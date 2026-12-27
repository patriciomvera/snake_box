import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2290109 : Store4 := (node (node (node (node (node (lf 57349) (lf 483373) (lf 13134568226422339960868) (lf 3539285)) (node (lf 46731190509587) (lf 40136939708425) (lf 69826572574827) (lf 3441023)) (node (lf 4228112407) (lf 46734814781461) (lf 1711436586065690716) (lf 136350717116456)) (node (lf 129754184654988) (lf 53332555702301) (lf 3227927) (lf 16912449615))) (node (node (lf 40133315338245) (lf 12819325103) (lf 62129454243881) (lf 3514795)) (node (lf 10256524826167014998022) (lf 1679437) (lf 13577312604388730732592) (lf 16643981319)) (node (lf 53328528777233) (lf 12618104422856248573974) (lf 140754602934462) (lf 139649520484396)) (node (lf 62125695639569) (lf 139103053717709) (lf 3309863) (lf 136353804124246))) (node (node (lf 112710479126669) (lf 17248493745) (lf 132506789159081) (lf 3285391)) (node (lf 6789122479188201341064) (lf 647239) (lf 1666398940255895602) (lf 131951596797976)) (node (lf 3020234789) (lf 123709622493385) (lf 17249018097) (lf 15033172035)) (node (lf 16174686353) (lf 69825364418591) (lf 3244351) (lf 16912449638))) (node (node (lf 5436219409) (lf 55531042086981) (lf 62129722466349) (lf 3449251)) (node (lf 6241394717) (lf 123709085556937) (lf 140754200363192) (lf 131951865233436)) (node (lf 89464347790445215167578120) (lf 6376087579) (lf 3514795) (lf 138551887888456)) (node (lf 12416524441) (lf 1585320401457348688) (lf 3162443) (lf 12416524441)))) (node (node (node (lf 1409359877) (lf 8389091373) (lf 65427854647335) (lf 3473751)) (node (lf 46731190542357) (lf 12101532530700077023240) (lf 69826438291503) (lf 10200743943)) (node (lf 10805829783) (lf 1531270608053633044) (lf 17181941980) (lf 11543273516)) (node (lf 7449485359) (lf 105181121531399715726917660) (lf 3490073) (lf 117661971955796))) (node (node (lf 40134926016521) (lf 1564831) (lf 66528037642341) (lf 3424613)) (node (lf 14429659287) (lf 6241755205) (lf 141303419347153) (lf 92369177608216)) (node (lf 10805829789) (lf 122060287959190) (lf 141304359002353) (lf 13893058618)) (node (lf 11879702701) (lf 9298167940976811344076) (lf 3178801) (lf 15033221216))) (node (node (lf 385041) (lf 140750240546976) (lf 7449976939) (lf 3441009)) (node (lf 7969822190145161576584) (lf 1695943) (lf 8523800679) (lf 92369446043676)) (node (lf 6778331173) (lf 119311307448473) (lf 3162371) (lf 16643981379)) (node (lf 417829) (lf 123710025195679) (lf 3547567) (lf 139654083887216))) (node (node (lf 14026940553) (lf 97926681115943859833552900) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 121506840682651) (lf 123709085524113) (lf 1153058409375531192) (lf 94569274638376)) (node (lf 127555698294953) (lf 14832853147) (lf 3211529) (lf 14362001487)) (node (lf 16711622825) (lf 1585320401323032608) (lf 3293515) (lf 16711622825)))) (node (node (node (lf 4630814725) (lf 1024029) (lf 108203214782563847118569510) (lf 3244381)) (node (lf 5704425477) (lf 128107668906121) (lf 139654017433774) (lf 12482723847)) (node (lf 12819095703) (lf 990910679573102740) (lf 2089087) (lf 116559775957036)) (node (lf 7449600047) (lf 139103053766869) (lf 3440925) (lf 131955623329876))) (node (node (lf 110511187435657) (lf 12819325103) (lf 66527500738601) (lf 3359079)) (node (lf 1261025489527685140) (lf 15906480325) (lf 9445818464107209818288) (lf 109961363914776)) (node (lf 10805813401) (lf 119311441764553) (lf 17249067249) (lf 12483067962)) (node (lf 11879686313) (lf 9298167940976408625308) (lf 3375413) (lf 139653010145376))) (node (node (lf 1695903) (lf 565315) (lf 68727060930667) (lf 3359091)) (node (lf 10404368998033204142098) (lf 53331750395977) (lf 206716307161192) (lf 109961632350236)) (node (lf 56628003282983) (lf 136904298930329) (lf 3227907) (lf 13893173320)) (node (lf 1556664) (lf 140202699579551) (lf 3211591) (lf 1556664))) (node (node (lf 7674638256168252833928) (lf 56630687899719) (lf 139104396091565) (lf 3416479)) (node (lf 720662262378037388) (lf 5839167571) (lf 8523833451) (lf 11274936360)) (node (lf 1417261) (lf 68725987057755) (lf 3211535) (lf 819279)) (node (lf 8254873627) (lf 9445746397716005191840) (lf 3342673) (lf 8254873627)))) (node (node (node (lf 581639) (lf 69823216705583) (lf 57731273498697) (lf 3375457)) (node (lf 1237015) (lf 1695949) (lf 13577312605488510992464) (lf 15033171975)) (node (lf 53328528793629) (lf 1761367) (lf 14093884496544365527102) (lf 11543560236)) (node (lf 62125695688749) (lf 123709890928797) (lf 3277089) (lf 123159664394326))) (node (node (lf 109962438246537) (lf 140200551866527) (lf 62129453998121) (lf 3506535)) (node (lf 119307280507029) (lf 15906480269) (lf 974899) (lf 117657945423896)) (node (lf 10805780625) (lf 136904298930391) (lf 17249050873) (lf 138550948364346)) (node (lf 16174686381) (lf 69825498701911) (lf 3522869) (lf 16912449636))) (node (node (lf 3288473609) (lf 46734412161093) (lf 62129722662989) (lf 3252619)) (node (lf 119857371906203) (lf 53331750363153) (lf 25233924200) (lf 117658213859356)) (node (lf 26940786663461) (lf 1794139) (lf 3350935) (lf 13422592072)) (node (lf 1556630) (lf 53332690051153) (lf 3408201) (lf 1556630))) (node (node (lf 82814444134824463330082835) (lf 13826064583) (lf 131957301805228) (lf 3539325)) (node (lf 1302559) (lf 5839151123) (lf 8255135803) (lf 123156577386536)) (node (lf 130304007577741) (lf 53332555767885) (lf 3326223) (lf 16107044943)) (node (lf 12752216218) (lf 57731139018789) (lf 3391829) (lf 12752216218))))) (node (node (node (node (lf 155653) (lf 483357) (lf 1603338648727093284) (lf 3359063)) (node (lf 5704425491) (lf 44535120437257) (lf 69826572574823) (lf 3473791)) (node (lf 6375596055) (lf 51132995510293) (lf 141304224653533) (lf 138549740404776)) (node (lf 1433647) (lf 68725987057693) (lf 3277079) (lf 16913129596))) (node (node (lf 22541666164741) (lf 12819325087) (lf 66527500755017) (lf 3539297)) (node (lf 84023517438318590189256710) (lf 5436448837) (lf 132507192107241) (lf 16912449543)) (node (lf 53328528744465) (lf 122610110881943) (lf 1153061708313116862) (lf 12482797626)) (node (lf 11215841098488869093392) (lf 121510330736797) (lf 3326247) (lf 138552827412566))) (node (node (lf 112711552966797) (lf 17248493729) (lf 136904835670185) (lf 3309935)) (node (lf 7969714099905612644488) (lf 778319) (lf 8523817079) (lf 136349643374616)) (node (lf 24741763391493) (lf 136904298930389) (lf 17249018081) (lf 819267)) (node (lf 483379) (lf 105784551419033653416149022) (lf 3277119) (lf 17046683750))) (node (node (lf 82209907429036952849055752) (lf 55531042021381) (lf 68726792429645) (lf 3473785)) (node (lf 6241361941) (lf 132505178579145) (lf 140754200232120) (lf 136349911810076)) (node (lf 10920940888539839889416) (lf 6107586587) (lf 3547567) (lf 139651399532616)) (node (lf 16711622825) (lf 1585320401457348640) (lf 3195211) (lf 16711622825)))) (node (node (node (lf 2483101701) (lf 8389091357) (lf 13208400242012188368966) (lf 3490135)) (node (lf 1677893637) (lf 12101532530700077006856) (lf 110620845065368920025317422) (lf 10469212167)) (node (lf 14966595743) (lf 12544200348022960848916) (lf 140754468831452) (lf 109962706092076)) (node (lf 7449468971) (lf 105181121517887267174711324) (lf 3522841) (lf 123159530176596))) (node (node (lf 40134926082057) (lf 2089151) (lf 62129454227529) (lf 3457381)) (node (lf 14429708439) (lf 7315497029) (lf 141303419314353) (lf 94568200896536)) (node (lf 10805829785) (lf 118761685827734) (lf 17249067261) (lf 116560715481146)) (node (lf 11879702697) (lf 8265136760400524181660) (lf 3211569) (lf 131956428636256))) (node (node (lf 385031) (lf 140750240481440) (lf 7449960491) (lf 3457393)) (node (lf 7969822190145161560200) (lf 1827023) (lf 8523800663) (lf 94568469331996)) (node (lf 55528088969221) (lf 136903762026649) (lf 3187075) (lf 16912449603)) (node (lf 303125) (lf 140202833862871) (lf 3178821) (lf 138555109113976))) (node (node (lf 11879587985) (lf 117111747322053) (lf 110016824881924623630434348) (lf 3219847)) (node (lf 86322065875085) (lf 132505178546321) (lf 8523849851) (lf 102265856147496)) (node (lf 127555161366664) (lf 14967070875) (lf 3326217) (lf 14362992726)) (node (lf 16711622809) (lf 123710025179297) (lf 3342667) (lf 16711622809)))) (node (node (node (lf 73735) (lf 8388976669) (lf 1908841) (lf 3277149)) (node (lf 117108525703317) (lf 7969930299079227113608) (lf 1974385) (lf 1695751)) (node (lf 14966579351) (lf 120960776315028) (lf 14093884496544902529118) (lf 117659287601196)) (node (lf 16040468655) (lf 121510733455517) (lf 3522845) (lf 136353669906516))) (node (node (lf 110512261177481) (lf 12819325087) (lf 57731139051561) (lf 3408231)) (node (lf 1261021641035644936) (lf 13758931085) (lf 9445818464106941382832) (lf 10201194520)) (node (lf 123705863938201) (lf 136903762043093) (lf 17249067233) (lf 12483084346)) (node (lf 97318390276241) (lf 1826911) (lf 3391797) (lf 835684))) (node (node (lf 113261375897744) (lf 581699) (lf 68726792478821) (lf 3391859)) (node (lf 102815008792731) (lf 62128917192781) (lf 206716307161192) (lf 10469629980)) (node (lf 1324083581899038726) (lf 136903761928345) (lf 3252619) (lf 116561655005256)) (node (lf 12752191638) (lf 9371954918371161129118) (lf 3227975) (lf 12752191638))) (node (node (lf 1812111379) (lf 98530627489893313900199942) (lf 132507057627309) (lf 3441021)) (node (lf 990879889489084564) (lf 6107603027) (lf 8523833435) (lf 13892911144)) (node (lf 3288703013) (lf 53332555816989) (lf 3244303) (lf 1695844)) (node (lf 94905178124557991190806554) (lf 9445746397716005126304) (lf 3227987) (lf 94905178124557991190806554)))) (node (node (node (lf 1122313) (lf 69823216705567) (lf 57731273498665) (lf 3408225)) (node (lf 17044108140563) (lf 1794253) (lf 13577312605488510992432) (lf 819207)) (node (lf 53328528793625) (lf 47834326425623) (lf 14093884494345342271550) (lf 131952938975276)) (node (lf 62125695688745) (lf 139103322218701) (lf 3211559) (lf 14362116182))) (node (node (lf 1155085) (lf 17114325151) (lf 66527500509225) (lf 3178861)) (node (lf 88520954929289) (lf 8707854109071898083468) (lf 1007699) (lf 123155503644696)) (node (lf 15100813465) (lf 136903762043081) (lf 141304224686305) (lf 139650460008506)) (node (lf 11879653521) (lf 53332690001951) (lf 3359035) (lf 17046683748))) (node (node (lf 5435957257) (lf 55530505183301) (lf 62129722662957) (lf 3375481)) (node (lf 119859250970779) (lf 62128917192721) (lf 141303956185305) (lf 123155772080156)) (node (lf 22542605918217) (lf 6376104027) (lf 3416479) (lf 13422608456)) (node (lf 1515689) (lf 53332690051105) (lf 3457353) (lf 1515689))) (node (node (lf 1220629) (lf 14362984647) (lf 138554371571884) (lf 3359103)) (node (lf 2214846487) (lf 102157552558725185994768402) (lf 2072701) (lf 11275108392)) (node (lf 11812577420) (lf 68725987057749) (lf 3490065) (lf 16107823216)) (node (lf 12752216218) (lf 59930162274341) (lf 3424597) (lf 12752216218))))) (node (node (node (node (lf 1161964988953313284) (lf 1024059) (lf 13134568226422339960868) (lf 3408215)) (node (lf 15944596496389) (lf 12101532530700077023300) (lf 69826572574767) (lf 3506559)) (node (lf 6375858207) (lf 1531274456545771588) (lf 140754468831452) (lf 139649252048936)) (node (lf 3288719399) (lf 68725718556749) (lf 3408153) (lf 17046683727))) (node (node (lf 22541666230281) (lf 17114325179) (lf 66527500754985) (lf 3375461)) (node (lf 10256777031044682629126) (lf 6241787981) (lf 132507192074417) (lf 17046683655)) (node (lf 10625473221738958618640) (lf 122060287959238) (lf 140203706269886) (lf 109963645616186)) (node (lf 11216124826914795126800) (lf 139103053717661) (lf 3457321) (lf 139652339056726))) (node (node (lf 112161729937549) (lf 104465954111648) (lf 136355549880520) (lf 3375473)) (node (lf 7969822190145161576596) (lf 909391) (lf 8121147495) (lf 138548666662936)) (node (lf 55528357437477) (lf 123709622493337) (lf 17248952545) (lf 835651)) (node (lf 417811) (lf 123710025195735) (lf 3326271) (lf 136355548954736))) (node (node (lf 11879456909) (lf 97926090784102505085681668) (lf 68726792429613) (lf 3506553)) (node (lf 85837127537679366701088780) (lf 132506252353741) (lf 136904768684216) (lf 138548935098396)) (node (lf 10920940892388331913224) (lf 104576584825608357357961242) (lf 3383707) (lf 14227767375)) (node (lf 16711622809) (lf 12986944728738600452128) (lf 3244363) (lf 16711622809)))) (node (node (node (lf 4630585349) (lf 368669) (lf 13208400242012188368934) (lf 3359067)) (node (lf 5704458261) (lf 114912455598217) (lf 140203907735727) (lf 11274616839)) (node (lf 10671579287) (lf 1531274456545656852) (lf 16980476124) (lf 11543371820)) (node (lf 4228243495) (lf 139103322218715) (lf 3195163) (lf 14227898452))) (node (node (lf 79791760605864921497911300) (lf 17114325167) (lf 62129454227497) (lf 3506533)) (node (lf 117658348617879) (lf 5167947789) (lf 9445818464107210014928) (lf 102264782405656)) (node (lf 15100813471) (lf 122060220711062) (lf 141304358969585) (lf 117660227125306)) (node (lf 132503030849705) (lf 9298167940976811344028) (lf 3244337) (lf 136354475212896))) (node (node (lf 9961593105864873607174) (lf 1153025970560958624) (lf 1941613) (lf 3482023)) (node (lf 1269787) (lf 1958095) (lf 7986798679) (lf 102265050841116)) (node (lf 6778363941) (lf 136904298930377) (lf 3195139) (lf 17046683715)) (node (lf 169328146415636) (lf 140202833862815) (lf 3195205) (lf 139654620758136))) (node (node (lf 14027071633) (lf 13691846853) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 121506572230805) (lf 132506252353681) (lf 8389615723) (lf 11274838056)) (node (lf 1044936280432255112) (lf 1810525) (lf 3244301) (lf 15033172047)) (node (lf 136901614182553) (lf 141302345474265) (lf 3178833) (lf 136901614182553)))) (node (node (node (lf 188423) (lf 1423205655862673436) (lf 62129454243941) (lf 3277151)) (node (lf 10470228117) (lf 876635) (lf 62129856946257) (lf 14227767303)) (node (lf 14966841503) (lf 118761551593620) (lf 14093884496544902529086) (lf 123156845821996)) (node (lf 16040583343) (lf 139103053766813) (lf 3178785) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 17114325179) (lf 66528037642313) (lf 3424615)) (node (lf 1261025489527685128) (lf 15906611405) (lf 1007735) (lf 13892780056)) (node (lf 10805813393) (lf 119311441764505) (lf 141304224751857) (lf 131953878499386)) (node (lf 132503030833321) (lf 53332690034775) (lf 3473717) (lf 16107044964))) (node (node (lf 1187857) (lf 680003) (lf 59930565189677) (lf 3424627)) (node (lf 120409073885339) (lf 53331750395921) (lf 25233924214) (lf 13892812828)) (node (lf 1324114368627269638) (lf 8265118743802991411352) (lf 3285391) (lf 117661166649416)) (node (lf 1507478) (lf 9371950412022486253726) (lf 3342663) (lf 1507478))) (node (node (lf 1812127763) (lf 98531217785703672605851654) (lf 139104127393965) (lf 3473789)) (node (lf 990879889489084556) (lf 5704933395) (lf 8523833403) (lf 116559507521576)) (node (lf 7315267629) (lf 68725718605909) (lf 3260687) (lf 835663)) (node (lf 12752216218) (lf 9445746397715736690848) (lf 3342675) (lf 12752216218)))) (node (node (node (lf 13745036271621) (lf 1432179320012783646) (lf 66528037642343) (lf 3440993)) (node (lf 47830433718291) (lf 1794255) (lf 111225344864161882050265136) (lf 835591)) (node (lf 18143888220177) (lf 12618104422856248672326) (lf 140754603065566) (lf 136350985551916)) (node (lf 62125695672361) (lf 123709890863261) (lf 3227943) (lf 14362132566))) (node (node (lf 9887797121270329483268) (lf 17248542897) (lf 136905372803273) (lf 3195245)) (node (lf 119307280490633) (lf 1695823) (lf 1007667) (lf 10201366552)) (node (lf 15100813457) (lf 119311441666201) (lf 17249050865) (lf 1695811)) (node (lf 16174686377) (lf 69825498701855) (lf 3244349) (lf 16107044966))) (node (node (lf 3288604689) (lf 55531042054213) (lf 68727060930637) (lf 3408249)) (node (lf 1286173) (lf 101553310987325458780586000) (lf 136904835801273) (lf 10469802012)) (node (lf 26940786663433) (lf 6241869907) (lf 3449251) (lf 131954818023496)) (node (lf 1515673) (lf 53332689952801) (lf 3490121) (lf 1515673))) (node (node (lf 1677893651) (lf 1646665) (lf 1957999) (lf 3383707)) (node (lf 4228128799) (lf 1744981) (lf 8389615709) (lf 11275124776)) (node (lf 15839133869) (lf 53332555767837) (lf 3490067) (lf 16643981391)) (node (lf 1532058) (lf 1603340847951945796) (lf 3473749) (lf 1532058))))) (node (node (node (node (lf 872488965) (lf 3959791645) (lf 61029808136231) (lf 3424599)) (node (lf 1946361877) (lf 12101532526851584983048) (lf 69826438324327) (lf 3539327)) (node (lf 10805829787) (lf 1531274456545771540) (lf 17181941996) (lf 102266124582956)) (node (lf 4228259887) (lf 68725718556701) (lf 3473689) (lf 17047347326))) (node (node (lf 40133852274697) (lf 1564847) (lf 57731273269289) (lf 3391845)) (node (lf 10671562903) (lf 7315529805) (lf 141303419347177) (lf 85772107743256)) (node (lf 10625756950164884652048) (lf 999917878962077846) (lf 141304359002361) (lf 12482895930)) (node (lf 97318524526761) (lf 139103053652125) (lf 3522857) (lf 15033204832))) (node (node (lf 253969) (lf 140750240546992) (lf 131957033337000) (lf 3408241)) (node (lf 7969822186296669536392) (lf 1712335) (lf 8121147479) (lf 139648178307096)) (node (lf 2751766533) (lf 136903762026697) (lf 9482770506747171700960) (lf 16107044931)) (node (lf 3959840787) (lf 140202833862875) (lf 3350935) (lf 138554572243056))) (node (node (lf 10805715081) (lf 97926681079912863791333380) (lf 59930162339885) (lf 3539321)) (node (lf 88521223397517) (lf 132506252353737) (lf 1153058409375531192) (lf 139648446742556)) (node (lf 101166882300040) (lf 14967087323) (lf 3178761) (lf 14228774996)) (node (lf 12416524441) (lf 1585320401457250336) (lf 3260747) (lf 12416524441)))) (node (node (node (lf 4630683653) (lf 1024045) (lf 13208400238713586106406) (lf 3178845)) (node (lf 5704491029) (lf 128107668906181) (lf 131957436039342) (lf 11543085063)) (node (lf 14966579355) (lf 120960776315076) (lf 140754468831452) (lf 13892943916)) (node (lf 7449468967) (lf 123709890977949) (lf 3244315) (lf 14227914836))) (node (node (lf 92919001391241) (lf 17114325151) (lf 66527500738633) (lf 3539301)) (node (lf 1253401) (lf 7315628109) (lf 8892402629997261095088) (lf 10201096216)) (node (lf 88521223381137) (lf 123709622509781) (lf 17249067257) (lf 123157785346106)) (node (lf 16174686383) (lf 9298154428528259072156) (lf 3309873) (lf 138553498501216))) (node (node (lf 1695889) (lf 140749837828256) (lf 62129722712165) (lf 3539313)) (node (lf 10404224882845128286226) (lf 1712209) (lf 2039929) (lf 10469531676)) (node (lf 6778298373) (lf 123709622395033) (lf 3219847) (lf 13422420040)) (node (lf 12752191638) (lf 140202699612375) (lf 3342661) (lf 139654889193596))) (node (node (lf 14027202705) (lf 1630279) (lf 139104396091597) (lf 3391869)) (node (lf 121506572230797) (lf 8855446076609906966728) (lf 8389615675) (lf 109962437656616)) (node (lf 1044936280432255112) (lf 53332555817045) (lf 3162383) (lf 15034081376)) (node (lf 1531963) (lf 8302034753247350751392) (lf 3211601) (lf 1531963)))) (node (node (node (lf 319495) (lf 1564735) (lf 66527500755045) (lf 3318163)) (node (lf 14228324501) (lf 12175328519692063703106) (lf 62129856946225) (lf 14362001415)) (node (lf 1318945) (lf 120960574849172) (lf 14093884496544902398014) (lf 11543543852)) (node (lf 1450033) (lf 139103322218709) (lf 3244321) (lf 139652204838996))) (node (node (lf 109961364504713) (lf 140200551866543) (lf 66528037642281) (lf 3457383)) (node (lf 1261025489527668744) (lf 14832738445) (lf 974931) (lf 116558433779736)) (node (lf 15100813469) (lf 123709622509769) (lf 141304224751841) (lf 136351925076026)) (node (lf 11879686289) (lf 69825498701915) (lf 3506485) (lf 16643981412))) (node (node (lf 2214731785) (lf 1613893) (lf 68727060930661) (lf 3539315)) (node (lf 120409073901723) (lf 62128917192777) (lf 206716307161192) (lf 116558702215196)) (node (lf 1384489) (lf 9150593986187708924056) (lf 3326211) (lf 123158724870216)) (node (lf 12752191638) (lf 1843297) (lf 3375433) (lf 12752191638))) (node (node (lf 5570224147) (lf 98531217821735768159698950) (lf 138554573168844) (lf 3506557)) (node (lf 990879889489035404) (lf 6107619411) (lf 8255266875) (lf 117659019165736)) (node (lf 7315234853) (lf 51133398294557) (lf 3293455) (lf 1695846)) (node (lf 1556667) (lf 9445746396616225063072) (lf 3375445) (lf 1556667)))) (node (node (node (lf 22541129293829) (lf 1564859) (lf 62129454243913) (lf 3490145)) (node (lf 47830836387863) (lf 14631420108) (lf 13577312605488242360368) (lf 16107044871)) (node (lf 53328528777241) (lf 12618104422856248672278) (lf 140754603065534) (lf 138550008840236)) (node (lf 62125695672337) (lf 139103322218653) (lf 3260711) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 17248542881) (lf 136905372803241) (lf 3309933)) (node (lf 119309428007049) (lf 663631) (lf 679987) (lf 10201382936)) (node (lf 8264866511433774596240) (lf 136903762043033) (lf 17249050849) (lf 14227767363)) (node (lf 132503030800529) (lf 69825364451415) (lf 3326269) (lf 16643981414))) (node (node (lf 5436088337) (lf 55530236715013) (lf 68727060930605) (lf 3424633)) (node (lf 2214830101) (lf 101553901283135817486237712) (lf 140754200363224) (lf 10469818396)) (node (lf 10920940892388331929636) (lf 6241869851) (lf 3482023) (lf 136352864600136)) (node (lf 2039993) (lf 53332555735073) (lf 3539273) (lf 2039993))) (node (node (lf 46730922074131) (lf 44535120453701) (lf 62129856929895) (lf 3408255)) (node (lf 6375612447) (lf 51132995625029) (lf 8389501021) (lf 131952670539816)) (node (lf 129754184654988) (lf 68725987057741) (lf 3211543) (lf 16644694136)) (node (lf 12752216218) (lf 1603340847951945764) (lf 3490133) (lf 12752216218))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4621484170f79 0x1f443d9841d0f69 0xdcc1da83e28fa3 0xb4c1c083e8876b) (w 0xe541d3829e8fa7 0x1cac12e83048fab 0x147a3ebc7250e62 0x4dc12547d9891a)) (q (w 0x15bc33485a88fb7 0x1f7e33885b28fbb 0x19c432e47e18cba 0x14123f2c66f0fc7) (w 0x19642f247e7872e 0x1414b85510fd3 0xa7a3f6c2610fd7 0x17e23f7c38d0736))) (q (q (w 0xe8414f47f18ce2 0x193431547f38722 0xffc3fbc5b50feb 0x1fee2a985508ff3) (w 0x19ac2b847fd800a 0x1ffe002804d0a9a 0x18c2400c43f09c1 0x201631288038cfa)) (q (w 0x138a403c2ed07e5 0x202e0f288098696 0x17fa406c6710cdd 0xfc038480f8ac2) (w 0x1342ac85789023 0x6022bcc5d50ab3 0x34c0fc4813807e 0x15bc3348566902b)))) (q (q (q (w 0x13022b3c04d005a 0x203c2db48178ca2 0x206e33885849033 0x158c2dc481d8b66) (w 0xe741c7829e903f 0x208e22685069043 0x1a04303c6610c0d 0x1432413c31f104b)) (q (w 0x200c32d4829874a 0x20b6318840c9057 0x742417c09903a5 0x19f433d4831842e) (w 0x18d633086349067 0x144c41ac8330c89 0x186a41cc49b106f 0x188430f483b8ce2))) (q (q (w 0x20f61d285088c3f 0x2b241fc2570629 0x21060e881d50222 0xa5c2b8866b0bc5) (w 0x19f43224843809a 0x211e18c8840908b 0x362424c33309c5 0x20cc30c484b821e)) (q (w 0x19042cf484d8a26 0x405081530b06 0x6f425945838006 0x213e09d86f88b3f) (w 0x21461a7813b0191 0x1be4427834f0191 0x18a63308628909f 0xd4c1a484d50f25))))) (q (q (q (q (w 0x215620e84d290a7 0x13a242bc53909d1 0x1fc432e44e986a6 0x216e0d8816690b3) (w 0x6f438d485d83ce 0x20ec2fc485f8362 0x1632430c3e91077 0xc32431c57f0cd6)) (q (w 0xbc4184486586fa 0xfa42ae861c90cf 0x21941be88608abb 0x21ae238850690d3) (w 0x7402480470b05 0x110c2724583803e 0x21be338862690db 0x6ac02948718c8e))) (q (q (w 0x21d63f1862690e7 0x215a2c9c5630b25 0x89c0e7487786a6 0x324095805310f3) (w 0x73a43ec34910f7 0x19342fe487f8452 0x88c02948818c56 0x7343fb84028447)) (q (w 0x220e39480528fef 0x5ba442c22b0a3d 0x14e427148878036 0x222e20b84029113) (w 0x732446c1a702cd 0x69c0b5488f903e 0x22460f081d482d7 0xd1c27248938132)))) (q (q (q (w 0x225e3268674912b 0x74449820d0d55 0x22640d888869133 0x8ac0eb488783b6) (w 0x120c36381db1133 0x18942b28631081a 0x1af436184c51116 0x110422186c10d7e)) (q (w 0x224c35888870826 0x8400e800b001a 0x16422b2c5830132 0x198a2c1c5fb0cc2) (w 0x18ac26985918abe 0x28244dc403110f 0x11c4282486390c6 0x227e430830c913b))) (q (q (w 0x1bf2450c36d0a09 0x77442748a3898a 0x21aa434c6f510d2 0x77443d48a58a7a) (w 0x16c02a88690692 0x1bbc00e86a90de6 0x2402b80990042 0x159400f801b001a)) (q (w 0xd3c09980c88acb 0xd2404980c68267 0xc2417886b8818f 0x206418448698676) (w 0x229e10f81ce90f7 0x1b1410288a98d5a 0x70c454485790ae 0x17fc43488569153)))))) (q (q (q (q (q (w 0x22a40e685b70ac2 0x110c0f488950d6e 0x215e44886b10d86 0x1382422c8450c61) (w 0x8bc02948698a72 0x14ac1248891845a 0x2400688569153 0x264010801d0016)) (q (w 0x22ae10b81ce90af 0xc2a456c8871115 0x1634068836306be 0x219c051857f0a9e) (w 0x2400680030002 0x28e2b2801d008e 0x160406785530b1d 0x40e680a10386))) (q (q (w 0x11c00580090006 0x1b5a1b1c565003a 0x3222a9c6d510fa 0x131c3c4487d8262) (w 0x214e1a4833d10a6 0x214c0f0887d0aa5 0x4c404980c08aa7 0x22be368875303ce)) (q (w 0x22ba458c3a50625 0x19742ff80a30aa6 0x16cc2db855b0ac2 0x8402a801b06c6) (w 0x154e42b85650132 0x3d415c81b10089 0x4dc29f850f049e 0x81406740458732)))) (q (q (q (w 0x2842bf854f0b1a 0xc00080450d8a 0x1a9c0668055008e 0x17fc05186b70aca) (w 0x741b185b70ac2 0xd7c1f240458aa6 0x218c06840a186c2 0x600180010142)) (q (w 0x11c00080450d75 0x186c2b2805b00ae 0x741b185b30ab6 0xb841fb40018aa6) (w 0x60ed8000808b 0x1b2404c801b10f9 0x8437783530aca 0x7c00e80010d52))) (q (q (w 0x7400086a903ca 0x24c06140a1803e 0x28c37a88530187 0x156c2b0865d0bfe) (w 0x6c1b185b30b6e 0x1c0401086ef0132 0x159436481310142 0x7c00e80010d52)) (q (w 0x2861a480c28003 0x28e0f6844309d1 0x14a061c23703ed 0xee428b40cf834e) (w 0xae611081f6834f 0xd7e09582e180a6 0x322111c2210445 0x160c072435f86be))))) (q (q (q (q (w 0xf9604988b086c7 0x1482287c37b113d 0xdf41b1454f8796 0x3540fe436390ca) (w 0x15861e685208aa7 0x14a2b2c44d0a09 0xb820b5c0d302d6 0xa5a170c1fd01a6)) (q (w 0x11c40be45838bc6 0x88c0b581f48b1b 0x81435386ab0d5a 0x21a43628211041e) (w 0x1ac435a81e90886 0x7d611181f682d7 0x18ac2af85b50399 0x70c35f86bd1116))) (q (q (w 0x1b0c35a81f50d5a 0x2c02a802102d6 0x224c00d800d0012 0x120c24c416b803a) (w 0x1bd41a4835e83eb 0x80c42786eb06c6 0x20ec1f3435f8de6 0x1c1437b83b910ce)) (q (w 0x32445486f5067a 0x4cc37c81310142 0x286379835f0d92 0xd7e069823303f1) (w 0x1c00d81dd0141 0x15c02a8009001a 0x1bbc000809900b6 0x7c00e86a90042)))) (q (q (q (w 0x31c37a400182d6 0x1b2409986f90a1e 0x438181dd0422 0x15c004800d0036) (w 0x84377809900b6 0x7c00e816b0d52 0x1e33085fa8003 0x5243db40098ce6)) (q (w 0x8621d84d8803b 0x28625c84bd0a2d 0x31e28d84b50a31 0xc7a099c4bf0611) (w 0x19ac2a6416b85e2 0x120c1dc80c686c7 0x152c2f082968a1f 0x1ac0c980528a33))) (q (q (w 0x146e26184d28327 0x14a2a5c46f053d 0x1b7a2f0c1c1035e 0x1b722f1c4d3098a) (w 0x178e2f186df082e 0x13520d6c1ad00a5 0x1ac02945fb8986 0x15d432085c28bff)) (q (w 0x213e10f81f88b87 0xc5a301c67d0c05 0x189c1ff48538722 0x218e05481d490af) (w 0x21f621c82d70511 0x19942c4c6210b11 0x227e26c80b11127 0xac26c88930165))))))) (q (q (q (q (q (q (w 0x22a602181809127 0x155614b85550bcd 0x1f0a0a1c14302c9 0x2ec0b345e7898a) (w 0x22be21184d68177 0x2da459c08d0611 0x22de08f88b58056 0x7ac45cc33f09c5)) (q (w 0x22f605481d29177 0xffa45fc25d0619 0xdf445f48c188b6 0x592462c08f1187) (w 0x10ac20248c78036 0x104c1ff48c984ba 0x2336054832a9197 0x100a467c861117d))) (q (q (w 0x179414b46278c4e 0x100c440830891a3 0x156c32e84d7096e 0x22445b46278c4e) (w 0x135c42c830691a7 0xffa42cc4c705e2 0x235e26888d590ea 0x22a22adc55b10ad)) (q (w 0x19a42b7485788ea 0x169246cc04d0bda 0x16442d2455f8abe 0x169608780da8b23) (w 0x176246dc2710815 0x15c402648dd8fbe 0x158e2b1858a8ae3 0x1f860e687e109b1)))) (q (q (q (w 0x1404315c8970c55 0x237e08f83e8912f 0x132315c62b07f9 0x14a3eec1a30fba) (w 0x1eea470c1b70352 0xce427148e38292 0xc1a473c54311cb 0x23ae0e688e9897e)) (q (w 0xff22d9c5b30bf2 0x12ec18348ed84ba 0x23c61bd830691df 0xff223fc47f0fd5) (w 0xbc412e83091102 0x227c209816891e7 0x59a47ac8790132 0x23405b48f78036))) (q (q (w 0x15762ae865e91f3 0x135247dc2d709b2 0xa223f1c66f0fc6 0x4240e748fd85b2) (w 0x22c619888b091ff 0x16ca480c44d0a19 0x2341bd80b71036 0x52421681649037)) (q (w 0x17ae2f582969207 0xc1a482c3a5062d 0x6c412349079032 0x21e60ed88789213) (w 0xa1418e86030bad 0x1922485c41f04e2 0x492486c65f0cc2 0x1342487c08d011e))))) (q (q (q (q (w 0x152400249118852 0x4bc07b45498cd2 0x13ac28b412f807e 0x2456019816c9227) (w 0x245e04c83b30651 0x246637c84250f51 0xeb248dc22b03a1 0x134a1d6c3b10536)) (q (w 0xb5c25043b1886e 0x75e05381d6923b 0x19bc338865d09b1 0x247e01780708cdf) (w 0xca2490c8910a41 0x6ec43949238152 0x249e41086c8924b 0x24a60a681410df5))) (q (q (w 0xf2c1fa82e91241 0x87c37549218a66 0x8a411380529257 0x179e26185e6925b) (w 0x1d6a497c3670649 0xeb2498c41d086a 0xc1a499c1310276 0xc04201493585e2)) (q (w 0x14c0d4824a8603 0xcdc49049379122 0x20b633e882c9243 0x92a49cc8210d99) (w 0xbac408493b844a 0x1cec1dc872c9023 0xa741d4493d8e5e 0xda40fc493f8532)))) (q (q (q (w 0x250e15b817e9283 0x15d24a2c1490e2d 0x170c02645758c82 0x190604c80c48b87) (w 0x251e14c829d075d 0x24e610282111271 0xfd2490c9210e59 0x15824a4c2cb058e)) (q (w 0x11f424f45618a66 0x120c399494b859e 0x14c1118814929b 0x16524a7c1b70352) (w 0x4942cac56f0cd2 0x9fc18e4125809a 0x1654026427f87c2 0x89440a85e08b2b))) (q (q (w 0x14cc2b08936902b 0xbcc3f54561844a 0x16cc183814705ea 0x81436649518bf2) (w 0x205449d49538422 0x255621784d6902b 0x5ea4abc23503ed 0x131442a4959807e)) (q (w 0x12dc48381cc92b7 0x19c432e84d50972 0xad445445b38b66 0xbf410f89410752) (w 0x5243da43a989f6 0x24fc4a783a89153 0x16ca483c4fb05fa 0x2564496495d811a)))))) (q (q (q (q (q (w 0x13ec17e893f12bf 0x258e04688f492c3 0x259608b81db0d8e 0x258e0ed89630d81) (w 0x1724046858b0161 0x135410286670d5a 0x258c29889650986 0x4a402988790132)) (q (w 0x91c08b8933026a 0xbf427d81db048a 0x258e102873a8b17 0x1cc24b2c2050e69) (w 0x2342d989678292 0x9124b4c36d0d5a 0x25a44b5c93303ba 0x25842c582050dd6))) (q (q (w 0x241c27d82fd127e 0x162c0dc89648b17 0x11040b4458b920e 0x25a610286ac920f) (w 0x11744b6c45112a1 0x23c425d850112df 0x197433889718bf2 0x1bac21b84d90cde)) (q (w 0x81439186910e4e 0x1cba337c969011a 0x7744b9c66f040a 0x25840e8897583b6) (w 0xea62c5836d0752 0x258635481490d79 0xb824bbc67112d9 0x6dc27d82fd127e)))) (q (q (q (w 0x25d40eb897292f3 0x25ee0ee81d692e7 0x14c496897912e5 0x13ec17e893f06da) (w 0xea40db81a90362 0x1f9428043a98b16 0x1f96275851b0b17 0x81410f872912bd)) (q (w 0x197422e8976927f 0x23421b83b10fca 0x1e1c35a86f30986 0xaf4349873d0ef6) (w 0x257e21b851a8763 0x76c0ee83b11041 0x1f6c12285330a8a 0x1f6e09b836d127e))) (q (q (w 0x87c11482051105 0x72c46380ca927f 0x2a419348c780f6 0x169c4638950864f) (w 0x117422885c90ce2 0x146c3f286670cba 0x92429983ed0f0e 0x1a4c15e836d03ba)) (q (w 0x147a1f6c4370e7a 0x1bcc1f683b10a66 0x65c41082cd0ef6 0x6c40d481b7127e) (w 0xdb409b87db0372 0x18c420543a98752 0x11340be43ed8cfa 0x1f6e0f081d08c63))))) (q (q (q (q (w 0x251c1d6821f1271 0x1b9a410c4fb05fa 0xad44a148c78422 0xbf44a083af1273) (w 0x20864a9882109f6 0x74a4a1c3670a41 0x75c029497383ba 0x6dc49f894703ba)) (q (w 0xbf427d88210352 0x19c44b687e492ef 0x1a9c32e8437011a 0x1b4c2f186e1124e) (w 0xeb41b6868b0d9e 0x84427d82fd128e 0x249c2b088c6924f 0x24fc4a083af0542))) (q (q (w 0x6dc4bb81b90362 0xeb44a388210352 0x74a150c4fb05fa 0x4b402943af8156) (w 0x6a40db89470542 0x208427d82fd075a 0x1c1a150c3a912a6 0xeb610f83a9840a)) (q (w 0x9222b0c4250e31 0xbf427d893303ba 0x25144ae4821875a 0x91c0ed86e9118f) (w 0xdb41d688210d56 0xdb446386aa924f 0x14a410c821118f 0x6ac12489338252)))) (q (q (q (w 0x1ba40ed893f8376 0xeb438789271042 0xbf427d896a9043 0x23d40294927875a) (w 0x91408b81350252 0xecc19248f583b6 0x23d446386e8928f 0x1c3c49386ab011a)) (q (w 0x9040e848c7875a 0x9061d688c71042 0x9041d6c2110d95 0x196a120c20f0542) (w 0x1fec2c742a19066 0x2042068c0d1000a 0x19f440b458f8062 0x8cc4ac80528ff7))) (q (q (w 0x8c40e842338462 0x20463fd85b08463 0x130c3f1c7e30a01 0xdec2d9481789d6) (w 0x16ee33e85ba8b67 0x97433187f50809 0x1c940a484310042 0x1f8a410c6eb0e62)) (q (w 0x205c39d47e386f6 0x1ed2463c37b040a 0x208247ac431086e 0x12a42c7891f040a) (w 0x93c26784fb0a8e 0x87c0c0844d0456 0x774122892d007e 0x12a42a284768953)))))))) (q (q (q (q (q (q (q (w 0x3d406d829b0302 0x87c114892d007e 0x13ec0ee824f048a 0xe1414b44778482) (w 0x163e10287288953 0x11dc0ee8245043e 0x208610f824488ef 0x16cc18683fb0e61)) (q (w 0x1cbc046837b118e 0x197433885f90d5a 0x153400248c789aa 0x12ec31887e28a9b) (w 0x197433885f911e2 0x87c0fb47e389aa 0x8ac10288c6924f 0x16ca463c1db048a))) (q (q (w 0x1cbc375808d12ce 0x231e46382050d5a 0x1cbc39a837b12e9 0x92c1228531040a) (w 0x231c26189630456 0x36a463c92708ee 0xfc40380f506d6 0x15141258229125a)) (q (w 0xfc04b80f6900f 0x170c10e4967925a 0x126c08281a10b87 0xbd4260496b8a26) (w 0x15440e68147000a 0x8c008816292db 0x714459800502aa 0x15442ce896d097e)))) (q (q (q (w 0xdd42544551811a 0x140415589508953 0x19642f284a9061a 0x120424284830aa2) (w 0x154604684eb0bf2 0x145424d819b12d5 0x17e60a387fc8bcb 0x114427f845d12a1)) (q (w 0x114621b85510bca 0x1ab439a86eb011a 0x19c439186910e4e 0x19f433d86510cba) (w 0x198432486730cb6 0x17242dc85a70cbe 0x81427584d50cce 0x92c299880712c6))) (q (q (w 0x259c12281db118e 0xbf41208477124e 0x201c2618962900f 0x259c463824b0a66) (w 0xbf41208477124e 0x154427f85e4900f 0x15143bd83b1086e 0x169c2dc87e30ede)) (q (w 0x194433d86730c92 0x19f433085c90ce2 0x196c32f86670cba 0x1e1c27584c309aa) (w 0x9140ed86f30a4a 0xb340f7821f0496 0x1cf434982bd0596 0x11dc40386b5011a))))) (q (q (q (q (w 0x24ea1d8c8070b1e 0xdec4b844778a62 0x141b1857e8aa3 0x15d62ba804c86c7) (w 0x12044b687e90951 0x15fe4b788168953 0x1b823f1c1dd1041 0x14cc23b86db0aa2)) (q (w 0x11de36986cf0d16 0x16cc2a8c1490db9 0x1a9c04685450db6 0x1fa422886e08fd3) (w 0x23436986cf0d16 0x194432e86710d4e 0x19cc32d867d0cf6 0x169c32f86610c92))) (q (q (w 0x178c33385c90b72 0x11dc37384c309d6 0x23433086710ce6 0x1a9c364865f0cba) (w 0x1f8c0f783b10bc6 0x87c12281db0496 0x84435344518422 0x19ee241840c88ef)) (q (w 0x1f8e11585310499 0xec61d8845112a5 0xf34291894b07e5 0x12a424d44518a66) (w 0x1c9c2bf84eb09fe 0x197433882050e46 0x192432d867d0ca2 0x17242dc865f0cc2)))) (q (q (q (w 0x12a621b84d50cce 0x11422bfc37b0cdd 0xb3424844519122 0xf5616583d48923) (w 0x123a1e9c2cb07a5 0xb1c177448f859a 0x64e166819285df 0x292292c2350a49)) (q (w 0xafc16e40a5802a 0x9ce00c827285bb 0x9da13ac01904e9 0x4c01642778032) (w 0x9961288264805b 0xf0a134c25104d1 0xb1424543c38586 0x99e12882668917))) (q (q (w 0xbea16fc2bf05bd 0x5c0a942fb84aa 0x55600b815482a7 0x21da2dcc41707fd) (w 0x4c2b3465183d6 0x197e21a88fa8acf 0x12337c4cd1215 0x15cc02640058aae)) (q (w 0x15be2b7804c8aaf 0x18a026c5770099 0x15f403c40638af6 0xa5e2f4829680f3) (w 0xbea2b9c5f505f5 0x18341b242fb8be6 0x15de32984c086cb 0x13022bdc6550981)))))) (q (q (q (q (q (w 0x19f41b244c18cae 0x15f632685da86cb 0x192a2edc64d0c6d 0x18842ee45e98c9a) (w 0x17ce310860a8bbb 0x1e2031c62100c5 0x19c42bb40798c42 0x15ee330857a8aef)) (q (w 0x15ba2d3c5c90b4d 0x19ac2e6456f8cd2 0x1736335863c8b93 0x160a2a6c66b0a99) (w 0x19642e945838cd6 0x160632c85808ba7 0xbea2cec6590b39 0x185c02642fb8cb2))) (q (q (w 0xa5e30b8296809b 0x168a2b5c5c70ad5 0x171c2df45a38b8e 0x17162e385c48b7f) (w 0x9ca002c5c70009 0x94c13a427384a6 0x9de129827684eb 0x9d2139c2c104e5)) (q (w 0xb0413b42758582 0x9e6164827884ef 0x224a13dc2c904f5 0x14c440a45c78876) (w 0x182e39489208beb 0x8943c383b91225 0x1544364460d842e 0x7f61b481fc8aa3)))) (q (q (q (w 0xc5a30bc3b70fd5 0x213a158c2b50562 0x7143fe40d781ae 0xc417580708c43) (w 0x2ac087832885d7 0x79c122410f81b2 0x75c47046378362 0x18f610f81dd048a)) (q (w 0x1ffa067c1b3019d 0x5920d9c6f10dda 0x11341ff464b828a 0x194e0a288c08c9b) (w 0x1956160857904ed 0x21f232bc14507fd 0xcec3b046598056 0xb4c42146618f46))) (q (q (w 0x161e2be85868cd3 0x112c02686430915 0x13d428a81f30316 0x7ce2d385de8317) (w 0x112e0e688dd0515 0x1c6a245c2f5060d 0x58a2efc70f0a96 0x10e40b246438046)) (q (w 0x48c05b466b8056 0xef44214671804a 0x974201467d876e 0x1452403c4330fd3) (w 0x69a40ac4c90906 0x12042c141a78996 0xb64168867c90ef 0xdbc1bc85ea85a3))))) (q (q (q (q (w 0x224629c850890fb 0x100a2b2c56507fd 0x13d440a489384ae 0x231e27a81a69183) (w 0x2376044837d060d 0x23ee05583d30649 0x22fa485c8710935 0x1762490c5850fe2)) (q (w 0x974143840310de 0xdf449088d28bb3 0x14642f648d38112 0x106c1ff45ed85be) (w 0x102c2ed85b49243 0x174c3108273039a 0xcaa49dc4830992 0x4c05948fb91f6))) (q (q (w 0x5044a2494b802a 0x27c04e87fe928b 0x258e0ef84e092a3 0x23824b3c09903b1) (w 0x93c124896b8452 0x7524b7c1df12db 0x12fc459497183be 0x18b440f880f039a)) (q (w 0x1c424bac4030c5e 0x120c41c49778402 0x86c28b48398842 0x1fe63fc81cc8437) (w 0x11343db801d085a 0x1b0c0e1808d0a1a 0x113c24d49798f26 0xdbc183497d8902)))) (q (q (q (w 0x264058497f85e6 0x260e22783fe9303 0x25e64bc853d0f89 0x261624184c90a25) (w 0x13024bcc9790a11 0x1cda260c2f10996 0x13024bcc89112f2 0x24ec3e044c189ea)) (q (w 0x260c130826311a2 0x13044bf8403100e 0x16d440f880f0fea 0x52421681cd0b6e) (w 0x2343c0874b0d46 0x150c3dc87af0386 0x130639c86c50f2a 0x1306260852f0f9d))) (q (q (w 0x1e0c100896d0e3d 0x24ee1a684e2900f 0x1ce426081df100d 0x261e16b88ce8983) (w 0x26260e882170a29 0x1f1c0ef8541100d 0x25e439c87cb0982 0x93c4b586e88983)) (q (w 0x77c37982010492 0x53c20148078a72 0x25e622c88d092d7 0x1a02403c8070dd5) (w 0x1bcc14f457b8af6 0x1c0c40387009317 0x12143ff44c18982 0x94417a87b50d36))))))) (q (q (q (q (q (q (w 0xb0c1ed830d060e 0x99a403c5170a2a 0xbd4183830906f2 0x26362b885c90a9a) (w 0x201e10c853d100d 0x260c20282610b05 0x264617a87fa931f 0x121428a49938a9a)) (q (w 0x21da4cac4f50432 0x21de250849b05a6 0x265e27a83bd0435 0x940d082db00c5) (w 0x2666240851280c7 0x144a4cdc2550ff5 0x15c24cec2c50586 0x1fc4403899b1326))) (q (q (w 0x51c27a899d0cba 0x70c40f81cd0292 0x196c41989971296 0x135433385630ce2) (w 0x342403c08d0986 0x12240c5807580ea 0x263410c89950a2a 0x19c440388b50162)) (q (w 0x1fc42dd899712fe 0x80c419899d0cba 0x207c0e68149028e 0x13d432d81c31336) (w 0x199c2b1808d1296 0x49a068c4c309aa 0x3fc28b45958b2a 0x26443fe40ff81fa)))) (q (q (q (w 0x20cc07f81270b2e 0x99a093c4f51336 0xbd418383090552 0x15bc2b885cb0a9a) (w 0x13d4081821a8b2f 0x62c1b080748437 0x265428b85150912 0x2c410d85970432)) (q (w 0x26742dd8127116a 0x252c27a899b1066 0x49e1b180a480eb 0x2cc3fd82f105ea) (w 0x34403a8047004a 0x51c0a4899b1296 0x2340e181cd0406 0x207c2b1865b09ea))) (q (q (w 0x135432e87f10cce 0xedc1b240758986 0x18a068c2f306de 0x1d426040638246) (w 0xbcc1ad830680eb 0x3fc10d80b08317 0x14ac3dd421989ea 0xd860e181cd0292)) (q (w 0xd8e295853d0f91 0x1f7c32e84d9086e 0x130403a808d06c2 0x954128830880eb) (w 0xd96070830686c3 0x1eaa2ddc2f10ff5 0x552403c53f0a7a 0xaa41c441558b36))))) (q (q (q (q (w 0xf0c1788867060e 0x15bc2ba860f0c2a 0x184c1c443c38316 0xaa418443898aaa) (w 0xde41f04555860e 0x440b2459b85a6 0xaac18646138046 0x185616983790942)) (q (w 0x263615f82c307cd 0xa9615282a30619 0x2646295853f0f61 0xf8a4c9c0a50169) (w 0xac0b1499f86de 0x268e29586c69343 0xc1c1c4c5550711 0xbd42bb418b8316))) (q (q (w 0xb6c2b841c7838e 0xfa243bc4a110ee 0x25840e649a58242 0x1344333881f0386) (w 0x130c29e86c1086e 0x263c2b849a79346 0x21dc35e89610342 0x1acc34486af089a)) (q (w 0x3cc06680d10a1a 0x269c03d808f0d4e 0x17a432e886f09ea 0x20cc4cb89950cc6) (w 0x1b0421b84d10cb6 0x14fc35d84c30a7a 0x1d626080751346 0x263e08d8101113d)))) (q (q (q (w 0xffa4d1c62111a1 0x113439889a78292 0x1cd421b850d1353 0x135432e886f0a7a) (w 0x1d4295873b0986 0x940b240758982 0x109421887b29357 0x1ed43b9854a935b)) (q (w 0x26c63bd829e935f 0x2da4d9c47108ea 0x142208ec025023a 0x1d9c14f407580ea) (w 0x11344d3878c936b 0x130c269865d10de 0x26de295850d0f2e 0x14244db84310f19))) (q (q (w 0xa7a03ac4c100ea 0x236416e49b78f06 0xb7624d84a1031e 0x1417a807f0611) (w 0x116422783fb0bd6 0x1fc04d889e91b3 0x7340a487b880ff 0x234333881f0386)) (q (w 0x1b143ca873909b2 0x1ee204dc4c100ea 0x130403a809b0862 0x13e42aa85ea80eb) (w 0x59204dc4bb09ee 0x2d227cc0230296 0x114449b49b992ce 0x50e011814288a3)))))) (q (q (q (q (q (w 0x29249bc8131259 0x1604001800d10ce 0x2dc05885570ace 0xb5c1ee84c3132a) (w 0x160c240849f0a26 0x15bc2d481a30c2a 0x17a433385630ae2 0x265c4ca84f50cc6)) (q (w 0x25fc261865b1066 0x29626c865d0fe2 0xa5c31f88d908d9 0xde443b849f0902) (w 0x2c41f4800100b2 0x29416d8123016e 0x25fc0e181cd0402 0x158c376868d0de2))) (q (q (w 0x19743f88667103e 0x198c2f486650c3e 0x196c4198997132a 0x1be404684c309b2) (w 0x1bfc295853f0e0a 0x1c0c29e86a90e06 0x142438140018dea 0x105c37e40018002)) (q (w 0x8ac2a740a58df6 0x1bac05280008a9f 0x210a000c4c100ea 0x99a052c94b06c2) (w 0x94418242678c26 0xb0c1f044c184aa 0x1174280456f857e 0xebc4704385870a)))) (q (q (q (w 0x120428a445d848a 0x184e13187ea8b53 0x11a430ac2970c7d 0x1342d781a488d3) (w 0x16be1028000809b 0x26ee131814b0805 0x24dc12249bd90de 0x210c1e08272926f)) (q (w 0x205a1e0c8d10ba6 0x14c4397873b06f6 0x7244d549bf8a8a 0x121425483751086) (w 0x130c3f282a50902 0x1cec250849b01f2 0xec4299819711c2 0x83c2bf87070e5e))) (q (q (w 0x1a4439489bf0e6a 0x199c2d387270e46 0x198c2f4865d0fe2 0xdd6356808d09b2) (w 0x130c25484ff11d1 0xec429981970e76 0x117c2bf87070e5e 0x117e356808d0d22)) (q (w 0x1c1c474c1b90761 0xdd422f8735041e 0x1cac26c865d0fe2 0x57a1bac0010b5e) (w 0x13222fc18f0312 0x40c1f1404d830a 0xbd4184410381f6 0x204e0db88129357))))) (q (q (q (q (w 0x57c27f802505b9 0x724183866b02ca 0x130c1c284a9097e 0x1cbc228873b09d6) (w 0x238439a80f90afe 0xec40cb81b9036e 0x1a44394820f0e0e 0x1fc433385a70e4e)) (q (w 0x198c2f4865d101a 0x1cac356808d09b2 0x26b400083750b5e 0x19cc003830c81f3) (w 0x77c496824882bf 0x8ac297824885bb 0x564206437583be 0x114624184c90936))) (q (q (w 0x1402254c52f09c1 0xc1a0afc37b02be 0x21341f0457f811a 0x213623286568b5f) (w 0xc344bf82591085 0x132c1dc851284b3 0x26fe0dc824a935b 0xffa4e0c47d0815)) (q (w 0x200c31485e908a2 0x140433686730cea 0x104c398873308ae 0x1cec397837b09d6) (w 0x1262228c52f0a86 0x15a241ac513106a 0x9322b4c2650b92 0x77409d8031125a)))) (q (q (q (w 0xbdc17c87ea8b93 0x271622a86569387 0x2160118085016d 0x77405485c910a1) (w 0x271e136830e8b93 0x198649a88bf0cc1 0x22fe30d87f10f72 0x1c0c3b088d30f71)) (q (w 0x137426d8801087a 0xb5c43086609393 0x1f1c22187610f72 0x18841da88d09397) (w 0xb4c0a481cd1306 0x207c2b187f5010a 0x1e8c33086010bfa 0xb5c3b0833b0f72))) (q (q (w 0x272c38188bf07d2 0x104c3c0874b0d46 0x1f1c1be811f0112 0x9ca1dac7af1392) (w 0x77c27145798af2 0x2c448b83e28cc3 0x102a45fc5890c3e 0x15342e8447f88fe)) (q (w 0x11fe23f8273122f 0x1faa4e4c26304c2 0x52c22c89cb889e 0x18b44e4840307fa) (w 0xbc43d188bf0c72 0x1a8c25b82f305ea 0x103245fc7810e96 0x100c1fe815b092a))))))))) (q (q (q (q (q (q (q (q (w 0xa4c194827a9393 0xb3c00d89c904ae 0x133419487a284f7 0x1fd42fb880304f6) (w 0x2641f480b70bfa 0xecc30085630162 0x2374003861d07c6 0x47c1be8089117e)) (q (w 0x1d8421e87c70f82 0x1ebc1da87b911a6 0x261c3b0427b8826 0x1c0c21f84430f8e) (w 0x47c04487b904f6 0x15e213dc7af06fa 0xa4e206840b02a2 0x224167c14912e9))) (q (q (w 0x1c0c3b087b904ba 0xed6209843f087a 0x9ec22381df1275 0x7322bcc157076a) (w 0x150c2bc460190f6 0x150c13d457984f6 0x102c24a8284917f 0x17dc2fe88030afa)) (q (w 0x133413888f310ce 0x78c47248f384ba 0x1ee445f88f30f46 0x1c0c22187610f82) (w 0x9ec1da87c70af2 0x6b213dc4130112 0x3430041ad837e 0x53c0e641bf8016)))) (q (q (q (w 0xaee17182ba876b 0xc92171c5d104e5 0x270428e45798666 0x14dc28446019006) (w 0x239608f80b0917f 0x1fce28487290fe5 0xb3a49dc34309c5 0x1ca43f74975811a)) (q (w 0x220418248bf917e 0x123a4e0c3fd130f 0xd0c3304195832a 0x1ca43f785089393) (w 0xc743f886048fdf 0x100a4e6c2f1060e 0x14e44b149cf8292 0x1cc412e82ce93a3))) (q (q (w 0x1cac04689d10826 0x198419d83330e4a 0x6ec12742cf8a72 0x21cc12349d3826a) (w 0x274c16e892d0252 0xdf446742dd83d2 0x1ca416e86cd023e 0x10fc39a82d70a72)) (q (w 0x110c39288bf0e5e 0x1cac04689d10e62 0xb3c37581e91092 0x8b424742cf8a72) (w 0x22ec35648738a3a 0x26b2167c539059e 0x17cc340831d0976 0x18d620586390c6a))))) (q (q (q (q (w 0x24f231cc5390cc1 0x19bc2eb83b30c02 0xb5c2668271050a 0x1cc439a873304ba) (w 0x14e445f872f087e 0xd4c39289d10826 0x18e41a5872b05e2 0x1f5a300c2cf0e5a)) (q (w 0x1414319836d0fe2 0x147423e84a30816 0x14e445f83b3127a 0xd2c39582f10826) (w 0x1cb43928271099a 0xd4c4e88447059e 0x103a337c6010c72 0x176c201828702b6))) (q (q (w 0x1814304886f0afa 0x9c4337831d02b7 0xbc44e88413099a 0x180437582cf0e5a) (w 0x1cac1a9872504ba 0x1cc439986390696 0x19be41780b08c03 0x17f43fa88231195)) (q (w 0x14223ebc9d10a72 0x2343eb893506da 0x1cb429c87310292 0x1cac30086ad059e) (w 0x7a41aa84e28faf 0x14e43eb86eb0886 0xb3c45f860113a2 0x1806422840a859f)))) (q (q (q (w 0xb3e29c87f3059d 0x1f5e22383470cc1 0x127a417c3910a11 0x173a422c2d70872) (w 0x10640ad48bf800a 0x232e0a4892082b7 0x1892467c087116d 0x65c24f492187da)) (q (w 0x19a616d866893ab 0xc4a4ebc4f30a25 0x65c0b349d98722 0x17a4145849f0036) (w 0x276e34286830bba 0x210a4eec6210399 0x13c433e49df89e6 0x27862418815018e))) (q (q (w 0x25e24f1c0a90e59 0x200c2eb4979889e 0xc724f2c2850816 0x13c44ef49e785e2) (w 0x27a641d830493bf 0x85c04c8827018d 0xf8a413c1d103aa 0xe94480483b9076)) (q (w 0x27b633e851293d7 0x91a4f7c2d707cd 0x13ac2f249f191c2 0x14bc27149f38906) (w 0x20cc32489f30e76 0x1c9c4d386250c52 0x1bac1a984130d22 0x133439884570886)))))) (q (q (q (q (q (w 0x27ce0f282cf0e72 0xc824fac25707f9 0x24f413889ad104a 0x120c04c80a90e5a) (w 0x14bc4b8873b0992 0x162c268482587ae 0x25c44f989e28b17 0x120c46d49718e66)) (q (w 0x105433d48db8996 0x1324241840a8cf7 0x13ac41249e3882a 0x25c429787250e76) (w 0xb3c39c85410e6a 0x1ccc0f284e50e5e 0x187c13f8304904b 0xb5c4a685ae84ff))) (q (q (w 0x24f439a84eb0996 0xdec29785410e76 0xd2c392872d0e56 0x1cbc4128353067e) (w 0x20962a182cf0e72 0x57a436c33b10d9 0x1ce422b825d011a 0x20943568731059e)) (q (w 0x1cbc297873b09d6 0x253616787390a86 0x21b427284510dd5 0x1ce44a687250676) (w 0x114639681df059e 0x18a441986490bc9 0x120c26489a70c4a 0x1cc4375873308ae)))) (q (q (q (w 0x77c348872710da 0x104c167873909d6 0x7d41d98836929b 0x115c24184c9064a) (w 0xb5c398873304f2 0x1394209894d0e4a 0x150c39781df0666 0x1cb4297873b09d6)) (q (w 0x1caa41bc2cf0e72 0x1cd2228c83708a2 0x209442384510a82 0xb5c20f81f488a3) (w 0x11460ef8450904b 0x20de24284811085 0xc5a423c4431129 0x7142a6494d84ae))) (q (q (w 0x148419181d292e3 0x27ce12e89748647 0x4d4094892d13e1 0x1c1c0ef896f13e3) (w 0x1ce43948953041e 0x2212167c451059e 0x115c4d34451894a 0x27de0f18800894b)) (q (w 0x9124fcc52f1011 0xc124fdc217022e 0xff24fec6330fe2 0x4dc12749ff90de) (w 0x110c13c4a018a86 0x281619983129407 0x196a503c33309c9 0x221c2dc4a0987da))))) (q (q (q (q (w 0x283611585229417 0x283e262842509a5 0x284616787370e66 0x21ce1b388731285) (w 0x92412388ff0325 0x16c25041938456 0x105c3994a1380b2 0x285616787370e62)) (q (w 0x24ca50bc4c50e65 0x11bc2864933826a 0x101250dc3a71433 0x6142064a1d8292) (w 0xcd44664a1f8312 0x1840828556919b 0x28860c383e907c6 0x238444182270495))) (q (q (w 0x834383829f0792 0xba409d83f10e52 0xd3c09d83f7008a 0x134c2c88164808b) (w 0x65c42884c30036 0x1724054873b03ba 0x23c42c872d0c16 0x84439c83970e56)) (q (w 0x10c4394804506da 0x4ec0a482cf0e6e 0xba61088738808b 0x992022c0450a7e) (w 0x100a132c5490b96 0x197403d886f107e 0x66c24b89ec869f 0x99400681650342)))) (q (q (q (w 0x73425e81c50806 0x1c9c3958349069e 0x169c40f865b1066 0x14ac39d84c30cce) (w 0x9f432e886f1306 0x1cd422c87230d22 0x1cbc10887390a7a 0x1cdc2188149008a)) (q (w 0x23c475434f859e 0x19743f88667103e 0x21bc1a783fe8793 0x10c40a483c90cba) (w 0x9921a7c2cf0e6e 0xd3c3f945498556 0x84439c83c90e56 0x224c187434f8292))) (q (q (w 0xdb41be872b0692 0x284432e834f10de 0x52416787370862 0x189a022c0450e5e) (w 0x10c4047834f84ba 0xedc1f043c98292 0xfa21b9c3730b93 0x268a2e5c0df01c6)) (q (w 0x269c201845904be 0x260c1b985cb039a 0x199440f886f0c3e 0xb5c28d86670cba) (w 0x14f4397873b0e6a 0x1c9c3f9853f0a56 0x52421886910e46 0x11439283c90e56))))))) (q (q (q (q (q (q (w 0x1bac17482cf0e6e 0x142c43789a8808b 0x257426c836d0cba 0xb3c39b87f30e56) (w 0x10c410887390a7e 0x1bac0a482cf0e6e 0x15221e4c0450d5a 0x7141ff840311ba)) (q (w 0x73445b8085097e 0x207c2b187f110de 0x47c26c86670cba 0x1a4439183c90e5e) (w 0x52416787370862 0x11435680870dd6 0xba429f87ee808b 0x116c0a683fe85d3))) (q (q (w 0x152629585208793 0x172e1678a170e6d 0x1c92305c07b1299 0xcd41a4893d13de) (w 0xb5c1f046278e5e 0xd2449e87250d23 0x24f2393c72f066a 0xf84396c3b31246)) (q (w 0x27ba393c72f0e4e 0x1c9c07086270e5a 0x14ac29e873505ae 0x189e392872f0fe6) (w 0x187c31388c50e55 0x134432e86650fe2 0xb3c39b8725085e 0x1cbc2e582110e72)))) (q (q (q (w 0xd442e45cb85d2 0x11410687070b96 0x2dc00d885a8b97 0x285426c86670ac6) (w 0xba4397811f010e 0x1140ed85cb0d5a 0xb3c39b820d0e0e 0xba625c88d6808b)) (q (w 0xfec46c82f30611 0x71403e81cc8613 0x23bc28045cb8292 0x152e3bf854a8c4f) (w 0x167a083c1070bfd 0xee431a459f8a7a 0xf822ffc2710996 0x1b5414f463593d2))) (q (q (w 0x23c04386b68e4f 0x1fbe21989f28e5b 0x2b23f9c8311029 0x944185410d821a) (w 0xb2c28e430b84aa 0x132433d483f859a 0x214620a83fe8cf7 0x214242ec3bd0a2d)) (q (w 0x8b43ec488388ae 0x22de10f82468fb3 0x1ef246cc5390f29 0x14e43e348dd8a82) (w 0x120c413493d8a82 0x209e17884cd0772 0x14041f084951359 0x13ac339861d0d02))))) (q (q (q (q (w 0x26b2340c37b0772 0x7424d1c5770cfe 0x80438f49a7843e 0x120c4d149a9840a) (w 0x27a608681d29347 0x23ca300c6010931 0x8b449948f38112 0x12ca4f6c24f048e)) (q (w 0x13ac28944918922 0x28462a089f693e7 0x4460ea811103a1 0x75612d825f0fd5) (w 0x1afa16cc2d907cd 0x16ba50ac6c70992 0x2244614a178766 0x47c1be88611187))) (q (q (w 0x107c24185fe90c3 0x24fe49f82469447 0x271a4edc9db1181 0x15e447d829b06ce) (w 0xb7247dc33304f2 0x116c42842dd8a72 0xe9c28549c7829a 0x289e4f4884e944b)) (q (w 0xebe49683af00a5 0x7d2513c21f144d 0x28a622d89c710e2 0x28ae49f89d31259) (w 0xfb2516c36d07c1 0x1e6a1f6c41f04e2 0x1e1c14f4a2f9446 0x25ae12f896a9463)))) (q (q (q (w 0x21aa519c1170189 0xbd423f4a358a6a 0x3bc0bf447f85e6 0x1cde167873681df) (w 0xa7a51bc77f053d 0x1c3c14f4a398e52 0x227629e889c9477 0x177a4fcc1eb13f1)) (q (w 0x6432a45df9366 0x34627980d08cab 0x23b23ecc5310fb1 0x14f42844a3d8832) (w 0x8ee11d88fe947f 0x6ca46dc41511b5 0x55c03a41b38d1a 0x23fe12a89c280eb))) (q (q (w 0x1292132c25104c9 0x76c51549c38842 0x29060ed89a69457 0x19f2479c41511e5) (w 0x132441c467d8586 0x6fe04881be9073 0x19a24a8c01512a1 0xb1441b4669857e)) (q (w 0xb4616182d0906f 0x11420eac25103a9 0x263451044518956 0xf0616183c09443) (w 0xf0a0c5c2c30315 0xc2c12c43c38586 0xc2e1b0859684b3 0x1faa2cbc99d0bc9)))))) (q (q (q (q (q (w 0xb0c30b45e584a2 0xf0612983c08c2f 0x62a4cec1db1235 0x266c30b418b86c2) (w 0x14161c885048c2f 0x192a521c473136d 0x221c32b464b8866 0x221e2a189c88caf)) (q (w 0x207c4e4c7f111d5 0x2d2522c6670cba 0x144a523c123004a 0x199a524c5170322) (w 0xdec2c5488f911e 0x2936241890a9497 0x552110c22103f5 0x10140cd825f0a9a))) (q (q (w 0x21bc335816310a2 0x1364333865d0b4e 0x19aa0aac4370056 0x97e21b84d90b22) (w 0x19f2202c24301f1 0x12141f483e10246 0x66c33e4495892a 0xc240e64a4f8342)) (q (w 0x732184c08d076a 0xa447e4a5185d2 0x141c15a850891fb 0x9ac1d1830e94a7) (w 0x1ed4219875c94ab 0x10b421c875894af 0x3b418a4a5794ae 0x105437e40ed861e)))) (q (q (q (w 0x1ef252cc6fb0dfe 0x1ed252dc41b085a 0x296452d87b30842 0x296e23a829e94b3) (w 0x8ca52ec4eb034d 0x1f2a119c1f7129e 0x297e3db87c508ae 0x11b2454c8a90dfd)) (q (w 0x1b0a236c2970c7e 0x1fbc3b14a61811a 0x299610b81f694c7 0x299e2168a4d1195) (w 0x225a534c1df134d 0x1c475489786da 0x140433c8673103e 0x582535c08d06f6))) (q (q (w 0x1eca0c4c18f0312 0x29344284a6d8292 0x283c24187cc949b 0x1f0c28d87be941f) (w 0x2c2507c49b141e 0xb5c24c4a6f8202 0x232421586290c92 0x274c111893e9193)) (q (w 0x271c20a890a93a7 0x149c28e490b88b6 0x29c616682cb0f0e 0x1d9a539c52b107d) (w 0x29d61b683a50afe 0x148e112852b0a45 0x14fc09b839f07e5 0x1dbc1c1872694ef))))) (q (q (q (q (w 0xa7414c813b0262 0x1c9c09b83f28707 0xa64280821306da 0x13ac14e82c70596) (w 0x29ee0a688d694f3 0x1324505c4171415 0x14944fb87870efe 0x29f60a682cb059a)) (q (w 0x1dfc264841714f5 0x29f429485350f0e 0x8043944a7b889a 0x29fe294883e94fb) (w 0xa744d78a7b14f9 0xa6423d877b0eee 0x22da23dc6f30e1e 0xa641028a3903b6))) (q (q (w 0x29f60da8a7b853a 0x13ac51c85250f0d 0xb2c14c82cd09de 0x76c0b44a81853a) (w 0x1bcc0da8a7d094e 0x11ec14e89b31486 0x14b441f41b58ef6 0x13741fa447b8f0e)) (q (w 0xb1c1658a01026e 0x18340ef8246894f 0xdec3b385790ed6 0x1c9c253876f0a02) (w 0x12cc10282110e6e 0x20cc33981b90a82 0xb3446586250c52 0xa7416382cb0532)))) (q (q (q (w 0x132427584cf0592 0x258a23dc44d08f6 0x11ec3bb44a78a82 0x1dec14e89b31486) (w 0x249c39b447b836a 0x1c3c26784b38402 0x252223dc77308f6 0x131450544dd8276)) (q (w 0x1dcc0a487730c1b 0x1dfc0da844d0eee 0x13143bb41b588f6 0x252610f824888f7) (w 0x8243938a390262 0x26ce14e82990426 0x6d43bd853d0a0d 0x282e23287729403))) (q (q (w 0xee40d389fb07c5 0xb2c054832c93f7 0xe0c1224a7d8592 0x13ac0d3821713f6) (w 0x1e1c3c18a7d0ed6 0x77425585310a7a 0x187c32d88330ede 0xe0e20984d90cca)) (q (w 0x28043c181dd1365 0xe0c25881b90e1e 0x6d43bd82c7059a 0x12ae41f87868707) (w 0x1c3c50089b30f05 0xe0c2a284b10372 0x1dec16382cd03ba 0x282c53c4383836a)))))))) (q (q (q (q (q (q (q (w 0x6e4387883f0f0e 0x11ec26b865d101a 0x23aa41fc4130a8a 0xe5c3b380890282) (w 0x29dc393850b06da 0x207c3f8883f0f06 0xa6426b86670cba 0x1ad4209829d0596)) (q (w 0x6e4387847b0706 0x6d416685450962 0x58a41fc77b058e 0x1ffc0e58165030a) (w 0x2d408d807d0116 0x199c2b185a7148e 0x1d4401584d90b8e 0xc9419683310132))) (q (q (w 0x1a4c16482bd0596 0x8fc337432d8e7a 0xec42b181170486 0x14f426c87830cce) (w 0xb1c16681b90962 0x1ffe04681b50ef6 0x1e0c29e88a112b9 0x1ffc38781410b66)) (q (w 0x1d9c0da877b011a 0x11ec26b432d865a 0x20fc196876e8fff 0xcb620983830d6a) (w 0xb2c16685311419 0x83c28387829417 0xb3425881b90e1e 0x28360da877b058e)))) (q (q (q (w 0x19c4102898f0b85 0x170a523c693057a 0x160a53cc693057a 0xb7c2f78777090e) (w 0x2d41b8837f0056 0x46c04f83e307ce 0xee439e82bd14f2 0x1842fc81648bdf)) (q (w 0x48c10e83e70b82 0x1a4c2f78047004a 0x8141dc84130e7a 0x27cc5248a4700fa) (w 0x14f43c18a8114ba 0x282c3c383b9141a 0x187c196876b098e 0x199441985630b4e))) (q (q (w 0x1dbc3ff865b0cce 0x1dec1c186b5107e 0x1c3a023c77f0826 0x14f43c1820f02fa) (w 0x11c37981bd0962 0x6d43bd82c7059a 0xb3429e84ac808f 0x11c0da877b058e)) (q (w 0x83c0dc870e865b 0x1dec02384af0f06 0xcb416682c7036a 0xb241658326808f) (w 0x9c40ad831c864f 0x1dac12e82f10772 0xe0e5008782865b 0x12c40dc89b30e1d))))) (q (q (q (q (w 0xb3416381b50a82 0xcb2257c0470ef6 0x20242718767067e 0x1d4421f86f30ee6) (w 0x29fc3c384c9087a 0x12b43bb84af0f06 0xb3416381b50a82 0x29e2196c0470ef6)) (q (w 0xc840d388fd013e 0x169c2ee82090312 0x18b42ff86031066 0x213454086250c5e) (w 0x9c4266802b028a 0x282c3c383830772 0x10fc37984130ee6 0x12b421e87510eee))) (q (q (w 0x150425881b90e1e 0xb1c0da82cd008e 0x27e19686b50ef6 0x1ca410b84f50a29) (w 0x282c534878703a2 0x5841438409080e 0x18b441985a70bba 0x97420186250c5e)) (q (w 0x27c3b585790ece 0xb2c19686b50056 0x1d440cb84130592 0x1c3c0a28777087a) (w 0x1bcc3b984b10372 0x6d42a084ad087e 0x1dec02382cd058e 0x221c2ec8766813f)))) (q (q (q (w 0x1c3c0a284130056 0x1bcc3b984b10372 0x239c3b58271087e 0x1d443bb809f0ede) (w 0x6d42a084ad087a 0x1dec02382cd058e 0x6261a884dc82c3 0x27c3b781610d6a)) (q (w 0x27e023877b0a82 0x11e04f81df008d 0x1c9a04fca690e6d 0x8143c18a770406) (w 0xa640ef8a270e52 0x62414e82c70596 0x6d6513873682c3 0x232a143c76b118e))) (q (q (w 0x1ddc3b987670612 0x1a4c15e8661068e 0x1ca40e180470e7a 0x207c3f8886f14d2) (w 0x77c14386870cfe 0x1dbc05784ab099e 0x288c3bb428782c2 0x11c143832d8ea2)) (q (w 0x5843b7876b0956 0xe0e1a98660850f 0x1dbc14386b5065a 0x12ac023876b02c2) (w 0x1d443f7877282c3 0x1d9c45d86b50676 0xb2416581610af2 0xb241658161064a)))))) (q (q (q (q (q (w 0x14020b0c1df1062 0xb3429240098012 0x288c3a842878596 0xcb6102809e859b) (w 0x14343c14407899e 0x12ae023844d08ae 0x1e0a256c4bb1309 0x5860b08539080e)) (q (w 0xd92257c1490ee5 0x524528436581be 0x774098824489bb 0xab403185568a4b) (w 0x28740aa82650ffa 0x734046808b0956 0xaf43b981490b96 0x11c21b873d0d26))) (q (q (w 0x155a0aac1610efe 0x257404685f90ce2 0xe9453a876705ea 0x1dbc4cb815506da) (w 0x80c0e1872714ee 0xa7416382cb0532 0x1e0c39e8693057a 0x199c2b1881f0cca)) (q (w 0x265432e886f0fe2 0x10dc26c865b1066 0x1dfc49387290986 0x29cc3c3804702c2) (w 0x80c39441558f06 0x12bc0e642ad924e 0xcf401c42bd8386 0x13c05483270182)))) (q (q (q (w 0x13442dd865a8073 0x5843bf84370986 0x5e407b404f808e 0x13c3b383a50a1a) (w 0x1dac4638217048a 0x80403d870f0072 0x199c419881f057a 0x1dbc0e184d10cb6)) (q (w 0xab43938a770262 0x13d40aa86b503ba 0xa6453987870986 0x55c14e82c70596) (w 0x11c0b0877f086e 0xe649387290f06 0x13e07180df07c5 0x20cc3bb8a651029))) (q (q (w 0x1dfc21b87ff0cb6 0xe4275804702c2 0x30414387868183 0x14614e805101b6) (w 0xa7414c82871471 0xe4427858e8183 0x9c418e403980a2 0xe601c86f280a3)) (q (w 0x196a06fc8330fe5 0x1dfc261895b07da 0x38e0238483080e 0x83c53d81b10e1d) (w 0x10a43b941558072 0x115c2148a4a82c3 0xa1e0d883b082f3 0x1dac3a880e30eed))))) (q (q (q (q (w 0xec43b3832f0682 0x1b540d8813707de 0x83c108836d0e1e 0x1dcc22b84290fca) (w 0x1dfc01c82c70596 0x144427d81550a8e 0x38e0238493080e 0x81407180c10f0d)) (q (w 0x38e14080b28183 0xe40aac1db03a1 0xa762df82148503 0x87c39488c10eed) (w 0xa0410b865b1066 0xb6c4d242ad808e 0xab41158786857b 0x11341fe42818502))) (q (q (w 0xc9e2e98272855b 0x1e0a0b0c161008d 0x141a1f6c0c114e2 0x28f43b344ab8a72) (w 0x97416b89da895f 0x15e447387670ede 0x1ddc24182c90596 0x11c1f6803903d2)) (q (w 0x12ba164ca690e52 0x1dbc319893b10de 0xb243b58a2311b6 0x104c22187730ea2) (w 0xfb4023821712c6 0x14e401c81e90eee 0x12be22680c10f06 0x11e2166c2cd0edd)))) (q (q (q (w 0x124c14c84af1212 0x14e401c81e9008e 0x271a14cc0c10f06 0x27443c144af90de) (w 0x1f9c3b3458f8182 0x1dbc53b86d511e6 0x163c22187511446 0xb1c16586b50ee6)) (q (w 0xe43bb83ed008e 0xb1e06087830a72 0xb1c05181890599 0xe43bb83ed008e) (w 0x28e06087830a72 0x85c4848a290e1d 0x1dcc20982d70592 0x239c43487510ede))) (q (q (w 0xa64051876b10da 0x11c29c81e90eee 0xfb406087830072 0x28f443884988073) (w 0xa040b084d0808f 0x11ec01cc0390efe 0xfb426487768147 0xe601c80a30efe)) (q (w 0x28e3df843f0f79 0x1e3c060c25d1165 0x110c42487b30eb6 0x5863df879d03c6) (w 0xe941c883a10e4d 0xe8c1c989b68313 0x732140c7950dca 0x1e3a14cc0b7103a))))))) (q (q (q (q (q (q (w 0x1b7a163c79d140a 0x1efa164c78f074a 0x1e42165c4c90986 0x23416342cd8fde) (w 0x10b41ff42c780f6 0x1ed4166875c87db 0x11ee40c81cc859b 0x139a2c7c099114d)) (q (w 0x1d6c19d85bb887a 0x1ef40ef87b30fde 0x132446e879d0f1e 0x1fe22dfc2cb0996) (w 0x12e40a4842d08ae 0x160c1b685c88b83 0x176619d86388b93 0x1fbc2e0875b0f82))) (q (q (w 0x1e743c787b3011a 0x132c26482cb0b7e 0x1f0429c88488597 0x8fc0e945bf8f3a) (w 0x77c2df41d38486 0x16fe16584cb0992 0x115c163889707fd 0x29b43d98a590b82)) (q (w 0x132c26484b50926 0x1fda163c5bf02ae 0x198225ac07b04ae 0xb1c3ce833311ba) (w 0xb1e16584cb0992 0x12e418784b50625 0x132416387be8597 0x3ec02642c78986)))) (q (q (q (w 0x2dc0b28163109a 0x157c3fa86710166 0x7342db85b50b12 0x136219802b0972) (w 0x1bf43ad81e3108d 0x12d413e88fa896b 0x132416384cb0f3a 0x1f0225ac8870a22)) (q (w 0x1fd41fe84570a72 0x1d6c12e80c10bfa 0x1394271886d0826 0x1ecc265879d096e) (w 0x1e3c16386fd03c6 0x23c225ac4c9096a 0x237427340098012 0x78c26184b50146))) (q (q (w 0x12d626482c70dfa 0x21a2272c44f1085 0x132416386fd03c6 0x17442e4850a8abf) (w 0x9dc2268459089e 0x1fd430e828507fa 0x17f4003825d0afa 0x28c0b082d70f66)) (q (w 0x12dc2af841309b6 0x1dd416386fd0986 0x1ea4199878f0e8a 0x1e7419d875b0672) (w 0x28e26484b50996 0x8140b0ca410e6d 0x1f0225ac4c304ef 0x132437e84b50146))))) (q (q (q (q (w 0xe8451b40a3858e 0x95c18842c78722 0x132405187be896b 0x8cc37340a38986) (w 0xe5451844db8072 0x16fe10187368abf 0x36a2e0c45707fd 0x172607880f706d2)) (q (w 0x17be390820f0f9d 0x14a119c0390465 0xe411140538072 0xb8601c82e08447) (w 0x17d22f0c0390bc1 0xe449645f58072 0x18f601c863c8c3b 0x253a14fc039053d))) (q (q (w 0xe406746938072 0x1ad601c88e0819f 0x117236ac03912d9 0xe40d6445d8072) (w 0x1bce01c896e835b 0x27c2387c0391265 0xe451547298072 0xebe01c83ae8e7b)) (q (w 0x24fa16ec03905b9 0xe408347518072 0x1d9e01c8936820f 0x296a3b5c03913d9) (w 0xe4492476f8072 0x1dde01c89d28ee7 0x1f0a01cc0390fa9 0x1cda3bdc7a5099a)))) (q (q (q (w 0x2514374477f8466 0xe8414f47839252 0x1c4c26687188f0f 0x1e6426687a88fab) (w 0x1e6c26687b28fcf 0x1bf426686f68fe7 0x1fe60a487a68fef 0x133436f47ff8df2)) (q (w 0x13343c4481d8db2 0x14e43e748318f1e 0x1cda41fc52f0146 0x81410885ef09b6) (w 0x1e92426c4fb099e 0x28c4264871899a 0x9da41fc52f107e 0x40405a484d899e))) (q (q (w 0x23761ca898a912f 0x212419d8a630f2d 0x1f0c3dd84cd0f4a 0x20fc27180a30e0a) (w 0xe544da48e183be 0x1ea2479c50911cf 0x21c247dc7a7147a 0x21c63d887c30672)) (q (w 0x1d8410282e10e6d 0x8ec035813f107a 0x2bc1158375048e 0x1d8c0ef883f099e) (w 0x20fc27183470146 0x52423d406b83be 0x1fcc3fb808d060e 0x4fe25b84b91062)))))) (q (q (q (q (w 0x111c11dc4a31109 0x1384470813f0676 0xdb428381df09c6 0xeaa09fc83f0a12) (w 0x110c3b188730e7a 0x1384035813f1002 0x142452983d703be 0x6d2035c83f0146)) (q (w 0x20f440e813f8406 0x138c26780af0666 0x2382251c1df107e 0x77c27084470476) (w 0x8ee13e883f0a0e 0x30651e88810181 0x1d8e3e187bb0f2e 0x1d8c43982dd0755))) (q (q (w 0x12dc035823b1002 0x142452983d703be 0x128c41f8507089a 0x1ca4379406b8146) (w 0x17bc10886e70477 0x64c44243ab8f9e 0x77c41f83ab0327 0xc8a035c06b0146)) (q (w 0xfac29043238456 0x1e521bac22b06ea 0x1f9a1d5c7b90fde 0x28c035887106ea) (w 0xc8c0ef883f09c6 0x20fc271806b10e2 0x22035c0a303be 0x179c3e6400986f6)))) (q (q (w 0x1f821bac0a300d6 0xfae25c81490862 0x1e84251c4cd0f7d 0x1e723b1c06b0de7) (w 0x28da3f0c4c5098e 0xb1c16547e78722 0x1edc00e87bf0836 0x1c02163c33100d6)) (w 0x26405a47f39146 0x1ecc04683ea8fef 0x1f5c4c50f1e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(2,1842008532686258180),(3,3449173),(4,37783433354953238615048212),(14,136347495243813),(16,206716306792489),(22,9740205152083120300036),(28,16980353181),(34,102261359853597),(35,2292184664666116057855129167724617),(38,1393958567926059017597326365975338370637922310),(39,1585320401456832533),(40,103367511472574634396368969),(41,11678236816),(49,129661463554701342867070988),(53,16711082009),(58,66498742336049359281422377),(60,129660319644891343849947155),(63,36573843348933426714714131),(66,10330361346456203501573),(77,1010261835289819438783794733076),(79,16711090234),(80,1720444882952634419),(81,8523800601),(82,3791507817615253956627998588333557120564887568),(93,6789194545579070529687),(96,32644797613784468996825113),(97,17114292399),(99,1720444884026638398),(103,97318390276254),(104,15237582615369187237914),(107,14698373279),(111,15237839337042702377063),(113,84627500917452312196333588),(118,972894630655008923),(119,8707858595077191606427),(124,544757697216952384430357291049),(127,14093884496544901898271),(129,1585320401322631191),(131,97318457319579),(134,117658147291287),(135,981903480452251803),(136,1507487),(142,10330361344806667583505),(146,193132549993065123368197554182),(147,25994340227052891329839108),(151,8117346601489669456017),(153,1531270607113969684),(159,963871485528571933),(161,89464347790447414392070149),(169,161631296618535),(170,1556649),(173,849262534061933683024857694249),(175,37783433354953238614933524),(176,11342381114),(181,12618104422856248696854),(188,309521886523486867637536563285),(196,139103053717532),(197,6896326306411387140988765131210772),(201,17181958328),(202,16108085439),(211,14093884496543493054526),(214,132503030800542),(217,50776581704429685593735172),(218,963871485528571962),(223,382851051658747909),(227,15385134061505196023827),(233,17248297110),(234,262473817026211141840734928902),(235,104465953972377),(249,2695465),(250,111225861386506744800010320),(254,14832853179),(268,945870819507408005981089767444),(269,14093884494341919203351),(272,12550791322),(273,12819325072),(280,12550865071),(281,12550774941),(285,1153058406153953437),(288,121504424468565),(300,3791270979592536053018604915250385118984011782),(303,36574175336292354722398233),(306,25390246441303524050518020),(307,53839737680053527868128533549515350041),(308,11953940565911115702276),(313,179226167279687),(314,179227241021511),(315,11342422136),(316,1638599),(317,76171514163677233965932569),(319,583981373029461656867476285911297927299145),(320,1135028610454421532),(323,6383334645809850294357),(329,3991994022093162792972664185696610467493052422),(331,14942340130748496445506),(332,1844836554551404429320),(334,1842040421208129564),(335,1786060),(336,3137913),(338,1531270607986597908),(342,1603411766451937348),(344,130306423758996),(348,1532079),(349,72846488485888830138253452),(350,12987016787981905403921),(355,626462647500424970321151729689),(356,1139532208605397020),(357,66498890031576595687055396),(358,8855392028460266627097),(359,16711630906),(360,2576128492272047016320048250077190),(364,12986944728737324990481),(366,139104932405405),(367,12396716465226405969936),(368,12550643856),(369,215510050996295),(372,4464598511778850562084),(373,72845197015620544632070284),(375,1080987069898653896),(381,14647120165776485146642),(384,107598235323379625314517013),(388,462835196582496216241012476563968424615942),(389,462800636086621578477483257690950329221124),(401,1153061706903773368),(403,218258830065735),(406,16711131256),(423,36573843421020160629440532),(431,12550660253),(432,186922681524244),(433,141304223744112),(434,1531270608053346333),(441,12987079838376621899805),(442,17046626329),(449,140754200109209),(450,14020088513050473832525),(452,3791295481418417005295087090829540971006623764),(468,102266125131820),(469,9298113844445236764697),(470,94568469995564),(471,118209849442448),(472,6494033124650617086037),(474,1387164213922922501),(480,21103644603739337658805854290623725574),(481,462804623993757532755614960456840637448198),(484,1603343596731015213),(489,1144037465621479582),(490,1144036915530088606),(498,1139529467276009625),(501,954829649442316313),(502,13134590746619499847716),(514,5213124025835696327904465649606697),(515,2039933),(549,257515709381282296788974469128),(552,140203907686577),(558,968378385838743712),(559,10920972448372451778596),(564,2271899778577775274351287710793772),(566,2515288693821595319438654726225964),(571,85772108537880),(573,187470088273940),(575,267898183950914175001258628602374615798462124728041476),(581,1531274456545263635),(583,16108085422),(584,77380624486820779138613422),(586,3925104037161382567480636527985430687037726726),(593,136347495882839),(594,13134644792564009181225),(595,16712081640),(596,140204444549304),(597,16980582636),(598,14093884491596093440083),(599,1878063173933506605),(601,983085),(602,990910679572709445),(608,186923151433795),(621,1144017121300168732),(622,93091752708838225302855700),(626,153825742628452977716961403045848719425542),(628,9445854489603344892057),(636,89464348029139843910148101),(642,1153060608667246805),(647,115457101755155197662519358),(652,14352044320389790793794),(653,206716709838952),(657,1148557009174118587),(658,104465417085081),(676,140204712902846),(677,9335169526511678734456),(678,1769950938648330244),(679,140754602959063),(680,92369446019100),(681,14698373277),(682,1531270608053706772),(683,14610172612439680614406),(684,15089787958356128956422),(685,1878060425221546020),(686,1697910392007295008),(687,9372085521659903320190),(688,774685663407996969),(689,3547417),(690,107603843818199394823217188),(691,193140408490553001469529890820),(692,9777152703221035737092),(693,3350793),(695,193520556802127),(696,14462598659850004201478),(697,15052948535398095282194),(698,14794640053176776130566),(699,1878068122742308914),(700,1121518367436087494),(701,1724945735411712050),(702,3481929),(703,1531274456545771545),(704,3252503),(705,14499618272979467206722),(707,2695449),(708,3514649),(709,37783433413511580186640476),(710,139104395591853),(711,12550864919),(712,3088681),(713,3547421),(714,237708063293524588113074192390),(715,4259943249667425820696730748161635561790316550),(717,12987016787982040080461),(718,3252519),(719,9335137999664684073129),(721,3350823),(722,122610177753243),(723,3547433),(724,115457101795695841719967806),(727,314473646569911886701293961296),(729,4612231007314318229524),(732,13134626775416653520932),(733,9445854494552153989304),(735,12483231773),(736,13134644792564009181220),(737,23576378033472625478598662),(738,3350847),(739,4464440851152175808532),(740,6862909458232288379020),(741,1387164213318983699),(742,3219821),(745,3252551),(748,139104932782281),(749,3481959),(750,3514697),(751,1139541012483276844),(752,16174686366),(753,206718655995932),(754,262470492037476334439774601220),(755,17046642807),(756,3481969),(757,15053020595190753755202),(758,2271892346101135253292025345753104),(759,139654889570430),(761,3514711),(762,1148550408681291933),(764,14647012054643261980678),(765,25233973369),(767,38387453524891685003911241),(768,292188005484524000307753648198),(769,3383639),(771,3449175),(773,120960573808661),(774,544994935452770340),(777,17614319690375003757757909580850020358),(778,13466600604851732316226),(779,4605276767212090037992371461345493535758008324),(782,1564816),(783,3514721),(784,1787965339372404740),(787,114860497212369227316109332),(788,3449189),(789,1715930838636208196),(792,11812577389),(794,29319919527918515348176964),(795,855779048298905753),(796,16980582616),(798,102815948341401),(800,7969822190145161560087),(801,89464347758918368374235141),(805,89464237222574612355031048),(806,1603411766451937316),(808,1139547610493296793),(809,13134590744420476624937),(810,3763523139640452431888),(811,36574359961389869128065065),(812,99136086609449551411879961),(815,4464621025928092917792),(816,17181909208),(820,2292174757820739162940200003551238),(821,89464679944432381115793433),(823,10331032466363766743060),(824,10330613552982870097937),(829,13208440776058035019814),(830,2576128492272046993798200480104454),(832,126941897095542867908812885),(840,12987016787982040137801),(841,102816216883357),(858,11879686302),(874,140749837803680),(889,136353804124279),(903,11678261405),(915,119860458913820),(916,1153022671287754909),(918,116558433329173),(923,12483231802),(926,17181253789),(936,1153025970560901277),(945,117655798210585),(947,8707691961890978922653),(949,1153061704688861341),(951,139104127500461),(953,11879653534),(955,1153024321293459613),(957,139652339056759),(959,95118292877370),(961,11544100901),(963,139103053758677),(1000,16107118697),(1001,12987016787980898795549),(1002,117659287871532),(1003,9445854494003539124392),(1004,17114734767),(1005,12752068761),(1006,193133457167108237248782532614),(1007,3416373),(1008,14362288247),(1009,1148550408480096416),(1010,4686036011203349512284),(1011,9335169515514951729272),(1012,13134550210373489336356),(1013,262470492037476332790507159556),(1014,17614319690375003757726382730969661444),(1015,454910296507883545),(1016,3416405),(1017,136350717108264),(1018,3481957),(1019,1261090910939324424),(1020,123151745097765),(1021,1860053724232826930),(1022,1787965337157812228),(1023,123156577386533),(1024,1153058409979248809),(1025,3383655),(1026,2941285),(1027,141304223629408),(1028,1153058408100200601),(1029,140754200207513),(1030,3416445),(1031,3514709),(1032,1391679362986295346),(1033,129753983197329),(1034,14093884496544566927422),(1035,572025880273846364),(1036,2793781),(1037,37782510914133223046062088),(1039,3547445),(1040,102816686669984),(1041,17181941869),(1042,111225861386506744732852297),(1043,55615273684231053514563669),(1044,139104060350621),(1045,3088743),(1046,15237542090120239046694),(1047,140754468692181),(1049,3383679),(1050,2576168112700828914875934930878544),(1051,2576145827663652890332513010057222),(1052,314473646385435442063478226985),(1053,1535780805556273184),(1054,140754468642973),(1056,14362804376),(1057,2150158270771006118235229424582662),(1058,111225344864155832655675433),(1059,1121513418694000809),(1060,1153058408234655928),(1061,122610177507483),(1062,16711491709),(1063,1532058),(1064,13134590746619634556964),(1065,1139531116543770772),(1066,1693419988264558695),(1067,1139523417479159965),(1068,4464580490782332067860),(1069,101166680973448),(1070,115457101795695840645857311),(1071,97318121373740),(1072,30528955996469640005132313),(1073,14429913241),(1074,12544222866020157857812),(1075,1531271707766587412),(1076,139104932921528),(1077,140754468872365),(1078,1121514518205628585),(1079,3416421),(1081,1153061708447326427),(1082,3088741),(1083,33615953909756450349072306871418365109981552033798),(1084,11745435798),(1085,1391659019605147668),(1086,123314344747336099095494722),(1087,12349333654),(1089,13134644792563942072356),(1090,17181958382),(1091,16711950549),(1092,139104932790456),(1093,13134626772667739963428),(1094,828758550314819720),(1095,207261297573908),(1096,16980582620),(1097,1603389776219381796),(1098,1121523864859910328),(1099,10330460425648139870216),(1100,17114267798),(1101,4464643547775124406308),(1102,139104395952301),(1103,4464580457792821968916),(1104,140754468831325),(1106,16980517037),(1107,12550865046),(1108,131952670539813),(1109,12349259839),(1110,36574359943374920862957604),(1111,1693419988264476745),(1112,9335020892328396300436),(1113,1531270608053633049),(1114,10330505466592283009044),(1115,140750039220400),(1116,1153058408234418329),(1117,140754200223897),(1118,118210252177561),(1119,1463706163987136516),(1120,14093884491596093177915),(1121,102762421346442267177754649),(1122,12544240887016878317597),(1123,14093884482798926413883),(1124,279807698323486981245152862244),(1125,1603340847884836905),(1126,118211795796121),(1127,10330613570576129957913),(1128,14610298737421724516418),(1129,30528955996465789566951449),(1130,1697916440126726180),(1131,4464643549974349258788),(1132,1157562007659970644),(1133,108203546837467422882717769),(1134,9335047908976143605800),(1135,12986944727638283100185),(1137,139646432780325),(1138,10330613546385800347668),(1139,9335047913376606036052),(1140,8892109854232858796117),(1141,12545173129390964637716),(1142,13134568226422340100169),(1143,1531291499445788692),(1144,12544348973407935283220),(1145,9445872493006939201620),(1146,131949516365865),(1147,101166882299913),(1148,1261054627055607816),(1149,13135090646177802788937),(1151,32039744327098153717252100),(1152,16980344941),(1153,10920981453922506186760),(1154,1139527816867717268),(1155,1085478023464353961),(1157,4169459613248996638765),(1158,3088753),(1159,10625707410568983519248),(1160,1693419988264558693),(1161,14093884498194169839678),(1162,8560194574893215719569),(1163,1472713363241877508),(1164,1008898683628757088),(1165,2089144),(1166,111225344855152483302449200),(1167,62870636635070971071570060),(1168,13171506753864769265734),(1169,122060287959193),(1171,187),(1172,11274657829),(1173,105014635216936),(1175,995415928669397190),(1176,109959283875945),(1178,1531274456680013844),(1180,121509793628333),(1182,141303955292272),(1184,121510733267131),(1185,1153061707172241598),(1186,11543060517),(1187,118761685827679),(1188,140750039220384),(1189,153933305774087),(1190,120960574455877),(1192,215425143324316050159313223684),(1193,12483526781),(1194,1693419988264460361),(1195,2089147),(1196,96768634364049),(1197,206716307120231),(1198,544986138151256089),(1199,1693423287000768553),(1200,92369177583640),(1201,17181909224),(1202,131953878605936),(1203,1556503),(1204,102264782954520),(1205,1603338648727134213),(1208,1769950940862922756),(1209,12751937686),(1210,3837377677627759075353),(1211,116559775957051),(1212,119687825596956837415600194),(1213,12751986841),(1214,111225861386506195044180016),(1215,1531277205727518740),(1216,1261090910939324436),(1217,13134590746069945851940),(1218,14093884496544566927454),(1219,1607835650211070020),(1220,14094141204472710217838),(1221,119860459012136),(1222,193520556695584),(1223,36573843402993664673390612),(1224,141304223744096),(1225,693330445517260283031622664200),(1226,14093884494345543311407),(1227,14093884494344469569567),(1228,115457101795695841719967838),(1229,1860053724232704050),(1230,2089129),(1231,12986944728738533384224),(1232,89464347903035205851840537),(1233,2576168112700828883344689084383282),(1235,1532088),(1236,16912842811),(1237,1531270607113715731),(1238,14093884496544365551703),(1239,1139541012483276900),(1240,131956026736752),(1242,119860996178004),(1243,138553096503420),(1244,1261112351416066056),(1245,13134550210373489074181),(1246,15385052987366054371333),(1247,1153054008510095520),(1248,32644834507276464908025924),(1249,13134644792563942072361),(1250,13134563722822712401961),(1251,1603343596663906349),(1252,15385971716742235586580),(1253,18777556473199826381465015018365960196),(1254,35666780080896418228256788),(1255,1603338648727093289),(1256,16980582632),(1258,13577600837514064363600),(1259,14093884494345342271579),(1260,1139531116745236628),(1262,119997251088358718631362564),(1263,2576170576490284032236265043787782),(1264,4259615215139179625607818890244983145778774022),(1265,13208440776058035019846),(1266,292187098568775829257068265540),(1267,12618104422856248696902),(1268,963874786211225752),(1269,139102516387949),(1271,12987016787982039982112),(1274,1603389776487841893),(1275,140754200436905),(1276,140204444393625),(1277,7748752033999676537872496169025623),(1278,1616842849465811012),(1279,1878060425221546052),(1281,136904835653801),(1282,1121517267924459668),(1283,1121523864994226360),(1284,13909376516813151330374),(1287,7627097211617881758842143270895657),(1288,16712081577),(1289,13577312604388730216457),(1290,139648178249752),(1291,552159645417589406302116479056),(1292,139104395952333),(1293,139104395829405),(1294,13134568226422339960873),(1295,13208400238713585934383),(1296,980554900165229981190756499462),(1297,4685981958111478079561),(1298,1153060608667132061),(1299,117660295037080),(1300,38387564205356127529599021),(1302,1585388571379613776),(1303,64682217331340772526268489),(1305,7969822186296669536289),(1306,139104932995245),(1307,136354073247864),(1309,119860459044908),(1310,13134568225872584286281),(1311,16980517084),(1312,1532073),(1313,9298244510966569345148),(1314,1697907642758103060),(1316,14093884496544902397999),(1318,314470926117855854012699901988),(1319,21103786607843360405955800021114101766),(1320,93091752708838225302814740),(1321,17181941965),(1322,972894631259349149),(1323,131954817966121),(1324,16107503721),(1327,1135043461646319725),(1328,1116976278525354005),(1331,38387564223370526038818857),(1332,2039995),(1333,37783433354953238614671385),(1334,6845440037),(1335,10330460425648139870228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2290109,get4 s2290109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2290109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e2848a530fcd 0x207639b82330e39 0x844102820f0dc6 0x1ac3c982c70f96) (w 0x1f3429587e6858f 0x1efa418c0a300d6 0x17740b186590812 0xffc317862d0b4e)) (q (w 0xac3db801d14be 0x20c43af84390926 0x1eb43c98763058e 0x83c40e440980d6) (w 0x1ac41887cb040a 0x7402680870dc6 0x20c43e584090f6e 0x1e4c3b182c70ebe))) (q (q (w 0x1ac3d686a10efa 0xb1e2958508809b 0x23c42bf87cb06da 0x740e685b7101e) (w 0x1ac3e684b70972 0x1eb4026808d0146 0x28e2f3804d80d6 0x1e1a204c52b1079)) (q (w 0xcc429082cb079e 0x29b43ce822b0862 0x14ac26384c50f66 0x21c08f82988597) (w 0x1d6c53686df0056 0x102426284b90596 0x1f0402684c50f52 0xa66051804d098a)))) (q (q (q (w 0x26fa165c2df07c1 0x1ef429887d90e1e 0x1c6432e886f094a 0x8ac218820f09b2) (w 0x28c02684c50f66 0x84436f40a38532 0x13426282990146 0x28e02684c50f1e)) (q (w 0x13405182fd07d5 0x28e10186e4809b 0x1e8214cc06b0945 0x14cc03582990a9e) (w 0x14cc2a787e08533 0x1fcc02683750532 0xcc452a404d80d6 0xa661ca850880d7))) (q (q (w 0xa0617e81890501 0x1d721f5c0d5053d 0x10e649887b5085e 0x1bca251c5290a11) (w 0xe9c51b44a58fc2 0x60c2b344b9872a 0x159e29581928a9f 0x1bce3ca82050e55)) (q (w 0x136026899d06e9 0xdd623a83a70a19 0x1dec26484cb0f39 0x1aac11986ac8ec7) (w 0x22e43b1477b8d4e 0x1ae426686be8fc3 0x20761ca829e8fe7 0xf92418c8dd0d91))))) (q (q (q (q (w 0x12e437143e5866a 0x1c742398a368973 0x21c605488a6907f 0x74c30e80310191) (w 0x2a4195827912e6 0x77c50a8763067e 0x28520e9c04d0a5e 0x19823b1c1df0fc2)) (q (w 0x77c3b183238646 0x138a3f0c04d0fe6 0x7ac48d47f383d6 0x74c3f0804d0ec6) (w 0x4e4095805283a7 0x8ac0ee88bc8ec7 0x12943df84c90f9a 0x74e02681d30d86))) (q (q (w 0x218a3f0c1dd0acd 0x21ac38c488183c2 0x179c115897290d7 0x131402686bf0152) (w 0x74c026c4cf094a 0x129629a84e083a7 0x1a143f885f304fd 0x273a13fc2f10cfe)) (q (w 0x279a29ac25d10de 0x48416c45e78772 0x17ce022873085b3 0x228e1be808f1269) (w 0xc8246ec43109a1 0x1fea190c0150032 0x1c7a470c4f50386 0x8cc38c48fd8466)))) (q (q (q (w 0x1424529855e9213 0x56e12e815a8abf 0x249612e89870805 0x1c82496c61f0cc9) (w 0x59a498c7c9138e 0x10fc25240cf819e 0x24ce1db899e894b 0x99249bc06107cd)) (q (w 0x8cc374493b8556 0x253e119872e927f 0x1b424b6c101063d 0x25be36f86e11446) (w 0xc7a415c82b09a1 0xe4414f44ad895a 0x267e28384750a12 0x19022bec57d0cc5))) (q (q (w 0x974385464180f6 0x17449b49a58e2e 0xdb44c38a1c926f 0x261e2838509089a) (w 0xe162758385106d 0x17e248bc91704e9 0x23c475830705ea 0x1e1e1c887868bf3)) (q (w 0xfa230ac61508d5 0x13d439b49b380b6 0xc0e1818402939f 0x239e2848a5311cd) (w 0x1452245c0830915 0x20b24e9c83713be 0xa9c30a482d8906 0x18561dc8690854f)))))) (q (q (q (q (q (w 0x1a4616282c3018d 0xed24d5c0831355 0x206418649db8122 0x2066048826313b6) (w 0x244131887b13b5 0x27b620b840a90f7 0x15ca4b7c96f0db1 0xabc2004573800a)) (q (w 0x22cc35744018552 0x95612a82510e7e 0x27c627983b70a2d 0x524012802b0615) (w 0x2722185c00b011a 0x207428449c98fbe 0x25fc3f549f39436 0xde416983e89403))) (q (q (w 0x2836130830c9417 0xbee31082fb0ff5 0x85250ac2630c41 0x15ac2f84a1b8b7a) (w 0xa9414182df005a 0xc341f480b700b6 0x70c40881cc80b7 0x634206428389ea)) (q (w 0x19f42f882ca854b 0x26cc40d42cb8ab2 0xdec4e4861b0246 0x3402d42df811a) (w 0x141a2b5c865016e 0x24fc36445f1935e 0x206e16b88609023 0x5921c4c38911dd)))) (q (q (q (w 0x2932430c02b0876 0x5a249fc14508b6 0xbc402849b3835a 0x28c6129840a9457) (w 0x28e640a82a112b5 0x11040d6891500a5 0x245622089b2835b 0xff249fc421127d)) (q (w 0x8cc37049b384a2 0x292e48486de948f 0x11e252ac38d053d 0x29762838a5b94a6) (w 0xc2252fc59d02a5 0x22aa531c7df0fe2 0x218c3d148ab8152 0x292e525873294cb))) (q (q (w 0xe22408c8110dd5 0xe2627884f30976 0x1eca52ac39b14a9 0x1aa2538c41d0852) (w 0x9b2539c6c3086e 0x11c4521426d8566 0x11c60ee88708567 0x20c2438c4cd1455)) (q (w 0x132c2f34831856a 0x239e41e88e68bcf 0x28a207cc15701f1 0x13244164a29882a) (w 0xa9e15f82a6905b 0x10121e0c0190781 0x106c32b440582ae 0x11e20f80468caf))))) (q (q (q (q (w 0x14d220fc4151499 0x13ac1c444338866 0x14d626085f88713 0x1252185c0130615) (w 0x1a444e944958902 0x11fe25b847e8bf3 0x195a165c56f0595 0x106449244b7898a)) (q (w 0x195e0ce893e8adf 0x1eda23fc2f108fd 0x11641fe4925938e 0x10a4201493f84c2) (w 0x1b124e9c2510e86 0xff2054c7a30152 0x5c2074a2b88c6 0x1dbc2864a438032))) (q (q (w 0x2b608480ac8edf 0x12d6201807b0969 0x1c6a526c26d0621 0x81439b4a47948e) (w 0x29de136831694eb 0x142253cc26b053d 0x291c39a4a7b8f0e 0x1fde00d87f694fb)) (q (w 0x130c1c483c30a2d 0x23e21e1c69106c2 0xdac425469180b2 0x1da20ffc52103fe) (w 0x29ba425c2c113ce 0xe743d74a6f81fa 0xdb403a439d8dca 0x250c529829e94ff)))) (q (q (q (w 0xdf442c49438a12 0x13dc3fd48598112 0x2a0e20e840c9503 0x2a163d389c70f51) (w 0x10bc26b887511d9 0x194e210865290eb 0x2832170c2e10e65 0x298c1fe48ed86f2)) (q (w 0x53c3fe4a0d90de 0x2a261c8898a950f 0x15e2545c475146d 0x2a3650383b31406) (w 0xff21bac37511e5 0x3f444b42a98552 0x1284224846c912f 0x26f44ee446d893e))) (q (q (w 0x1c72479c4310292 0x61c4ef4a8f8a72 0x107a548c513018e 0xa6c23c4a9388b6) (w 0x2a5e31483ec952b 0x22b254cc1d31221 0x88438748ad882e 0x13b422985008443)) (q (w 0x18ae315850089db 0x232a54dc14902c5 0x24860e9841b1242 0x12b249dc93b0805) (w 0x12b626586031066 0x197443782ad0a19 0x28e4a980a2855b 0xbdc47f81d51455))))))) (q (q (q (q (q (q (w 0x249c39a42f785f2 0x132e49e880a85f3 0x21bc2bb896b05ed 0x29c114897291ff) (w 0x13a621e84e89457 0x93c12381390445 0x23860e988e0953b 0x28021b5c36b0b49)) (q (w 0x28343f882610916 0x257454c814f0cba 0x5922d2c429011a 0x48c01283e900c2) (w 0x5d40bb8860804b 0xc7404e891682ef 0x814525431d863e 0xc7e3e0820f0422))) (q (q (w 0x1dca48bca6d0df9 0x280612782490452 0xf8a46fc37d11bd 0x6bc1234a0d8232) (w 0x292e19d84e2835f 0x50a54fc8b90f39 0x9743d94143833a 0x7ac1a584e69543)) (q (w 0xbee0e982fa9547 0x5fa19ac3350625 0x177a0bfc22101ce 0x79c54e4aa58722) (w 0x7f60fe829e954f 0x1f042848aa994a6 0x88a555c6df0422 0x87c1254aad8382)))) (q (q (q (w 0x2ac60e08135155f 0x2ac455581ef05c1 0x2ab412742e19556 0x88c0d74aab8492) (w 0x6be55581350e1e 0xb84399820110d5 0x21ac10287c090d7 0x1b7a170c2e10e66)) (q (w 0x14f418f486b8406 0x76c45342e185c2 0x18741224aad8132 0x111405b8033022e) (w 0x76c42d81690036 0x1c642b184cf0362 0xb8426a86670402 0x207c0e6891703a6))) (q (q (w 0x1ec0e984d50cce 0x245e49387330386 0x21aa558c52b1109 0x1ccc48b86bf0126) (w 0x14e4405486b924e 0x81444887c0922f 0x249c399886b0f7e 0x2ace11986de90d7)) (q (w 0x1e7255ac539063d 0x14243e04ab788e2 0xc7c55a85089573 0x8ee0ef823a956b) (w 0x93c12481b70445 0x2af60cf88769577 0x2ae255fc8a3156d 0x1ef255cc719041e))))) (q (q (q (q (w 0x2ad43df82e114e2 0x2b0e10087189583 0x120412c8379106d 0x27bc08b882084b3) (w 0x1bf40f38259077a 0x65c0ce8199033e 0x1d1434e84a10932 0x17a4332861f0eea)) (q (w 0x19743f8897f0cc6 0x1ef416b81d309a2 0xef44f7482185c2 0x67c35f82590236) (w 0x128424c88210332 0x1dd43a2869d05ae 0x198c2f486650c3e 0x134432e87f112fe))) (q (q (w 0x9660e982e10f7a 0x12ec27881bf0fd5 0x2dc03f85170142 0x46c1de898f1416) (w 0x199c2b1865b1066 0x1fc44bf86650c3e 0x2860e984d10cba 0x6fe41b8a910935)) (q (w 0x6fa410c0491579 0x5cc47541bf8b36 0x126424d83d9131f 0x19743f88667103e) (w 0x263a55ec6630bd2 0x121441b887706f2 0x28441081bf157a 0x199c40f865b1066)))) (q (q (q (w 0x198c2f486650c3e 0x134432e87f112fe 0xee455b40a183a6 0x196c4198821037e) (w 0x198c2f486650c3e 0x134432e87f112fe 0x1ef405086bf03a6 0x1a743a2877505c2)) (q (w 0x9d42f38ab69043 0x13c44cc42758ba2 0xef42cd82750b06 0x96405086bf1042) (w 0x1f0429587c31202 0x25fc5618733041e 0x180c41987f10c3e 0x134432d865d0cca))) (q (q (w 0x1a7438c8ab91582 0x1ec0e987750e8a 0x2ad43df82e10f7a 0x2832050c86b0f1e) (w 0x2a1c468425986fa 0x1ccc12c8ab284eb 0x20cc0508997077a 0x1344332861f0cb6)) (q (w 0x74c3c78ab50f7e 0x24040df425990d6 0xf9c1bd82db0f82 0x1dd43a2869d07c6) (w 0x198c2f4865b1066 0x1ec32e87f112fe 0x1344332861f04b2 0x1efc435878f03a6)))))) (q (q (q (q (q (w 0x6fe17087bd156a 0x2a4447783df093d 0x18da410c8370a26 0x1ccc27a8517042e) (w 0x1b7a4c7c1d30466 0x23cc37e898f0242 0xdec224846d11a2 0x1afc1f08877093e)) (q (w 0x12409182db126e 0x166c0df81171042 0x5c43ba87450d3a 0x207c32d88330142) (w 0x17a4332861f0cce 0x19743f8897f0cc6 0x1ec17087bd09a2 0x74c3c78ab50f7e))) (q (q (w 0x21da024c25910d6 0x121441b87dd0556 0x1bf431b82170a2a 0x1ef43ba87450d3a) (w 0x6fe0e9817105c2 0x6fc236ca6d0399 0x196c41980a10242 0x198c2f48667103e)) (q (w 0x23bc08b825912fe 0xf6c18384bf061a 0x134432e87f10092 0x2ad43df807b03a6) (w 0x184a0dfc86b0f1e 0x127c3d984490556 0x2654092805d10ee 0x6fc36f82330e66)))) (q (q (q (w 0x1dd43a2869d0d7e 0x17a432d88330142 0xf7412c897f0cc6 0x1241ed830d0916) (w 0x134432e87f100f6 0x1efc0e982e10f7a 0x6fe435878f156a 0x21dc24f82ab0929)) (q (w 0x1ccc03a89950fba 0x5c43ba87450d3a 0x187c32d88330142 0x25fc33185e90cca) (w 0xc341ee811704b2 0x1fc403d804907b6 0xb843de84d10cba 0x1e3c55a87bf03a6))) (q (q (w 0x6fc09180af10d6 0x1ecc54385bc892b 0x1a7424a81ef042a 0x122c05081710e8a) (w 0xf6c0df895d023e 0x134432e87f10092 0x1e3c0e98ab50f7e 0xe144ea421590d6)) (q (w 0x6fc09182150762 0x1d1434e811707ba 0x198c2f4880d0142 0x134432e87f112fe) (w 0x1efc03d82e10f7a 0x74c435878f156a 0x260a0dfc04904b2 0x98c4ee4215950e))))) (q (q (q (q (w 0x1a744c1840311a2 0x199c40f87750e8a 0x74c268865d10de 0x21dc02c87dc892b) (w 0x218c35f80b714c6 0x290439981c3132a 0x1dd43a2869d03b6 0x1fc44bf82e10f7a)) (q (w 0x29b437e81d300f6 0x6fc50587b3092a 0x96402483b90f3a 0x196c41980a102e2) (w 0x199430f86670ac6 0x1fc44bf86630bd2 0xb843de84d10cba 0x2ad43df807b03a6))) (q (q (w 0x25a024c86b0f1e 0x1f0202cc86b1102 0xbc447881bf858e 0x1fc403d80590f3a) (w 0x1efc3c784d10cba 0x1f0c0e9886b156a 0x29b447540498092 0x199c40f807b06fa)) (q (w 0x1e3c268865d0fe2 0x12437e81d310d6 0x11b202ccab50f7e 0x1b7c11987330386) (w 0x207c02486fd00b2 0x1ec0e984d10cce 0x29c40508ab50f7e 0xb843de8ab50f7e)))) (q (q (q (w 0x20dc548849e8093 0xe041f382d90232 0xb5c1b986150772 0x1d6c1a489d880b3) (w 0x1f0c23a8059053e 0x142438c852b0a1a 0x20cc30f85e9041a 0x134432d86650cc6)) (q (w 0x1d1434e83350f3a 0x1f043de81d30eea 0x12417087d10422 0xa7c4fa885280b3) (w 0x14340a6871908ea 0x207c437890114a2 0x2a6404386670cba 0x1f043de80590d7e))) (q (q (w 0x1ecc17087d10422 0x288428a40598092 0x1694543897d0902 0x196c419811f12ba) (w 0x198c2f486650c3e 0xc1c25f88ef0916 0x74c268865d0fe2 0x248a050c08f06fa)) (q (w 0x199430f83e30766 0x139212cc1d309a2 0x127c28a8499030e 0x484410883707ba) (w 0x1afc19e82590232 0x1dd43a2869d0142 0x198c2f4865b1066 0x21bc49f897f11de)))))))) (q (q (q (q (q (q (q (w 0x23143ad89350f3a 0x1ef4268865d0fe2 0x23c1be81d305c2 0x155c10a88428143) (w 0x28416387c28233 0x8443e080590f1e 0x16617087d10f66 0x4861bd84570c4d)) (q (w 0x1fc43d9808d037e 0x1f44268865d101a 0x1f0c0e982e10f7a 0x8564848732837f) (w 0x6fc35f87e10f85 0x9660e583fe837f 0x21bc3f884570242 0x74c268865d101a))) (q (q (w 0xc0c3f683048243 0x3440e589830602 0x1afc09880f3019a 0x1a7404680830122) (w 0x196c02487750e8a 0x134432e886f0fe2 0x16436f81bf03a6 0x1ecc3e881210f82)) (q (w 0x1252048c2e10f7a 0x25fc437840304c2 0x1ef4268865d0fe2 0x32a16cc1d305c2) (w 0x4c40f38035067a 0x21dc0918690866b 0x26544cb81c70232 0x196c41981d309ea)))) (q (q (q (w 0x197443786670ac6 0x1e7219ec6630bd2 0xcf417886bf066a 0xa7c2a9873311c2) (w 0x1a7412e83fb0eb6 0x1243de87750e8a 0x215c32d82e10fa2 0x1c6453686fd0362)) (q (w 0x1b7c3e087b3029a 0x26ac4e5433580b2 0x1d1434e833507fa 0x1fc44bf886f0eea) (w 0x53c0e984d10cba 0x1f040df809105b2 0xb843e887bd0242 0x21bc3d9893f0f66))) (q (q (w 0x1ef43e884d10cba 0x1b7a048c1d305c2 0xff20dfc05913d6 0x1ecc02481bf129a) (w 0x1f44268865d10de 0x2443c781d305c2 0x81410a40498f82 0x16436f8049041e)) (q (w 0x12444887be8093 0x88c0fb4049863e 0x2aec074822080b3 0x83c36f87330e32) (w 0x2460248211040a 0x2443e080390091 0x1f045548048837f 0x2843c740918122))))) (q (q (q (q (w 0xa7c29183910f86 0x1ecc0248a53091e 0x1cca050c2e10fa2 0x6fc36f82030122) (w 0x21c04682c88123 0x2460ef8090837f 0xfb210ac80f11dd 0x53452842c98c5a)) (q (w 0x40c536854e85b3 0x2c416d800b0142 0x257447c87330cbe 0x1e3c101811f11be) (w 0x6fc1ca83910dbe 0xdb417087bd0eea 0x199430f86670ac6 0x2443df81d309aa))) (q (q (w 0x12415a829f06ce 0x1b7c1c9878e8143 0x2843e082110482 0xad414f80910f7e) (w 0x141c18f40918092 0x1e1c18f40918122 0x213c39940a18092 0x14d437e41038406)) (q (w 0xf40c0856d0362 0x40c06680e50076 0x237c3e9871905b6 0x1ef434e820d023e) (w 0x164c40f850305c2 0x44332861f0cce 0x135432e87f1061a 0x1e3c4ae81bf03a6)))) (q (q (q (w 0xc7c29c87bf0142 0xf6024836d0122 0xc7c01e80390dbd 0x21cc14f403d8092) (w 0x18d2048c04905c2 0xbc43ad82d71542 0x2024271878f06a6 0xb843de804906da)) (q (w 0x1f0c29c8a9f0772 0x14e40f58a530122 0x12440e86de8123 0x80c0fe87328143) (w 0x2afa050c0490142 0x1354399865d0fe2 0xe8436f878f0406 0x2443df80a1074e))) (q (q (w 0xf435f804903a6 0xae43b1403d863e 0x1ad2048c63d0093 0x2860ee824503ae) (w 0x1404066ca970ce5 0x8ac2a440e588ae 0x6fe22d82d88207 0x7f601e8a550f51)) (q (w 0xb6632e886f0791 0x88a170c1dd1291 0x79c54e82490376 0x14fc0fe8508866b) (w 0xf618f803d0f52 0xff20fec08b0769 0x127a008c60d0022 0xdec4e0431f8852)))))) (q (q (q (q (q (w 0x12ec315433d84ba 0x10ac12e8457067a 0x67424d433d86f6 0xe0604388e486e7) (w 0xf8a18ac3470629 0x49a1dac3bd01fe 0x5343064015802a 0xad41b489b0824f)) (q (w 0x8441078a4687f7 0x2a7409586b488db 0x11b439a448f9576 0x290439a446d840a) (w 0x139642f876a892b 0x18ca291c20d0e29 0x1e1c44844af895e 0x15bc01e45358f5e))) (q (q (w 0xbc40a683830eae 0x15260f588b90f32 0x97418288e10bed 0xb3c45c879905e2) (w 0x152438a81eb091e 0x1d5a2a4c7a706da 0x152628485490706 0x1fd447d844d0955)) (q (w 0x14241b6830d0bfa 0xc3604687a704ba 0x289c36d8203059d 0x77c38a8a4b0476) (w 0x152435d830d0eae 0x18944e3454f8f16 0xf416787ab11c2 0x292c4b18a27087a)))) (q (q (q (w 0x77c525879905e2 0xc343ab87a70a9e 0xc363c585490d76 0xc343d881df0325) (w 0x1ebc29c87af0a6a 0xc3615088548327 0x11c439788ab1181 0x75c3b9453583ce)) (q (w 0x1cba2a4c1e7047a 0x271c47087150122 0x14d43cc82f10f4e 0x21bc32d88330f16) (w 0x201c01e895b0cba 0x64c3d687af1322 0x12ec1b283888a6b 0xf0a1b2c7410eda))) (q (q (w 0x91410b861d00aa 0x1b6c38a870f0362 0x80c4ca82010436 0x26443c8aad0e5e) (w 0x196c419808d0d32 0x74c26a865d0fe2 0x86e0ed81930f5a 0x1db410189950b29)) (q (w 0x1cba1c4c1d30d32 0x3fc1c483c3934e 0x2c4059836500ae 0x196c419808d0436) (w 0x19743f886670ac6 0x1eb435d81d309aa 0x14d402bc1db0326 0x201c4c8878b0df2))))) (q (q (q (q (w 0x249c39740ff8f5e 0x140c07780f08437 0x8f430e812f007e 0x1aec36d81310142) (w 0x73403d808d011e 0x70c10087150ff2 0x257c333881f0436 0x1ebc4c8880701fe)) (q (w 0x3be3c581930f5a 0x1b6c07fc7290da9 0x73438a808f03ba 0x3bc3c581c30402) (w 0x1eb44af8667103e 0x86e35d821b0326 0x1ebc10d87e10f61 0x142a10dc7f90d76))) (q (q (w 0x227211eca25103a 0x8344e4871506da 0xd9632e87f9011e 0xd9436d864d0479) (w 0x1e2c32e886f0ff2 0x135c0ab89190f4e 0x8f60e981571232 0x92412781c10c39)) (q (w 0x1eaa281c1dd0713 0x1eb43d7821b047a 0x1d8a10dc0ef0326 0x8f62818247044e) (w 0x21e229ac1e7037a 0x2ee0f387630176 0x153e01e84f51471 0x93410b822b0f62)))) (q (q (q (w 0x1eb429a87ab0176 0x14d6553872f03ce 0x14d43b9822903ad 0x1aec10d86f903ce) (w 0x148a0ebc0ef0326 0x86e39e86db0362 0x1ec2291c1db048d 0x86c291405780ae)) (q (w 0x2bc07780570456 0x15e3d581d70f16 0x1cba10dc4170079 0x76c36d88b70406) (w 0x3bc02b81bd0e7a 0x14d648c84d080af 0x1cbc2378553053d 0x7341b681c30a16))) (q (q (w 0xd9440f89c90db6 0x1fe429a86670cba 0x1be43c5808d03a6 0x113426e87a686cb) (w 0x197445089c88a6b 0x15be02b87fe8adb 0x207c2b785350ad9 0x1eac21b84d10cce)) (q (w 0x3bc0e987af06ca 0x1eb40eb878b011a 0x15e02b86f90326 0x1432077c60d0079) (w 0x253c36d41d78f0e 0x14d643783ec86cb 0x1e9c0a484d30cba 0x75c21b81d3089a))))))) (q (q (q (q (q (q (w 0x11120ebc7ad0f56 0x76c0b381690522 0xa461fe8257061e 0x10a454c865d10de) (w 0x6c441487a7089a 0x1eac3c381d70df2 0x1eb43d78057114a 0x80c1e1456f8326)) (q (w 0x1be42b786db03b6 0x1ebc0c988a503ae 0x21fc3b941d780ae 0x2e405e844502de) (w 0x79c18783170692 0x2e63c3829f1432 0x1d5c21782571135 0x2e453c87a7029a))) (q (q (w 0x2e638a87ad03a6 0x134c32e886f1509 0x1be438a843703a6 0x1cba05cc7ad0172) (w 0x5be10f80bd8402 0x2e41e1c80714f5 0x75c3d780570326 0x43c53c80ec8173)) (q (w 0x213c0ec810d0662 0x97c3ab82010e5e 0x1eb40b781410d76 0x2f2076c3c3033a) (w 0x6ac08340bd9482 0x22dc10f884f0492 0x2f437c410783b6 0x1ebc05c871501da)))) (q (q (q (w 0x2e60eb80570326 0x2f61c888070a11 0x143405e84931529 0x15c0eb80b90722) (w 0x4ac2f040578f5e 0x1c3c2fa40b9847a 0x1c541078056817b 0x1f6405e81fe81db)) (q (w 0xfc30e40bd8a62 0x4ae0ed8244821f 0x15c108820506c9 0x16b40d2405781da) (w 0x9d4234405d80ba 0x5be47e873881db 0x165a0c9ca6f10b9 0x189431488330c92))) (q (q (w 0x80439b41a58906 0xb04162840a83af 0x1dc420b882b03ff 0x384369423d83a6) (w 0x8f43be8539107a 0xb0c15f83e1131a 0x104c4b140e18f02 0x1e0429c81d303fe)) (q (w 0x1864401823d0efa 0x221c3be40e181c2 0x38611e80e100ae 0xa242eb880303fd) (w 0x9d6015842704bf 0x97a144c2c1057e 0x14e445d86b30056 0xafc0e9874f084e))))) (q (q (q (q (w 0x97e11e877d0582 0x97c11e85d90ef9 0xd9629c838284bf 0x1acc2bf836d1121) (w 0xbc411e877d06ca 0x212c30287f10ed2 0xd960e982c304be 0xd943a7842703fd)) (q (w 0x97c42586090bb6 0x27920ffc2c303a6 0xb0415f841904ba 0xd963b8825f858a) (w 0x3843b281d30e9e 0xf0e22186508723 0x1bc41c8844313a1 0x1e04070876503fe))) (q (q (w 0x1df2070c23d0efa 0x1df20ffc23d0cc2 0x1ddc39b43918a86 0xe1c0f486d3040a) (w 0x23414489cd0de2 0xd343b487650e9e 0xb040e983390686 0xe44070877d0586)) (q (w 0x8f41c881ff047a 0x13ac2d741ff8d66 0xd960e983648513 0x1e145118a110ef1) (w 0x7a450384a90ed2 0x1dc422b8600870f 0xafc209843f0ef2 0x1d921c8c2c50582)))) (q (q (q (w 0x15c1c88365070e 0xd960e9823d0efa 0x139c29782890f09 0x2344e687690676) (w 0xb0415f81d306f6 0x1d92144c2c3058a 0xd943a78289108e 0x1df40e981e90722)) (q (w 0x2252161c057047a 0x115c490436583be 0xb0421e87790ee2 0xe1e11e877d058a) (w 0xd943b281df0511 0x15c11e877d070e 0x1acc0ff82c30de2 0x9d43a7428981c2))) (q (q (w 0x74c16186f10512 0x1acc07082c1057e 0x123c39b41ff83fe 0x1de438682050a82) (w 0x1dc4490845708ca 0x1df416282c103d6 0x9d60ff80e1047a 0x2a8c3a7825f0ec9)) (q (w 0x10fc0f6854109d2 0x7fc13a86f103a6 0x18020f6c23d0efa 0x7b43bc8457082a) (w 0xb1416082bf03a6 0x38601e877101c2 0x15920f6c34d00ad 0x134c32e886f0292)))))) (q (q (q (q (q (w 0x15a0ffc1d30862 0x14fc02b423d8682 0x9d629b805684bf 0x15a09bc13700ad) (w 0xce402b42898686 0xb062998056857f 0x15a161c54300ad 0xd4402b42c58a76)) (q (w 0xd061cb80568673 0x15a1a1c34500ad 0xe7c02b43458a8a 0xd461cc8056869b) (w 0x15a1b2c39b00ad 0xf2c02b42e585ca 0xe461e38056870f 0x15a1cbc3cd00ad))) (q (q (w 0xbb402b42e785ce 0xcde19b805685db 0x15a197c32f00ad 0xe3402b413b8276) (w 0xe3e1c78056871b 0x15a1ccc3c500ad 0x4f402b412d825a 0xe6e1fb8056827b)) (q (w 0x15a1cfc3f100ad 0xfbc02b43c587e6 0x15e1fa8056878f 0xbba1e5c3d707a5) (w 0xf5c1aa42ef87ae 0xd5e1eb835686ab 0x28a1e6c3d70a8d 0x76c50040a383de)))) (q (q (q (w 0xf5e26688ae87a7 0x2f205cc1dd0171 0x115c16440bd844a 0xb262108a0e844b) (w 0xfbe1b2838d053d 0x14221f8c3410a11 0x187412343ef87de 0xfc612f83f087e7)) (q (w 0xf8a1fac4150079 0x256430e43f7925a 0x2e42814469848a 0x12a61dc89848173) (w 0x25ca274c13d0c39 0x29843c945038c3a 0x14de0e181cc8a67 0x14ee046888f09a1))) (q (q (w 0x234229fc0e10aad 0x3842b8454381c2 0x151e07085748a8b 0x17aa2abc0e10ab1) (w 0x3842c1455981c2 0x146607085188acb 0x29214bc0e1052d 0x3842f240a581c2)) (q (w 0x15c607088428adf 0x21da2bac0e10b29 0x38404d457f81c2 0xa4e07082928137) (w 0x27822c1c0e112a1 0x38443e459381c2 0x75607081d48b2b 0xc222cdc0e10fb9))))) (q (q (q (q (w 0x38423f430981c2 0x496070812488ff 0x277a2d2c0e10b85 0x38418545ad81c2) (w 0x16f607087ea8617 0x23fa2e1c0e10bd9 0x3844bc45d781c2 0xbde07082f68bb3)) (q (w 0x3b208cc0e10231 0x1ff429f40e181c2 0xb62b4802c81db 0x7ce33581f30cb1) (w 0x26d22b4c2890cc1 0xc3440a45e5871a 0x1b5a2f5c4eb061b 0x17921bac71106ea))) (q (q (w 0x11443f145e586ca 0x3fe07f89768bdb 0x1cac07f82030dad 0x178207fc54114d2) (w 0x77c07f45f592f6 0x17f647386d681ff 0x18061c585190c1d 0x1362237c46f1369)) (q (w 0xa8428943f787ee 0x4b409e80528c0b 0x183e0dc817c8c13 0x184e30e813d07a5) (w 0x12aa313c8c10079 0x9c4504462b94b6 0x5921ebc42307ae 0x15fa00fc1a1003e)))) (q (q (q (w 0xef41db867d08b2 0x10bc12e89fe8847 0xf2621483c88c6b 0x190a328c53d0abd) (w 0x854535414b8296 0x2340a48457044a 0x11ec477421586f6 0xdec0468a6b097a)) (q (w 0x116c46a88dc844b 0x1314210847b828a 0x17bc26d873a8c87 0x136e27d82050422) (w 0x91a2f7c3450c25 0x76c0de85ef068a 0x4b43b982468bdf 0x76c12f83d30c26))) (q (q (w 0xff412d867c8c27 0x110424484870da2 0x12c42cf803d089a 0x1b3c29e83d300da) (w 0x110623e80550d16 0x32a02fc05f07c1 0xf8a258c0350692 0x17c1f1459f9466)) (q (w 0xf8c027812480bf 0x17dc30c88f100be 0x118c165404f86f6 0x13b440b805f08ae) (w 0x6ae0d587628cbf 0xf8a348c1bd0489 0x1cd234cc05f024a 0x1a4e370871b0d26))))))))) (q (q (q (q (q (q (q (q (w 0x1b1214ec29d0ab1 0x4541ea469d840a 0x45614d82e5078a 0xa6e11e82e70735) (w 0x2a52172c23100a5 0xd143e242e782e2 0xbc30e87da8737 0xbe0f0854902ce)) (q (w 0xbc1e981ab0175 0x134415088c6805f 0x7864b786e68177 0xf563dd8a230f69) (w 0x1c0220cc4190fd1 0x76c4204549805e 0x1c040ed81108d67 0x1f32088c7010ee6))) (q (q (w 0x1aee10b822b1182 0x1b8a13bc2770e01 0x249438e820312b2 0x1f1435d867f10de) (w 0x1aee10f87370c3a 0x1f2c35d853d0fcd 0x44401e827702aa 0x8143e542778e02)) (q (w 0x1afe10f87370d77 0x1cdc100858d0e39 0x28f423f458d843e 0x176c4ed88ed0612) (w 0x207c3f8886f0aee 0x2304343867f0d06 0x1a843a484150c26 0x1f3427a81c303a6)))) (q (q (q (w 0x1afc2c687b70f8a 0x85c115821f0e6e 0x9dc3c9853302aa 0xf42a486c30e02) (w 0x14f424841118222 0x218c4d6871284ef 0x1c72248c7210906 0x2a3c38f45498a82)) (q (w 0x144441984908b1b 0x18944e187168923 0x13ac374803d0922 0x1c7401782c303d6) (w 0x12462a4871b0b1a 0x1c7424889f90e41 0x1aac38e880b0d56 0x1afe19c87f28923))) (q (q (w 0x1c5a369c71d0d56 0x9c43ea85e702b6 0x27f22f3c70b0e26 0x11f44f2840b07b2) (w 0x56c43883b30a3a 0x179c3908717134a 0x138420987d504e2 0xbc43f983530e16)) (q (w 0xf40f288b90e26 0x1c7401786e90da6 0x56e24887110d56 0x224425582b508f1) (w 0x179e0ac849a83cb 0xf4241867b1106 0x19d440186290bd2 0x10b4280866d0ce6))))) (q (q (q (q (w 0x1c6c01786e908ae 0x1244388837b0a92 0x14bc39084eb0d56 0x1c5c0ad858d0e3a) (w 0x56e38e815b0586 0x12463f1845109c1 0x1c422a4c4a70e39 0x10f438587ef0ad2)) (q (w 0x1c74161815b0a92 0xb0c4b145498e36 0x152438b46d38e3a 0x1ba421f86d28a93) (w 0x152638d871d0a92 0xf2369c1df0e39 0x7b4385815b0182 0x1c4c144871105e2))) (q (q (w 0x1c5c22b871d057e 0x1c7416184e30a92 0xb0c33045498da6 0x1c5a36dc71d0da7) (w 0x7b4385815b0182 0x1c4c144871105e2 0x113438e86db057e 0x1c742a4871f0956)) (q (w 0x80c38340c1807a 0x163439e81070d96 0x163452e410789f6 0x6d2255c49309f6) (w 0x234c38882030666 0x12ac38d843d0e16 0x1c5c06080af0d96 0x163433081df12c6)))) (q (q (q (w 0x41c374871d09f6 0x20f438840c182b6 0x163438b815b0fde 0x30408386e909f6) (w 0x23417882828183 0x1c4c51387110e0e 0x3043858a4b068e 0x41c3c185670e42)) (q (w 0x2bc0e981df0cc2 0x13ec2c6871d02b6 0x41e41e86ca8183 0x1c7a0adc3550cc1) (w 0x30638e80c1065a 0x6d610189270e0d 0x292402f83b50249 0xa0e1db84f31266))) (q (q (w 0x1b2c1ca83a71475 0x304120871f036a 0x2a9428341b58e22 0xcb629484a30483) (w 0x128e26984290e2d 0x102c207818f02a5 0x103e29e88e6831f 0x1c1a196c4930659)) (q (w 0x1c4419680bd1352 0x12ae52086e8865b 0x14ac1d081ff0e2d 0x267437482050e3e) (w 0x14d2294c7110182 0x255c383453588ae 0x11e428245298a52 0x141651d89a90a56)))))) (q (q (q (q (q (w 0xeb22a4c52b1285 0x152438f8a3b0aa6 0x8ac38885050e0e 0x1c1a196c529065a) (w 0x7de365820303ee 0x1e0c0fb864d1051 0x146c32e886f02aa 0x1c8406087170852)) (q (w 0x3020fbc711065a 0x1842cd43ad8946 0x126c24c818700c3 0x1ba43c183ec8947) (w 0x115c10287071482 0x21bc0fb871f0e2e 0x7de0e983ad0cba 0x290438b878307fd))) (q (q (w 0x13ec4d4870710de 0xcb4390851b0cba 0x10c425543ad8182 0xeb41d487170182) (w 0x3042b084d28753 0x158406043ad8dd2 0x1f43fe805c8957 0x2642e380b50116)) (q (w 0x21840b1815103b2 0x1a3c23886ab0056 0x197a282c0c10e12 0x26b41dc83b50912) (w 0xd4414d452989d6 0xa4a2a4c345026e 0x941da82cb0912 0x14a438984710d56)))) (q (q (q (w 0x1a3c13e84ff0a92 0x13ac06081d30e12 0x1c6c255832d0e42 0x1c1c22984630e22) (w 0xefc0ea4529840a 0x175c17b81c500a2 0x1c2c282896b0e26 0x180c275888b0a52)) (q (w 0x158c32d88331006 0x1974406886f0b4e 0x114c25586650c3e 0x1ba438b82110d96) (w 0x1e0c10287070d1e 0xeb433387210752 0x74c060832d03ee 0x7fa028c155007a))) (q (q (w 0x14f406087170482 0x7dc028871f0e36 0x148a0eac6e90e22 0x1c7c29e81d510be) (w 0x1460fb871b00a2 0xf418681ad0e35 0x85c06081d303b6 0x1c1c27a8229044e)) (q (w 0x41a0d6c721043e 0x75629e81078406 0x1c4a0fbc71b1352 0x20f4458825f034e) (w 0x80c0e686cb00f6 0x26a4419881f0f06 0x7dc4af865b0cce 0x85c06081ad0dd2))))) (q (q (q (q (w 0x87c38384f50386 0x96c38b41ad8e42 0x19f41688655050a 0x1c2434781a7132e) (w 0x265421a861d00aa 0x30428a84810a2e 0x85c10f870709ea 0x69c12f8106834f)) (q (w 0x13d406081d3061a 0x19942ee865b1066 0x85c10f87071352 0x41c0ea871a820f) (w 0x1c8410f87071352 0x302083c1ad0e16 0xcb4028810709aa 0x1782028c71103a6))) (q (q (w 0x6d41e24107825a 0x196c41985170766 0x1ba438d843709a2 0x93c1e985e100de) (w 0x187410b805105fa 0x1c1c27a80c10986 0x8a41158721043e 0x97c4d4412d83a2)) (q (w 0x74410f8707025a 0x243c4768716825b 0x20dc2a38a0b0b32 0x14544ca8997076e) (w 0x20cc3f8861f0a2e 0x135432d865d0cca 0x144384868f0e36 0x1c8427a80c10986)))) (q (q (q (w 0x69c29e89a8834f 0x1c1c30e8055042e 0x69e0e8822b043e 0x113438f81b50a15) (w 0x265c1db857f070a 0x17a428b8515132a 0x19743318833101a 0x1c6c21b84d10cb6)) (q (w 0xf4c0cb85e10dd2 0x1a3c09681a7049e 0x85c02882fd0e12 0x304261861d00aa) (w 0x1c8410f870709ea 0x4b60e882290456 0x187409a82030d95 0x744096821f0e0e))) (q (q (w 0x9240838246825b 0x10ec4d04107868a 0x6b6226856c834f 0x1c7a0eac5e10495) (w 0x257422684ff0a16 0x1c5c4a2843114a2 0x1aac04681db0dd2 0x207c17e81b503ba)) (q (w 0x4b40e984d50cce 0x10120fbc0c100a2 0x3040ee81f7124e 0xbf40da81db0dd2) (w 0x1262028c12d00a2 0x1c2030c49b00c2 0x142a038c1390382 0x6ac19a40c184be))))))) (q (q (q (q (q (q (w 0x4e64bf85bc825b 0x20a20d5c30910e9 0x67408841b588f2 0x192432e84a11222) (w 0x74c1ff862910de 0x113416b842b029a 0x7bc207882905f2 0x142c29e873483ef)) (q (w 0x207c528844d08b6 0x1cec2fd842f0cce 0x7dc100814d0e6e 0x7de03d8409074a) (w 0x7fe3828a410e75 0x7fc120c8250079 0x243416b84a1033a 0x1edc0e9843509ae))) (q (q (w 0x20f4226853d05f2 0x1440fb82011052 0x20f20fbc40907e2 0x11e20fbc1f70a72) (w 0x20a4158883d0a7a 0x290439541f783ee 0x28b428641ff8402 0x120422684610cfa)) (q (w 0x2114250802908be 0x169c30f85e902ca 0x1994331819d05ae 0x134c3cb87910cce) (w 0x1cfc295853d04be 0x10ec0a081d30d2a 0xd34226891c8053 0x198c2f485090a0e)))) (q (q (q (w 0x134c0ce80290876 0x1e42014c43b03a6 0x1bd43c98029081e 0x236407f862a8053) (w 0x1440ff84fb0052 0x256c3c9402983ee 0x271c437865d05ba 0x29a416441418f1a)) (q (w 0x50437a819d12ae 0x192432e82010e56 0x116c4e3862910de 0x506028803d0f1a) (w 0x11bc12580e90a15 0x213c2a9821f0bc2 0x804395853d06be 0x3a602881410f22))) (q (q (w 0x6fa0a0c4b300a1 0x59639887350852 0x12f41dc819d1071 0x7343dd879b0df6) (w 0x21bc0288783138e 0x256c333865d103e 0x20a4520844d05f2 0x5920dfc40903de)) (q (w 0x131426a8667103e 0x136415089ac82cb 0x7be20e848309ea 0x1ec10081bf02c9) (w 0x20f429e803d120a 0x1ac1f8826b00a2 0x3a40da814101d2 0x1ae074883d0a7a))))) (q (q (q (q (w 0x1ac10089270e49 0x54a014c02900a2 0x644152406b831a 0x5061b7830481d3) (w 0x54e0ba81730b71 0x275a0b2c35b07cd 0x5941f44173876e 0x5d649887ba82cb)) (q (w 0x159c52082030e75 0x2404428418d83b6 0x72c3cb83a50f76 0x11341484191811a) (w 0x6c416e83a51052 0x6d60ed85670f76 0x7c4002809d00f1 0x1e5c17887fb0136))) (q (q (w 0x1a943dd81fd036a 0x199432d81d30e9a 0x80402881910fe2 0x70c32e886f083a) (w 0x199c40f8a410e76 0x1b1c3d287c912b6 0x1b9c16e8111005e 0x76c2b38157031a)) (q (w 0x150c193818e80f3 0x1fec04d84f70b46 0x25fc0d588ed08fe 0x7f40c881b50f2e) (w 0x1fc443787bb02ea 0x199c32e8803103e 0x44420e895b0cb6 0x1b1c309815705ba)))) (q (q (q (w 0x70c3a686a5005e 0x1f240e98a410e76 0x1e418c81db0ace 0x26e10186e680f3) (w 0x76c2b3873b00f2 0x194404d40799482 0x76c2b3873b00f2 0x80c2f940799482)) (q (w 0x145c22085148137 0x26c36686dd09ea 0x196c32e883310de 0x104c21f811109a2) (w 0x89c30e806d04ee 0xf4c39e8247042e 0x159c0ab853d037a 0x1324520861303b6))) (q (q (w 0xcc067406d80f2 0x76c0aa82290c3a 0x1b4222820100a2 0x6c401e8169099e) (w 0xce0ed820100a2 0x28a036c1890a11 0x98423f40338066 0x110c434409d84ba)) (q (w 0x18c2051c1e90da2 0x1b5c02880470362 0x78416b88491452 0x144413e81e90926) (w 0x33e29c803d0906 0x15dc178806d0dad 0x14e40e988db0c66 0x1b6415f888882d3)))))) (q (q (q (q (q (w 0x7a427a80cf02d2 0x1b94051803d0386 0x21cc39340a3840a 0x28c373850914a6) (w 0x124c10286e50a72 0xce01986e30dba 0x14fa051c5410b75 0xe8450c40cf8ba6)) (q (w 0x5d60dc805082d3 0x246a0c6c4571239 0xdec28041ab83be 0x6fe11d8028836b) (w 0x1420f8c23b00a1 0x183c02841f78daa 0x151211dc44d03ff 0x1822135ca4900be))) (q (q (w 0x87213bc24b0572 0x13d410ec5590b8a 0x26140b980e90202 0x200c241850f095a) (w 0x25b2142c3b91066 0xd3439342918776 0xd941ce42a1936e 0x280c50342a18542)) (q (w 0xac60178840854b 0xac2164c57b1309 0x20ec45142b18632 0xbde07f879085a3) (w 0xa4a186c38f0541 0xb5c16d83b9077a 0xb8a18cc4210906 0x16b420585650522)))) (q (q (q (w 0x144c0a884bb09e2 0x5cc18c882d018e 0xb4c30188031066 0x108424182d705b6) (w 0xb8e30284d0818f 0x142193c4c513d9 0x106435842338466 0xcb6253843d0d7a)) (q (w 0xe7a162c2c507dd 0x97c1f743358732 0x45c01c800086b7 0x12042cd84228003) (w 0x187428b851500aa 0x26541008155042e 0x198c41985e9132e 0x1abc48884290cb6))) (q (q (w 0xd6c0ab804d0d12 0x76c2b386c709ea 0x1a9a1afca410d5a 0x1b0429e873d0406) (w 0x1af452086ad06be 0x1aa44b083ec86bf 0x29cc269865d10de 0x1134026835f099e)) (q (w 0xd9451f86c086cb 0x1af43c3850d0f0e 0x1874033816686cb 0x76c0de83d3048e) (w 0xe435340678a7a 0x197435b89c9011e 0xdb4354804d11ba 0x21bc2dc844d0a16))))) (q (q (q (q (w 0x14f402688dd0cba 0x19c4b0803d0d52 0x15ba01cc3650d7a 0x187c32d88330506) (w 0x19743f883050cca 0xecc00083e280cf 0x98403386c70206 0x20c1808303060a)) (q (w 0x80c0e689db0d4e 0x207c27d86890386 0x199430f87f10cce 0x134432e886f1306) (w 0x1341ad84cf14e6 0xd9435b80390d82 0x258449386bd0d5a 0xe603c803c8003))) (q (q (w 0x11a000c35f0001 0x1ae419986b71046 0x120c35882d71446 0x258c01e84430d7a) (w 0x1b041ad85391112 0x436181e3094a 0x78c2b386c6809b 0x13602680010d86)) (q (w 0xd6c2b388270d8d 0xcec1a386b70d72 0x1384360804d088e 0x77c00086c309c6) (w 0x1a9a033c0010d86 0x10f41aa883d041a 0xd6c0ef888912c6 0x1b0c0338a3500a2)))) (q (q (q (w 0x231435341678002 0xcb4316880f13e6 0xd6c0b388490d6e 0x1344b086bd03be) (w 0x1b0c4b1843d0d62 0x14e401e80670002 0x2272026c0010d86 0x932033c1b91272)) (q (w 0x49450541678ec6 0x1ee41f286dc8373 0x16a20dec78d0f36 0x1cc3fe41e389e2) (w 0x50402f853f001e 0x1fc430f83b512fe 0x1974332883301a2 0xb8c26884850cb6))) (q (q (w 0xbcc1db84f30986 0x1bdc23886ea801f 0x134362405f805e 0x3460bd805080e7) (w 0xb42096c12d154d 0x4b20bdc37d0772 0x19ea096c7a10a72 0xfec42742d1895e)) (q (w 0x80c28487370a0e 0x1b4a196c7c50a72 0xb743e343558672 0x58410186e1109a) (w 0x1dfc0284161899e 0xa1e143805085bb 0x8b43a8435f841e 0x14440ed83630e1e)))))))) (q (q (q (q (q (q (q (w 0xe16119896486cb 0x16a1c7c20f0f8d 0x16cc1bd88f90016 0x1fc43338563011a) (w 0x1354332861f0cba 0x83c1c2400b83a6 0xd961b287c700b7 0x76c42f822b0489)) (q (w 0x10243e3820906ca 0xd7c3e3420985f2 0x5843e2851106c6 0x1394100873486c7) (w 0x8243c883630eee 0x3da104c1db06ca 0x14442f8245021e 0x2c404c8878821f))) (q (q (w 0x72c23481170e1e 0x217c028856303b6 0x1f242fd86670402 0x1b040b087c50412) (w 0x23dc05a4363805e 0x45c38788790132 0x2343c883a5021e 0x217c1b181cd00f6)) (q (w 0x16c3e381db0402 0x17ec3338563103e 0x5843e282090f92 0x12540e1802f0d82) (w 0x16c10186e080b7 0x14202dca410e6a 0x6dc028410f82fa 0x5f6239805082c3)))) (q (q (q (w 0x1420c0c18100a1 0x10c02841b788ea 0x6c60d880508087 0x1420d4c1a900a1) (w 0x216c028403f807e 0x4be09780508413 0x1421b1c3b100a1 0x227402843658c7a)) (q (w 0xe6635a8050870b 0x1421cec63700a1 0x1174028439f9026 0xea63b380508743) (w 0x142159c2b300a1 0x2a2c02843ad946a 0xeee3b780508763 0x142050c0a100a1))) (q (q (w 0x5fc02843bf91d2 0x246048805082ff 0x1421f2c8a500a1 0x267c02843e7891e) (w 0x10160b889a887f7 0xa2204c88d00a1 0x5c40f2402982e2 0x7964df805082e3)) (q (w 0x28a028c06700a1 0x14e43b0406783da 0xbd40408306881f 0xc1e02d86fe8103) (w 0x104e344802f0d19 0x77c44c80ad0921 0xc8e0ef8322815b 0x123425387630bd9))))) (q (q (q (q (w 0x136c1918885015a 0x7ac0b3441d83be 0x14fa0b3c52d0fb2 0x28a210c7fd0236) (w 0x114425340a38676 0xc8e29683228677 0x2b6191852d0159 0x2b4115833b02cd)) (q (w 0x59e2a080b8815b 0x21241008a27059d 0xcee1d686e48647 0xb3a211c54103e1) (w 0xcec1018247043e 0x3fc19181750846 0xc8e2a081670fde 0x56a19dc1671081))) (q (q (w 0x834368802905fa 0x15040b38761075a 0x10f4270415b8646 0x56e2a0815b0847) (w 0xeb221dc20d0759 0x1b440d787370402 0x56c05187610876 0x28e2a084cf0646)) (q (w 0x1ca0adc5410845 0x1aa2051c1670146 0x28c0b386c5094a 0x6bc46186c88647) (w 0x80431682cf101e 0x56c25286ef0832 0xeb401e8541029a 0x1c0a0adc0a30646)))) (q (q (q (w 0x28c2a0815b1002 0x28c4fb870282b7 0x81c1c243238a82 0x1cdc36481691512) (w 0x59c2678a27037e 0x150407f88491422 0x28e051815b0646 0xa642f8415b8f72)) (q (w 0x5a421d86dc82d3 0x28c0ad84930a82 0x59c15f813e8147 0x15043dc81690dba) (w 0x138c0518493099e 0x28c1ad413f8a82 0x1e8c158870282b7 0x56e05182bf02b6))) (q (q (w 0xd6c0b387ef0d89 0xa2417b813f02b6 0x150433084930146 0x41c08a829e827f) (w 0x45609b834d0532 0x1cdc08a82030da1 0x133c33082bf144e 0x1d8405681670a82)) (q (w 0x19e0518067027e 0x84436881af14e9 0x108c03384cf0a82 0x150420e40a38a82) (w 0x4f455540ad80ce 0x41c16781158446 0x4f60338541040a 0x1b7209fc0fb0ae9)))))) (q (q (q (q (q (w 0x1504107821103e2 0x1134087415b80ce 0x83c11d815e821f 0x28c12e84eb011a) (w 0x19c0ad80ad027a 0x3fc424833a8147 0x11da051c5410146 0x19c10282cf035e)) (q (w 0x77c05181670a82 0x28e0f684de80cf 0x1f3a056c21f03c9 0x119428040ff89b6) (w 0x60209ec65d101a 0x140422b86e102ea 0xa0409e82b5056e 0x4f632e880d06da))) (q (q (w 0x27c41db8a490b49 0x19c07286e082b7 0x4f40a485e30dc6 0x1ab209ec28106da) (w 0x8820b3c13102fe 0x59c356817d07d6 0x81416e83bf0262 0x254a0b3c20f02ea)) (q (w 0x254c10783650092 0x159430b826a8093 0x187c32d8833076a 0x18840e985fb0cca) (w 0x153413541698a86 0x74c1da8169076e 0x12a436c41699066 0xcc52086cc82fb)))) (q (q (q (w 0x19c0d7c6e102ff 0x101c29c86e4837f 0x138c0f68446840f 0x81c0df806709c2) (w 0xd1c44441ed83be 0x1b940ef884903c2 0x6ac0f68207080e 0x209c36c41e180ce)) (q (w 0x1b5c27084471496 0x6ac37381ed03c2 0x6fc0ef8207007a 0x15c20d5c0670dc2) (w 0x113c22c8593112e 0xc7c0fa81a102ba 0x19ec063817302a2 0x200c20b84c50906))) (q (q (w 0x6b4465415d9066 0x19744378551011a 0x1b7420b84c509ae 0x6b60ab81ab0dc6) (w 0x1d8c11381a9048d 0xdca0dfc1dd03ee 0x1b9c3248ab108fa 0x116c3298a930c52)) (q (w 0x1a9c0df819d028a 0x1b8c36e8417035a 0x5fc36441ad8356 0x2904364417f835a) (w 0x57404886a6835b 0x1b3c34581ad0c86 0x158c32d852b0dce 0x134433185e90cce))))) (q (q (q (q (w 0x105c262817f04be 0x7860d586e30dba 0x26ec3fe85d903e9 0x13d436481c7018e) (w 0x5cc0f086cd0066 0x198c419886f0bd2 0x120c268865b0cba 0x5fc295825f0dce)) (q (w 0x105c26286cf0d16 0xce36e81ab0dc6 0x142ea843304e5 0x1b3c345840b135a) (w 0x105c43789bb098a 0x1320bfc1ab0dc6 0xfa40a28123037e 0x16f413082d51116))) (q (q (w 0x165429f826b076e 0x1a2c00287fd0a9a 0xcc370853d0d9e 0x21bc4dd86650c3e) (w 0x5fc2448487132e 0x196c4018833038e 0x105c26284d10cba 0x1b7427a81ab0dc6)) (q (w 0x11ac14b863e82ff 0x1c9c1c6838483c3 0x9842ac845500a2 0x105c36784030b72) (w 0x1b8436e81ab0dc6 0xbcc47041ed8066 0x26ec0bf800503da 0x196c32e886f038e)))) (q (q (q (w 0x1314367868b09a2 0x1b340a484f5082e 0x1636e81ab0dc6 0xe1402883670e4d) (w 0x1b9c36682010206 0x1601986e1000a 0xf92028c02f0d91 0x1a9c0e1853b029a)) (q (w 0x1314366800500a2 0x6ac37186dd082e 0x16e2002c0330dc2 0x178c32e886f1046) (w 0x154429e81ab0dc6 0x290401986e10dba 0x8143724005800a 0x249c3664005800a))) (q (q (w 0xa82002c03d000a 0x492019c4fb071a 0x23aa028c6550cb2 0x40e04684dd09fe) (w 0xd8a092c13b06c9 0x2652005c00b022e 0xb5c145417f8986 0x7b627584a8838f)) (q (w 0x41e1a28115020d 0x1b5c3728281058d 0x2f43668205000a 0x1b5c1408508817b) (w 0x456372853d000a 0x4f43934207840a 0x1b7400286d71282 0x2f4373811509d6))))))) (q (q (w 0x2f610386cd043e 0x10c432e886f1125 0x1b8c2f186dd0292 0x25418b41158356) (w 0x1b5c0ee80bd022a 0x81c36689a7000a 0x25610386cd035a 0x2f61a2860903c9)) (q (w 0x1b208ac095035d 0x14d432e413d8a56 0x1b7404a86e10bc6 0x154436481ab0dc6) (w 0x1ad822a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139098422452248),(2,10469679132),(3,3449173),(4,37783433354953238615048212),(5,3570013611826653890594380534054937),(7,21103948884453465863357888683955470342),(8,107598862544213775534039045),(10,3173137234747667398660),(14,136347495243813),(15,89464680084040120937881605),(16,206716306792489),(18,7140141072424295327036539052171281),(20,139098757693485),(22,207996898847158481117142654980),(23,1384601),(25,139103052759068),(28,16979927166),(30,102),(31,86321394720812),(33,112710479093804),(34,102261359853597),(35,279807698323495990643430916169),(36,10470236285),(38,16979787800),(39,68457777324312404427789587117733249030),(40,29962043696238551141042800100721034225299866386438),(41,11678236816),(43,9445732883617782431840),(44,1532048),(45,16107511920),(46,14610325736477352624161),(47,84118411362344),(48,61146779990770796269376243384201756678),(49,129661463554701342867070988),(51,2040049),(53,161632437469223),(54,140754468642844),(56,8892267476372868399240),(57,10201563160),(58,66498742336049359281422377),(60,139099563343975),(63,36573843348933426714714131),(64,1531274456545337363),(66,10330361346456203501573),(72,12550610988),(74,16174514204),(77,1523741),(78,487303126885849986572636982142785829257220),(79,16711090234),(80,104464343310380),(81,1153058409375408224),(82,462830544142487055252367311834356084015120),(84,1134990127547465752),(86,1153054008308662316),(92,17181843609),(93,314473344338429961445766053947),(94,1085471975478657068),(96,139104060407904),(97,17114292399),(99,68623971440603950927022911820937895942),(102,14056927950304977428516),(103,1472702368930988038),(104,11812306988),(107,14698373279),(111,15237839337042702377063),(112,18611402986106112216373817500357509126),(113,84627500917452312196333588),(114,37783433377473436244582436),(116,13208400238713586049071),(118,19948973259214048160956420),(119,66527702065188),(124,66498742336049359281397801),(127,17047715966),(129,56498437112538432977668464698573750297),(131,132503702012000),(134,117658147291287),(135,11812053036),(136,16643981352),(138,11342675996),(140,3969686470250311874804897561434805205884600326),(142,10330361344806667583505),(144,37783396483986938697359445),(146,102814605639724),(147,544994935452770349),(149,104465417183392),(150,76472454139354892307726422),(151,8117274541696272703532),(153,1531270607113969684),(155,10805813344),(156,56494339996462971774709670446526152708),(157,10805780576),(158,140204712828956),(159,29015916919840063881347078),(160,12544222869319834026052),(161,89464680084042320296747013),(165,89464348029135995418124293),(169,13134626772667739807789),(170,1556649),(173,63473212966842433169690256818934251526),(174,37729114731857816111126189559410282508833882578950),(175,37783433354953238614933524),(176,11879456812),(178,1585320401255923744),(179,1085453830248374296),(180,37728936117642588543012019087387415979574173941764),(181,12618104422856248696854),(183,1134993426082119724),(184,139104932986925),(185,14093884494345342296155),(186,16174686252),(187,89464975254480891217780761),(188,309521886523486867637536563285),(189,4685909891720541372445),(190,7748410354084545232172050715254812),(191,14093884495994810753071),(192,129754184384556),(196,139103053717532),(197,6896326306411387140988765131210772),(198,911161652015335430038917554224),(199,108209708072506589899702312),(200,7221166768910302579884992680370197),(201,7748573753404834224698339352584212),(202,16108085439),(210,485944323932279371016095798080273243250694),(211,89464975092333711976595481),(212,11879702572),(213,16711385116),(214,10470006812),(216,11879653420),(217,50776581704429685593735172),(218,14020088513050138386517),(219,139104127393836),(220,479136349937726023127546022468048813948934),(222,5645262187890270175260),(223,17181122604),(227,99136086640987943144554504),(233,119),(234,1153054008509989022),(235,12483231789),(240,307042983687591156904182169644),(241,14093884494345543704638),(242,1153054008509988908),(246,115457101809203891151839319),(247,38387859393793703260381243),(248,140754199748652),(249,279803768023161510011229995033),(250,111225861386506744800010320),(251,140749837697068),(254,1387164213922963461),(255,16175169580),(260,101166412267564),(266,37783101282034714451189785),(268,945870819507408005981089767444),(269,8121032805),(270,262470491963644318852812488734),(273,12819325072),(274,4612172460519162413081),(280,12550865071),(281,12550643756),(286,119311307448416),(288,13577375657532561563721),(298,186931205046339),(300,1603340847951945749),(303,17249050720),(306,25390246441303524050518020),(307,53839737680053527868128533549515350041),(308,11953940565911115702276),(309,533626229108552894575460383807830130671622),(310,13423386765),(313,179226167279687),(314,141304224751712),(315,1153025970762285152),(316,1638599),(317,76171514163677233965932569),(319,948297736983371661381382873161),(321,520009945263166711303323397691188527169542),(322,562167574041427566901124411861364378271810),(323,6235720141581805330476),(328,103367511445549188005748767),(329,487303957775044286251545894066902337191942),(331,1824016129241743426),(333,77380144776888824685133920),(334,307041169597750338975288360988),(335,1786060),(338,9187446939738585890985),(339,307042983687591156904517713964),(340,13134568226422340165709),(342,13909984563235985858628),(345,1085497816954929196),(348,1532079),(349,72846488485888830138253452),(350,12987016787981905403921),(352,17249067104),(353,17249017952),(354,16980516960),(356,314473646569925400798710874162),(357,32154452271064085514196671098464081357266514739206),(358,8855392028460266627097),(359,16711630906),(360,4685981958111746170918),(364,1697919188905795629),(367,4612122914322903146513),(368,140750039023769),(369,38387896323318894908211294),(370,102816686522512),(371,131957301927981),(372,4464598511778850562084),(373,72845197015620544632070284),(374,132505178087520),(375,1080978823225868385),(379,136903425654868),(380,16107044922),(381,68629447701093505241609782109384261636),(384,107598235323379625314517013),(385,107598235323384023495245845),(387,16107044904),(388,56498437082824245146607961732418838534),(389,841824918085010520510346502153),(390,995381837633945628),(394,1121513418694099092),(396,59485528969582654300809245979098554374),(398,465525886129820184124039995796830363369476),(400,1540295950055694343),(403,13208413752811003355206),(406,1139542655174049821),(407,119311441764448),(410,77379370009135779463561312),(411,119311441666144),(412,136903761535072),(414,4612194980717128228937),(416,139103053717600),(417,119311307055200),(418,17248952416),(423,36573843421020160629440532),(424,121510330343520),(426,16711360608),(427,9150562458240732561505),(429,2072672),(431,761196306345435221),(432,186922681524244),(433,6493974558613739053100),(434,102815075868716),(437,14966800539),(442,9445872492998885212188),(448,1261061223924047894),(449,140754200109209),(450,139104395952172),(451,140202699579488),(452,140753663099040),(454,139103053766752),(455,138554572144685),(456,140202699612256),(459,140202699120736),(460,11879563308),(461,1157561451730042976),(462,855776848671612972),(463,129752909357100),(464,968378385838637100),(468,8707691961890106482732),(469,9298113844445236764697),(471,118209849442448),(472,9335169524311379607596),(474,945892580172179116144766713887),(477,139102986649644),(479,8892051288195980763180),(480,2576128491667399616553449010085904),(481,1139547608412659865),(482,9445732885816805687392),(483,8191345279406278180960),(484,1603347995381506093),(485,1144036915529629793),(486,9482770506747171700833),(489,17181253792),(490,76775644446610076889440329),(491,4464643551073793663049),(498,16980516908),(499,1153024321293328428),(502,13134590746619499847716),(503,17181941856),(504,16980287584),(505,140749837828240),(506,7584161893),(507,4464580493531580956704),(509,140754468642860),(512,13134550210374026240036),(514,16911917101),(515,2039933),(516,828758550046113836),(519,1157562006854664264),(521,2684551175),(524,13134545706773861965860),(527,38387564223370526038818852),(528,1967557153543262224596157761372164),(537,1878056575655551017),(540,131954818097257),(549,257515709381282296788974469128),(566,16107151472),(573,36574359983907867264917545),(575,487303126885849981736859885184426168074244),(581,186923151433747),(593,61146779990770796269452804577867055110),(598,124826276857168573565165590),(600,64382716314351885700243604),(601,983085),(602,881479806861222324077324435477),(603,4464598511229094699049),(604,1139547059998621724),(608,186923151433795),(613,1121513415472283760),(621,17046683773),(622,93091752708838225302855700),(628,12819112032),(630,1711436585059000412),(636,89464348029139843910148101),(641,10268885136),(647,115457101755155197662519358),(652,1751958535203815490),(653,206716709838952),(658,104465417085081),(665,1117009266021957653),(667,169328750395412),(669,36574359943365021835493401),(671,1783450743219552262),(673,1783483732595408962),(674,1765436344710070278),(677,9335169526511678734456),(678,1769950938648330244),(679,572023680713343035),(681,14698373277),(682,1531270608053706772),(683,1841997538375368710),(685,1878060425221546020),(686,1697910392007295008),(687,1153061159563403390),(689,3547417),(690,1769972933713297474),(691,17114833080),(692,140754200207456),(693,3925393985485653871756437195514511943075569684),(694,113950704371184992807845908),(695,32039854976032446888329220),(696,262470491963644309505084358662),(697,222855202075917003446466691076),(698,29015916919841163728519174),(699,1878068122742308914),(700,1121518367436087494),(702,3088713),(704,3252503),(705,26296571754015242508697604),(707,2695449),(708,3514649),(709,37783433413511580186640476),(711,12550864919),(712,3088681),(713,519972560441794387891505622361117085007878),(715,4259943249667425820696730748161635561790316550),(717,14811038588914364519153670),(718,3252519),(719,7139943026198592355089000509980764),(722,2324550987356571828230),(723,3547433),(727,314473646569911886701293961296),(734,32039854976030797620887556),(735,12483231773),(736,13134644792564009181220),(737,277330608654923735874344075280),(739,4464440851152175808532),(740,6862909458232288379020),(741,1387164213318983699),(742,3219821),(748,14610330273066020192322),(749,3481959),(750,3514697),(751,1139541012483276844),(752,16174686366),(753,206718655995932),(754,1139532215987470420),(755,911158025127214137753154674725),(756,3481969),(757,38388007003783337366839358),(759,16174620768),(762,132503903281305),(764,4259615215970149929737662445656066197924478982),(765,25233973369),(766,1153060607055527964),(767,38387453524891685003911241),(768,307041169708493863709141647388),(769,3383639),(771,3449175),(772,11678261344),(773,120960573808661),(774,544994935452770340),(777,16979927136),(778,106390158108042179981795401),(779,4605276767212090037992371461345493535758008324),(782,1564816),(783,3514721),(784,1787965339372404740),(787,1720444884227702843),(788,3449189),(794,15385129552409084469321),(796,16980582616),(800,7969822190145160536085),(801,4464621029227231551529),(805,89464237222574612355031048),(808,1144053409747542142),(811,4685981958111746170921),(816,17181909208),(820,2292174757820739162940200003551238),(821,89464679944432381115793433),(823,10331032466363766743060),(824,10330613552982870097937),(829,13208440776058035019814),(832,126941897095542867908812885),(840,1085471976150343840),(841,8855234354091173183516),(844,7139648369266160522038188458573830),(846,138548666130456),(857,14362681496),(861,138555109081147),(863,140754199715936),(889,138552693702740),(903,11678261405),(918,116558433329173),(923,12483231802),(945,11678261401),(957,684579032150540312),(1000,16107118697),(1001,12987016787980898795549),(1003,9445854494003539124392),(1007,3416373),(1008,17114833049),(1010,4686036011203349512284),(1011,1153060609472503928),(1015,454910296507883545),(1016,3416405),(1018,3481957),(1019,1261090917985812505),(1021,1860053724232826930),(1022,1787965337157812228),(1025,3383655),(1026,2941285),(1030,3416445),(1031,3514709),(1032,756636626188566556),(1034,14093884496544566927422),(1035,572025880273846364),(1036,454914145603960837),(1037,34155881083312061513179161),(1039,3547445),(1041,17181941869),(1042,111225861386506744732852297),(1043,55615273684231053514563669),(1047,140754468692181),(1048,9335119975916029411356),(1049,3383679),(1050,2576168112700828914875934930878544),(1051,2576145827663652890332513010057222),(1055,9150670558376892497964),(1059,1121513418694000809),(1062,16711491709),(1063,1532058),(1064,13134590746619634556964),(1068,36573843403006862436835353),(1072,89464975092337560468619289),(1073,14429913241),(1074,12544222866020157857812),(1075,1531271707766587412),(1076,139104932921528),(1078,1121514518205628585),(1079,3416421),(1085,454910297111937029),(1089,13134644792563942072356),(1092,139104932790456),(1093,13134626772667739963428),(1096,16980582620),(1103,4464580457792821968916),(1105,1531277205459083293),(1107,12550865046),(1108,131952670539813),(1110,4464643547225368592420),(1113,1531270608053633049),(1114,10330505466592283009044),(1117,140754200223897),(1118,118210252177561),(1119,1463706163987136516),(1122,12544240887016878317597),(1124,279807698323486981245152862244),(1125,1603340847884836905),(1126,118211795796121),(1127,10330613570576129957913),(1130,1697916440126726180),(1131,4464643549974349258788),(1132,1157562007659970644),(1133,108203546837467422882717769),(1134,1693419988264460329),(1135,12986944723789992402969),(1136,227057674633275),(1137,139646432780325),(1142,12544240887016878350356),(1143,1531291499445788692),(1144,12544348973407935283220),(1146,131949516365865),(1148,1261054627055607816),(1152,16980344941),(1153,10920981453922506186760),(1155,1085478023464353961),(1157,4169459613248996638765),(1160,1693419988264558693),(1161,14093884498194169839678),(1162,1085478023464296606),(1163,139104932765849),(1167,62870636635070971071570060),(1168,4058770141607484768297),(1171,187),(1172,11274657829),(1173,105014635216936),(1175,995415928669397190),(1181,59152856852597611023977274347337334788),(1182,141303955292272),(1187,118761685827679),(1189,153933305774087),(1194,1693419988264460361),(1195,2089147),(1198,544986138151256089),(1199,1693423287000768553),(1201,17181909224),(1202,131953878605936),(1203,1556503),(1204,102264782954520),(1205,1603338648727134213),(1208,1769950940862922756),(1210,3837377677627759075353),(1213,12751986841),(1214,111225861386506195044180016),(1215,1531277205727518740),(1216,1261090910939324436),(1217,13134590746069945851940),(1218,14093884496544566927454),(1219,633901768509583003672350588969),(1220,14094141204472710217838),(1221,119860459012136),(1224,141304223744096),(1225,693330445517260283031622664200),(1226,14093884494345543311407),(1227,14093884494344469569567),(1229,1860053724232704050),(1233,2576168112700828883344689084383282),(1237,186922681532435),(1238,14093884496544365551703),(1239,1139541012483276900),(1240,131956026736752),(1241,1603340847951945795),(1242,119860996178004),(1243,138553096503420),(1244,1261112351416066056),(1246,15385052987366054371333),(1248,32644834507276464908025924),(1249,13134644792563942072361),(1250,13134563722822712401961),(1251,1603343596663906349),(1252,1878051627852922900),(1255,102263105216632),(1257,1603347995381227556),(1260,1139531116745236628),(1265,13208440776058035019846),(1267,12618104422856248696902),(1268,963874786211225752),(1271,12987016787982039982112),(1272,14093884494344469831742),(1276,140204444393625),(1277,7748752033999676537872496169025623),(1282,1121517267924459668),(1289,13577312604388730216457),(1290,119989614221898740826267654),(1291,552159645417589406302116479056),(1293,1783493626052313116),(1294,13134568226422339960873),(1295,13208400238713585934383),(1296,980554900165229981190756499462),(1297,4685981958111478079561),(1299,117660295037080),(1300,4685981958111746457645),(1301,1302681),(1303,64682217331340772526268489),(1304,13208400242012188368963),(1307,136354073247864),(1308,4686022500404802936894),(1310,13134568225872584286281),(1312,1532073),(1313,1612353544764841991),(1314,1697907642758103060),(1316,14093884496544902397999),(1317,1153058408234557624),(1318,8117540287063126081677),(1319,21103786607843360405955800021114101766),(1321,17181941965),(1323,131954817966121),(1324,16107503721),(1327,218256145448999),(1330,1135008271435792470),(1331,38387564223370526038818857),(1332,2039995),(1335,1261042532360593428),(1338,12483272824),(1339,990909029432852621),(1342,1080925487112749084),(1343,64079931349030277797879849),(1344,15237542088469494849586),(1345,108203325499062034667200550),(1347,14647169694374115295238),(1350,9187446939737579135071),(1356,206716307120229),(1357,10920940921525390065672),(1367,140750039154848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2290109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d401e886302f9 0x6fc36686e704be 0x20cc0ee80910fc2 0x6ac37185e30cb6) (w 0x6b437280950dc2 0x1a2c0ae803c82fb 0x199c2b1865b0d9e 0x1b842f186630bd2)) (q (w 0x6ac37186dd012a 0x5f435381150d92 0x141f886d6822b 0x4f408a86e682fb) (w 0x1b5c0d686e502fa 0x197443783c9000a 0x1b7404a86e10bc6 0x112002c1ab0dc6))) (q (q (w 0x116c07740958406 0x4dc00240ef828a 0x4de047897e822b 0x4f610189270e75) (w 0x1f3a0bec5390abd 0x18720bec17d080e 0xe642e48525007e 0x24c1a580c5014e)) (q (w 0x12053c13103be 0x282062c13d02fa 0x4c4049812f0c3a 0x5f61d089e8825f) (w 0x5240e681910079 0x70c32887c90f76 0x64636382330e76 0x6ae121823f03a1)))) (q (q (q (w 0xe94014812f0321 0x238c29d412f85fa 0x74c119873b0386 0x64632887c9086e) (w 0x644077c0ef0f75 0x1974437812f0f2e 0x10dc2698667103e 0x1f340e986510f92)) (q (w 0x31426d87cf000a 0x1722097c6c7027a 0x28430e8229007e 0x1eec0a481cd00f6) (w 0x4c4119873b0386 0x199c40f812f01de 0x19443e4843709a6 0x3143e684db0f9e))) (q (q (w 0x31609e800503a6 0x12077c36b0789 0x8cc002412f86a2 0x64613a86be827b) (w 0xf406280790e09 0xa400240c581fe 0xe3419a4029841a 0x48c50980b681ff)) (q (w 0x48c50988f8835b 0x24e0498004835f 0x1ed20e8c2a50af1 0xbc223420780ce) (w 0x844107813c8443 0x1e32113c2050e6e 0x19c3c8803d138e 0x3a408280608467))))) (q (q (q (q (w 0x8fe01787028477 0x9d63d1886d0ec1 0xd2c4448407047d 0x6c4127428183d6) (w 0x236c319886f0466 0x1d4c511813b0f1a 0x7ac01e83c30f12 0x1e5446c86f51176)) (q (w 0x31403383070502 0x19c0b84233880e 0x101c46c8795037e 0x29c101800482e3) (w 0x31432b8a690e6e 0x132c1198171099e 0x29e01e8171080e 0x101c05389170f71))) (q (q (w 0x288c3d140a782e2 0x18e43dc41718ec2 0x187c04c859e8467 0x23c4342816b00f6) (w 0xee40f680070c0e 0x1d743aa868105e2 0x28bc0f6c4c906f6 0x13a140c06703d6)) (q (w 0x12243018619076a 0x9c42ff89e704fe 0x1e7c21382f10772 0x7b414083070d3e) (w 0xdec03384eb015e 0x16ba027c4c903d6 0xdec27582d7128e 0x81c3ac84830992)))) (q (q (q (w 0x8cc0628279009e 0x4f439b404f814e 0x13e027803c83db 0x7ac161822109cd) (w 0x1902027c04f00ce 0x14478816b0262 0x1a0410880070c0e 0x74c06282f10772)) (q (w 0x7ac43142218f72 0x7ac44482210f36 0xe0a103c0a7040e 0x13e02782070586) (w 0x1d643cd83d50079 0xcfc19c835300ce 0x7c4002404f809e 0x299417889a283e3))) (q (q (w 0x74c27a81c3007a 0x314053835503d6 0x166a103c4cf013e 0xef4110c0e905b6) (w 0x261440a81f50936 0x120c4e389c31486 0x18a42f4803d082a 0x19cc33a88031066)) (q (w 0x13ac22b81b50cda 0x3140e98355040e 0x1742103c04f014e 0x27413987fb12e2) (w 0x1054264880313c6 0x27432284a2813b 0x21444d983fd029e 0x120c20a8a3d138e)))))) (q (q (q (q (q (w 0x9cc16d80ce813b 0x278c074882503ea 0x189431488030c92 0x272067c4150992) (w 0x14544d680cf1196 0x120c2648513077a 0x1a5a04ec5391046 0x120c4d6809d1176)) (q (w 0x14e40df409d8a72 0x27433f886f138e 0x4040b58272813b 0x159433485930ba2) (w 0x20cc4f18a310782 0x67c16986031006 0x232431280170332 0x271c168890b1452))) (q (q (w 0x120c20a84c9029a 0x164c07e83e2819f 0x19a416d82d3077a 0x290c5188a1f03ea) (w 0x200c419861f0c92 0x107c312862d0c52 0x120c20a84c910a2 0x122c14285f681fb)) (q (w 0x53c4e082610b7a 0x120c5188a4301fa 0x1bda080c4c9082a 0x12ec45d8101025a) (w 0x22441b680fd0292 0x13c427985391046 0x81c04e84f50e6e 0x13c06284cf014e)))) (q (q (q (w 0x12c24585bc8203 0xb6c2b285ab0346 0xff40fa849b04c2 0x1fc443786451366) (w 0x53c08086331006 0x22441b680fd0292 0x13cc29c8823019e 0x81c053809d09e2)) (q (w 0x314241804f082a 0x33e0f583e68097 0x12e103804b0321 0xf207ec1b71315) (w 0x9744c3404b8096 0x19841a9875d14ae 0x14e445d879f05e2 0x582080c067060e))) (q (q (w 0x19c08087c7041e 0x1f1c033846c825b 0x13c02580670202 0x83c381404b814e) (w 0x83c3e5404f805e 0x40641183fe814f 0xc1a0b5c1d311b9 0x666380819180ce)) (q (w 0x1baa0cfc0dd0619 0xd042f241a38406 0x1344046856c840f 0x984131856e8467) (w 0x105c21286fa84e3 0xe4c002427f807a 0xa1616287608503 0x120cfc19f0009))))) (q (q (q (q (w 0x14f405c4289872a 0x84410286928533 0x142a98a748543 0x59c02442a58422) (w 0x3dc0024049815e 0x3e1b7800e81ef 0x8040b3ca410e61 0x1c3c01b84088563)) (q (w 0x6c40ed83a9073e 0xdc2268240806f 0x26c06280050562 0x17a40ed8a410ace) (w 0x1d640e984d70cc6 0x9061c380c4806f 0x58a158ca430079 0x266a0b1c013002e))) (q (q (w 0xad60e984ef0386 0xade21482d91531 0x2a6211ac2350189 0x255c06242bf91aa) (w 0x30e06180c4858f 0x7342018a150a85 0x97c28442d192fe 0x1d24033874685ab)) (q (w 0x1b0c03386c085b3 0x644f1803c85bb 0x5be0b78004861b 0x1a7a18fc3910189) (w 0x12a191c6a100ce 0x19c2a5404b93f2 0x16e02d88a8866b 0x1f9a19cc067107d)))) (q (q (q (w 0xb34183433b80ce 0xcfe26288ac859b 0xb21a3c1750d25 0xbcc0a0400d801a) (w 0x506215818c805b 0x2a0a0c6c435038d 0x13341eb41c7898a 0x2ee26380ba8697)) (q (w 0xb22171c4c305c5 0x132418c42c98992 0x31e26480c68633 0xa4a119c1d30465) (w 0xc8418e42939486 0x9ae1da826a863b 0xca2028c0510ae9 0x14bc06243218662))) (q (q (w 0xcc629380c48653 0x3121a6c52b0189 0x123406243518a62 0x8ae11580c486e7) (w 0x3121c3c3d10189 0x8b4062438d879e 0x8be11780c4845b 0x31211cc2390189)) (q (w 0xb040624237846e 0xe461cb80c48583 0x3121c9c51f0189 0x147406243958a42) (w 0xe5e28883ca818b 0x121cfc5110799 0x34c00240e781ce 0x3ae075800481a7))))))) (q (q (q (q (q (q (w 0x1206ac0d50009 0xe8c00243a5874e 0x10e02180048747 0x12020c0410009) (w 0x4d400241318262 0xfe01f8004826b 0x12094c1290009 0x3d400240f381e6)) (q (w 0x16078800481eb 0xf206cc0dd01b1 0xe4a06ec47d0696 0x6541ca40f186e6) (w 0x44c1cb40c5818a 0x95c22541138656 0xccc502830f00f6 0xc3e06981fa832b))) (q (q (w 0x360e5800d016d 0xc46049812f0621 0x732195c2350725 0x4ce3ef87f10266) (w 0x93a1cbc03f01e9 0x213a1d3c1e70262 0x14f408043a981aa 0xeb62ae84d48203)) (q (w 0xe521c9c22b0725 0x13ac2c543c18456 0x8bc11680528787 0xf1625b87b8845b) (w 0xf021e4c84f0e6d 0x8340cf43cb86ce 0x9b613680f6833f 0xeee04989d90775)))) (q (q (q (w 0x3da136c26d0621 0x4bc1978115149a 0x133c483839e879b 0xf3e0a681b10ec2) (w 0x1ce202cc03f00b1 0x1b1410183810b1e 0x135a1e8c02f03b6 0x12c3ca43d583a6)) (q (w 0x7041a8824c87af 0x25542c8864a8383 0x15f401043e78056 0xfda010c02b031a) (w 0xd1402b418d823e 0xa2414f40578276 0xa7a1f5c50914a6 0x8e418743f7874a))) (q (q (w 0xcc619885068473 0x18220ddc1bb0459 0x6a612382490352 0xfca203c13500a5) (w 0x7dc09481350732 0x102e118860887e7 0xe8e1d1804301ed 0x756069811503a9)) (q (w 0x6a60fb84e90351 0xf2220ec0330a15 0x14241f583690406 0xf2628381b7053e) (w 0xb9c10683f71121 0x1edc03385070792 0xda4427809a85cf 0x6dc14f850907d6))))) (q (q (q (q (w 0x4c4170429f8a0e 0x804398820d0d7a 0x22fc1334369853e 0x26bc0ce866b0286) (w 0x1fc409985550752 0x197425f81c50b4e 0x234268853b0cce 0x834100873106d2)) (q (w 0x9fc14f80291252 0x74c3a1869b05ce 0xe4a099c6fb0a0e 0x1cc20a1c49d08fa) (w 0x29040ed83f30402 0x80c0b342678266 0x17e2099c13304ce 0x85c30e80550372))) (q (q (w 0x1a6c00780a102cf 0x199430f81310e86 0x20cc0bf81d3132e 0xbc37d895f0cb6) (w 0x85c05041b98d7a 0x23d40dc81bd0176 0x24409886fb0e62 0xd3427d86bd005e)) (q (w 0x1edc29e87b504be 0x122a05dc1330a72 0x23e43fe811714fe 0x19c40a3830b0a7e) (w 0x6e604682fd015e 0x1ed412f8439006d 0x4cc29c87b70a7a 0x6f610b8626806f)))) (q (q (q (w 0x914133c1170cdd 0x1bec0d881db037a 0x1a6c04681cd0372 0x158c40f84fb0e86) (w 0x70c32e87f10cce 0x1cc40bf81d3132e 0x20cc29e87b5124e 0xd3405d85fb0cb6)) (q (w 0x4cc29c87b704be 0xec03180ec8373 0x19943a1869b01ee 0x1cc40bf81d3132e) (w 0x196c41987b5124e 0x62412f834d0bf6 0x1edc29e81b90f1a 0x1f403d81330a72))) (q (q (w 0x4cc0d580bb0116 0x14415588248077 0x8445a858304d2 0x19c42ab85cf0b8e) (w 0x127c0ac84108043 0x7bc24180c704e6 0x155c2ea8021007a 0xec0e68671028e)) (q (w 0x200c3a1869b11ea 0x17743338563103e 0x70c33185e90cca 0x1cc40bf81d3132e) (w 0x20cc29e87b5124e 0xd3405d85fb0cb6 0x4cc29c87b704be 0xa3c0b640218372)))))) (q (q (q (q (q (w 0x1ec00d83170626 0x73c04c80b1016a 0xdc0de8245022e 0x8437d81b103b6) (w 0x1cc40dc878d0312 0x199c4198563124e 0x2ec05785fb0cb6 0x1edc29e87b5069a)) (q (w 0x1cc200dc1330a72 0xde1008021924e 0x80c010401b8036 0xc3c1cc401b8036) (w 0xd0c049826c8043 0x814398403b825e 0xa341b583c680a3 0xc4401d80cb01e6))) (q (q (w 0x77409783430126 0x18e0d8812a8077 0x266124822f0731 0x6c3dc813d00a1) (w 0xb0411a824880a3 0xdc02840b1822a 0x1460ea884e806f 0x4c40ee85f50499)) (q (w 0xda05ac3510456 0x6e00d87b90422 0xf0201bc22b02a9 0x102c03140bb8722) (w 0xe0a065c1db043e 0xd4405c412b8652 0x3c611b80f08173 0x30e061823900a5)))) (q (q (q (w 0x115c2188149057d 0x1b120a3c01b0267 0x29dc07b415586b6 0x207c22684dc82b3) (w 0x10c40b586670ada 0x26441f7416b8292 0x72427e857682db 0x7741f941ab83a6)) (q (w 0x1c043f7875e8373 0x2ec1cc41c983e2 0xb0408a822b0496 0x7560f887ca8177) (w 0x2ec0ef80b103ad 0x15a2058c0bb014e 0x84405840bb8582 0xeac051876083df))) (q (q (w 0x1e541aa815504f6 0x2c416081ef0e06 0x28c10887ca8147 0x1f2a051c0bb0162) (w 0x922051c0a303de 0x92a058c1dd0456 0x7be10880bb822a 0xe62117c3730725)) (q (w 0xe640f742379456 0xf04160822b0722 0x26a0f7c20f0582 0xe441cc80bb04ee) (w 0xb041e082c10456 0x131c218847a8473 0x113412b82ba849b 0x26dc3b0820d0082))))) (q (q (q (q (w 0x37402983c5115a 0xb0419580f1007a 0x131c18f8391028a 0x1e8c12687c7033e) (w 0x8e405187030482 0x1ce2020c1ef0036 0x8e40f780410402 0xe5a020c2c10782)) (q (w 0xdc02040a386d6 0x3bc07a404182da 0x29641ff40dd8066 0x35451b40ef8036) (w 0x7be01589b882db 0x23c1be8a4507a9 0x142414485de8473 0xb1c39b42418a0e))) (q (q (w 0x260c1bc82d0849b 0x207c0a4895d011a 0x197443787f10cce 0x5aa134c43109b2) (w 0x20c4284416b811a 0x74c46b426d8a0e 0x9fe102877a84ef 0xa36131814f1115)) (q (w 0x105c306844d0465 0x936100824c8467 0xe9a093c45b024d 0x79c1a682490376) (w 0x24c25841bb8262 0xa7e51585e0851f 0xe3c15dc34d0491 0x4c405a822b03ba)))) (q (q (q (w 0x4ac15d80a6816b 0x49c098822b03ba 0x14a053c01b016a 0x8ac3b181c11456) (w 0x1f1205ac22f03ba 0x834053412b8172 0x7060178198814f 0xaee22381eb10d1)) (q (w 0x6ee0dd82bf8e02 0x5063af81410f95 0x124c05381bb009d 0x29c01782be809f) (w 0xf5a0ddc1c10926 0x6ec3b087cb118a 0x18b4407804f0426 0x10400d81c1138e))) (q (q (w 0x19c15d404f814e 0xd3405a87c48377 0x18a432481428383 0x116c4e3819d05ae) (w 0xd340dd81c10ebe 0x106c0ab80a70082 0xe3a0a1c01b009e 0x1382095c12b00ce)) (q (w 0x19240a0832903d6 0x271c0ce84470c52 0x55c0a1812b0926 0x29c020801b009e) (w 0x2d61a680b4809f 0x4c4058412b860e 0x23343cf40b1869a 0x11f43ae87910696)))))))) (q (q (q (q (q (q (q (w 0x2c411c8393016a 0x105c05382790082 0x4ac00d8145069a 0x13c00d8127009e) (w 0x83c05c87c6814f 0x6c02780a7024e 0x14241448334809f 0x42c20340a78a0e)) (q (w 0x8d4078824b072a 0x8cc01440b186a2 0x9341a6814d009a 0x4e2027c01b009e) (w 0x2d61be80890102 0x2c42f080d3109d 0x80439c820d0f8e 0x9340278127041e))) (q (q (w 0x4d4116404f8036 0x1f1a05cc247049e 0x13c01e40f18c86 0x79c0f58700809f) (w 0x1b040b587908217 0x4ae0948406824f 0x4e63e580670f8d 0x506194834d0f95)) (q (w 0x13c0f884b90a11 0x50e027814103aa 0x5161a6804f037d 0x9b20cec2891369) (w 0x6ee01e834d00f2 0x6c1a6816b0099 0x5140dd834d0bfa 0x6c40ed80b88377)))) (q (q (q (w 0x188450d41c18e06 0x79e13181d58386 0x10c40a489750a76 0x1a8c0dc86c50382) (w 0x7063ca81d30e96 0x13c098822b0141 0x76c13380628143 0x23413487030456)) (q (w 0x199c2b180a10d8a 0xd443e887c709a2 0x1d2c3ca81d30382 0x6c0a181bb0d46) (w 0x3120a1c04f0082 0xcc407e850906ce 0xd3403c870100ce 0x259c1c04079807a))) (q (q (w 0x8ac02689c90b0a 0x524396804106fa 0xf2c4da40c58036 0x1e4c19881b70a12) (w 0xd340a18079018a 0x36203cc145009e 0x1bdc0fc838d070e 0x8ac20b88590346)) (q (w 0xf41a683c10072 0x316020801b009a 0xe606280390de9 0x1341e083b30319) (w 0x10c4020834d06fa 0x6c0a181450072 0x233c49d40c580f2 0x21bc2e584dd010a))))) (q (q (q (q (w 0x199c32e881f0ac6 0x1cb41ea8149023e 0x10c406286b70d2a 0x6c0a280790072) (w 0x16fa01cc1430082 0x1e60a087cb019e 0x10c4042c1490471 0x1e603c823f018b)) (q (w 0x5043e5827b12c5 0xf4206cc7950d8a 0x86c26b41458ac6 0x6c38181450cce) (w 0x364062804103a6 0x50c01c879500f2 0xe602780410036 0x1e6027834d07f5))) (q (q (w 0x6c40f4822b048d 0x3163e581410e06 0x55c03387d712c5 0x13c0a087cb018a) (w 0x1082062c03900f2 0x3663a586a30246 0xe403c80370e05 0x2cc0118264806f)) (q (w 0x50404582648283 0x172c2b186a312ce 0x22b41558667103e 0x524362860d03a6) (w 0x92c08b81ee8283 0xbf40a08861032e 0x8ac33385a70ac6 0x5ba0a0c6c50292)))) (q (q (q (w 0x46c2a241438386 0xb5c0a881a102ca 0x15342de81a710c2 0xd443e3898304ca) (w 0x183445682ab0282 0x10c43a586a305fa 0x197443785a70292 0x7f42e586650c3e)) (q (w 0x2374333881f0286 0xdc01e86c503a6 0x1e402780410142 0xde062801b0072) (w 0x6c01b82c70129 0x2e40988098806f 0x1aa40f486c28073 0x6c435440798216))) (q (q (w 0x82204cc0390172 0xc1c19e875f006a 0xca41a887010d86 0xdc02080790132) (w 0x6a01ac04f0036 0x4841a340798436 0x2860988363040a 0x6c435680b1060d)) (q (w 0x28435482050242 0x13c020803500f2 0x247a01ac01b006e 0xe8c177822d007e) (w 0x4c4049828f048a 0x76c35440798362 0x8d41ce40a183ba 0x2042058c6f50e56)))))) (q (q (q (q (q (w 0x81409880b100f2 0x1e4163896880f3 0xd4050809906a2 0xd601b804f0082) (w 0x6a020c1910221 0x84401a407987ea 0x8140f64035806e 0xdc1088037009e)) (q (w 0x774108827e8133 0x1cd2050c037009e 0xe41a8813106ca 0x81432e886f0b82) (w 0x52421881d309a6 0xd440ba80b88073 0xe416386ac8163 0xe6201cc211040a))) (q (q (w 0xe205cc24512f6 0x6c01a80990142 0x44201ac037009e 0x30c39a403983be) (w 0x29f2050c16102ea 0x284115824b06a2 0x31616387348143 0x4d41218053045e)) (q (w 0x28610280a10252 0x42e22b842904ed 0x13c10281db1021 0x39c0fd4121806e) (w 0x284099812081cf 0xdc04c801b009e 0x73c3fb84088143 0x45c094813500a6)))) (q (q (q (w 0x199c2b186eb00c6 0x48610281d309aa 0x213c061813502f9 0x30e057822b0242) (w 0x81408580b10189 0x26405080c30292 0xd400d8037009e 0x29a01ac0370422)) (q (w 0xbdc3c940378a7a 0x4e401b87c4809f 0x93c096861c806f 0x77c00d81310492) (w 0x292c51381d68133 0x77c04c82dd059a 0xdc17e8067127a 0x1e4c29e833a806f))) (q (q (w 0x1b417b40998f8a 0x4e401b8099127a 0xb0c2b44037841e 0xde106803680db) (w 0x774381853d0711 0x2861838131005e 0x29e29e82330099 0x1b14058c08d05a1)) (q (w 0x21bc5218255014e 0x1974401881f0fe2 0x119c22a865b0cce 0x53417e860d09a2) (w 0x4ac34840c3882e 0x101439c821f0462 0x30c014870303b6 0x28418380350986))))) (q (q (q (q (w 0x1c0a050c0370036 0x284062c2c50bde 0x912050c03d060e 0xa6439c821f053e) (w 0x80417c81dd0262 0x10c40a681008217 0x54c27c82648203 0x196c4018a430b4e)) (q (w 0x21bc46584670862 0x199c40f85cb0cba 0x30c08086c502ee 0x21bc46586670b4e) (w 0xcfc26188dd0cba 0x30e00d814d006a 0x3c436080b10051 0x119c128810b0186))) (q (q (w 0x534465833f1486 0x199c40f865b1006 0x197443789c50fe2 0x10c401a84c311ba) (w 0x142014c03d0036 0x14ec0e18739043e 0x1461a282c502aa 0xf9c39c8197155d)) (q (w 0x1e5414d87610402 0xb140cf834500a2 0x55408a8431029a 0x97c1f8812680a3) (w 0xa408580510f8e 0xdc261801b0142 0xa6106820f006a 0x1aa201bc077113d)))) (q (q (q (w 0x187c2b540519482 0x197433285630fe2 0x47c1be85fb0cce 0x4bc14d40a18112) (w 0x2612058c345022a 0x15942ab84f1077a 0x372061c5d10baa 0x93c30e806f00ca)) (q (w 0x97c0ee82e10492 0xadc01440658276 0x14ea014c01b0966 0x103c3af406f85d2) (w 0x27406789ce81bb 0x1c0c37a8539007a 0x6c020802f0e02 0x2882020c0350052))) (q (q (w 0x126c1ee848b150e 0x120c40a89851106 0x18a42f4861f03ea 0xfd401e8833000e) (w 0x19b433986750cee 0x1bd422b837b036a 0xbc0cc86ed0d1a 0xd400d804109d6)) (q (w 0x1060b98570800f 0x1fc4437830907f9 0x276343867f103e 0x33e05b85870515) (w 0xa4078c53903e1 0x40452085be8203 0x42e1d2819c8203 0x7a44d6886d0f45))))))) (q (q (q (q (q (q (w 0x11fa090c03509ea 0x98417f84151032 0x1a0c04e85770bb6 0x13d40e181210cfe) (w 0x120c00d841503a6 0x1d8401a874b0d46 0x18c08484068243 0x1cdc10f8231114e)) (q (w 0x42601481e90242 0x9e0138123019d 0x2744cb89950081 0x74c01a801b0386) (w 0x18c09a83ae8083 0x10439b821f0462 0x5c422c844f004e 0x9f412e82d7008e))) (q (q (w 0x6c20a81e90212 0xd43a586a30906 0x9e01486c5011a 0x47c0bd881b04e9) (w 0x4043ca86c5004e 0x6440f480070036 0x9e01e8111006a 0x1bdc37780391495)) (q (w 0x9b408f817b1036 0x1c0c37a86a90a72 0x6c01381990e02 0xb2a013c007006a) (w 0x161430d867f0326 0xdec27582df1392 0x191c0e5855a8083 0x442023c4570932)))) (q (q (q (w 0x25f204ec027109a 0x16f40d981e3030e 0xbcc17a8193035a 0x17a40a783f904c2) (w 0x57c00488330ac6 0x19b433c8675044a 0x115c0da808d03a6 0x1bb434686f50d52)) (q (w 0x9c275809d0332 0x1e01a801b000e 0xa72004c6350035 0xa401a84f109ea) (w 0x7541e781cc813b 0x95414683f30a7a 0x21bc0ed803d1296 0x197440f85630fe2))) (q (q (w 0x2342fd80a10cce 0xc1c00d802f00e6 0x1ce0148035000e 0x121c19283b305c5) (w 0x2743d1827901c2 0x219c01e834f11da 0x1a8c3628009011a 0x9540ed83f30a7a)) (q (w 0xb44d5802f06ae 0x255432e87f1118a 0x1cc13e842f04ba 0x130c00d84cf0052) (w 0x260038307006a 0x14f435480a104d9 0x14f40df8035060e 0x1c01480090e06))))) (q (q (q (q (w 0x44c1924009860e 0xf943ca402d925e 0x2618380290012 0x4a409a82e50d59) (w 0x2c0ed8211040a 0xc1c0148175050e 0x1ce0038009005e 0x28618380490011)) (q (w 0x1cc050800b0d51 0xc1c003802902ea 0x314183400b8012 0x2862f7830680e7) (w 0x844102892b0175 0xa40ba80730142 0x1aca039c307068a 0x1a410440a1865e))) (q (q (w 0x18c30e80a3078e 0x844014811503b6 0x115c21487e506da 0x28403980350036) (w 0x17ac11d898480d3 0x115c27580290906 0x196c41988030852 0x130c48886630bd2)) (q (w 0x1a2050c01b006a 0x442034c0290196 0x1a603480a380da 0x18c39c82170a9d) (w 0x45401a80290c26 0x32a039c0730136 0x16407b40c58052 0x1ce0628072819f)))) (q (q (q (w 0x1ca070c34102b1 0x1a601780a300d2 0x142a039c3f10f95 0x97c1a0882f01fa) (w 0x81410888108147 0x1a401480a30e06 0x160c07d801480d3 0x171c45a896b0336)) (q (w 0x560a4843110c2 0x47400a83f10ec1 0x172c2d38563010e 0x21bc4e98667103e) (w 0x52401a895f0cba 0x2ca00ac01b00d2 0x66c0d080b7027e 0x33c430802b00f6))) (q (q (w 0x4bc16a87610d46 0x25ac39240a3822a 0x252c0e681d50386 0x762059c0290036) (w 0xf3401f810d0c3a 0x2cc03d80f701e6 0x5409781150146 0x207c0aa84310052)) (q (w 0x274c33385a70ac6 0xd44af865d10de 0x5600d80690292 0x145428981050b49) (w 0x7c27c819b092e 0xfb4201845904ca 0xfc40e686a3097a 0x130c17e80870406)))))) (q (q (q (q (q (w 0x196c41981490862 0x172c32e886f0b4e 0xd44af8667103e 0x7e13e801b00d2) (w 0x1ce40e184b50399 0x7c1f8812f027a 0x207c4378015047a 0xd44af86670cba)) (q (w 0x1a40a484310052 0x17200ac1550036 0x22d44b581850c42 0x158c0148861034e) (w 0x100c12886670b4e 0x10c432e886f0292 0xa143ae401f8036 0x207c00f81cc80bb))) (q (q (w 0x199c2d381a7002e 0x2ea00fc01b0292 0xfc3e3861d068a 0x4bc08a80f701c2) (w 0x65c00f807b010e 0x199c2d3805d10c2 0x524218802907aa 0x540aa801b00d2)) (q (w 0x87c15c80bc80bb 0x1f1c00d8095010f 0x2c400a802907e2 0x5402e83f10f8e) (w 0x1760a38068802b 0xe8c07980d51361 0xd143ae801f00f6 0x4bc034821f0176)))) (q (q (q (w 0x1872051c1150052 0x1ec05d80f7007e 0x1c9439a801f068a 0xd1c08a80690146) (w 0x2ea00fc12f0052 0x1b043568345043e 0xa402e8347003e 0x10c428d8211040a)) (q (w 0x6c0348035002a 0x7c058846c803f 0x5600a805d0422 0x120c30685e70cf5) (w 0xf400d8431006a 0x196c33188030bd2 0x1ca00fc4570a36 0x165a02ec01500da))) (q (q (w 0x248441986490032 0x6624186250c52 0x5602e8015044d 0x25202ec2c30735) (w 0x1b60148069824a 0xa400d80690029 0x1ce11181e480d3 0x1a409d813d0075)) (q (w 0x2a6a00ac029002a 0x16f2009c013002e 0x5e537807f03c6 0x113c4ae83770b79) (w 0x13740a485cb08b2 0xee2148089137a 0x6a034c25f03ed 0x97c0df406d80da))))) (q (q (q (q (w 0x1c0c065809a80ff 0x249c0d140958052 0xea04ac0950c26 0x199c2b1894b103e) (w 0x134432e87f106c2 0xd426180950862 0x1b40aa80890036 0x30404387c68077)) (q (w 0xec26e809b089a 0x207c044802906da 0x6c21884d10cce 0x55401a84c3012a) (w 0x5244e4403b80da 0x10c4268865d0076 0x6c0aa8089012a 0x84403680350986))) (q (q (w 0xec30986f48077 0x32c395406d802a 0x1e5401486f50416 0x1b601d801500da) (w 0xffc22682070181 0x197443781490862 0x1e54162879112be 0xec00a80350422)) (q (w 0x1ce201dc01b00da 0x184c03180cb037a 0x20cc01d81150052 0x6c214851b0cb6) (w 0x97c136406d806a 0x1b601d806d0e06 0xb141a283d30e05 0xec08a806d060e)))) (q (q (q (w 0xec08a835e80db 0x10c4c5408780da 0x1bac06980d701ea 0x21c1b182050732) (w 0x10a422b87e506da 0xec08a80290036 0xc1a043c03500da 0x4540148087077e)) (q (w 0x22ca036c06d0076 0xa418484bf03ce 0x19743f88667103e 0xd400d84290a36) (w 0x25612f81b8810f 0x23429d894b03a9 0xd42618029137a 0x28e00d81490862))) (q (q (w 0x2c60e683010aed 0x130c39c84f50386 0x21bc0a48431103e 0x6c4af865d0cce) (w 0xa404a803500da 0x5244e980a302aa 0x1974333856310de 0xec036801b12be)) (q (w 0x28c0aa8365006a 0x158c437814913a6 0xa44af86670cba 0x45400d806d006a) (w 0x1d2c05140958076 0x197433385630076 0x55401a84c309ae 0x2ce00d806d0862))))))))) (q (q (q (q (q (q (q (q (w 0x554059825f02d5 0x6e2059c01b00da 0xec01487c7068a 0x1fa04ac0b3012a) (w 0x1fe04a80b30052 0x1b42188035003e 0xefc4b2401f8036 0x1fc01d81150052)) (q (w 0xd140564095803e 0x2b601d81150052 0x2b402d81030d81 0x19743f88667103e) (w 0x10c401a807f0a36 0x25400f801b00da 0x2fc1d98056815b 0xbb401f80711226))) (q (q (w 0x41c0f28073042e 0x45401484c3068a 0xd8a02bc0350076 0x25405680570542) (w 0x146c32d8833003e 0x10c401a802900fe 0xec08a801b00da 0x1bd430986f2803f)) (q (w 0x1bd40628015003e 0x3e202bc01f002a 0x1e52019c1150066 0x1cac019806d840a) (w 0x15c01d8015003e 0xce01d8029027a 0x1b4019803b00c9 0x1caa01dc015003e)))) (q (q (q (w 0xa4019803b024a 0x6a200fc015003e 0x26a019c2c303be 0xcdc07f403b924e) (w 0x62c465831c80af 0x203c3fa887b1502 0x16dc2da82f10c06 0x15c0e687a10b62)) (q (w 0x72422683b10386 0x1fbc12f841d0e6e 0x1f2c49381570292 0x45400d87490222) (w 0xa400f808d03a6 0x19616181f080af 0xa401d815500ae 0x3cc021816c80af))) (q (q (w 0x81402b404381ee 0x10a036c01f0e6e 0x454014836d012e 0x5400f806d0076) (w 0x13ac072801a80e3 0x7943e24073806a 0x1c400e807300ba 0xa4088806d043e)) (q (w 0x15c00f803b022a 0x15e014803b00ca 0x1cdc0ee80690d75 0x7c01480570276) (w 0xd540148057024a 0xa4019405780ae 0x5402b801f0f26 0x1241cf81b8802b))))) (q (q (q (q (w 0xd427d80290422 0xfc0c0401f802a 0x130c0bc40338c3a 0x5400d80070016) (w 0x1e01a84eb05fa 0x6c231826102bd 0x2e00a803509d6 0xdec02d895d0d81)) (q (w 0x130c275801b02f2 0xf0a024c015006a 0xa40248175021e 0x130c003801b0862) (w 0x89c00a803506f6 0xd9453a401f803e 0x4c400f8029099e 0x115c06681b48093))) (q (q (w 0x13ac108804905ba 0x5242678015006a 0x12600d8007003e 0x45c0ef821f0741) (w 0xedc3cf85c307d2 0x19fc0208a490772 0xc8c00584530c36 0x89439b89c905b2)) (q (w 0x85404687ef05be 0x74c0a48049040a 0x1c00f84cf00ce 0xa400d84eb06f6) (w 0x1e82003c035002a 0x1a640b383b9117a 0x77435087490506 0xa643e289950c36)))) (q (q (q (w 0x74c00a867f132e 0xa401a80910e6e 0x2e00387cb0d86 0x2c3ef886f0161) (w 0x70c27a81d3003a 0x10b401480910e6e 0xd43e582990f8a 0x1c013801b0d86)) (q (w 0x8da005c01505fa 0x1542fc401f8052 0x7c12282170c3a 0xd433f8995132e) (w 0x1060ee81d3002a 0x1f7c43783030399 0x2c1b783790082 0x1cdc3e281c3085a))) (q (q (w 0x1d2400d80910532 0xa400e87cb0d42 0x4c400a8007004e 0x2e2005c6c305fa) (w 0x2442df404182ce 0x2e014800b0d86 0x1fd44bf89830149 0x7342db85b5101e)) (q (w 0x1cdc0e18219132a 0x161433f8671027a 0x14cc4ba89c904c2 0xd401481d30292) (w 0x6c216800b015e 0x5417e8007004e 0x60c54080a48093 0x1d4094813500a6)))))) (q (q (q (q (q (w 0x98417f836d06de 0x203c21689750092 0x74c2d888330432 0x7342db85890ce2) (w 0x7409e87370386 0xd405785330036 0xbf400380270052 0xe12024c00b002a)) (q (w 0x1f2c02487c50972 0xf2024c029000e 0x186c46f83e30632 0x1a840a489c90c66) (w 0x47c044837d006a 0x12417e8007004e 0x2e00a801b0016 0xa400583e50f89))) (q (q (w 0x15c2005c0070f96 0x265c338897f1306 0x209c0544049932a 0x14e0038015006a) (w 0x14c06480310a05 0x1b1409881df06a6 0xa40f88539000e 0x37c31240318016)) (q (w 0x52401880dd0832 0x77c00a801b004e 0x4c41b2873709ea 0x7c429c80070d8a) (w 0xd401482fd0016 0x27c0054031807a 0x203c3fa804880a7 0x16dc2da88330b12)))) (q (q (q (w 0x14c0e181cd0b62 0xc4046897504c2 0x7c429c86a30e96 0xa4005814903a6) (w 0x9c00d842d006a 0x9e00a82fd000e 0x2c0138a690b7d 0x24f41968240804f)) (q (w 0x2c03380270f8e 0xa72005c0070052 0x1c014840304c2 0x21bc4e9800f1306) (w 0x6c21484d10cba 0x5400580350986 0x71404181cc804f 0x260c13884028063))) (q (q (w 0x197443780830396 0xd400784c309a2 0x54005801b0852 0x274c0b180270a6e) (w 0x199c2d3881f0292 0x10a4268865d10de 0xd400584c30036 0x26544cb8040804f)) (q (w 0xd9437686eb001e 0x20cc0ee8131005e 0x1344332861f0cb6 0x130c00d80150852) (w 0xd401384130016 0x4362402f8052 0x60058007005e 0x2c00d80850029))))) (q (q (q (q (w 0x11402f8050805f 0xbc2098119132a 0x228c47688ef076a 0x196c4198137011e) (w 0x1fc4260808110de 0x41be82bd0cba 0x10a426886650c3e 0x2c261801b002a)) (q (w 0xbc0134001806a 0x9e005801b0852 0x18424d8a1f0079 0x17a432d8803106e) (w 0x1344013800f0cc6 0x2c01a84c30852 0x10600d80150052 0x196c419811b002d))) (q (q (w 0x3c00086670ac6 0x134432e87f111da 0x2c26180150852 0x53c020801b006a) (w 0x21c47681af00de 0x199c2b18007011a 0x198c2f4865d0fe2 0xd400084c309a2)) (q (w 0x54005801b0852 0x166c4be8570802f 0x9c33185e90052 0x20cc4cb8995001e) (w 0x5421484d10cb6 0xd400584c30036 0x61c4be80b4804f 0x9c41b85150b4a)))) (q (q (q (w 0x23bc3e98263076a 0x47c0448865057a 0x20cc007801706fa 0x187c32e87f10cb6) (w 0x134433185e90cca 0x130c00d80150852 0xc3400080350016 0x10a4268865b1006)) (q (w 0xd400584c30036 0x417e80af04aa 0x10a4268865d0fe2 0x6c01a800b0986) (w 0xbac21987608003 0x774122861d007e 0x2446e865d0262 0x130c00d801505fa))) (q (q (w 0x1f1c0ba80350016 0x3e0148001000e 0x158c00780a30d89 0x2446e865d0cce) (w 0x5417e80070002 0xd400584c30036 0x1b040488734801f 0x5c14c80a6802f)) (q (w 0x40048149007a 0x6c00a82fd000e 0x9c200bc0290016 0xc0414183051502) (w 0x70c01881cd0606 0x196c419843100b6 0x21bc3f88667103e 0x2374332861f0cba))))))) (q (q (q (q (q (q (w 0xbf400380010012 0x2c261801b002a 0xa640264027806a 0x3c0518017004e) (w 0x237433385630cba 0xbf400380010012 0x2c261801b002a 0x200c21882b1006a)) (q (w 0x400488dd0cb6 0x6c00a82fd000e 0xbc01a800b0986 0x1c00080090862) (w 0x2c00d801505fa 0x13041b68384801f 0xa4007874b0e8e 0x2446e865d0fe2))) (q (q (w 0x5417e80070002 0xd400584c30036 0x1e2d389028003 0xa43c988d906e9) (w 0xeea005c4fb0002 0x3dc53b81890692 0x62401481310126 0x1414080da801f)) (q (w 0x1874114803f01ee 0x161cf8175048a 0x4c41b280010de5 0x24c00240178052) (w 0x7741b280170096 0x5401a81b90262 0x1a743bd40058052 0x912002c029000a)))) (q (q (q (w 0x13d451c8217003e 0x3c3c8800b0e56 0x4c40ee80910532 0x13401a80290002) (w 0x602002c03d000a 0x4d41cc822301ce 0xa0451b400f8252 0x34200bc0430746)) (q (w 0xa400fc1b100b2 0x13b42318168804f 0x203432d84eb102e 0x17ec332861f0cba) (w 0xbe00d8035002a 0xf8c10b811700c5 0xa401a83b713e2 0xdc2b94031802a))) (q (q (w 0xd400083b907b6 0x121c10e4037802a 0xdc17189131492 0x4412c81ab0326) (w 0xdc41bf84ff0c1a 0x199c2b1883309d6 0x290c102865d10de 0x130c32d8803082e)) (q (w 0x6c01a80150bf6 0x2840ff83068023 0x44280844d0052 0x290c32e880d09d6) (w 0x130c32d8803082e 0x6c01a80050bf6 0x8c4c94011807a 0x13fc13b40038006))))) (q (q (q (q (w 0x8e00d84310292 0x15c427c81850295 0x94017846302b6 0x8c28084ed076a) (w 0x5242e5820502c6 0x207c2d3880d0c3e 0x199c32e86651066 0x4421888dd0cb6)) (q (w 0x1400a84c30036 0xaa2008c03509d6 0x1ac28a4023855e 0x1844243859d081a) (w 0xd74011838b0c02 0x130c01e841711c2 0x21bc32d88331006 0x7c39c84f50cba))) (q (q (w 0x401a85fb0e06 0x8e00d80110052 0xff40c7807701c5 0x73420b83cf11c2) (w 0x11ac30b807d007a 0x159431d85a104d6 0x200c3518519052e 0x13d432e886f0ac6)) (q (w 0x76c1f9839f0926 0x1ce40e181fd099e 0x6c333881f003e 0x199430f80230062) (w 0x1c0c2fd865b1066 0x130c00a80050022 0x18a017c029006a 0xa9c1d681170066)))) (q (q (q (w 0x5401a84c3089a 0x2452019c0290362 0x1d841d983210156 0xff4151825b07c2) (w 0x1974437802f0066 0x1e8c26180310926 0x187c0d8802313f6 0x17ec32d88330cca)) (q (w 0x1ce427a80010f2a 0xfcc1cf821b003e 0x133c01a802903b6 0x6c0088703002a) (w 0x8c24389888047 0x7c39c84f5007a 0x20cc261870303b6 0x4401485fb0cb6))) (q (q (w 0x840c04023806a 0x238401a402180b2 0x99406c89ee805f 0x137450e87c70116) (w 0x1ce4010844d0566 0xd745248217005e 0xd6427983b713e2 0x196c41986a30986)) (q (w 0x207c2e586650c3e 0x52421884010cce 0x17ec32e886f0046 0x1400880290002) (w 0xbe00d8035002a 0xef41ed800305f5 0xffc22482e3135a 0x180430884f10b02)))))) (q (q (q (q (q (w 0x196c41980010716 0x199c40f85cb0ac6 0x21bc0a484310802 0xd400a85fb0cba) (w 0x14351802f0036 0x1ff2001c0110046 0x544149853f12d6 0x784243840d135a)) (q (w 0xa401a809d076a 0x6c46585cb002a 0x11ac2e6826a805f 0xbc14a84f3076e) (w 0x574465833f0556 0x5240018025007a 0x187c2f480230862 0x207c2b185a710de))) (q (q (w 0x199433188031066 0x17ec32d86670cba 0x6c26180110d46 0x1400a8029006a) (w 0x158c4c088a68007 0x11c32782050e6e 0xe41ec83db0932 0x4440c8801b08ae)) (q (w 0x341fe4011802a 0xb5c2b1886f07fe 0x1a1c33f82db07be 0x40088985106a) (w 0xdfc22b81d309d6 0x120c00d8415002a 0xf401a81110322 0x882006c003000a)))) (q (q (q (w 0x7d4521849b076a 0xf420a8483102a 0x200c41985e90c3e 0x140433686750cee) (w 0x6440e98457001a 0x6c00180290222 0x3600a803509d6 0x5d40fd80eb0301)) (q (w 0x87c00787c5002e 0xa43e282a50672 0x3c03382f8801f 0x3e00182050e6e) (w 0x115c4e182050031 0xd426484eb001e 0x6c006803d0836 0x270c10281a4801f))) (q (q (w 0x434a804f08ae 0x106c01a84c909d6 0x3401e800f0036 0xb2401e400d8006) (w 0x82007c2cf0386 0xd740078011843e 0x113c30084f3076e 0x5409c844d055e)) (q (w 0x400687cb006a 0x3e00d80290006 0x120c0b88a8d1069 0x1d8427a82d7007a) (w 0x9c42382cf00f2 0x540ef80010f2a 0x7d200bc1d3006a 0x18943148649018e))))) (q (q (q (q (w 0x52401e801981de 0x3c00b8703085a 0x4e43518015006a 0xc00687cb00ce) (w 0x285c0e8400f8036 0x5c424184f505ae 0x211c01e82cf0ec2 0x77c0008795004e)) (q (w 0x1a00bc035002a 0x18542d78623092e 0x74c01a801b0772 0x16ba003c01505ae) (w 0x9bc0f98497149e 0x1e8c1998195005a 0xb3c27a81c3000e 0x113422c844f0022))) (q (q (w 0x52421680350d46 0x5c381802b0036 0x43ca81d3001e 0xb5c00287cb0052) (w 0x54001800d0272 0x1ec12b8314800f 0x16c431281cd0806 0xb3c27a81c301be)) (q (w 0x113400380110ec2 0x524216803503be 0x74c00780170e06 0x343ca87cb0272) (w 0xf401480030002 0x52401e80190036 0x3c00b8703085a 0x1f2c09c806703a6)))) (q (q (q (w 0x6c001800d0d46 0xe12001c015006a 0xa400483070312 0x902003c4fb002a) (w 0xa400080990a72 0xb6c0c280c28013 0x7d424d827305a6 0xc9c286844d104a)) (q (w 0x1f4400d8a43038e 0x120c0b98029070a 0x3601a84c3002a 0xa44074890100c1) (w 0xee428784ad0636 0x120c1938a43001a 0x20cc4018603007a 0x134433185e90cb6))) (q (q (w 0x6c0c483850fa2 0x5400180070986 0x732006c0350052 0x16c0e1833f0c16) (w 0x4c01e815d05f2 0x158c2d385e9001a 0x196c3338663103e 0x6241c287d109a2)) (q (w 0x130c00d80030052 0x360028015006a 0x5cc0308a5f0bb1 0x5fc01e867b0906) (w 0x200c41985e9132e 0x1344395865b0cc6 0x1c37a84291482 0x130c00d80030052)))))))) (q (q (q (q (w 0x3434a8015006a 0x42c1c240078002 0x17a401e815d0f22 0x196c33386630ac6) (w 0x3434a800711ba 0xa401a801b0986 0xc0028001002a 0x7f42e580ec800f)) (q (w 0x684419881f132e 0x299c312862f0336 0x7401e890110a2 0x74c07886a10222) (w 0x240c481ed0386 0x1400180070016 0xa400a80350036 0x17ec15a865a8007))) (q (q (w 0xa401a801f0e46 0x52419f40058006 0x1d2c01e80050dda 0x1600182510036) (w 0xe143e882ad09a1 0x6c26180050312 0x1cfc1288029006a 0x2242002c0010006)) (q (w 0x20144d940078312 0x115c01e841513c6 0x1d2416c80070e96 0xc129873f000a) (w 0xec00080350036 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h64 h81 h91 h96 h105 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2290109 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u30 (R u26 Z1505 26) 30),(R Z2564 u49 49),Z3715⟩,⟨Z447,Z1822,Z2808,Z3883⟩,⟨(R u7 Z722 7),Z2126,(R (R Z3179 u58 58) u64 64),Z3996⟩,⟨(R (R Z1128 u82 82) u94 94),Z2344,Z3425,Z4128⟩⟩,⟨⟨Z154,(R u96 Z1581 96),Z2654,Z3763⟩,⟨(R Z514 u27 27),Z1905,(R Z2885 u64 64),Z3933⟩,⟨Z773,(R Z2195 u44 44),(R (R Z3260 u123 123) u125 125),Z4016⟩,⟨Z1201,Z2372,Z3505,Z4144⟩⟩,⟨⟨Z288,(R u96 Z1650 96),Z2692,Z3823⟩,⟨Z593,(R u37 (R u7 Z1971 7) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3956⟩,⟨(R u26 Z875 26),Z2260,(R u96 Z3308 96),Z4089⟩,⟨(R u96 Z1228 96),Z2401,Z3609,(R Z4160 u115 115)⟩⟩,⟨⟨(R u7 Z344 7),Z1729,Z2769,Z3861⟩,⟨(R u30 Z668 30),Z2048,(R (R Z3100 u122 122) u123 123),Z3976⟩,⟨Z993,(R u37 Z2291 37),Z3337,Z4112⟩,⟨(R u91 Z1428 91),(R (R Z2456 u44 44) u64 64),Z3661,(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u30 Z1509 30),Z2614,Z3721⟩,⟨Z453,(R Z1843 u44 44),Z2824,Z3895⟩,⟨(R u71 Z736 71),(R (R Z2141 u44 44) u58 58),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4003⟩,⟨(R u7 Z1139 7),Z2353,Z3437,Z4132⟩⟩,⟨⟨Z160,(R u96 (R u91 Z1585 91) 96),Z2658,Z3778⟩,⟨(R u91 Z529 91),(R u37 Z1910 37),Z2899,Z3940⟩,⟨(R u96 Z787 96),(R (R Z2219 u105 105) u123 123),Z3292,Z4055⟩,⟨(R u96 Z1210 96),Z2376,Z3545,(R Z4148 u115 115)⟩⟩,⟨⟨(R u7 Z305 7),(R u96 (R Z1655 u94 94) 96),(R u37 Z2703 37),Z3828⟩,⟨Z597,(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57),Z3960⟩,⟨(R u26 Z879 26),Z2264,Z3317,Z4097⟩,⟨(R u30 (R u26 Z1293 26) 30),Z2412,Z3620,Z4164⟩⟩,⟨⟨(R u71 Z367 71),Z1737,Z2776,Z3866⟩,⟨Z682,Z2055,(R Z3104 u122 122),Z3980⟩,⟨(R (R Z1018 u82 82) u83 83),(R u101 Z2311 101),Z3352,Z4116⟩,⟨(R u96 Z1438 96),(R (R Z2461 u44 44) u64 64),Z3668,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 (R u26 Z1519 26) 30),Z2619,Z3745⟩,⟨(R u26 Z460 26),Z1864,(R (R Z2858 u115 115) u117 117),Z3907⟩,⟨(R u71 Z748 71),(R Z2165 u105 105),Z3211,Z4008⟩,⟨(R u7 Z1149 7),Z2361,Z3454,Z4136⟩⟩,⟨⟨Z185,(R u91 Z1590 91),Z2662,Z3784⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1937 101),Z2909,Z3948⟩,⟨(R u96 Z796 96),Z2251,(R u96 Z3299 96),(R Z4059 u114 114)⟩,⟨(R u96 Z1219 96),Z2381,Z3563,Z4152⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u1 Z1666 1) 37),Z2755,Z3833⟩,⟨(R Z621 u5 5),Z2022,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3968⟩,⟨Z924,Z2268,Z3321,Z4104⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2427,Z3644,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z386,Z1773,Z2794,Z3875⟩,⟨(R Z699 u94 94),(R u57 Z2067 57),(R u57 Z3116 57),Z3988⟩,⟨Z1076,Z2332,Z3384,(R Z4120 u114 114)⟩,⟨(R u30 Z1457 30),Z2484,Z3696,(R u30 Z1457 30)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1568,Z2650,Z3758⟩,⟨Z493,(R u101 Z1889 101),(R Z2880 u64 64),Z3925⟩,⟨Z762,Z2170,(R Z3235 u64 64),(R Z4012 u115 115)⟩,⟨Z1186,Z2368,Z3472,Z4140⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1595,Z2666,Z3791⟩,⟨Z576,(R u101 Z1941 101),(R u57 Z2922 57),Z3952⟩,⟨(R u96 Z801 96),Z2255,(R u96 Z3303 96),Z4063⟩,⟨(R u96 Z1223 96),Z2388,Z3570,(R Z4156 u114 114)⟩⟩,⟨⟨(R u7 Z340 7),Z1723,Z2765,Z3854⟩,⟨(R (R Z647 u69 69) u73 73),Z2029,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3972⟩,⟨Z971,Z2276,Z3328,(R Z4108 u114 114)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2437,Z3653,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z410,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z2802 u114 114) u117 117),Z3879⟩,⟨Z705,(R u57 Z2080 57),(R u57 Z3124 57),Z3992⟩,⟨Z1118,Z2340,Z3390,Z4124⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2557,Z3708,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u30 (R u26 Z1506 26) 30),(R (R Z2565 u49 49) u58 58),Z3716⟩,⟨(R u26 Z450 26),Z1831,Z2811,Z3884⟩,⟨(R u7 Z723 7),Z2135,Z3198,Z3997⟩,⟨Z1129,Z2345,Z3427,Z4129⟩⟩,⟨⟨Z155,(R u96 Z1582 96),Z2655,Z3764⟩,⟨Z515,(R u37 Z1906 37),Z2886,Z3935⟩,⟨Z776,Z2203,(R Z3262 u123 123),Z4051⟩,⟨(R Z1203 u32 32),Z2373,Z3506,Z4145⟩⟩,⟨⟨Z293,(R u96 Z1651 96),Z2693,Z3824⟩,⟨Z594,(R u37 (R u7 Z1973 7) 37),(R u57 Z3000 57),Z3957⟩,⟨Z876,Z2261,(R u96 Z3309 96),(R Z4091 u114 114)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2404,Z3610,(R Z4161 u115 115)⟩⟩,⟨⟨Z360,Z1732,Z2770,Z3862⟩,⟨(R u30 Z671 30),Z2049,(R (R Z3101 u122 122) u123 123),Z3977⟩,⟨(R Z994 u28 28),(R u37 Z2294 37),Z3339,Z4113⟩,⟨(R u91 Z1429 91),(R (R Z2458 u44 44) u64 64),Z3663,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 Z1510 30),(R Z2615 u49 49),Z3722⟩,⟨(R u26 Z454 26),(R Z1844 u44 44),Z2829,Z3897⟩,⟨(R u71 Z740 71),(R Z2142 u58 58),(R (R Z3208 u94 94) u125 125),Z4005⟩,⟨(R u7 Z1145 7),Z2354,Z3439,Z4133⟩⟩,⟨⟨Z161,(R u96 (R u91 Z1586 91) 96),Z2659,Z3780⟩,⟨(R u91 Z538 91),(R u37 Z1911 37),Z2903,Z3941⟩,⟨(R u96 Z790 96),(R (R Z2220 u105 105) u123 123),(R u96 Z3294 96),Z4056⟩,⟨(R u96 Z1213 96),Z2377,Z3546,Z4149⟩⟩,⟨⟨(R u7 Z312 7),(R u96 (R Z1656 u94 94) 96),(R u37 Z2716 37),Z3829⟩,⟨Z598,(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57),Z3961⟩,⟨Z880,Z2265,Z3318,Z4099⟩,⟨(R u30 (R u26 Z1305 26) 30),Z2414,Z3632,Z4165⟩⟩,⟨⟨(R u71 Z368 71),Z1749,Z2777,Z3868⟩,⟨Z683,Z2056,(R u57 Z3106 57),Z3983⟩,⟨(R (R Z1019 u82 82) u83 83),(R u101 Z2317 101),Z3359,Z4117⟩,⟨(R u96 Z1439 96),Z2468,Z3670,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 Z1520 30),Z2647,Z3746⟩,⟨Z479,Z1866,Z2859,Z3918⟩,⟨(R u71 Z749 71),(R (R Z2166 u105 105) u122 122),(R Z3232 u64 64),Z4009⟩,⟨(R u71 Z1165 71),Z2362,Z3458,Z4137⟩⟩,⟨⟨Z186,(R u91 Z1591 91),Z2663,Z3786⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1938 101),Z2910,Z3949⟩,⟨Z797,Z2252,(R u96 Z3300 96),(R Z4060 u115 115)⟩,⟨Z1220,Z2382,Z3564,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u1 Z1672 1) 37),Z2758,Z3835⟩,⟨Z628,Z2025,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3969⟩,⟨(R (R Z938 u17 17) u27 27),Z2269,Z3322,Z4105⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2432,Z3645,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z1787,Z2795,Z3876⟩,⟨(R Z701 u94 94),(R u57 Z2070 57),(R u57 Z3117 57),Z3989⟩,⟨(R u30 Z1087 30),Z2333,Z3385,(R Z4121 u114 114)⟩,⟨Z1473,Z2485,Z3701,Z1473⟩⟩⟩,⟨⟨⟨Z141,Z1569,Z2651,Z3759⟩,⟨Z494,(R u101 Z1891 101),(R Z2881 u64 64),(R Z3927 u114 114)⟩,⟨Z765,Z2185,(R Z3236 u64 64),Z4013⟩,⟨Z1189,Z2369,Z3500,(R Z4141 u114 114)⟩⟩,⟨⟨Z247,(R u91 Z1598 91),Z2667,Z3810⟩,⟨Z577,Z1957,(R u57 Z2924 57),Z3953⟩,⟨(R u96 Z803 96),Z2257,Z3304,Z4064⟩,⟨(R u96 Z1225 96),Z2389,Z3589,(R Z4157 u114 114)⟩⟩,⟨⟨(R u7 Z341 7),Z1724,Z2766,Z3858⟩,⟨(R (R Z651 u69 69) u73 73),Z2031,Z3095,Z3973⟩,⟨Z973,(R u37 Z2278 37),Z3331,(R Z4109 u115 115)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z2439,Z3656,(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨Z440,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z2804 u114 114) u117 117),Z3880⟩,⟨(R u7 Z710 7),Z2086,Z3158,(R Z3993 u114 114)⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),Z2341,Z3397,Z4125⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z2560,Z3710,(R (R (R Z1497 u85 85) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u30 (R u26 Z1507 26) 30),(R Z2567 u58 58),Z3718⟩,⟨Z451,(R Z1839 u44 44),Z2815,Z3885⟩,⟨(R u7 Z725 7),(R (R Z2138 u44 44) u58 58),(R (R Z3205 u122 122) u125 125),Z3998⟩,⟨(R u7 Z1135 7),Z2346,Z3433,Z4130⟩⟩,⟨⟨Z158,(R u96 Z1583 96),Z2656,Z3775⟩,⟨(R Z519 u27 27),(R u37 Z1907 37),Z2892,Z3937⟩,⟨(R Z779 u32 32),(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),Z4053⟩,⟨(R Z1206 u32 32),Z2374,Z3512,Z4146⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 (R Z1653 u94 94) 96),(R (R Z2694 u114 114) u115 115),Z3826⟩,⟨Z595,(R u37 (R u7 Z1974 7) 37),(R u57 Z3001 57),Z3958⟩,⟨Z877,Z2262,(R u96 Z3310 96),(R Z4093 u115 115)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2409,Z3612,Z4162⟩⟩,⟨⟨(R u71 Z363 71),Z1734,Z2771,Z3863⟩,⟨Z674,Z2051,(R (R Z3102 u122 122) u123 123),Z3978⟩,⟨(R Z996 u28 28),Z2299,Z3341,Z4114⟩,⟨(R u91 Z1430 91),(R Z2459 u64 64),Z3665,(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u30 (R u26 Z1517 26) 30),(R Z2616 u49 49),Z3733⟩,⟨(R u26 Z456 26),Z1857,Z2841,Z3899⟩,⟨(R u71 Z742 71),(R (R Z2143 u44 44) u58 58),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4006⟩,⟨(R u7 Z1146 7),Z2358,Z3443,(R Z4134 u114 114)⟩⟩,⟨⟨Z164,(R u96 Z1588 96),Z2660,Z3782⟩,⟨(R (R Z541 u67 67) u73 73),(R u37 Z1912 37),Z2906,Z3944⟩,⟨(R u96 Z794 96),(R (R Z2222 u105 105) u123 123),Z3295,Z4057⟩,⟨Z1215,Z2378,Z3547,Z4150⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1657 96),Z2753,Z3830⟩,⟨Z599,(R u101 (R u71 Z2000 71) 101),(R u57 Z3013 57),Z3964⟩,⟨(R u26 Z882 26),Z2266,Z3319,Z4101⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2418,Z3633,Z4166⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2778,Z3873⟩,⟨Z685,Z2057,(R u57 Z3110 57),Z3985⟩,⟨(R Z1021 u83 83),Z2329,Z3375,Z4118⟩,⟨Z1440,Z2473,Z3689,Z1440⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u30 Z1524 30) u32 32),Z2648,Z3754⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u37 Z1885 37),Z2862,Z3921⟩,⟨(R u71 Z751 71),(R (R Z2167 u105 105) u122 122),(R Z3233 u64 64),Z4010⟩,⟨(R u71 Z1175 71),Z2365,Z3469,Z4138⟩⟩,⟨⟨Z187,(R u91 Z1592 91),Z2664,Z3787⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1939 101),(R u57 Z2919 57),Z3950⟩,⟨(R u96 Z798 96),Z2253,Z3301,Z4061⟩,⟨Z1221,Z2383,Z3568,(R Z4154 u114 114)⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1677 1) 37),Z2760,Z3837⟩,⟨Z635,Z2026,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3970⟩,⟨(R (R Z943 u17 17) u27 27),Z2271,Z3324,Z4106⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2434,Z3651,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z1788,Z2799,Z3877⟩,⟨(R Z702 u94 94),(R u57 Z2074 57),(R u57 Z3118 57),Z3990⟩,⟨(R u30 Z1091 30),Z2335,Z3386,(R Z4122 u115 115)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z2486,Z3706,(R (R (R Z1494 u85 85) u89 89) u94 94)⟩⟩⟩,⟨⟨⟨Z152,(R (R Z1574 u27 27) u32 32),Z2652,Z3760⟩,⟨Z497,(R u101 Z1895 101),Z2882,(R Z3929 u115 115)⟩,⟨Z769,(R Z2191 u44 44),(R (R Z3258 u123 123) u125 125),Z4014⟩,⟨Z1195,Z2370,Z3501,(R Z4142 u115 115)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1641 96),Z2690,Z3811⟩,⟨Z587,Z1958,(R u57 Z2925 57),(R Z3954 u114 114)⟩,⟨(R u96 Z804 96),Z2258,(R u96 Z3305 96),Z4082⟩,⟨(R u96 Z1226 96),Z2392,Z3601,(R Z4158 u115 115)⟩⟩,⟨⟨(R u7 Z342 7),Z1726,Z2767,Z3859⟩,⟨Z652,Z2033,Z3098,(R Z3974 u114 114)⟩,⟨Z976,(R u37 Z2281 37),Z3333,Z4110⟩,⟨(R u96 (R u91 Z1426 91) 96),Z2444,Z3658,(R u96 (R u91 Z1426 91) 96)⟩⟩,⟨⟨(R u26 Z443 26),Z1818,Z2806,Z3881⟩,⟨(R u7 Z713 7),Z2117,(R u30 Z3168 30),(R Z3994 u115 115)⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),Z2342,Z3408,Z4126⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R Z2562 u49 49) u58 58),Z3712,(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u30 Z1508 30),Z2613,Z3719⟩,⟨(R u26 Z452 26),(R Z1842 u44 44),Z2817,Z3886⟩,⟨(R u71 Z733 71),(R (R Z2140 u44 44) u58 58),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4001⟩,⟨(R u7 Z1137 7),Z2348,Z3436,Z4131⟩⟩,⟨⟨Z159,(R u96 (R u91 Z1584 91) 96),Z2657,Z3776⟩,⟨(R u91 Z525 91),(R u37 Z1908 37),Z2896,Z3939⟩,⟨(R Z782 u32 32),(R Z2218 u105 105),Z3291,Z4054⟩,⟨Z1209,Z2375,Z3515,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 Z304 7),(R u96 (R Z1654 u94 94) 96),(R (R Z2696 u114 114) u115 115),Z3827⟩,⟨Z596,(R u101 (R u71 Z1988 71) 101),(R u57 Z3002 57),Z3959⟩,⟨(R u26 Z878 26),Z2263,Z3311,Z4095⟩,⟨(R u57 Z1254 57),Z2411,Z3613,Z4163⟩⟩,⟨⟨(R u71 Z365 71),Z1735,Z2772,Z3864⟩,⟨Z680,Z2054,(R Z3103 u123 123),Z3979⟩,⟨(R (R Z1017 u82 82) u83 83),(R u101 Z2304 101),Z3351,Z4115⟩,⟨(R u96 Z1437 96),(R (R Z2460 u44 44) u64 64),Z3666,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 (R u26 Z1518 26) 30),(R Z2618 u49 49),Z3742⟩,⟨(R u26 Z459 26),Z1858,(R (R Z2855 u115 115) u117 117),Z3901⟩,⟨(R u71 Z746 71),(R (R Z2164 u105 105) u122 122),(R (R Z3210 u94 94) u122 122),Z4007⟩,⟨(R u7 Z1148 7),Z2359,Z3445,(R Z4135 u115 115)⟩⟩,⟨⟨Z184,(R u96 Z1589 96),Z2661,Z3783⟩,⟨Z546,(R u37 Z1913 37),Z2908,Z3946⟩,⟨Z795,Z2250,(R u96 Z3297 96),Z4058⟩,⟨(R u96 Z1217 96),Z2380,Z3550,Z4151⟩⟩,⟨⟨(R u71 Z322 71),(R u96 (R Z1658 u94 94) 96),Z2754,Z3832⟩,⟨(R Z620 u5 5),Z2011,Z3052,Z3966⟩,⟨(R u26 Z884 26),Z2267,Z3320,Z4103⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2420,Z3641,Z4167⟩⟩,⟨⟨(R u71 Z370 71),Z1765,Z2793,Z3874⟩,⟨Z687,Z2058,(R u57 Z3112 57),Z3987⟩,⟨(R Z1022 u82 82),Z2330,Z3382,Z4119⟩,⟨Z1447,Z2483,Z3690,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,Z2649,Z3756⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u37 (R Z1888 u5 5) 37),Z2863,Z3923⟩,⟨Z758,(R (R Z2168 u105 105) u122 122),(R Z3234 u64 64),(R Z4011 u114 114)⟩,⟨Z1182,Z2367,Z3471,Z4139⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1594,Z2665,Z3789⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1940 101),(R u57 Z2921 57),Z3951⟩,⟨(R u96 Z800 96),Z2254,Z3302,Z4062⟩,⟨(R u96 Z1222 96),Z2385,Z3569,(R Z4155 u114 114)⟩⟩,⟨⟨(R u7 Z339 7),Z1712,Z2764,Z3841⟩,⟨Z641,Z2028,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3971⟩,⟨Z970,Z2275,Z3327,Z4107⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2435,Z3652,(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩⟩,⟨⟨(R u1 Z402 1),Z1791,(R (R Z2800 u114 114) u117 117),Z3878⟩,⟨(R Z704 u94 94),(R u57 Z2076 57),(R u57 Z3123 57),Z3991⟩,⟨(R u30 Z1094 30),Z2336,Z3388,(R Z4123 u115 115)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z2487,Z3707,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z153,(R u96 (R u91 Z1580 91) 96),Z2653,Z3762⟩,⟨Z500,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2884 u64 64),Z3931⟩,⟨Z771,(R Z2193 u44 44),(R (R Z3259 u123 123) u125 125),Z4015⟩,⟨Z1198,Z2371,Z3503,Z4143⟩⟩,⟨⟨Z287,(R u96 Z1642 96),Z2691,Z3816⟩,⟨Z592,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),(R Z3955 u115 115)⟩,⟨Z806,Z2259,(R u96 Z3306 96),Z4085⟩,⟨Z1227,Z2394,Z3604,(R Z4159 u115 115)⟩⟩,⟨⟨(R u7 Z343 7),Z1728,Z2768,Z3860⟩,⟨(R u30 Z664 30),Z2034,(R (R Z3099 u122 122) u123 123),(R Z3975 u115 115)⟩,⟨(R Z992 u28 28),(R u37 Z2285 37),Z3335,Z4111⟩,⟨(R u96 (R u91 Z1427 91) 96),Z2450,Z3660,(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨Z444,Z1819,Z2807,Z3882⟩,⟨(R u7 Z714 7),Z2122,(R u30 Z3178 30),Z3995⟩,⟨(R (R Z1126 u85 85) u94 94),Z2343,Z3424,Z4127⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R Z2563 u49 49) u58 58),Z3713,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
