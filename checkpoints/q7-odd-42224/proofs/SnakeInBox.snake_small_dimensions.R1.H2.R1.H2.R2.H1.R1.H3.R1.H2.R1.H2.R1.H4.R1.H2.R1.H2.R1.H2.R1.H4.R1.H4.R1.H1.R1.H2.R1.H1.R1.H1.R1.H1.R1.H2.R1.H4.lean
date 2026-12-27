import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855906) (lf 6510223437) (lf 62129856897071)) (node (node (lf 1695919) (lf 131952670539816) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 123709622509721) (lf 17114816747)) (node (node (lf 100615582834835) (lf 14228652116) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501730326) (lf 9371950412022486253726) (lf 3359011)) (node (node (lf 14966841503) (lf 139653278580836) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 7047274537) (lf 3375457))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 14430134419) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 131952938975276) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 16846135515) (lf 140204578824415)) (node (node (lf 31337759285257) (lf 15436636262) (lf 31337759285257) (lf 31337759285257)) (lf 1531963) (lf 123709622460577) (lf 3440943)) (node (lf 123705863938201) (lf 125907840311429) (lf 1080992019110461608) (lf 3441003))) (node (node (node (lf 1237127) (lf 92369446043676) (lf 1237127) (lf 1237127)) (lf 89464347826474012186542088) (lf 990910679573217428) (lf 132507192074417)) (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 123709890978005) (lf 3375365)) (node (node (lf 972865490711134344) (lf 16107044943) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980123829) (lf 130307766132963) (lf 3391803)) (node (lf 15235080355) (lf 1679555) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 138548935098396) (lf 684626317392527492) (lf 684626317392527492)) (lf 1400875) (lf 999917878962077846) (lf 137454121795762)) (node (node (lf 117110136348821) (lf 12886425658) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 53332690001951) (lf 3391763)) (node (node (lf 14832378013) (lf 125358687682646) (lf 14832378013) (lf 14832378013)) (lf 69823216672815) (lf 1612349146718330918) (lf 3195211)) (node (lf 55528357404677) (lf 14832738501) (lf 132507057823949) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 7583965201) (lf 110620845065368920025317422)) (node (node (lf 5435957257) (lf 98967589650476) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 136903762026649) (lf 9372081034554964132026)) (node (node (lf 118209782161559) (lf 15436611686) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 106390194929471084095537232) (lf 3375401)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 7584161833) (lf 3490145))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 127005338427555) (lf 12544200349672429617172) (lf 1974385)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 14967070875) (lf 140204511707326)) (node (node (lf 84628054252196339615170568) (lf 2031811) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819325099) (lf 1013431976446263456) (lf 3375413)) (node (lf 123708011454617) (lf 1630279) (lf 16040960235) (lf 3408241))) (node (node (node (lf 22541666164741) (lf 102265050841116) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 1761367) (lf 1085498367919587536)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 139103322218709) (lf 3482023)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 12148121757) (lf 125909316706469) (lf 3326271)) (node (lf 24741763391523) (lf 1925327) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 24740957888517) (lf 100066832859176) (lf 24740957888517) (lf 24740957888517)) (lf 58827831894059) (lf 5973401685) (lf 827477)) (node (node (lf 7822230220957885309074) (lf 117660227125306) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387139475112755220) (lf 105785658228184424664121374) (lf 3424537)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 106115691372719) (lf 128108608643239) (lf 3457357)) (node (lf 125905692565667) (lf 14832738445) (lf 132507057627309) (lf 12080021511)))) (node (node (node (node (lf 1597587) (lf 2031751) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 132506252353681) (lf 132507192090799)) (node (node (lf 11879456905) (lf 11543273516) (lf 11879456905) (lf 11879456905)) (lf 7449600047) (lf 1117012018962530456) (lf 16980599005)) (node (node (lf 6715326495144419672198) (lf 17047224446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465887019174) (lf 106390194929469984315408416) (lf 3506473)) (node (node (lf 53328528744465) (lf 16913465468) (lf 53328528744465) (lf 53328528744465)) (lf 5704884293) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 121510330785989) (lf 111225898279995991999184976)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 1810525) (lf 70927023841393)) (node (node (lf 119307280507029) (lf 14227767375) (lf 119307280507029) (lf 119307280507029)) (lf 12953542829) (lf 15369789603) (lf 3522869)) (node (lf 2617548835) (lf 1035941177349128326) (lf 16040943843) (lf 3506545))) (node (node (node (lf 1677860873) (lf 13892812828) (lf 1677860873) (lf 1677860873)) (lf 128104447402121) (lf 12617996333166656798742) (lf 1085498367650955440)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 139103053717661) (lf 3178761)) (node (node (lf 120407194820755) (lf 123159530176596) (lf 120407194820755) (lf 120407194820755)) (lf 1135009372759752860) (lf 130307497435301) (lf 3342661)) (node (lf 55528357404707) (lf 1053962173398220994) (lf 68726792233005) (lf 3441023))) (node (node (node (lf 9961593105864873607174) (lf 13087604776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064430763) (lf 6510288981) (lf 2040040)) (node (node (lf 30238247673875) (lf 131953878499386) (lf 30238247673875) (lf 30238247673875)) (lf 12148056213) (lf 140202833862871) (lf 3326235)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 1044962122311188646) (lf 3408215)) (node (lf 125905692598437) (lf 647239) (lf 139104127393965) (lf 1572871)))) (node (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 14430150867) (lf 140203773485287)) (node (node (lf 14027202705) (lf 117659287601196) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 6241869851) (lf 1720445434923434078)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 123710025179297) (lf 3457325)) (node (lf 106113677910169) (lf 5704818693) (lf 132506789388457) (lf 3457383))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 121510599237781) (lf 111225898279994892218925104)) (node (node (lf 46731190509587) (lf 117659824472116) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 68725987057741) (lf 3195139)) (node (node (lf 88520954912905) (lf 15034081376) (lf 88520954912905) (lf 88520954912905)) (lf 16980074677) (lf 8634112179769926238370) (lf 3473719)) (node (lf 12013838499) (lf 12101532535098593296392) (lf 9224444023324234498218) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 125354795368476) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 119311441649815) (lf 2056371)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 1826911) (lf 3244303)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 1062975421309026468) (lf 3424585)) (node (lf 29139809902597) (lf 100344827939109294114897932) (lf 139104127639781) (lf 10200743943))) (node (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 59926403964965) (lf 123709622509781) (lf 17114833147)) (node (node (lf 47832447000599) (lf 1572931) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 140202699612319) (lf 3522845)) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 62129454243941) (lf 3539287)) (node (lf 125906229502117) (lf 1695943) (lf 1957999) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 927837191354318982) (lf 16644374568) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 136903762043033) (lf 17114816731)) (node (node (lf 118207768879251) (lf 14362869846) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835849238) (lf 1843297) (lf 3391779)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 565315) (lf 7584161893) (lf 3408225))) (node (node (node (lf 78582687194285503361908741) (lf 102264782405656) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338443943) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 12013707411) (lf 16644407340) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 14832853147) (lf 140204578693311)) (node (node (lf 31338296188937) (lf 16107044931) (lf 31338296188937) (lf 31338296188937)) (lf 172627486793770) (lf 1013431976714764496) (lf 3457327)) (node (lf 106113677893777) (lf 125908377182341) (lf 1117024664621465768) (lf 3211631))) (node (node (node (lf 1368199) (lf 94568469331996) (lf 1368199) (lf 1368199)) (lf 89464347826477860678582280) (lf 972894631594852500) (lf 132507057856721)) (node (node (lf 29139004465157) (lf 16644472884) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 139103322218715) (lf 3391749)) (node (node (lf 972865490711117960) (lf 16107823216) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953428125) (lf 128108474425541) (lf 3440955)) (node (lf 12013887651) (lf 1794253) (lf 68727060930661) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 139648446742556) (lf 756683911430455428) (lf 756683911430455428)) (lf 32438747504683) (lf 999917328870719638) (lf 1024101)) (node (node (lf 117110136283269) (lf 13087752250) (lf 117110136283269) (lf 117110136283269)) (lf 6863008549520194945170) (lf 69825498701855) (lf 3522835)) (node (node (lf 14832345237) (lf 126458199326806) (lf 14832345237) (lf 14832345237)) (lf 11732696719070564040734) (lf 1612345848116068390) (lf 3244363)) (node (lf 95119098552483) (lf 15906480325) (lf 132507057823917) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 16107044871) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 62128917192721) (lf 110621361574202983892762670)) (node (node (lf 82209907429036952849055752) (lf 100067101294636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 136904298930329) (lf 2072701)) (node (node (lf 100615985488019) (lf 16107700336) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 106389051217826615441096736) (lf 3408169)) (node (node (lf 18143888220177) (lf 16644964464) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 132506789404901) (lf 3514795))) (node (node (node (lf 10000375941) (lf 10201194520) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 121510599237843) (lf 70926084202545)) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 14698569883) (lf 140204511576254)) (node (node (lf 84628054252200188107210760) (lf 16912449603) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16845889723) (lf 1013430876934635680) (lf 3391797)) (node (lf 123708011454609) (lf 6912925767) (lf 15906726115) (lf 3441009))) (node (node (node (lf 1677795333) (lf 12886179868) (lf 1677795333) (lf 1677795333)) (lf 128104447402149) (lf 1540282755513507910) (lf 1085498367919587504)) (node (node (lf 99516071190675) (lf 12886392886) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 139103322218701) (lf 3514795)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 16980025517) (lf 130307766132933) (lf 3350935)) (node (lf 29139809902627) (lf 1794243) (lf 62129722466349) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 102265856147496) (lf 42334217805837) (lf 42334217805837)) (lf 58827831861283) (lf 6510288983) (lf 827445)) (node (node (lf 7822230220957683957892) (lf 123157785346106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170917) (lf 123710025195735) (lf 3473689)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 131407277777063) (lf 3391829)) (node (lf 125906229436579) (lf 15906480269) (lf 139104127590605) (lf 12080701492)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 1080987069898670284) (lf 140203907735783)) (node (node (lf 14026940553) (lf 13087637548) (lf 14026940553) (lf 14026940553)) (lf 91277957943850287122169894) (lf 1117015867454570648) (lf 16980484317)) (node (node (lf 7895918115861830975622) (lf 1597519) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465887019158) (lf 123710025212121) (lf 3522857)) (node (node (lf 10625473221738958618640) (lf 17047683198) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 6778626117) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 121510330785941) (lf 111225898279995991999184944)) (node (node (lf 15944596496403) (lf 12080242740) (lf 15944596496403) (lf 15944596496403)) (lf 26941055115281) (lf 53332555816989) (lf 70927023841377)) (node (node (lf 88520954929289) (lf 14228774996) (lf 88520954929289) (lf 88520954929289)) (lf 12953542813) (lf 15772475619) (lf 3359031)) (node (lf 1306066984232058915) (lf 12101532535098593296452) (lf 16846282987) (lf 3539313))) (node (node (node (lf 2751602697) (lf 116558702215196) (lf 2751602697) (lf 2751602697)) (lf 128104984289445) (lf 122610110882003) (lf 1085497268139327664)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 8265136760400524181660) (lf 3227913)) (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135012671294636188) (lf 1062977070778040516) (lf 3342663)) (node (lf 29140078370853) (lf 1679437) (lf 132507057873125) (lf 3473791))) (node (node (node (lf 1187975) (lf 11274936360) (lf 1187975) (lf 1187975)) (lf 1053944578930204834) (lf 53332287332377) (lf 2040024)) (node (node (lf 47830433718291) (lf 16644522042) (lf 47830433718291) (lf 47830433718291)) (lf 99517749035156) (lf 123710025162911) (lf 3375389)) (node (node (lf 12819112095) (lf 16644833376) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 1071984270166769830) (lf 3424599)) (node (lf 99517145063557) (lf 778319) (lf 8855504637150434525356) (lf 1572999)))) (node (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 96218610196643) (lf 14698586323) (lf 140203773485231)) (node (node (lf 7674638256168252833928) (lf 123156845821996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 1558297154291458074) (lf 1720445434923434046)) (node (node (lf 18143619768329) (lf 15033983072) (lf 18143619768329) (lf 18143619768329)) (lf 31339772813337) (lf 123710025113761) (lf 3506477)) (node (lf 123705863954585) (lf 6778560517) (lf 136904835899561) (lf 3506535))) (node (node (node (lf 319495) (lf 16644243480) (lf 319495) (lf 319495)) (lf 31338833174537) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 15944596496389) (lf 123157382692916) (lf 15944596496389) (lf 15944596496389)) (lf 11215841098488869093392) (lf 53332555702301) (lf 3227907)) (node (node (lf 720660063086346376) (lf 15301640271) (lf 720660063086346376) (lf 720660063086346376)) (lf 16980074653) (lf 1876069) (lf 3506487)) (node (lf 15235063971) (lf 12101532535098593280008) (lf 1941613) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 126454307012636) (lf 92918464454789) (lf 92918464454789)) (lf 1044928033423917192) (lf 999917878962176198) (lf 1859795)) (node (node (lf 117108257235077) (lf 131953610063926) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 53332690034775) (lf 3260687)) (node (node (lf 18143888236565) (lf 138552693194836) (lf 18143888236565) (lf 18143888236565)) (lf 69823216705591) (lf 1062977070777794724) (lf 3457353)) (node (lf 55528894308389) (lf 14027432133) (lf 130307900350637) (lf 10201653272))) (node (node (node (lf 1433735) (lf 123156577386536) (lf 1433735) (lf 1433735)) (lf 59926672416805) (lf 136903762043093) (lf 16980599019)) (node (node (lf 47832446984211) (lf 1597632) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 140202699579551) (lf 3440927)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 12953575601) (lf 7047274597) (lf 3391835)) (node (lf 125905692565637) (lf 1827023) (lf 62129856929895) (lf 1105999))))) (node (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 7584096337) (lf 69826438324327)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 136904298930389) (lf 17114816699)) (node (node (lf 100615985504407) (lf 15033958496) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036613654) (lf 70925010329693) (lf 3211559)) (node (node (lf 18144022470681) (lf 16644882534) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 62129454227497) (lf 3440993))) (node (node (node (lf 10000343173) (lf 12886147096) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 8043744303020015894674) (lf 9372026984762097385646)) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 14967070931) (lf 140203773386943)) (node (node (lf 84628054144109948558278664) (lf 16107724912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 172627486793754) (lf 1013431976714764448) (lf 3522863)) (node (lf 123708011454621) (lf 954875284410613892) (lf 1925227) (lf 3285391))) (node (node (node (lf 1630343) (lf 98966515908636) (lf 1630343) (lf 1630343)) (lf 89464347826477860678565896) (lf 990909030104334484) (lf 132507057856689)) (node (node (lf 46731190509573) (lf 138550545711156) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607917) (lf 139103053766869) (lf 3416479)) (node (node (lf 1269787) (lf 2031695) (lf 1269787) (lf 1269787)) (lf 16980123821) (lf 128108474425509) (lf 3506491)) (node (lf 8338730055520019054755) (lf 1925325) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 756688309476966532) (lf 94569274638376) (lf 756688309476966532) (lf 756688309476966532)) (lf 32438613270563) (lf 1777753) (lf 1024085)) (node (node (lf 6641530511650192507012) (lf 13893058618) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 69825364451415) (lf 3375385)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 13208364209916567142438) (lf 3342667)) (node (lf 99517145063587) (lf 13758931085) (lf 139104396091597) (lf 11543085063)))) (node (node (node (node (lf 1335431) (lf 16107233392) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (lf 7449468971) (lf 1117015867454570708) (lf 1711438235534458972)) (node (node (lf 118209782145171) (lf 2031808) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 106390194929471084095537184) (lf 3424553)) (node (node (lf 53328528777241) (lf 138554572243056) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 136904835916005) (lf 3539297))) (node (node (node (lf 11074117765) (lf 13892780056) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 119311307530437) (lf 70926084186193)) (node (node (lf 12013756563) (lf 12886376500) (lf 12013756563) (lf 12013756563)) (lf 26941189365801) (lf 16846119067) (lf 140203706269886)) (node (node (lf 84628054252200188107194376) (lf 16913031292) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9224227823600260169882) (lf 15504023779) (lf 3473717)) (node (lf 8264866511433774596240) (lf 98531217821735768159698950) (lf 16846266603) (lf 3457393))) (node (node (node (lf 2751537157) (lf 10469531676) (lf 2751537157) (lf 2751537157)) (lf 97318121824393) (lf 1540282755513507862) (lf 8892402629997261095088)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 139103322218653) (lf 3522821)) (node (node (lf 50031738707987) (lf 17047347326) (lf 50031738707987) (lf 50031738707987)) (lf 16980025501) (lf 130307766132901) (lf 3547567)) (node (lf 55528088969251) (lf 1925315) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 774704907479523460) (lf 12886278184) (lf 774704907479523460) (lf 774704907479523460)) (lf 837765199746654370) (lf 53332287348761) (lf 696373)) (node (node (lf 7822230220957885309060) (lf 125356808634426) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170901) (lf 140202833862875) (lf 3490073)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 1071984270166999238) (lf 3473749)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 139104127590573) (lf 12214919222)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 1008921229322190992) (lf 132507192058031)) (node (node (lf 11879587985) (lf 13892943916) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 1117015867454554264) (lf 139105000063196)) (node (node (lf 7896026205551489900678) (lf 14228676692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 100617260679318) (lf 123710025212065) (lf 3375405)) (node (node (lf 10625756950164884652048) (lf 139654889193596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5167947781) (lf 136904835915945) (lf 3408231))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 117112149942421) (lf 111225344864161882050265136)) (node (node (lf 46730922074131) (lf 13893009460) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 68725987057749) (lf 70927023743073)) (node (node (lf 119307817394327) (lf 14362001487) (lf 119307817394327) (lf 119307817394327)) (lf 16980123835) (lf 15504007331) (lf 3408183)) (node (lf 11208532131) (lf 12101460473105837752328) (lf 16040943787) (lf 3252619))) (node (node (node (lf 2751668233) (lf 117658213859356) (lf 2751668233) (lf 2751668233)) (lf 128104447385737) (lf 122610110881991) (lf 2056419)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 9298167940976811278492) (lf 3162383)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 1062977070778040484) (lf 3375433)) (node (lf 24741763391493) (lf 5436448837) (lf 139104396091627) (lf 3506559))) (node (node (node (lf 1302673) (lf 13892911144) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 5973385241) (lf 16712007896)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 140202833862815) (lf 3391773)) (node (node (lf 14966595743) (lf 138553498501216) (lf 14966595743) (lf 14966595743)) (lf 140200551833775) (lf 1071983720075411622) (lf 3473751)) (node (lf 125906229469349) (lf 909391) (lf 9298240007368015970476) (lf 1597447)))) (node (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (lf 100616656707747) (lf 14295916691) (lf 140203773452463)) (node (node (lf 1234000593027235859) (lf 125355869110316) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11745452199) (lf 14967087323) (lf 1720445434923302974)) (node (node (lf 31337759301641) (lf 15301640259) (lf 31337759301641) (lf 31337759301641)) (lf 31339772715033) (lf 123709890961569) (lf 3522861)) (node (lf 123708011454623) (lf 97926681115943859833552900) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 89464347826477860678582308) (lf 121510330671253) (lf 132507192107217)) (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 68725987057693) (lf 3252619)) (node (node (lf 972865490711134356) (lf 15302516836) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953493677) (lf 6778560549) (lf 3522871)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 131951865233436) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 999917878962176150) (lf 1859763)) (node (node (lf 117110136316053) (lf 16644489270) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 69825498701915) (lf 3326223)) (node (node (lf 10478164982626875818004) (lf 139652204838996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 69823216705583) (lf 1892455) (lf 3490121)) (node (lf 29140078338053) (lf 14832771277) (lf 139104127639725) (lf 10469212167))) (node (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 11068532859376786243596) (lf 119311441764505) (lf 16980599003)) (node (node (lf 47832447049751) (lf 1572943) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973103861798) (lf 8265145767599913156766) (lf 3178785)) (node (node (lf 12819095703) (lf 16644866148) (lf 12819095703) (lf 12819095703)) (lf 12953575585) (lf 7584161895) (lf 3490139)) (node (lf 125906229436549) (lf 1958095) (lf 69826572574827) (lf 1695879))))) (node (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (lf 8412526040113757855876) (lf 6510223377) (lf 69826438291503)) (node (node (lf 3288473609) (lf 139649252048936) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 123709622493337) (lf 16846119099)) (node (node (lf 118208171548823) (lf 15302393956) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841255) (lf 70925010214945) (lf 3227943)) (node (node (lf 53328528793629) (lf 138553901154406) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 7047258153) (lf 3473761))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 100617059360931) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 16846151899) (lf 140204511707358)) (node (node (lf 84628054252200188107210772) (lf 2031683) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 172627285327898) (lf 1013431976714698912) (lf 3178801)) (node (lf 106113677861009) (lf 1026932878448541828) (lf 1630363545496281130) (lf 3375473))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 990910679573102740) (lf 132507057660081)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 123709890928845) (lf 3449251)) (node (node (lf 32437673631771) (lf 2031823) (lf 32437673631771) (lf 32437673631771)) (lf 16980123805) (lf 130307497681061) (lf 3522875)) (node (lf 1351717) (lf 1794255) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 98967321215016) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 53332287348821) (lf 1024053)) (node (node (lf 7822122132367603810436) (lf 116560715481146) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339638464533) (lf 69825364418591) (lf 3408153)) (node (node (lf 4228128799) (lf 16644751446) (lf 4228128799) (lf 4228128799)) (lf 140200686117051) (lf 128108608643271) (lf 3440973)) (node (lf 125905424130211) (lf 15906611405) (lf 139104396091565) (lf 11543830572)))) (node (node (node (node (lf 1335443) (lf 2031623) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 123709085556881) (lf 140203907735787)) (node (node (lf 10805715081) (lf 12886310956) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 1008925627905638552) (lf 16980599021)) (node (node (lf 118209782210711) (lf 16913006716) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 106390194929471083827036192) (lf 3457321)) (node (node (lf 53328528777233) (lf 139654083887216) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 128108608659625) (lf 3391845))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 119311307530389) (lf 70926083956785)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (lf 12953542837) (lf 15772459235) (lf 3506485)) (node (lf 1335331) (lf 963883583311200390) (lf 15906726059) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 1540279456911376406) (lf 1085498367919390896)) (node (node (lf 117108525670547) (lf 13893025846) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 139103053717709) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16979959965) (lf 128108474179749) (lf 3227973)) (node (lf 29140078338083) (lf 1925339) (lf 59930162339885) (lf 3408255))) (node (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 5973401625) (lf 16712007896)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 123710025195679) (lf 3522841)) (node (node (lf 86441664369572614550798358) (lf 126458870415456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117039) (lf 1071984270166999206) (lf 3359063)) (node (lf 95119098552453) (lf 663631) (lf 130307497500845) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 1080978823360118928) (lf 140203907735727)) (node (node (lf 14027071633) (lf 116559775957036) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 1794139) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465886920854) (lf 123710025179345) (lf 3391789)) (node (lf 106113677910173) (lf 6778691653) (lf 136905372803301) (lf 3424615))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 121510599237829) (lf 111225898279995991730552880)) (node (node (lf 29139004465171) (lf 116560312827956) (lf 29139004465171) (lf 29139004465171)) (lf 62125695672337) (lf 53332555767837) (lf 70926889525345)) (node (node (lf 119307280507017) (lf 14362992726) (lf 119307280507017) (lf 119307280507017)) (lf 12550840493) (lf 15772442787) (lf 3424567)) (node (lf 11476967587) (lf 12101532535097922191368) (lf 16846250155) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 123155772080156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 792726454291169416) (lf 122610110881943) (lf 2056403)) (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 9298154428528259072156) (lf 3211535)) (node (node (lf 981886983952629915) (lf 131955623329876) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576148527) (lf 1044961022799544484) (lf 3408201)) (node (lf 55528357437477) (lf 5167947789) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (lf 26941055131685) (lf 6510288921) (lf 16712007896)) (node (node (lf 47830836387863) (lf 139650460008506) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930791) (lf 140202699612375) (lf 3490077)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 140200551833759) (lf 1908841) (lf 3490135)) (node (lf 125905424130181) (lf 1712335) (lf 9298226494919463764140) (lf 1105987)))) (node (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 14698602707) (lf 9372026984762366017742)) (node (node (lf 10134659219) (lf 126455380754476) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 14832853203) (lf 1720444884026638398)) (node (node (lf 31338296188949) (lf 15302418532) (lf 31338296188949) (lf 31338296188949)) (lf 31339638497305) (lf 123709890896033) (lf 3359023)) (node (lf 106113677893785) (lf 125908377247941) (lf 1117024664621465828) (lf 3391851))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 89464347790445215167578120) (lf 990910679573217476) (lf 132507192107185)) (node (node (lf 46731190542357) (lf 126455917625396) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 68725718491165) (lf 3350935)) (node (node (lf 972861642219094152) (lf 15436734566) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953493661) (lf 13134568226422339960868) (lf 3359035)) (node (lf 12013854883) (lf 1695949) (lf 59930565189677) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 16644276252) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915941000) (lf 972895731106496662) (lf 1728691)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (lf 12550824099) (lf 69825498701911) (lf 3490065)) (node (node (lf 10478164982626875768844) (lf 123159664394326) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216705567) (lf 1612349146718330950) (lf 3539273)) (node (lf 55528894341157) (lf 15906513101) (lf 139104396091621) (lf 10470088732))) (node (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 136904298930391) (lf 16980598971)) (node (node (lf 87421443301523) (lf 1695936) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973103861782) (lf 9371954918371161129118) (lf 3277089)) (node (node (lf 14966579351) (lf 138553766936676) (lf 14966579351) (lf 14966579351)) (lf 106115624206496) (lf 62129454243881) (lf 3342687)) (node (lf 6641602578041397330052) (lf 1712209) (lf 69826572574823) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268257dc3fb07ee14a23d2c5ff0ac9135e1df83c709ad1b6e3d286da94bb184c52e8ad491ef23ac47b84df11d12be61c7855a95ef040c22e4af58052155a522c31306220414522449f893e127422d4af381de0c5a578c36b06d2020a577c1df03a621f2508c2c714212bb635686ab07fa19642d98311044a1882575c37506ee020a574c05f01352b9e16380828b9b17342e4897a95cb101431c4ae38a5a15b2570c52d15a92b7e3f7808295bb03bc26c845c95b716d41374ad989b6112a3a7c7b50e9d2b5e077844e8da71ed43694ad58c2615b2569c57d07562b461d98acf88961dce10387548d8f1b1c3b94acd8bca1a523dfc45f08c2107c27f46c58d1a101436287be8273023c012813900c12b2e54f873302552b264da8708958f167433b47658eca0ef2562c1db0b0a0912561c4c5095d2afe20383b8861f0c3c12482f2957b196c2ba4abb85e6197c2214ab78f0a1442559c0f501e226aa509c20906291c3e509870e955f11fc3394aa7843a27ba54fc0f905fd2a5e1d58562951f06342884a4b88ee2a9a50bc4850ce526a623b8a8e8ddb285c37646e98f6e1ba2377c679153e19e44d4897715422adc4ae46cf8d9e1bba4d4c679157e19e44c989a9110e2abc2cd866b13011b5e36b807093531a3c33c8abb107e2acc550895d125e253452589a9073e260423b8abd157e19e455d883f017a2a5a4d4c679125e2534550895d13262aec41f8ab30cf626a432b8655087e1114232847b016225ac02a8671157a26044f385590b2e26240e382f1131e0eac4638a7b063e2b06174899f0ead2af602a8abd157f2aa44634abd83b60c7c395c2e90e5604b2557c679155d2aee33c8aa1156a257255cc3ab0abd2ace33c8aa112ba2acc41f8ab59372264a559c6790cf624bc4a68a4b154225744d48ab512ee060c5598ab7890a264a55ac18d152d2ace32b852b07b610fa364c6c90e1d0a5614a82709563089418849b18cb2003c04f89b1062a0a8c1894aaf8ce2264a386c7b70e190f961f28558955b162c2aa4aab817e2a3a554c34112212a9e2028510954b043418a47638ec60ef2550c67915422442551c70f0f5e1baa550c3410cf219b44634a9f8ce6264a54ec10908bd2a6e25b842988e20e5c2144a9982120c4a54bc863152b0d1c4884a93890619ca547c18d151d2a4623a8a8f80aa04b2546c48b0ce52a2e2c78554951304cc12b4a878bd61552542c21d06212a0e1cf85589503083c1ab82fc94ff1e2c3764a658a5a163c5324a7d94d607dc12d85550aae0f8c01483a494f7162420283b894f3042418a4a7784260bf253ac435074929ce1098581048129b62628a6c8edf13242428446840f1f343b742018402001c1034a71834e0b1c1bf4a6f873e10fa536c41b088929ae0fb83a30aad29a630685330ad9299e082808294cb079c2aa4a63857e020a530c5d30a5e154a52fc0db0885297632a86a8945719e45154a5b859a0b040414a5985fe0bf407d8217042a26aa52bc40b0c7106860cf81a1120929561ad82fe94a717fc3184a518a62155237bc76107791b2e36586f6949f078c12b4a4d8cfe1a144ca4a1d89be1a72362c6c51439292e33d867d07a129261b78371010527de12e81b504bd1e4e4fb8792948f0d941894a458442020a521c66d0cce256a520c8c30cda256251fca29147b22dc51dc669117928e629685528deb1f0437a4a378b7628d6258869494670ddc1894a3187c60f8434a4a2f844a096a516c6790d2928ae30986a8945319ac513c66d12a52896342832c9447087416d83148437086c12b4a218352122c0a04a1f86da1aa250ec7830a21286e1108a1986d20c5a50bc78b0f8d0a663b5850a82e70a640b98082942b0af4110825c94271b2439646f98d9e1be238cc7af0e311c5e38b87a894230af4041478f8f821e3a507c41b08811b1e36387848e2f1f0438b4a0d81a228224f0c5110ed727843b54915922a0052505c7ff1266020a504c41d015d238e47187ef0029281e164825c940b16343374a038b3619da500c69913ff1f2c3c049fd93661c224fdc47b0ce527e626c873d8e7a1134367877893ef1f343d349f586b61a724f9c1270e671ccc3e686e493e301c41de86d70f761d824f7c311062a05f4089442d8cb610b42ab49ed8b2e19ba4f4c48513d127964f2867693d7165c33849e9899211024f3c58d0ce11e263c5878893cb153c22149e38f7e27863e0878293bf106422f49dd93761ea24edc6330d3227663e587a68f2f1edc3cb49d78d9e1cf24eac3a30ab11f2e3e687ca93a71e5c3db87d093a30b4418941778cfe1982053c177014e04424e7c4df0a1927363e887378f6e1cda4e5c7d113931edc3b949c7883619824e2c2130ac11cc636787309387106422d472b8e561f0437349c186da1aaa3a9c0cd083a110236ec7530d7f01c435f86dc937f12f428649bd808e026a4ddc7c10f7d26e62448672936f108c33049b58f9a1e4a4d9c7cd0e6526c600a8231013e0c52101c005001e080a4d7c59d0ce126b60af815d00d205240a389ab800201c435c87bb0dad1af623286728d77000435e86ba9353131426783d0934f1f043b549a580020ef435d87b50ec5268e264869493431ccc17f499f8f821caa4cec593044a09721e6c3cd0029266e07c846d089d266610b86010ac1100e20184bb0a21265e25984db0a19) (q (ReplayFast.packedGroup 6 0x17b44bd470587160e3433046fd80021c120b4c16702d21a720cac6fd03292e2e2718b8a97430d74301869a972f21d45cb4b9f8bf215ba5cec7d30e42157a5cdc34110d92e663368876972f002400980110ecd2e561a38840972719a44bf4b91856a2e425a3c18d096e10145a34b91867a22925c7c17f02252e362ff869897170d7c34e4b89868224324edc57f0bfe276a5c3c14509b212ba5c2c9d90c652e0e2fc86a897030d044804b2791fe2c9a5bfc575127d28960048a248e1f1c3c1224b7d83a62cca5b1cb6308bd2dee1d485f90ad92cf62de8b3c96f302fc25b8aab0dce269c2144b778bfe0eac3ce855e96eb1c4c3678b7096e717ac2ec8b2b916a2caa5a9cb5305e52dc616882450486071c10482f3062a02c4077812896df16a43104b6d86220c540be8b6b813e044a5b4c8cf0026002400887a096cf081c3724b65862a0a8c0da823096c7043c27f845a968f2d1c31b4b618f121ec25adc2d103d607f43cf810d16b52d7e055866096bb0ad44474b5b86260c545acc2a304612d5e296858d0aa92d561188b53801e2d4600380e6969f15b42b882a50c452d3634c89cb9396112a5a5c29b0c412d262038401166d2d1e3d887890a212d162ff869a968719b44ad4b418eb21eaa59fc33f10c12cf62e58b36925b19b44964a75801229d2490c00912412cee1a3885e96730d144514b3789ba138c4f84b3380aa2cca55ecabd08c506ce13281b2966b0acc033827c966716241224b3180221dda597c669120d2cb61a388449657004c00880090f312ca61a6884a964f004c00880090f3d2c96389875e9647083c3018b2185fa273434d4b1f8682207c58ec66d105d2c6e38f86ea958716443384919831a12dc239891915552ade53b89fd047929d6009801111c5289600980110ef51b0e02a847714f503160628069073201340ea86c29363099c1de492f8682212a496c8e111ea0d04455492989b21aaa492c3411175248600980110f59247e13189aa923704a43998a54923310143748ab6922b0ad431c49138c7223ee38687aa8dbb082c0e48240870b0fc436e8384919b163429688b18aae15541f183a491271644337487180ea0b3a045c067080e022a427c1d7048920a6439886f1355200e32b84408763186429985b887030e041d889aa8fff14bc33047fb85b20dcc51247f985c20b7c1e547f787ce0f8c22247f580b6026a3efc143027611f408b47cd8cbe11123e0c38708891eee00589b0802b203400a47b790061eda3dac8150f691ebe3ed87ae8f5b20443d647a18fda1e823cfc7f30f3d1e663f587988f731ffc48a478b90021e2a3bec8090ef91dee3ef877a8eef201c3bb4769902e1da23b3c7e30ecd1d763f3875c8e9b19f4561474b806229d21e8c7fd07a10ec63fd874c806b00d43a54389808a0e221c0c7f707010ebe1fc83ae875b0fe41d8438587e20e141d643d18ff20f42009c01307a1002600483d0802300441e84015924a00523dbc91b00291ed649680148f5f20a400a47ad925200523d0c8cd00291e7e47d80148f3322c400a478b923200523bec92100291dee42780148eef247c00a4769925e00523b3c87100291d7644980148e9b244c00a474b8fea00521e5c3cb00290e261c4801487030e0400a438b871600521e0c3c100290e1e1c38014871b0e3400a47498e961d22378c74b0de11c1e3da87068def1eec37b40018f760002038c7b900e10a4e3a68292813b1d3404e40238e9a008a389c74d0e251c763a6871c8eb31edc3ac47038f821c0a380c7c10e011b663e086d88dab1f0436a46c38f821b0a3a0c7c10e81126e3c5849a81171e2c045475b8f161dda392c78b0eb91bee3d786fa8dbf1ebc36f47238f5e1eb2390c7af0f311c7e3d7875a8dc31f3437041b38f9a06ca2d3c7a10b4d1c0e3cf85a689371df424d47018ef6126a1ecc76707b11bee3b483d885271c9414946e38e420a4a370c71f05251b7e391829283671c040d946d98e0606ca0b7c6fb02dd0276371809c8dab1b8404e408b8dbe022a038c6d500e11b3636c807080471b3401146c38d86008a360c6c1004526c600889b0956700e45594a7d801229f21dec3f507792aae2388aaa9587106c5614a75870e29d210cc03b043118261fa86088c170fd430544e987e613a21cec3830739015e01b8056875b00f41d643a5870e0e92031c03f00c5018601f8060882f0fdc20b441587ee1052209c3f70825044e0208112822f010408b41118082044208ac041022908c602182308c430ff4310422f808608ba119c043046513fe1fd84fe884b0e2c21243a7870e0e9a30fc3fd0c3d188e1fe86228c4b0ff43124539871a14e2280c3fb0a0113f61fd84fc875f0e241d7462787fa189a1d8c3890761019601f806495b70a8456d4139807e04e2053c041014d2c662ff85608db70db41bf46b98db601c2000c6b900012c5e02d82568e8f084c120473f8e9a1d1a0b9c7cd0e7d025604a8172962b14c40e24761821a0c4a1dec3bd0c121d843dd87a287d3017c574814307d200ac0374b13821e0c4a588c6590d552c3e250849d0d552c3657686ab04422c2e32c83109613002c0208003007e03ac09d4adf91ca2b7a583c81b03b620d2582c3dd07ce193a581c1c1160306fc3304aff89ce13944f846fd80e21b543dc86fc83e307c42ad4afd8c321aa24d0c3550f9a) (ReplayFast.packedGroup 6 0x155a474c66b11da19b447388c910d624b4411831f11ee23c4479852d0cde23bc232847b090a23a447583ab00aa2ccc5928a7a909322ac33588ed0cda239c33388f50ede232442486c4925b1dbc362892d115619b447380db019a238a496c76f0d8a036406588e291ef24b446488f30ede1b143f788ab0cce19ac47a88ed0b2e177c424c84911ee07fc560c34511c123de3f788ab0cd623b44798c150d8921261d1802f0ab51fbe3b786c501a2038c471476f91e630743b788f50cca198c47388ed0b1a165c47788f10fde1adc50b88ea8fdf2384464886b0cca239c362866711560374411805501c2212419e888d13f619cc2e488e908ca12141d588eb14f612f45e7476f8fde1dbc47347ef8fde23c460e86c5180e22ac33588ed0a622b0447b8433087a1a442ac81b90cc123de2c688ef0d2a195c377867911ca17fc2a7843f08ca11ec24288e911d623dc1d586b516992b0660e88ab0cd623b4003800f0d8a1a4c2a589e5083610fc2448ac101c9307e18e80f915451fbe60e85970fde23b260ec67111e52a0e2268b67024d232646488f294eb106433048e591ca19f433d89e5150629d260dc2d5154d2326338859b1191300e47284c51805306633c8660982f06340934c158ab610ec33a46c58d8a24b6473866512591dbe336876e98271d6c3cd4c1196b22742607c59b0ce130362c3805515470914551812a97ff301c47a49e98e3e1e1a362c6c5119323b433188f50fdf19ac3b7cc0711551b1647987ef0d8a22ac33388f50ede0e3c1d18bff0836131433e89e908821194244847b104623a41d788c911de30345d888f0981b23a41d588eb080a15f456983b309b223dc3aa89b513f32f9c35348c99156199c47a867d0fde14b42c685710cc208240df8bef05c62324056831b01f212bc4fc830097ff23943b7839f14ea1b14455866711ea19ec4f288f30d2a10dc3394ac1868e23823b7c6c51156199c47a88f30ede29b447589e517fe15642a981c70b1a165c2cd88ef11e221ac60684d11092303c2218465091211ec41188e9063e015405e83ab158229ea607c42b0ce5303622286570d292ffe53688e50cb614bc601844493cb23942ec85eb14e91b1647987ef13ca1b142428aba8d8b27943f788eb0d8a2aee1798abb05ae0b545ff46c591e61194244882311c20cfc4248341067a063447a888d13d612f447886b70b921b12605c52d0ae127964f2833f11c1279660388f5109223cc0fe81eb11c610740fc89e511d612f444681f510d627ec4f388e911de302c22184650912208c02a83ab0ce2165c47886b70b9229ec5e7cbcf0d19302e2a7867093cb12144f24c0786822382602c65f0881300e2678a7497ff0e8c1c3432d865a0ccc0aa4b9390960d244474b9188f6270a5b8c2a314c70a9435442cb8596298a5aac66f0b220eb2239c47317251e96168831088e708d4239842702b20464334897f0b1a261c23a87a50eb6243c33688c5155e25a41d5844f01de03e446f82d11802274418a836916a91e9633687a4948f0b6452347a5921e23143cd866912fe11d42c68987180e26342398577155e25a41d58b710dca081c22780ef01f21e9446f4b7192d21c443cd8c07131a02fc2bb8b710cd225fc2c6898712d20eac603898d0aee0c7446f82d10ac6157c10485ff17fe0c423d2c2d113a20c541b682090f4a26525b8c05508ea04a45c880f916e2237a3b5c55d0b4111ce4ba847311be1dac5c9c8850b362e4a3b5cc07131a02fc2bb831d0cd225fc2c689870426246402a89a90dca1bac4da86c9048618ac4e2447392ea301c4c684b7031a11cc05f876b110a302c6018c0496cb2d944e84c0185a22f5c4e88315036a0da4118476b931a11cc2cd897f080a10a43b58c009817301c25b818d017e0c7c462890f05a226342398055080a30043c0878d0f061f2c36789a7024a10a4077897f062616341aa836d130e2654604c6b51689301e2cb8b92980b10146004c038f1a1b3c5484c01931a142c28884d90d6a243c4ca836d0d561ab432c85b3062215ac152862097ff0db44ca4bfd82e204425fdc21314ee15945fcc7210e712fde01883a697eb02a408b4049809202ec0964a6795e20c44189822d14cd2fce168831497e304244ef4bef85b60b741c34bed81ee03cc4d54be1863a2f825f5c69913b3276431846e98dd21e125f4c7230c712f9e2fc855e97cb137c34c4b7b840e1f2c2258b7b0d312f8e18e8bd097c301542c0821314e61b74180824303aa0acc5594bdf8ae215b45eec2a5045d2f6e3ad873a940328042844bd9908a0d0c4444bd785a20bca3b6c71f0ed92f5618e88ca97a70b5c16a87ac97a30d6c50e89cd153d2f3e3ac87c2979b0d6c53b89cd16892f2e1ac83570d992f2621182d70cc11846308864e8c131e8c3044bb781ea2eda5e3c60f0d021a9a5e2c535045615ba5e1c35b0d352f06405892313e12efe1b68312977b0cfc19e88428f430b5c3d0441f883e19825ddc1c9041608f25dcc5310ab106c612281b104852ede1ac82fe976b0b441b683109767252c009800900221ed25d8c5df0d292ebe33d867d164d2cc65d78b30942703bc50945e78bce17c45d64baf8bbe17ac5d6c943002600240088014966325ec49e85e5002600245984ba38bce2e8a5d5c8a10bbe22725d4c18f0a212e9e01c803702552e961a08b289747))) (q (q (ReplayFast.packedGroup 6 0x22dc4fd8c99075633443cd855f0bf21a9c27e83c3079e13142f9869499a30eac3ad899a91db17e44764ccd8cd622a261bc4850cd2328224cc629050619cc6618499057a0dfc6668679068e1aac28c8c36999b19cc3388cc311be0c6c462833f186e21842428c9588e6256a24cc62911de333433984650ce215dc34b8c950dde2934340868310262524495898711be1b143108bb30d5a0f4c26c8cd112d20eac07c8ccf08a217ec30087790eea081c39f871f0e421e04334856312b60bdc50b897509fa10140b283b900a2048c4f8850b09320c92668c94b0ce633443384c958c5223bc666867308ca19c42bb8c970d561aa426c85f90c420f141e785a9192a261c46f8ccf12d2334623d84fb12b6020c23982c710c202241bf4ccf875603e4611855e992b325c338857711de19cc34a8347068a0d0428984d3193e27ec27e8c9900ea32541558cd106362364667888a99a322fc4448ccf880a0eac2e287930c6933363f68815063630ce1a087ea85070db41418ae78082010c18b428386da19cc6668aed07f619c45738283011230cc1bf4ccd86da01f450d8cb70cb20b74355845702252b9e3398aaf15ce01f450d8cb719230b740894ae786da2bb41fd851909ea2b9c36d428386da30dc57683fb050530de03b807d057a3242141c36d0ce22bb41418c33858e093c041817f062d0a0e1b68aed0ce619c41bf8b11010602341418659186630da141c36d06fe2c4457688ef0ce619c450f8621078a0f3c2d485b509fa11ec22b84d313a20c4c18b869505b2092c141835095ab11dc4f1c4050d6e278a22acad50c260ebc22a86a69987330c41e8cc999922092665c7930c6133266078cc7906a0d04335881e998b1aa4353818109f9330e6078cc18cc620d265fc1e503e60e2a65ec44308820f841d34cbb8016000c006879e99730104021831493c7063425e851113c61a3265bc22106ea0c4265ac259004e0972553c2db154d2a1616d8a849967107404f8444996307dc12f4caf87c6194a656c35b143932ae25b8ba49953199c653c663117932961ad8b449947110421f80d1070d3286468831b116d327e45d831b11a932761b786170d51326e07c835b191e273450e4c8b85ba322a64cc8d3063622e2645caf11915323664688ca9917322c0414c9787fa0fec3534c95810629241bf81750d551bb637681249927236c18d88c0992306b41bf4c8f86b60c12646c8ad06362092645c10b0625322616d822b0629321e436831f1049321643683191195320e16d8388990325dc4ba86b112e131fe002800f040931f612c809104b5031e06380bd105d2a9616e8aa4944b14b40fb81e7071215c2428c851144931ee1d5846b09be223263ac9470bb217ac490412d80aa11dc096441f8d06107a1f2c3eb07c9108e0098c748143108c05084ae98f3004400480e498ef084c62b4c75802200241e882e30e0931ce25984dd0a1931c6202850898df0b1c15e8af1010631b6082831698d70424634c47d13bd319e25984dd0a112c2e1b68b0b143d319630e836f0d51318e082814098c3050c0b8813e8347162c51c40898346022262fc2c904b1065e30685330add03fe07f813a8113065c0414087810e022431c4b0f893a2c3c46486a698bb006c1ce4ae18b162b8262dc41908f611024d5cb1b1849083e107820b135531660bf811098af03e42378c538756314c2274c5597f2158a629c77913ae0c0252ec59114b93146278845b08c2195c210811102fa1aaa52ec61314ba2b542b98535189f0a8c11749ff8d3a27fc2864c4d883211ec5c889df183a05fc220849d09fd2e165c2869a968318e45a083ba989702cc35d4c4989e211fc2304b218ae215b410485f91641311e103844e988b14b42988232988712d428449d38bfe274a3b9c77308a131062258508987f138426d89f093f313644fc4c3d86da296c3208c3b943e1ab4519c65902fe28ca61cc6ad0d0613f261bc6590d021a0c189831109fa044c356800f0ad608c42ce8620962305c40ba8b10986b1c7c6124c3388ae0c4a5a6c4e50bfe0eac5a64c31804a00bc12d4c2f805200cc12d4c2d880a15f40764c2b831a26fa614c5950ae51db63b683ba984f014c2048c25168218da4e9cb4513a61592612c57d07560ee2225c6c708952c662bc8b1896232c441894c2398261142610c4050a1d27ce4f982fe983b117c22d817f013e044260acb5711eb23d42a94c0388b215c25ffc3b30abe26d43aa4bcf883210fa560c5330cc1294e06d8443005204fa4f2c4c5088124b62cb855307b6194c324829b0c4d23de05e89a891eb00cc1d248ef8b2a19c2476c4d90d4d239620285890c6d238e3778a1e8f271e4c2af48c986de1882446c55f0f361d6c22540ed8d6a294a074c0e9000a03b2435c6b51231212623d866e8fdf0c0439981288edf0eac22546c58d8a1fbc473866517fd1b1645586670cda19ac47a88e711da212436286550a8214bc60186948d8b22ac33588ed0cda239c33388f50ede232443586c511de071c0e988e5111a17b42ac8031086a238c051866091df22ac33388f511de2b0444648ef91562324435892d10460c7c47b88f10d8a02c4475c2b5166623a6385899f05d12126455866b11da19b4473866711ea23dc478876f119221ac362884913ca17b420d867d111a074c15a88e90cc2028c47183a3005e) (ReplayFast.packedGroup 6 0x15844da87970f4e1f440768637174201c43938b3d0575016e408805b04ff0eb45c187ac8053261419086290d2e00a416d8a8503ce14c41aa81c5168a09843eb873f064500a6552894710221eb40fb827315e20c5c08783110106197430f802884e70b1c58b402983ee0af41b482a904ae00a42ac85af04fe09ca30fc1f70c4a187c15e85a904ae00a42ac4a15928e2044112852d0b1e32845528a150ade1eb45128623185e16a42ad4cef81be1eb2676c36505b20c42671c85f0cce0d1c4c841ef83de2c5a66ec53d1185328654281e718fa2bc25cac58f18151ff618f88c28a7b14f465087fd172a19c42c6887f153621e44fd8b988b4315742d08670972b19ac43e4b63972a22123fecce31942048c2818697181e3374514847b16c601043fe804500f21efa675c97f068e2162674c345112d339e335890699af197c1858462942b285411082bd19ae009c12c4ce391de338c09185030d2e20244848b6312aa339c607897899cf101423b86b50cca27844c3834710b5338e4778ce31941339654d890899c719c42cd8cdd19c319ac4bc4cdf868a227a66eca9b0cd625824f7ccb913dd336e2bb8670982b14b42b68b4f078a16a460a4cd9808a0eba66bc07700c2285266acaf11626020a669cc7d00c2096a650cca1117a048c29e886719a61fac20284770d6a140c34b8b63116e19944f088c5108a0d1c4564cd391722a6c47788be994314f45f4cc0f10cd14f629e867096831e24610453d8a7a0c7c5a08be5917e279c6544b41953622e44fd85698cca22da29ec31f115a162402a840508ee048c35a88c50ce6335c45f89e7117a14f432c8cd30ad20c44104805508ee0d1c422818d13c222dc23d88b9068a137c444850f03ae1e34389823e8ad30d545f485688a7b0c7c09188ad118a335c45f89e7117a19cc2c4805508ee2f942fc8be90a7a0d546698569880a1ad45a08639072e1e9c45b87cb08f6287445c453d93ce22f45f48589080a1ad46698b410a7a0e5c45b453d99a61ad44f388bd17d218e43d987130ce61fac23d88b9075e137c2b4865d0aea082429e823e97d31714650456986220c4c2b480ef0cc210ac22686950eea16ec5f44be58ce60c7c456858900aa101423b86b519aa1e9c3d587cb0eb20eec1cb88b708f62f9445c4cd7953622e44fd88b70bfe162423b86b519a62d1c5964cd591ca334e15a8ca1868a222264cc2c700b6097a5b1c849083211ec2cd8595075a2e445b183c3093a316c5fb843e8247048c0e8c8c306362372091c671080a11dc6688119191a1ad42cd859502462a6c64c8cd30636235c4fd8ca10cca27840e88347108d334e668859502462a6c64c859b080a11dc08c8c8d0d6a22f44fd8ca10cca278459681d099a33344454831d10cd334618d831f10d107460e888c4998726bc0158c8d1222242c4778909181e241c655890508ee101435a8a9b120627ec480866313c22ca6594890e995719a450b8900953715f42ff8c7a93c3063425b89e1017e2a6a649c535043e15ba553c00f154d2e0e210810d08c5278e203850e8d8f1b1c22849a78af62a5a36cc1f30b4f038c5eb4499880e0eea214c3930736269217bc31502fa0c420e8c1d110790a0e4d38a9a83a30c6c46f402b935e07440158cc3131a0bdc141834119250bde015890a85330bdc2b141d18056303c4d780478cc625ea015cc0f008e241c331802a808f00ac3148cc30506011a091c8bf06362362023c6730cc6011a090c21504ca07442b186d90f29047e2fd82670b4d011e60788d7063622f419e889d0b92119419f885913c625b4242866512a500ae3148cc3181e00ac4bf80470506235c1a0831b1179011e6078907005719cc338857711de330c6078047093200ac646811f1206232c09085171209048648483ab0cf211943148503091e048409186a70bf2157c3cd8cd11211048e26c84fd199e06045c1412187860f3c2628695069617ca08fc67308ca19c42bb862908fe11ec22984d9120224146558405023e048409182990851047e20283970eda0eec08f87590f0a142a3b6c397080a1db421444538cf21aac35382a719ad00ae33c88ef0ce618a46078cd319aa0b440158cb708fe11ec22986a719af18841e283cf0b52335a229c67308f611fc168867911de303c22b84f708a60c54330821d0a720f142d58cd7869a134c34a4cd58ce6240c23d8a3e99a718a4224802b199b19ac4564c37890a241228bc48504a319a448040a58052095a015c679192e23bc3398671181e0b441a5802b05e60d34125825303ca07cc12a8311062a0ddc020811315d602ac3308539078a0f3c2d8806f0d4e145c27e402b85a232dc33c8c9711de19cc3388c0f186e0ddc5b5831500860874128824f15d6029438280e30056123c28b86a70c420f3c2d88c9f884a198228bc5190a2e026a052c67901a2029424786610a7216c42d586a70a261a5261bc2d1196e2744576817f16d5126648780478ce61194338857711de18a46618c0f050612641aa837106ce30dc40a894b130e237c524831b058e231419f886108e6256c4fd848512d225d41d580f9199a011c62a81150412327c12b4c5598aa0c12666c405075630943aa82071335327e0f281f305e20bac3da8a0902ae0f3c3418539138d30de4778c0f0ce60d141a08c37199a0c6c64f88bf0cf219c42bb86290cd2)) (q (ReplayFast.packedGroup 6 0x2062eb83fd0d6a135c416807f116a02041fc83c707920fec1df8afa87fb135c416805508ee175c1fb88cf00fe22d404083f9078e0f241fd83bf07fa25343568c9706aa19e45bf894b0d6e2b8c49b8afb972224cc48c8d2495c70f1c1e483bf01f232f40c68d24927f2f8c44ac32f0d890fde1fb882d09af2bec659893887ef01fc45a83c707920efc1fb8939067e21440c683bf078e0f2403f88b50ce219cc19f88511a3225342eb83f712721ad4232857701020fe41fd8055123224cc5c88937067a137c44a8c21056a2dd43c643f79a32253403f83f71169020668b882d063a23fc4678d1b00fe22d404089391a2e20b447f831d119e0fde02a83f715c634821fbca17155e24dc23785d7127e2ddc36783f70306348a1fbc3f707f6149c1a0833f09ad348e50b8933078e0f241df81a510a202fc09280ef06fa274268bc08112722bec47f40818102233c18e882d196732cc4dc893299672a4c49b8cb3129a325c33c8665129532ce2eb8a9b158b24fc5718cb2810301fc45a83f907f619c43398577010224dc5c88483126620b447f8d19129a2b14659c66912792b162eb86b5078e0f241df8ae3067a24fc44a85ff056a2d1c69240818102253468c88fe8103137c2eb86b500fe22d433885770ce62a6c49f8ae3127a348c2eb840508ca0f1c1e483bf105a23fc19e833f112a214415a85c5031a18e45b08c2080ff01fc18f8d2a80ff34ac339807f00aa233c0408ac51a6224fa562c0f908ca345c109893301821fba040c3f907f6020203fc3f907f601fc040cd29126d01fe3398119158a0d546938235010201fc224867119660b6c16e8113062e08c4698cae30cd624f2659c577046a046422484650bae020403f83bf06260c440898209000a003c1188ae3127a0e9c0ed80550cda09044998711090a32cc3c4893909621ad426f8c709a5b06f41174ac587f20fec5628d29972234a2562cac51a5720b44dc8d28958b349c2eb89371a5624e454d893f15c624f402a846d09be34b447f83c707920efc69887d70faa1c4c3c48ac518420ad40c6889506862142698ca1d126d34be19a86c49a5b349c2eb86b5127234ae50b8d298cda24ca693c94d192e19e4333894a95c716345714afb89162bea690c93d142e3482692c33f10a1175e2eb893d0cc6252c47f85d7127a0d042ee4d239372348633489329287198c49e45d7928e175c4a183f707fa165c3244d1f83a60ba25bfc65507f20ff4104821316fd347623e89c29a3734644a645d78bae251a68cc3fb07fa344a57dc1a915f5175e4a185d713d624f268bc48911e620b22ebc3c9077e14ec2eb85f70bba0d0447f45dd8cd622d22ebc943078e17742eb4d15863229da2ebc3c70cc6175a689c36d0d59344606e8aba95c70fe41fe8ae298bf16640fa8c5e9a1f0c8c3a0873483c7079c0f185f29a1b212466c4d0b8cca198c4a94d099a02242a683c953018220d2682c31911b93406358891095bb2b7434e45db8bb63402681c41919b13396482890b19ca2442680c5ef002533fe47988da99fb120c66c4cfb80a62afa67cc35b05f933de1d187cc87bf19441ef864a8f430b543d042918d3a0a4434c4cf58ba615525b4c5d516d12bde2108af699e71c141e683cb0d1133c60ec81cb0d7531962b9856d0caa14d450f8c65045d33762398860909f161c4274cbd82561ccc18141118832270c60e817f197a00140884ccf93f6256a5cfc209173d175e2f485d71765330e32d855299431bbc645c4c50d2930fe02f813a96ef15f45bb4c278572309a496c5e112592d6e0fa8b5a97e301445f8476d88e21db2587c683161d2f060068bc0985f16046174c278b12309a5a3c475168d2fc623b8bf088530e0c2144c1b88de333a3b6c5830ed92d261f98b48961f0f3c58749f3863627ca5f6c3f3187d083e01d820e95ff00e45f6438187e62bfa01ac03507012cde1f98b3693c311d44f04bd98016322a5e0c00f18352ef64a08bc08117063c04548298fc220a2512c58f14492a9e0068aa696230ddc5884b55808a2d523ddc0050f7507be16181ee975704646614aad8a5a2ab21c2c03d07091ff63fe88828347177c0d145e7977a2f622eec5dd0bcd2e8e5d18baa87631a041d84921928e24821d6c045075931860de8230985f29cc59283b897e3101c0c883b916372c6c0954b8398c2045a59ec6b70d192c5e07c846d182d2856202857d076523ce18e8c768e4f01d402f81170281187e09e813f011e018a2d7c3ab08de049c62386e48a7b2a6c45c43db953625821d7c3db082d0c864ac841912cd0aee232847708d611c441d896717e2256213fc3ab188d00a629e8cdd121a00a447983350247199c4c840298a7a337409187fd110619ac4be802904fd0aa616e87ac84ff259c40883af1536261402dc225172900a602d853d19ba048c3fe88830cd625f448686b50c521a5c08c8a15130a00a42ff8b8d04121f4c390857d0ac1016e66e853d02461ff4441866b12fa204448686b50c521a5c08c84d909be259c50a8029043a016c0fb827e80b714f43fe888302461ad466e890d0cd625f426f896702321a5c3148a150052088426c89471022016c66a83ad19ad016e29e87fd1106048c35a8cdd121a19ac4be84df12ce046434b8629142a00a410e8209130a17fc27184d9128a203c4938085058e016c12f8577080a) (ReplayFast.packedGroup 6 0x155c21682df00793786343866091ab257c46a88f312dd00f62d486610d0e31ba01bc03d006e0ee256ec7cb13662b7452a4ca3919e328a6efc50f13d20ee26eec47b022133d62978cf49b0303346c04ddb9bae1d4c3d64dd9844e0c5a6ebc3a301b6111a6eac5ff0afa157a6e9c52d0b162ab42a98d35006700cc1c34543887e150c3304dd198de10fa107c04d041d2da62f28b689b9f2a6c4184b2381b207f41794a598012004c382411f8b7a047a01cc03914b10d861b08b22939b0d6c4e64a538832294a04ac58f01292f6616d8bd89b4314b46d04dcd8d66287261fc1a7187d0c0e26483029a5b0a7469647a185a21e82618c041021e020a53ec59b03ea334c6188da914f9372e2d5853890a319ec33e8850925b0f144964dc991e6235a6e3c0550485371632886530baa189a6e1c02504ad37065428d28986330c46694dbf841208fa6dec581110536ee234876e982711a41d5844f182615926a9cd53110536160fa8d84973f26cc3e58cf9173e1a6a528c1eb14a136e62f1865296cf1084086845c8e07113c5b3812884d709ac3814c11813e30445524db79b3a21b26cdc59b1b3536d641282e50052321c4858db3935e24326d8c9af10d936be39086ea87c32ec41f081a29b5b165411282589b57137434e420f80a6083a6d4c65d05e5369e3e58b449b4b0b5c06582f29a4714bc6914da3937224324f2c41b13c936862c785569af335e442a4d9f91b62a6c4694d9d981e2cba6cdc52f0bb215526ccc2671691365e3ea8d958eb6364e235876e98e3137c2358c709b2326cc3e58add05fd363e29a82df02ed36362628c6e939b33e44e6869c936f0b844db4d8b99b223326c4c21319f1345e0f581fd0f590c0e2628d168077304c2b14039807200ec1814d878cca243a466c58d11992f762b8856d036a2f72169c2d302ed23362968bdf0ae2001c0da88cc9b0b07f40f587669acb35944ac4d8399f62fb2517c66913010b2e2ce82ca944b08942c78a25145d0b2e165825c9b03036c3d64a5b9006296a6bfc52f0b7135f616889d1062203bc6bdc209184530564868c150ce5308e4d3846b0756308a6bcc85b153621726bbc8bf1aeb19b44aa4d7391322a6c4504ac5898a2b126b8c261038935be54d89569adb14f44604d6b953600523e0c38b0f8133565738cd5062d33962138a40982b305448684830912240c4808ce51ad319a46b3c9eb120d2d665ac8bf29acb19a44be4d6393d625c26b0c85f0912214a6afc9670912253a630c29d18c1278e0c789e287c30f841d24d5d898a133c2158ac10cc20f44004801300220e326adc4ff08c50e960d185df074a00cc5564c15982a24326acc02700c5355e06580d90f5933f6561890a98e31ad46384c15891233f44808ac3165e034e2c68c1481930324069878a9aab120c4864d5383ca07cc3d64ac18cf62b0269ac5351a692f660078bd89aa30344071870494a7042423e8c6b14a60e2269dc4cf0012004c69d4095844a02545ca8c830629353e112831694bf0e8c52f4d4d844a292257ec68115f9352e2e5806b04f935261128a4904b9351e34184f70d5d35160fd85589a87069c0cc80829a8317842e989209a7f1a0c27b86a69a7b07dc0f387ac9a7700443d74d39827a050c083805f010534de004801100261dda605c58d1815293e33c86a88587187469341ef83de0b0c52787ac813302643254d35845615c249eccb9127a24da699c7ff18dd34c6238846b129d025602e8225062e0c5465a8c31012a04ea695c595075934a615487610f5920b6112831105ba20b2693ccd90ae933be0678cee9a4b186429985749a4717642ac4d218d6e262a65ac65d044a15c465a8c829a3730742214d198d021ffa688c58f0a5a29ac68886609a2f133c64b4d11844a320c5ca4cd58442020a65ecc6f0aad320e16e8c8299670a941884c978022002400987b698f300240ff4c6f87460e7c1e8801100260e1a3bec011002600243be4c59899e17ac5164c3d88c2259a601c5310cc12fde04f80e497b308ac4f74ba98d0a0b6433042a985b60aa25bfc36d0d56115c189831705b62dde5b8823096eb18ec50f4b4181de08241aa831695f70e3c1dd4af1836a08ba575c6790d4d2b8e309856e958b133c59341118832044422f4a6789b2308252dc4470a961a52508cc5908b516de2db81c480ff01fc50845db80fe176a524c07f18dd291603f8c78884701fc211494d80fe2f624a5c07f19a9251e03f8c3c811301fc044494380fe299a165c07f0595002603f8008802301fc008401380fe004a49fc07f15e1025603f8094927b01fc575493980fe292249bc07f14891efe03f87be926701fc52d408380fe020a416c58f105923fe5a0872e919f10fc0188440916b1314267892090eb10fc2208a3117ed20b62968a2514fa334a39ec093013209722eec4a70cc1175e33d867d1241135e4fd8962897f300c18a440b8cda253a1fec96318b625521fdc4d1098a133c428407f80fe251a1e3c4df0e7901fe47f807f181e24f41e385dc87f30eac50a43f788162ea21e3c3c70682252a1e3c3c7128d0f2623e8d10878f250c607807f80fe21d21dfc48308c101fe03f89468103171c25f868c80ff23fc26b882d00fe2abc49b808112660fdc46788f31589020650b807f89ae20b41fb88cf00fe22d42eb893907fa1ad4040893f126d)))) (q (q (ReplayFast.packedGroup 6 0x1adc33b4baf874607f46d48558923f0c9419181470292247a56ecadd175726e45cecb9d13d6254a5cec66b116e2d961a0866312b52d562c8861318c92b764dc895695af365439d4ac5973a1a7a3c9c12f013e2ff2395c1b51a4d10fe1e88013001200441c3838b087d0f5e2e7827d07ae14fa28bc207089910be32f8ad7062910a630082110ac90ae615c8242865717fc3c9863285030d6c56e426983a608f211dc5f90c6908161aa82fe82fb02f458b40df921626bc339890b0ce2165c48380df13f6094206fc90b0ce2165c483851719fa19c4102886d12121b54412890311e6232c06f8bd704760b444858597120e24140be8c391afa0c4411884d909be0a94356891082fb1b542cb890702fa044c101834b1c5908ee1688b6482df13840a38451139205ba102c90b0ce2165c14041c18b02371a06fc90b0ce62d54485872b13d6241c102890513f6240c23580df01621fc447e88f9085e1224412823b135e268c456886d0ce20b4407080d10b0e01542c88b6d10961e7c4848209038206340d783ab134e19843ce879b0d9e1cfc392875b024a0edc67d8ad901de03cc1cd842906262bfc1aa832b11c209a4191472b9216359c12889fb199a240c395890b135e21b44dc8825040a2414058867105a203842c88b6d1096242410489a91b5e269a395c90b0cd622b456289031b621b5441288cb121623cc3954ac58cd622b436a853b12162b145aacd6912012b166ee847b16a92a5e07c8c468e572b0c4844205942e2a5c48040df9216359c06f8cab1209076e4fd890281bf02c44858a971202038c06f80db115a212c412823b031a0814483890b135e21b40ed805508ee1caa54bcd69121527b633688ac93472eac5ea886c925b0b5c16a879e8dab1b5405ccb2f0cca02e448746d59372240233bc5c90d19119e26f845088a71cfc4eb82fd064608246b8443982921aea1a9c27b0c6d0ca62628d3a853f17ec2af4281999a241a11dcdb3190d07c62cd81f08473195432b867b175e2b142f5844503761562100c88f16ba2df205cca8d120a08143148a931206119c1008427182a279c60780b8846f0b446f58b6c840b27ac4854201951a0d3448284b7109502e6229886d12161014484857d09b219cc2418903067236ec1d58ad30d8a1de43b88775040e0e64389871f0e421e046128cfb0a16158c11d823907561fc447e88f90402232c1a6884b030e081411e8209041a08445f986d701de000405c81490da9081611b85628403084c54b41e986520a7c13641bb921a27b443682f1115a02c40e381bb120e08040f48825190e0ba4397872d14fe1b24717884b1352389a0f4c205122206ec48382f1005e033406b84890f3e19bc29881e90372153460c8352840b0814719890e840b08040dd890713da21b417888ad005e02c40e38205104a321c174872f0e5a29fc3648e2f109603944d480a3120a268c24284c91ba1081634b81bb120e122460a86771919080648581bb120e38cc4878439040219ec33e8c6f0345080621c86550cf219ec33e892d164d06ee4f682f1005e14ec10281b9037608041408c7f115a30dc4888e2b18331bbc60c84330d2930de34b8c37151a3052646c4c91c521a5261bc0e5069e38b24f6c2f1115a27b40f38ce693db0bc4456802f0f3e027c06680a313da3234486802b062a24441258db5186e19d24f6c90d005e1e7c33880b105e222b40e382e90e5e29fc067884b019a2094051824b0ce611ec242890316da241458b88ca8873177c34a843913d90a361ae8323051a1a6a719c2f11c63199c4564e2f805e071c06b80cf104a1e7c59981e916b938b6331890e8cef153433b4e2b8cce243a714ca8d0cf23052713ca17120938961e183cf0be5388e23d8bce9c4319cc48641c9856a07226dcc9b50bfe15fc4e24b838b3236e209fcb83027d387e483888f03ae21b2161c223058538760fe81eb0715386e1688cb90e0938660b881129c2f07d42cc825e987306d40dc831096ef279c1188b7700fa0a9461c4b7793ce2dda0b5c16b05fd37e60ed82448ff71a146fc87fa9c2b197416e8a6b0795384e07c85ae9c23199c335897e9c1f11ec4248a031a5604423b0c2dd0ec12c6e1cd804b1635383663785589c17170c56a4de398de378a704c47b13da224c1d68ddc8beb0f9c2fa495f92a211ec4af4e078d521aac60dc4d90bf2306a2edc5db0ab1381607c89f28a03129c2804e038eaa0eda0d8c1b10486084457f4e01875a118a6ffc4f90d5537f6028804b1bd91e463c8853e9bd737ac1184b1b96360eda518ca310bd628e2150c5b50542188252cc3d114b1327e0e0800f193d335631d869494b3004452c41c98b0a075c11e41b3839208340d94cb780ee32dc6488cd498a311fc6284dfb88ae19ca6fccadb0d5121be49389af10dd37de4b389af10f137d6132832291eb23d42aa4df383ba0ba26f8c00b00061eba6f7c2d1153137b617e82ff042e085455949cf88da273a1e3c0f908da0f1a608c00f182137ae1688b6d00fa0a8c5b589d09b1f051c19243c7878e2a7a0bbcd8f02ed374632b867b0cfa37426f4c855108e23cc42d4a5b817a1caa0bbc17705c20e224d1c4850992268c33785eb0bb2150452d89c71489379e07180d10f5937962cd867503ea2f5c21d80e301a20e342ab4de38bc2154a01ec58d0a5a15b45ee8bdf0aaa) (q (ReplayFast.packedGroup 6 0xc7411a807b00e61f9c16781d7056a303412281830e1226841bf4333846a20443d082f50666200447988091b1616341cf8a3886670efc3d0831d023220440e48235027e0f1417a807b008a0034001800b18a211ec3db87b9119a04b4310833314ee0d54527875d8cca2052199c7a104260c7409f880d001a000c00587390e761b2453f81c115560ad43bd83430eb9072609f880d078a0f0c03d8623039220441998809001a1634403800300161fac50b87be8fd71e8400688090fd637c440b807b00f201cc001800b0f6e13fc35a88c910022f8c56f83350cc620523f5c811001a000c00583bf09121efe33487b8877f19cc408433386660cc43ed4333902e20443d0807b00f201cc006800300160c744798801077e11ec23f87b90f6e1ad45e6891915be0ccc3bd43bf90221e84479880100f201140208aaf0f7d072609f880d00f60f1431187eb102e0f0c40887a1008a010c0068573025a0cc46f8831d0392201c33788110f4223cc4008055063a01e4022800d00060104005846508fe1edc27f840508c6196c6618555071e071c1dd8b250e8d0cc640b881100f2011401f800d000601040058a210f6e13fc54d83bf100107263d0821316321e7438989d700f601e4039800d0006002c0e48cf90eba0cc456f47eb808a010c2bb857f0ae6202209fc8110f420bd403d807900e600fc00588930fe6258c3f1889f1416260c09689850fd627ec40088f30fb6122406e813e930b1fcc4b187e310221e8418c89b90fe6258c3f187a1025a084c408800d05ea01146f8897918ae165c400866f08f231324c1cac31021227e44f88109127204400680030016224c4dc87b9113f27ac4764893801a000c00588930f6e32ec4b787e30f42011440882f514ba04b46f888f3100238243dc889f0f420c74006800300162de4336877b067e1faa4bcc8110f420bd4022800d1be23774479880092df0034001800b0f3e258e408859d008600fc50348939022258c400896f112604b465d88110f4200fc0068041144237c44798ac70fc525be4b1880110221e84021803f001a122c6f887f312de04b447987e30592167412e496f90221e8417a8045135e29724b1c811008a010462449558ba6192246cc2c90b32194a464c0450086010455e474780aa1d1a45fc1910a211fb62e186308f431fb40068003001632ec46c8811117e1e843f5800d0006002c50b89fb0f6e2004464880d0fd62a6c404866b13ce201a494c8110fc6242660788ed8cd2201a45fc7a10fd600340058003117d238e56888ed17fd23663b4836d15cd23264f5866b100d22fe33687b8913f27ac403487f981e1f8a42dc0450082277c23d88108f431fb400187a119710e0614f8380906f199c461477d9072220467f8964825b2614096896f199a3262096c12d19fa238c4c245db8cf22702096c5db117e26140968837137235d226bc7d50f1231c21fec437087a050a096c5db1aee32ac4c1812d1212261435a83fd13122c3c35b898709ae176c45f84cf0efa0d1444f885b05d2071c0e981df10fe366c4bc485b825a32ac4c186b50d6e261c3778909130a0ff44c484d110b6063464684d70962176c45f872f0f12101428584d913f61aac4b1836d1252236226bc5db117e02f406084d6825b0ff46b88987199a255426784c50efa26a442d818d0bb622fc05e84b11956260c4c2866b12f2292c3c687310d9e0ba409681c71b3621fa26bc95509a2216a1fec3fd1ae2261a1fec98519fa238c41b8c8d09ae32ac4c185db117e33344aa83fd18b6337c43f8909068e216c05e818d11921ad44c486ef1ad228b2464c5db117e33f441b84d7130a3334484834710b602f41fe8c8d119233826b4c8370bb622fc4c4892911b2287c1b68b6f196f01f465b4cdf9212261467e883700aa238c64685db117e0d1c42d8c3703a6337a67ec9851ad233362ed866d117d2a0e6a181351435135e2ed8d7709ae26144fd846b12c5135e4c28cab1306135c35b86b51212261c4c486ef13720d1c516883711c6216c0c689fb106e02c42ed88bf12c624a446c8a1f16de01f41528b6b143124a607c8e0506aa24a454144d7930a135c6668ce18bb6338445f4ccd816235f4464885b135335c44c383471211238e41b8cab1306176c6ca88be919326142ed88bf1212363c41b818d02b232ac4c185db119230843c686cf11c600a44d48ccc91c732ac41b85030bb622fc4c486ef145a176467e86a911c60d5470288d899fb18845a58cfd06de0dfa464ccab09b2137c4c486ef145a1aac35385d91191238e47189889b2b00a418f8989005621fa6c7c667130d35f64dc89849ae3176c33388be995732ac2ed866b117d35a64dc8954996301746584d67883211f42204a5b88ee015452d4a0d85ae283269dc5c9122933f603b807d03593336607887e991b11946464cab92f227ac4c24c8d8ce6261263fc09f05e5176e63f8984886b106c21a85da96b30b44007810116b20c4a63fcc7f12de323464cca1712a931fe63f8955191b24241a08665130d0d7e1af8d8e98ff31fc1a0890898ff261c484833f067a216c44f8c7f137220da63fcc7f190f172456a4c7f930627ac331897898cb174c2f080088bb7196c20e85db071530de0c68a5a951714b45454c198b06305606f890c97fb07dc64c45938b2632d455844218842040c22f4bf3897a) (ReplayFast.packedGroup 6 0x116296858d0aad010e10f85728083138c0b4850c807f02f460b4035953a04242408d5a801b284422f400b8c2e0dbc356400380862044006800b00060ccc02087b7101a04fc2cd8777065a1e8417a807b00f201cc02280350d2e2a6c3c58c4d077d00d609f8811001a002c001804306661ebc3cf80410f6e11dc4068405065a15dc3d08769005600fc0e4885b0f1603e462b83ab078e381c5f88217042a2a5c3da835506ce1b943aa83470d8a30943bd804b031a2c5c0b780b3006900fe01f86810d060f421dfc66914150cce0068003001601043db8043101a204409f8405065a166c3bb857700f601e403983bf08ca120c244878b14162a6c1d583970666238c3b4432d808620442ca813e80870034005800303922044196800d0016000c02180150392216c3c588110ece1e843aec8f313810cb64dc87ae80870724001800d00161d9c42d878b102201043db862900861ed43cf89b90f5e1d74333833d0f31010e3d0800d0016000c0e4885b0f1620443b380410f6e1e7c02186b513721ebc5f18d2e8087003400580030f3e072442d878b0ece204401f87a1008a010c3b489b9068e1ebc19688f3074e258c1e88a6d068203920e4ccbb001a000c00587ea8083204403d807900e60034001800b077e11fc242848b0f16282c3d7804103921d9a406c96f101915762ae8b4a858715745ac42a18aba0a82096c2c302591cae395812c95172a2c09642378aba08da2c9c59302592b9e5aa812c95c72b8c0964ae18aba2dba56fc55d1c0128c6518812c9587157460848d58aba2352560c55d1bd105de0bb812c807b00f40964abd973e04b2534ca6902592ac62ae8dc4955b374c0964aa1992604b2532c55d1b952976558812c80b7016c0964a399b5a04b2515cda102590f861f0812c944b15746bc4a219aba04b2503ca25025928165ee812c93cf362c09640d381a604b21d2c3a502592706561812c9353322409649a1958204b24cecd4d025926265ec812c905b20b40964987996a04b24c2cd4f0259260e57e812c92f315745bf49639a4a04b24a1cd11025924a669a812c921335240964095812a04b2477cd27025923b62ae8c60897f12fc09648cd972a04b222ac455025923262ae8b0e913f2c840964893969e04b243fca390259065e0cb812c902f2ab40964815945604b20d1c1a302592026477812c900f2b84096480196f604b23f9cbdf02591f9e4a1812c8fc7157460047db8aba2d6a3dfcb5702591eee5e2812c87630ec409646278aba1eea312ca6502591886502812c845308a4096422d845a04b2111c2230259087e10f812c845708ac09646158c2a04b22b5c56b0259187630e812c8c331864096460d8c1a04b229ac53502590896112812c8b1b1634096458f8b1e04b22cac595025908c62ae82308c27157431042338aba08ca2bac575025915ce2b9812c8adf15bc09645718ae204b22b6c56d025917c6309812c8bd3157431245678ace04b229cc55d0a7114ce299812c8a5b14b409645a38aba189a2cfc55d0b3d0eb62ae83ac8b232674096458b8b1604b2198c59102590bfe2ae85a284df279c096403f807e2044006800300160efc24287b91252003401f8811091637c40058003090a1ee423f880103930bfc476403f83920034001800b0f6e00fc1f183e7078a0f0c408807b00f201cc1988a0b1c46200427e826f0bd217c43ae87e311de23243108aea8ebb32ec196880708ee1f9a2f4c81503922044039807b00f20cc4505803f07ce0f8c7118801065a258a1e3c7a111e6260c3f1432d90221e84196812d11e621fa196c811008a010c605426f8f422044039807b00f20cc4505803f07ce0f8c711880103920464006800300161edc1e283c305ea0114021896f0bca17842f487e3102a25e4137831d101229742c888170ae21acc1e38bd10caa19743f98355065a2b7a198c8ed007e17ac3ae42ff90221e8417a8045046a23cc466880883930034001800b078620443d082f5008a1f6c0e483310f7232ec3df880d0cd2201c44f88cd05fd1efe01f85e50bc2258c40a4331937220420e4c81100f601e403981c9141612241df42ff866204b20e4c81112de20341e283c300f601140218cbb121220444b783c5078601ec34b83bf0f7e224a09fc671102100fe0e483c300f20bfc27e8801007e1f8c006800300161edc09f83c500f623243df86210d4e19e440a89839022303c4b1c663100d2326406881100f6011402188170c462a6c46449098c460cc4464cc2910111efe477881085ff204401f87e3181e201c006800b000627ec3df41c9807e1f8c020c041142e2042020c00d0006002c3dc8909102100fe006800300161e7c40881c905fe1f6c1df84831022010401f8a21078601e427e800d0006002c4dc87b90d2e0ccc3558665102a0d041a3837d1611227e006800300162044020803f144226e43dc8697078a0f0c03d89e70ce6224e3108483198a0cce550875c85ff046440887a105ea0114006800300160ccc17f8ddd0fd71ee4332866d1866205217fc333100e0034001800b0f7e20041998807077e11940e4813f0786204403c800d0006002c24287b709fa203420287a101f201542c4831d0fce1fac37286eb13661c8c17f83550d5a1aac2fc8679102a1adc3f647eb801a000c005812b031a0d0c3bd47e78f4203e402a880d0b12))) (q (q (ReplayFast.packedGroup 6 0x165c4dc8839065237447118dcf09091fb633d867d18de19543f685df0ab220ec33d867d18de1bbc33f86570cb20d143488dd1088a11f40988487005e07fc0da83151abe2374362888309be084c18c835b15ae0bf23f6c67b0cfa31bc17f85dd8cfa19ec32a85530aae17ac2f6801318f1175e2eb84cf12b1129625285dc895712ac256866088e318a460a44698c020abc31b43f5833a01ca1f9c2d10b1e07d452e822506f609621f8c1f51b490fbe234894907de199449843ef88d2252450b894507de1adc4a089b9135e19cc415887313f6270423283f312690fbe4a28671153a20ac50b8abd126a11ac4a2846912920fd41f883ef0aee11c4439805507e60ee4198858d0eb2250449d87ab0fd92af64fd8944827b06a409e4abb890a19ca557c5c3199523f62788bc6916711fc339446988d222cc1a088fc955b148c295817503562a5e03980790c2a1942195c6b1065505be0c3816e94b70c7c52d4201863e08023a3c5810e8d2a361e18de288e311c42ca493788ee24da47bc31f11ed05f618d817c885315fc21447fb86e61fea42dc375196d14a60d3885a8a070c6c54f448d8a06123224ac503092906b628181ac89ab140c26a44d38a06134a249c5030925123e281848e882b140c20a44138a06104a27fc50309fd13f628184fc83bf14a40ef45278a4e077a292c52503bd148e29181de8a5714ac0ef41ab8356077a0cdc19b03bd06760ce81de89d713ac0ef44c38986077a260c4c103bd147628e81de835306a40ef45198a32077a23cc47903bd120624081de8a3f147c0ef45218a42077a207c40f03bd104620881de8a37146c0ef45158a2a077a279c4f303bd13d627a81de89df13bc0ef44ed89da077a278c4f103bd103620681de898f131c0ef44cb8996077a266c4cd03bd144e28981de890f121c0ef44c98992077a245c48b03bd11fe23f81de890b12140ef41a5834a077a234c94508d209bc54b4a89951a077a238c3f507e20fbc2bb859d0b36250449d85c30d6e332a234c945151211a4415847708de2ab40ef446988e22a244a28a9d126211a4556caaf12692a764dc894488e32a244a281df08e211ac556893095132a2433689309513251454e8a89155b27ec49a4a89928a0fcc5444a9d928a21cc6078a978cd624ea1f9c3f307e20fbc02a8581159e0ee250bc1df142e2512544c9b910552a0e33189808a23100425c851094930d6c55e42398cfa19ec6378238933b10646c8445386b6114a072c00f000e03924b9c46f1849164e3d082211512286a2c8c5930b2122ee341899c9067037417941df83be22ec419897294232a941b4823092ef08c4188497585aa07941794971852e2bc2187c2d1143630fc3d0813f061e04ea0cfc19f06fd25b6298838c83bf199c0ef495f8a5a19824a8c9eb1372342a43dc57f0b920ad42ff86b1170920ce0ef887b106626e43328950924b0c746c44905863a2a045f0487b90f6254433281de90f7077c43d866312d921ee43d826e91ab1074406842c913710ec179487b981e109c339895f075611ec08c887b11aa1604482887b03be27ac19e89711136172415a892506da27443d28b77044e003c70c811310e20dfa492c97103be1a2c4bb8c810655077e482897503be2492505c5df102d27a61688b2283bf077c4b9499d810637fc03940a58066029248fcdf5123d10ce32f842b0866252c0a1896f80be04fc03d494b8cbe1e840d3836900f5251e29a89468dfb33e452a821901e21bf24a3c2db0cc1215e1d68c6a8b27164c02f813e8e1f04fc1bf43038bb228b2134c2b504d1077e0ef866d12a10be617c856483bf25d448281df06060d1444d8947137220cc607887b12de1c3c32a867d192e31bc2f583470aa6215c4a5858c8e1f01540e983471762215c4b880bd056a16243878d1e92df0c7c4dc883283bf19ec0ef86950bb2251a0efc905068a226c1a38857137220cc05e894b12de202443d805503be25b42ec86210b1a10dc43f41df83be0ba439686c90b0e37e412082b5041225c4198819692df0c7c404887a9297251c05e8c0f10f60c7c0e98d1f00aa160439686c9048a0ad46b149478cd625b2475c1d311d524ce55788ba9213292c4f486c291e303746b3470181de19cc4848465091212144b2883919b225c407b80f90ce2236c2bb859b0b2a25ec499885d0e02263c1b689d10cd62302380ca4711e2238c380893f840e1dba380c3ab0ee206343aa8781126e1c04302888c92731e6c3ad876e8ee30d743038ac48e0324e42858401177a2b640a587010ee124e625984bb177924de0288abe92670d1c19f8ca91319242623d88491a56277a471c4d909be2e444b2485b858e2ba2408c98b15ba20e2001c003150510d60018434901b000c70e4033800600ca3fcc0031c291fae0018de48fcf000c55647c18006328a165c00305951ede00187c08f5f000c4ce47a18006350a3bdc0031a711dde0018908812b000c04a4767800635421e4c003079101fe001807e8e0b000c679457380062922286c003197d1156001845489c7000c4a543d18006251a044c00301110f360018bee8797000c3f343c780062aea1e0c0030e090efe00187f8870f000c1c3438d80060e321c5c00307950cce00183cc865b000c1c541c980060f0209fc003127d020e001893880f7000c49b4079800624ca039c0030105) (ReplayFast.packedGroup 6 0x1543a381c10dba075415682b30bb9252603b8414928b0c5c16d82309283063452d452188221484387493b916e19c42cb893196ca254a415c213063a1d1c4fe82fc8d23123c339467f88fe3362280c08f00e50f8626184cb164d036603683e080b3036402c813a897f06ac0ce8a9687db33d465e432982920576059815c83c7074c18f82b501a503a605e882a81a72ccc59286c2819f0b4433040c78c1a255205cc74f0c4d02361d5875b089d01b611c8c0f018e2e6c07480c703f208e40f181c7019e19e432c8655126224ec06f80b90c522d742c4882500aa11d4036858d01a6154c1d48cd9071e0edc3af8713166608fc5ea8209097e19d2036c93104721bbc07480c7127602e4412847500aa037c2c481f916ba07f433d867d164e19fc36281e3038e19e432c85ff0652232c3ed89030d220d3454d86710a9e25043848755047e25cc10483ff05ee0fb4280806d011a149a4a0c3ab0cb226d413f8a130ac924ee1a080c6926b05d41bf4931818e033c5c040c78472033c49888b7120224d4063858c926b19c411c493193da0d1433f82390d8a1bbc07481c70cb207fc33688ad1112219c1a388450ce215dc2cb858d11820ad4498881f152619cc6b6848a926317fc08c8055065222a449889330d6a2d1a498c8b913de0eac1048565159208fa482c6b511c908e611c890c87df0fbc482491f87de247a0d8c3ef036121ce1f789a490e30fbc6f6420f87de083a428c3ef15fd1fb61f78be08ecb0fbc5e5419587de06523b1c3ef13e11bde1f786f68daf0fbc3b246bf87de1afa35cc3ef0d711b361f786d680e30fbc038462787de1d8a2f6c3ef0d9917761f78ab280730fbc01c45d787de26b21fdc1b5046107fe002800f03fd08e61a082388743016c1128aa519b10ca61ad8213063a2ada0f1c67b0cfa03a42a685eb0022078c5b986711a2d078e074867d0cf617ac00480130bda0b940ff8c0f18e903a619481e301d2033c32a868f0aaa1efc1d080c712010e8633680e8865303a41728239819e29020f1c0e905ca033c6078a4081d319f433d865501d205141a0890d164e166c5434145981e230a074c67f0d8a1bbc067867d0cf6195c32c865504720ca45b98b2b115a230c43383470ab215543df838f074215dc2cb83451182222415a80e9152619cc29e81e281d322a44338213103e03a466881c1028a1c22194c3410cfe1b1437780cf0cfa19ec32a890d164e240443688cb01be02e42f588250aaa1efc5ea85770426362439c80550d92090c1a58b5c847308e41a0890d04de033c33e867b0caa2f5c3478341069a189c2ac8e29164e0e8407342398dde033c33e8655116e2dcc45688c310ce0d1c2ac85550b2e16343398845071e15dc46083450bfe222415a81e30d6a35b45a38483103d078e232848b1266207c45c805507560edc3aa89b51ba905160b989b314aa0d6c67c80ef064a0c8c104814504c2071405781c881cb01f443840cf8cfa19ec32a8c6f03c619ec33e8c6f0cae0ca42eb84cf088a08e406781eb01a20722067c0cf1186039448642398bae133c1fd80cf0cf619f463786ef0b2e16343f68e23047203941a08d6c8baf19ec33e8c6f0652033c00880130f3e03941a08b2a87f719ec33e8c6f0caa154c3388c74865319f433d8657005e00242678444819f19ec33e8c6f0caa033c3478552819f19ec33e8c6f0caa033c0f1c68f0ab1033e2cc858f0b3619ec0fb81e7049607d406788b503c5033e33d88b5038e0fbc33d867d18de195c22280b11ba21194377867f0cb2249c46186c5121a20ec3d680cf013e0c540e888dd05d20d6c39489b30a0637f44b38c3708f1078e33d867d18de1bbc32b8dd1088a121c23e80cd1ad61e2a072c0cf0cf619f463782e50bba21cc49880e4819f0d1c33d867d18de0b9406781e30bb9033e33d867d18de195406788510bd6154c0f1c87310bd033e33d867d18de195406786290cae0fec22283290aa6155c2f581e3181e33ba194c67b0cfa31bc32b83fb088a1954439832918ea1562194c1e719dd033e33d867d18de195c1fd84450caa14ec59885590aa600bc194859903ce21745d680cf03910ca633d867d0a762cc463786550aa621cc194811913160d1c2eb43298cf619f463786550a762cc42a9865707f6111421382e50652162c41c80d710b9039633d867d18de0b942ee84270652162c0ac80e5131624d444140e5899203942438dd0926b19ec33e8c6f0cae20ec49a8d05116a374422281311352360249ac6ef0d6a19fc362867b0cfa31bc37786570caa22d463a8dd1088a156423e8131016236040e3896713520ba446e87290f9632b2498c15905ca046407289311105039633d867d18de195c32a84c9088a291407285eb0ab200bc1a281fe926319ec33e8c6f0caa06344988559038e296a2ebc67b0cfa31bc21386570caa0b942ef85590bae11141a2802f01ca07fa439c67b0cfa31bc21386ef05ca165c2cd858d0fda0ca44398881172e2a6c2678e2310f124c633e8c7490e71fb433d867d18de1bbc32a834510e60fec7118347144921ce23b8055063e23dc61b86eb038e074c3918559114216ec61647ed899212146e840c78fda046443b89590b2e255c1a38853018e33a4415c31f11d51fb61728329105e256437785971526255c339894f1536122a194c6ef0cfa19ec63785dd0fda)) (q (ReplayFast.packedGroup 6 0x4ea001c035046a017408080031aa6230c69e81ee8007017403d81370006041403f8101006a00b424586db025e032c0fb81e7002a16443c540cb80ba041403d8003026e04bc016807f0db6122c24480eb01aa19a4065412f80fe0b2c186837e81d701ec6af866912c101ee339807a81ab260454d897a80f703ac06a81a7027e0174097894b020200d403d8a85055200cc0fb84431ac903ae01a802700be095409f8675055201ea06ac0d5027e093206ac035028600bc02e810500fe0404016830901aa1eb412489f681ab058c1848143140603ac06b80d5068e0a0a075c05d020a01fc01a802f020203ac0f681e503920fa2075c035005e017408089b901d50fa6209806f15d10c260a18ac7006a00bc02e8101046a354c3d688c303ce07be335897c82c7050c02e810500fe0404126830d04ba0c242ce841103de14ac0b183e8861300d4017805d020200b4339824885071fd4331866912b509263d681e70b3d017650d87a103e6050402e8249090e256401a866912fa07d4520424980ba286c3d081f3027612345118d8080bb07cc244805d091507ce01a824900be04fc18b405d94361e8409d89af00b90256332897e80bb00d450d87a1012a00b402e894f019735bc4ae40958db6094c338405d944601743348c0f13010176016803500ba2a6c04a866d03ea0512064ca2510c5017601a802f0f16032c33688b8806b00b4184849d0ae6082410e8593006a050409d80b100ba1c3c39580c912ce357c42a848b181e07cc4b082830f291cae2c9849d006a050409d8573043a00b442b838d89060e32387c49d0b2600d409d8573043a0b2412f85990b3a36046b2405d806a12742b985930276050402e848b090e08741c6cd5714810256395895680bb0e342248593093a01743878095027e0dec02f814104be12342ce8add0e5719a44bd40958b260254189470f8b26127404a8c0f091a25bc0a0405d80ba15ca2c9c57304421c3a2b9c573157901764dc849d044208746c0859300ba04ec387c105061a29c40394593871a12744c587ad02020b2461f870e871b0c24016838d1372303c54d8a2f12b9164654d8768893b284c2c9424d849a0dfa1c6c02d06122a6c4c94309812a24f41b68a70849b318c03f41f392ca25ac58c8960833f127427e4095806a025412b8593060e0dfa04ac03505b60b4432e807f0ae60664082824f027619c40968557012904b601883cc812b360451f4035956e09342b9402d844a1ebc0168a3904ae017402f82a9079500b63d7802d00be09544c383ca805b1ebc2c88225025a01dc01682d114ba032c0f281f314f20db40cf402d825a01dc3d78591044a00d452e8a79062a0db4080802d0a6a1cac31183cf0b5216cc184838d01291fd645e87778cce25fa04ac7770b2a0254219c97d084b198c4c8438d934210cc34a4309884a251a016c225006a29e452e836d062a040409681a700ee1ddc2ca80950f5e1644019819f005e00b43fa81430612188c1e28413090e3592184c1a702861ddc2ca87af0b22089447783090826121c3bb859514810c2632d83dd081e1114246419f86660e3431188ee806b04b40d380750cbe0b7416d819f0212261409d836d005e320c1c58034833f0b6c16e865d025a069c03b87af0b220894477819f06da0c24311813b005e0cca0cfca71025b08941e5813f0cba197c16e82db130a00cc082810900e623bc09685f9130a04243bb85950f5e16441bf819f035204bc0018443157e262c698899310be25644b384df096e10145004abf93161ad44c94abd84ae2ade2c9805f0e1d2ad620e832c956712fc2934aa9890e13243a94aa599e217b252ac0fb0899284e15e87a0808714b42c78a6b00860e2a503c52d0aa927c60368bb086730ce460349ad83520dfa4c1c0d101c60722423c8a905af0cfc42342b98d6e2b92027c04f0571003632f82d700190c3e55489951222264c18789638cca04c2187c931067e218c4d7898f181e26043398485061e382c41f493186822652187c911156a0afe4ae83410cca265212dc1f5000e017465889e904b60afc11940cb819604041874021981e264a00fc021003e0ba2473c4c90d29148e4f88956876317fc4da8c471b4e2d042b24095812a040450342fd89b20ffc29141bd8bb20ec44c18963037a07a2098c90112b226b44ab89311426225c1378ab310ee04c44178341067e256c55288528263239c09888d1156621dc18e89ad12ae24c44ac826f0afe084c5098897056a23cc0e0894f0e121c3445989b30f56362417e895d06aa2adc35b8a54956f101415a88e51a7617e4527895a956725646078930954b25642bf867312b2122c20287b98d6e2fcc4ee8d3a826325644d6895712620b4460786710ce616344808aa513d22a4c161848b129e1ee454d81eb12ba2f5c0988bbe954b24c419f88530ce2284c44b89ad12ae303c43b82b50b1a15dc33982d1105e0d044ad85c915aa22cc4a783ab065625741b68bbf0f4a2a741fd823117ae31fc5a84a9d86da0a5c15286db0a321ab254bc36b02160c5a4d6c90105ca26b207fc06301fd2a1e042887094b7132c34a49319262240252ac34112b527662ff89d91689239e19788e6948b05240a58872942f33642b64a13867a24024f8c959173a24024d6c93b12b126960ce81ab00e508e611c8bb092ab2e744ac41d58426) (ReplayFast.packedGroup 6 0x3d607888a51112087407a8220843b03c445281cb8cc6227207ac1cb01ea0aac0b1805503ca101423b888f01e2229435b8629114627ec44c8d7311e63094453888b0eb21b6c3c2818314ce09520ecc2130601072e13788a281eb058c18f858900aa0794202888f01e2229435b88a301ea0ae431b85bb0b8617e444e866d112e072c3af87131666090c0e382090f7e084c2ff888b1616229a0e5c8a30b12058c02a81e5080a11dc53d83bb071e27ec44c83ab0297163443f40f582c60c7c2c4805503ca101423b88a30f661eac38987591bf22ccc1dd889d038e0e3c0228c2501e903c644780f1043904f625b80bf0ed903d60a5889881e304f44518c0f043a0c241a3884310ca222c0788163017a01b445181e51122015423b88f70dca1bac4d986c90e3e03d4310852d1462072c4508589080a29ec1dd83a9071e28142ab41cb80da2ec41d28437034503d623b8055063a14ec2c082131a2a29cc3f781c10512071c0e581d90bba013c24c8ba315f103c60b180bd063a079445188910fca15dc2c685970426228402a847711ee1fbc37286eb01ea03c44d986c91a2a29cc02781c105122a92184c86511460d1c421806d03ca058c33989eb04de1194450840500aa0d04444831f11ee1bac38f8c25113225e44fd88a710d6225a0f2c8a303ca223c1b288a5090a0c221b2c1e511461214110430d846a11244798621090a279a185c6db07a219c2184c309112d08761a0888882c708740b18897111e0c261a0866d11110a0e29d876a84ab0db435586ad0cb21a0465986128443199444b421d82c6225c33288a483ef26d42b141e58ce6228a0efc4c50cfa106c43a4163903a26e44514155899221d20a5c9fb0cda225a09ec66b11390356243813c819701a4033891e814b0d6c44a40898112243409b80891106029410e80cb03ea077a065c14b011f19944ac408991060294110890d02c603540658ce512b207941b6808f011205540758aed00ea13f43418221079e184c50f415591060294110807302c624340f2836d126a220c0658163121a02940f2808f06da08845764089844210640448073186213ec56f4089918602241a28122811301d410e822106da1d846e088c3161a0dfc27b808902aa1fec1a8866b0cf225f450f81f7074631d430985b10ab1023e4618ce512b20db411086db011209545888073012e023c14181ee85970db450f86ad057b1a0c27e42838b322e0c329825f0bbe151c5d4835083cb220c06a8163121a02946728959118608840f2812f0b320a0c07582bd024608e455884cf08290af62cc812306fe025c558428399ca04bc2cc895911860874183813f17fa1eb420e812300da08e43ff88b483cb220c06580d502c62434052883713220d140f242558cbe107420c8e19062507961108ce5106e26442f4898b13262564461883b04aa079455f8ce512b2230c10e8335050619ac32d841d083625f43d68d3d18ea2752141c8c3043a0884136866b12fa01b46728959043a08841bf8283057a1a546bf88b4857b01b463a87f90cc20c4c2a381710a02097a141c06d0bfe15dc12583ad153610144b38dc10746348c45a86950b7615045f5866109b2335a12ac221099203ac4d28355060e04fc335828312fa01b434a8c75083619842a0854704bd051e1e7861281d70b2c1fa837e814b03ac52080eb110624340b180d5019620ec12a8991057a0c5c184831105ba0b6c154830b021e02940a3837f09a206b4264430b85ba091e1238316861320ec15e88c303de0c4416e82a91a7a09ca165c1ab06fd0af64c888c3027e0af40f2866b12fa16642ef873d0ca50796461836d132626444c58abf005207943eb87310e7e2ce41b286c5027e02141aa8991101e249c59d80bd1be6247a15ec36d027e0d540d5828304ae0974335897d00da153447342838992264c049852b0a4e119423c84d912ce0a0c4c5823903dd0a0e1d585ff13961a7a12ac0eb106d093628e837e849315f41d583b11c05091e70c837e844b233c5fb844083cb0d541b68b45132503ae441890d01d624340f2814b0449079648688830196001c007834105a233b43d28bc106d20cf419f8433162a09c4179819d0832039a0efc66312f9067629b85b70cc1058e06a80cb11062434164807f058e0dac0b188c3033a2a5c18b810f02fe05c417b89671316197409185db13262a6c335897d1a7a077c1d784170bd615620efc52703be1324248419d85920b1c15e807f0412091c12781e50cba196432f82a90616048c1d68249132606744b3845f08c613cc24a866b14d625f2124ca1f15c215540f7419d8892262c54d819d0cd625f42aa855714d61a4c1d784910a5507964c5857d06d62c4c4b3812303ca264c54d85ff033a19ac4be8249075e105c2f5855a84932c4c4b3831301de05fc6098527099225620f2cbbf02fe176a0b1c883121a01fc0f28163044b0d040f9c95903db19944c841e585a20bda0b1c21d048e052e6f38bd681ab0354486414785521f340178dc281ab220c065814712fa03540974147844a20b42c783a1027e34f463e413786822642097c1ef118503ae0fa897d01ab0d0421240cb9106000c486407b8296051c3b1405d80ba000c6aa80031c4101760018902806b104404d402d86d631b200ac1a9090e050a001c02d0006215c0848a1b03e6288c3d08141071a))))) (q (q (q (ReplayFast.packedGroup 6 0x22f40de85170dc906f6404886700aa11dc095818d108a0cec0de41df88f6106468d40f58b1a03d209ec933117100ee456813d103e26e445b803b0cf20fba01dc13d103e26e445b83ef027a207c15e826f152622e4339848b08ca077c4608c0f0afa219c4dc88b7068a03c41e183910606230415a83ab115e1fa42c187550f4e33ec1428a1f0d4e22a426c8213007636ea142c3ab080a17e430986350abe0a142de879b17da1d6c6dd4303878a0f3c181834709a5160e1d58207136a27e46dd43c3875610145698a1509b21d5435385db136a17e44e288a8857b04f440f89b9147d04f633988ad03be04f424288b7057a22a41e1826f04aa144c2768665118a2dcc51643c3827a121451f42bd827a11fc45c8485147e0bd4607830d10cd02a61b682550d4206e427e83cf0c262dc450c83110152044a0dcc36d00fa05fc0a3c945177d04f645681df118206e409e88bd181e219c15a85e703be230409e88bd115a06e46078867056a03c41a288c50d6e063425e890904de0eac45c847b0ad104f60dc88ad03be230420284650b06051c4048867056a03c409e85f90686211415e834511890af635b85c307422d84318413d83be23040dc81471012219c15a80f100aa0af423d88b70cca04f4462834f10890af60ef88c1037222b44048867056a03c402a82ab08ca22e41e1842b1152334407c820506aa0d0c422818d1595081635682bd0d51051e0ef88c10b0614ec0dc82ab08ca19a445b847b11720eac0a3873b0f36157c2fc862b0b4222e4456811903be230401583c3115203e42df8183040a0dfa2dfc0f90b3e136410286ac8b3f1b1c610442b86e224d435643c38db62c44165414791720eac456811903be230439286c310ce0eec454885b04aa1b6c58882cb028e13f21ddc0f9011906e645681df1182101423281b910ce303c40488bd0af20eec2cf88c5078628fa1ddcc0f117a20240ef88c10af2101445787e90f4e1eac10389b50eb219a445b89fb117230941d589a700a2285414f855f051e0e4c5f6876e8373077c460840508ca162402a81b9117a16fc3d5842b0eb230941dd88b9072e11ec45b45bf837222f402a81df1182162445684050b3e23141e188b7027a2cb21e1c47b0785167e2e182b887871a5c33c85410c6a17e41e883c3079e32841a285f2885706e445e805503be23042c488ad080a11943d987ab0e261d641dd8397116e11ec215859f118a16fc26284cf07a2186459545bf80aa08d4516834501e238940eb884f047e3344104836d0bb60c5c2dbc17f09f9167e0dc8ca6885722f433c81bd8cc623120dcc26f03be23040dc87ab0eb21b0c45683ab117211ec45b81bd07df199446241bd91821eac3ac86c3075622e41a280f10cf21ecc38987a7136608d4457833511560fbc4bc88a88373077c4608589046a22b42028465023206e445b81bd0bf2239431a86b70b7623145168679068e12c4422818d0856232426983c50c26157403b807d06de06b435586db09b2334428586e9155510ae296858d146223d20dec26f115a046424788b7046a077c460840508ca06f44548cd104260704384871113661e2453b8355149e1ab446284d90d6e310a0deca1f04aa196422b8bbe837322b40ef88c108f622e466c81b9118a1adc47285f9037a23cc4548a1f059628cc12a41b988f6336445c805503be23042c48235080a22b433c81b90c6a17e450f88a911e606f6296858d0ad906e61a28c590cf211ec66c88b903be230420284650d2e16ec5168ca1066a10dc2158b2b07a2346469181bd0c3606e40ff83fb07563094171875506da0c265798c4683bf19cc4f588bd115a16dc46283090cf226bc40f8c9d10ce077c4d2859f061622a22dbc9eb195116d61cd88508b3f08d423f867f117223cc5734309937222dc4f58a3a83bf26bc43381df0cd222da0efc8c50cf214ec45681df0612165e2678acc83bf270433c869703be328423d88b911e622a45ba867086132cac4fd83088b2719cc242853b147d0bf625882fc8b230e1c2ab4573868603c214ecadb04da0a742b7456390b2158c5d2866310c1158e42285478cd621622a0c5c50a6f0d14078439d9576214a1c1cceb120d02e61c180b90739147635d80fd0bd9143623c89c28a0316fc2e786f68953137434c43098c1e0c245e3436988f20a0204cc09908290bfe168865b0832107420d880d0aaa156463783a30666336417f822b06d22c5224ec2b714ad0d361a68347120107460e8883a869b03c41a68abb068e24321a6c347069a368c4868825115a037c33589070ce611ec13789030756078c24ccc0f10d9124623b883a891b17144898b3287eb022446e43e9881218e21e8c6a70d520dc427e43af86b60c945c389f4874312f4547417b895205ec27e438d883211e422043698b6a15d21b2c7070bd90b7e29882df0cc1029e053845c86131aa4144c18109f90886036895e843b0b6c60141e58016269429341cb8d4213d403c864e82c7106420e82d10a1a0bcc06e8aa70ecd03d6296856d112628142d487be81e303d445088a301e222944f581ca81eb087445180f5181e219207ac0f1114a1994451816300aa0794202847701e2229444b80f513f61e1444c8759184a09bc0e540f581ea223c17280f1114a079411084bd0bcd088644780f505ca03c445281e50d6e058c525818d0bcd) (q (ReplayFast.packedGroup 6 0x25a2247c673090a04c40e5848d8696361a233c31d01f2246a14ec9a302890926237824884eb09d414e443584ea38921a6c2750699039613a80e483ff09d40ff40f1886a03c2204c2750be907a613a81e883e307c4078420384ea080a100c27504010fa613a8e1e87af09d45ae429584ea0a52037c27500dd0f5613a85f6869f0d3c07842cf84ea0b3a136c27504d909c613a8270870317bc078435184ea0d420fdc1fb01e10d261a480f0868b0cdc4c6433d8dd61fbc36481d4866f19944ab421b934a04e410d427983ea0f1a0bec4810a49049e15386128167262c015c90b016619a401540b3981e25ea015c02b0d8a0cd41978337131900ae162817d13f6236c00181270056263c41c896508de33643808809181e2aec1d5897b0166238c61189c904121f4433588c1068209e44c64127824e0d1442e412793f6259440483ab000620e423787010ce22aec0c680b30ef2272436787d1007e049c46080b106822f5c4c6824b04f32ed43d2898f06aa3732059c45108ce136413c409d829202cc04e8779089d05f616289fb12ca1c04491880b067a21740be898f181e2aec338867313722024015897b0aee119441c83ab18ae06345f88217042a2c6c1af86bb029202cc04e877913350d7e3b2816f0bd905f619e885d058a1c041ad881115ba05f433388c106be323c1048a7d008d0d7e1ad89fb12ca1cdc3e88dcd157505f64fd8965131a0d0446085030e6605f455d4345867e230460783471c210cf61a3898d067e0cde33388c0850b0cdc0784283875607da13cc255131d05b603e81990ef5021e31886f70ec61e8c0438c250c1505ae0b6816a82870e1c221414184f2172c5228326813f050404f814283970cf4078400b934a3274005851b0395064e1c4883b050620944e088390ce619c41f4883f0d6a10141ea826f070220d42bb846510361f6441385410cd220bc14289fb103220c419a84df10462fac2fe8603068a03c415a83c30f4e1ecc3d487b102e61c743c7878906be2cd41eb819287d319e42ed836d143e15ac188831705ba115c5c742839076209414189eb198d067e33c85db143e25e40dc819f19a90a0e1ea883b050620d403683e910490fbe152823087d320e41c48341103e2c744fd8831153620fc0548a1e850720ec33883d505050d2e1a580f087ab332441d4381960e0e021e1c5c51229064e20286b9166e1d8c37f8c2118ce064a1c4c38910750ece15b83e8871320943398485163d0e061a0881e86bb16ec2e4855903f307e407843438bc603c2145c639051618c2106c57f041a08fa181c3b918ba0eca06cc1a30472363406c42c5973a255a15ec4bf0ca6149c2778078832f350443f819718dd0a460fe8bd2851f004c0048011071109ae2c4898a8483161c66d897c8423075c2c382b50d6a101424641cd8ca20f7c0dec4150e7a01dc049816593ee08ca0aec5c91a762774346414d9c16241a0a2c6d5104904f6239867081eb005c461404f86b60c8a00bc04f1182270400b8145027a28ea00bc13d002e22e44fd8a3e802f03d440f84770076231c26f876f01ea112402788c10076231c456881f0ce2167443388f3115219cc2478427075611dc02a813d117a15ec45787e90ef21dd437c871f0e4224dc1db89a70abe0e6c1c98209041a0a3c3028ced1156005c16280790c8a059417b86630d9a1d8c32c88c5069a000434a8845029a12c40c6815c802f00ec46388ad01ea207c02788c10ce2167443388f3115204f445e87750e42269c1d5857b0abe17e400b805508ee1c7c1dc83ff076e0e3c4e487d10ef21b3c2248673091e193c0de81250162198c46285d50bca29b459541bd8306141c1bf8355143903d607a813d809e27ac460404f827a09bc02781bc827b013c09e81bd8b2622f209ec04f027a051655d88b6827b2fa401d88c7027a090445c84e7028a207c23a8211118a1ac45a683ab0afa17fc45688af0fd2015447981bd184e22a40778249148e005c1c78391073222ac4e985650f2a1e5c0e64241809e24ca09ec211118a00ec46386b1009e2e343ea875b1b7604f2108c145103e11d401d88c7009e19cc23f88b9075608443b787750e423752108c145103e013c339847f1172303c43388f3115200ec46388ad066a22ac02a83ab08ea15f42ff88af0fd2139427381bd002e15943ce87950f361c843928973076e0f54204838f07321e5c0e687d3042107360a2881f0fd203bc01d88c70bfe22bc1aa835d06261d8c0e6865d05ba0b6c08f85bb0f32351407842118bfe2d14316862f039a0a4c1318536839b1d8c1358850802f03bc4578209041a084418a831705ba0b6c09f8799010a005c42841bd80aa0eac23a857d0bfe311c2278c130eaa1dd41088973076e1c841ea840907010516544804f8076231c027881f152614f413780f5937228f2027c8ad01ea21140a2804f0ad105161a388c481eb013c45b803b118e00a435a84051232278443381451179013e01d88c7005211dc35a8405115a22bc21389fb117214f426f80f5115209bc3388809117a15dc4338055037a23141428845031a143c3c0878d0f961b3c38982910d3a04ac024835501de0c5c104804f04820734428428586860d320dec03b118e27ec29e8be481eb27ec45c803b118e00a435a80f917a21b1401d88c708ee18a417a88b919b214f426f880901ea) (ReplayFast.packedGroup 6 0x6c41588194844b002c42e88630d6209bc33288530016217443185ff10320b941d680c9080a11dc23d89c30832277c26c82250962280211ec8fb047907966078562833f198c42c40bf9292193201dc4bf1109002e01d800b017e27ac660400b817e198c4e080bf13d6002c4b089fb1a15002e31480df13d6002c05f819f0d66137c0f28859067e32a20f2c47703ca30aa102c89b0aad079649f8780833f18a406f819f15762e720cfc665017d002e05f800b13d62a0a05fc6730c52037c05f8485058a19a44f58673017e18a406f897f068e216401d8835090a0b140cf8a3e817f02fc0f289eb12fd079605f89af091a18a406f803b13d620d41c185370682005c0f0c1d3128102fe05f862903c2037a05fc0bf135e221205fc62901be00ec05f883d03c30d043358016833f19c41a08472817f18a406f866b002e02fc1a08b3e817f18a406f866b002e056405f89fb0ce224ec1a08cdc817f18a406f866b1382005c0068587046a14ec05f803b065e1b140cf834105a224ac4b484df07561dc40f08bd70fc6080c0778d7b13dd07861d582d10b0e015423b8235046e2db40d78209134e308c3cd8725076e33ec2da419f8c52037c33589c1002e00ec1a084be817f18a406f803b001620fc4ca89eb135e19cc54a8981110e119429b886300aa075c1a08017063e30da01dc9eb007502563368341002d020e0028063013d00ee01d80170cda18a45d580de807726e4098862901be19a41a08094801718a400580de8047160455c401d993e08c2005c00b0d06327445d82cd00461a9c69f84ed06620072011c00b0d060cf200ec02304ba00ec0058683193a22ec16689eb003a27044d7825506820ab2011c25d007627044f5800b0d06327445d82cd003a0cfc0428497001a0cbc36286710aee19cc23289af10de37dc3f0881b10820eac041825510d2048407c8e07013a0d540b78c55042e20a436680bb0736078402580690a02008c3c8408384ba00ec4d78abb017e2e72005c25d007619cc4e089af033e19e404181e509162aec459800b173a0c2c05f8665097d07960cf867903ca08144fd866517390816102819f0cf207944e089eb135e0954142866310f90a1615689611b9220d2102c19f0cf225440f2c9eb12fe0b2c4d78885138220f40f28255097d079612e803b0ce227ec5ce833f19b9020e0cf867904ba00ec338833f010627ec54983488107097401d8673033e19c432286430c7600344f586790d020f5458281e5085608141be825d007619c431d8645085619cc321800d13d619e434083d5160a0794102808307c60fac00e8657135e18a404d8669058a2b7422280e300c907960f286a30a320dfa0cfc25d007619c4339835d0c760cfc14283d109162aec5ce8341033d0a1612e89eb0ce20d74322863b143e27ec5498285173a211c4108b690cca11ca1aec25d007627ac1a0833d143e1aa41b8808300f2193c20883d113f60a141ae433d84ba00ec1a08671138219cc4f589af0c820cc419e89fb050a25e41aecb9d0cca237a19ec25d00760cfc4f5801d068219c419e8abb06932e740cfc19f0cca337219ec9c1135e0954156866311090cc64f582cb00390ab633184be84bb19ac4f5801d059a020c12e86a90c8219c212ec9eb0cf21dda0b2c16504b90a16549801d05ea3824142419f8682199441e40bf868202d63328884803b24742738835003a26bc43e80b50076003433989c10ce2119419f857710b201540cf88d7063a084c62b89611c12255423f80bf067a2aaa0cfc33f0ce627445da819f04aa2a74075419f976a0b444e089fb0692185c11883fb16a502d64d7887d003a139c05a897f102a067c46b883511e625847048a28833f19e464e88150ce619c40cf80ea816b0b94654401d803a26bc43e401d89ce08d400e85f106620d741ef8d3f1a6e1a0429984550ce500761b688d706aa20d418e8a770e721b24109891d003a00ec247866712fe19c4339857708ca14dc02a81d50fdd00761b688d706aa20d418e8a770e7629fc39c86c90426020c0428805123a0034339867108ca15dc4798055105607040ea896102521b74095801d055a22cc7048955016a1aec0c485ec89cf26e4514803b06821396685897e891f0bd468388351c121d744b0448d93d621f21aeccd915cd051e5df8317028e196453143499bf6344a12ac36d19b209545738617066e051c70c830a828f0db40a34337801e0b744bb42cb93720a163348b9c83731b3c47b40478d6e0cdc35b86b3182a27ec4c789b9037209bc023425586da30ec16541b981661df4054c255015206e416541f981662202078c59919e900360e5848d091e0d2c0e58349121e037c0a2884b001a382c56a89070b7607e41798baf125900360e580e301a21e7c17882ed0692212c0a280df0696243c006848f1c162b5448385bb0a6203c468c84e509cd00361a581cb001a07e4487814d8cc6241a006c285039605342478b93028a1b1448880df121e340436a84bd031a0d74168829d11962f44481847b001a383c1d4890910d90d7627782f2829b123c1a481cb121e037c0a2884b06ba21b4607814c86bb037c0a2814d01be18a429884bd01be0514684818d08ee0154525858915aa10143c2835d0eb22bea277c0e301a21c12273c1f91c19139634189c6897f237c25f883c891b123409844bf91e6))) (q (q (ReplayFast.packedGroup 6 0x8e6005823883b30c640ec43a781c62eba08bc67b022d0e960058d4082c7195c0b14241801a0902023c00b008d0b1616289008057002c0154365934624321a7c9830fed0d0e29688ee822f17646bf405d822e2fd45af405b80ba016c2248cd8860f03341a7426b901e002c405422989da0082087c10f09e611720b0c83b001620e20a8c9270016248a0a3c0c3016e21ca057c0af0746042e1ea897c815f09ac1d3852d015e379c21d843d14a23504556863d02c213ac11440af84d60e9c5e982f31a2e14b42a8864b0ca6051c30a8411098201cc1c6815119b2042c057426b881a32ba05fc7a108fa36043bd402f84d600bc2bb82350b0214b457185f1100e0bbc66c8419060e24846a083ed14c2346447e80bf0746320a183c41f1a8e06fc1838c4e85df0f14546421986ca08620f4c4f10041030605e80c103d103fe03c82cd01fd026604c864885b3106c24384c1088109060e5890c805f09042bb867104d61604017857705b226440368a3107490b66017808e857b2f4c68b8b150f5908e626282388347137c2368800818f1624485402f848200bc2c0826f04d500be120802f01ea199c0d1402f848215dc0058581005e281c2968629182a08d40f58d171bce031c0a384c1071a0af466c84110ada18540398151141a042e0858a04828f21fc503852d001631bc0cb860d0c9615b403c897119b213cc0a340c7848215dc2c0802f10fe0e7c16c80c718dd0b6600582410b0215dc0178a0703d6379c43f83a3156a2f4c68b852d05b2033c25584a1141a1104080810d09250b662bb824100161604296802f140e07ac6f3887f07462ad45e98d17046a19842558a050942283466c8459088102fe4b880bf15e10aa669685b882c314b450b40e1835600d2017c2410016350420d85bb0b0214b43148c150042068c2bb802f19b2058433084a50d0e128415482d911e220ec02a82290d661244102844108ba02c407080ef012a12f40c686ed0d1908a655984790c7a1f04292856f0452269216cc00b106d0aa63458551088a0bbc21541618482160429681a30aee19640b0855708562f2468b41618482068c1d18bd3106d00be0058d4108360d0c296868b046a15b42b8863f07f2154450281b505b210fc15482d1060e00bc1bf844502c20d4221fc41b0016198425084451bce10ae33380f487f314b42b6863d0c2a17e42b8800b1a82106c010868b0aae0e8c1fc83cd05b224a4382883701a20bca1fcc41b001608d446e822f037e1984252868709421b141fc84530fae2f0c3598ab287f32374682831d01ea20cc41d41a3834615dc2c486711315068e2bb800b0b02264409781a30bbe03641cf80c78c1a026406342ef83d60bbc27743eb81ba121c1e341038206187a16cc2d91bc10e7647385eb0bb20e72053c4eb014e12ba1f1c4c714dd05f6275817c87bf002c09781ec87ab04bc21242958c2a192a097c471052a130c1a0800b047204ba132c26504ce21ca14ac00b07aa24320b8c1710f260e3408a425384a6093c14a82f3038a260a00ec30700390f5e4d2851f0c210f561ea85d50cf60d04473800b14810f5600589210016132c11c897d06820f4633580f480f70c8c192826300f50e762648487087d0e0e1c1890e804f19740138af487370f5c485438383ca242a1aec883067f002c0fc40b590da220c006800b03f20d0444285c9067e025405a8877001607e44dc8abb15aa206a1a7c1010c3d02d65cd80b4869b3614179416b869e02520b4c6b502d605a461041a1834202521a4c34106890d1e1a38094813f017c04f8726867b2a6c43c4331953625a2187c21304d21c244da89c486171f143918c2c81af035c04a42cb9a1a15b215fc5c709722cf2142c573012907a61a68094804300844c081e90cd6231a010c28500410ae602d8d03128500860108886855b2aec51f4285855a025454a82851329079615a85c903c90ac6202815c855b07a44638993050a265448885370ce60ab441f84890cda2572156c00b131e07a407488c6850b07a433388c684bb0e3c12ac46b07f1089615a81d31a9506960d2809483d3264c112883f03d21b52112c993044a244455d82be844b24440cf89930016263c0068341190e26520f4ca89033e24c4006830f110e002c4c782b50b922fcc3e2872303cb162415c419f867e025604a885e832b070c0f4414788f22d9a064c2d5180502a65eb8443083a203204ac19510c219cc005885d0152218c04a86b51096067c2ff81e5108214dc06482b511ca120c3d988190e260d0400b802916f9025604a839c8153067c0ca88610ce602a4245881910960d040a38016815319cc0cf809510a635844fd80a9109502560ca8861012a212a0d8c66d002d067e0cf801704de151a0cfc195125e21820cac66310b209bc339819504aa20620cac00b10ba07944208195002e003415a85c9033e15fc15c87ab0eb2101402a8973044a21520cfcabb036106560cf81950ce609563328d60832b212c40c826f032a19cc0a380a9044b27ec0d8c66510a502a640c81e51082002c0548ac0828f0794420805508ca0c7c55d847f10a6215456080c107561c0c1b680ef028d065640c826f0016217443186b1044a19cc0f2884100aa002c42e85ff063e15fc42687dd08ca121423f885310aa2b0406083ab184e0ec438182490dca1c2407b83991522) (ReplayFast.packedGroup 6 0x122441280c7121e011c23287590f0a0e842be847b12060eac3aa89b5053e081c56c8173023603cc07b80d305ea2a6c47c87f102d61d8c36b805103221bc43a48ddf029e0d8c26c8021064a23820b5c75713760afa010c41f06e6008208dc01d120211ec48183ab01be15f42428405018e243c023860102d62abc08d416b8c021d543ac89b50f56159414386368237241c00e890108f6240c1d580df0afa121420280c7121e011c244882508ca09544b986c3071e006c08d886d02d61e9c3d88207136a1e2456c829f0a2202e20b5c469051616ec0f84111803a240423d89030756037c2be8485080a031c48780470912209423281550222058e62387550f4e0954361846905160e3c43685bb0b8607c44834155831213842cf4111803a24042428489104a037c2be847b12060eac5f8808d811a1fc435f8751003a2404242847b1206037c1d5857d080a031c487846511f21e6c3e3829f0cc60afc1818bed0ee5034e00e890108f6240c063890f09122094465836511e6315c43682090cc6241c53e8e30818f007448080df018e04440694145840e03e426f846d0899034e06988ad04de339a069c0c7003a240406f814501a619cc036847b090a240c66c86b51536163429688d50ae20b4c067820911c2326c465412993ca13da069c907018e007448080df01a604464fd890315362aea069c01d1202076c404886d028a11bc00680c7003a240406f8abb080a1ad426f83c30f621e24610818d1749031e00e890101be002c377816310da034c46589b9018e044400686710ce60b4455d89fb0252241c1f4876b0b8a28844c486950ece06b421a8bd7164e080c1a789ef0cb615ac0c04129803a24044fd890301be101433984650ce2209402a826f075625cc3aa8207136a04a410485651b2617e426c84f082530b442178b6d0cc215145eb411182c621b400e89011372209402a80df115a339c339847b090a09bc4818405075625cc0f1875f037205aa069c0df046e03d40068251120e17140b1886d0b0a0fa4005839b05ea0a740a286d50dde00744808b330e161c443c78a7f0a7e0e3c144866f0252240c20c811102aa1dac2b380d28253015407c846f154604a4058844709920634268428984a2241c11b80f5001a058c1f4886d01be16142e2800b07360bd414e814516661c2c3c7853f071e1c343d5871114fe0154377801d1202119423d84851206101407c8635025217e405884f109da29b41444251846e03d40a282f502c621b4377801d120219cc23d890319b223cc2c6852d11aa03243f9423785ea058c436801d1202321433589070ce611ec244826f120631dc41241638ce200744808673090a26e44fd86ef0b2a166c4838237154e19ac07a816305a21d9c33082f314ca14e41258ca10b620bdc27e84f0846f16542bb801d120226e441289fb120611bc37788cb06ca08dc1dd83550e762a7a11bc4ef183613b2106c45f02fe13da0efc3ab0afe1e543ab829f0852360a055c533099613c42ba81e919b1025626c84ee803b00744f640878626115c277403184aa0e44043401d965e09bc5978031003a1262018cb2f012a037c2be8145001a109c00580ab1b6e08d40ef8d870fb62f5c561867305a21b54005806d174a039c00380311a46049c22b89d1062a0dd4118412789e2049c27741df80aa0e6c46583650426090c388870d14fe1eac5558ba5070502ae36a8690803b08d45978095028a1b542138d8700da2e94459801d12060c3411b88ca803b08d40a288b312060c3446582d117ae19c40fe81eb0a8a386c3308bc90156274418a8375003902566ce867310da077c16886d5084e037c005825108fe240c04a86b10ce2243c3b58ba5041a0bcc11bc237001e092600380e6841b01b433882d10a9a07f40f585450d2a386c33084c30156274418a82a3003902561d5814500aa0034005839b01be17fc2be847511f21fc45a6824907620e3c1cb839107321c243d389070c6616ec2e485bd121e01b434a833907c20254691809d038e08344394251801a002c1cd80df0bfe15f40a286650d6a2d1c59441df828a0034005839b01be232c1b28213038236e438441ad920e09442d485ab0b5a0f3c2dd81ad0b2a0b2a0d6c90710da0fa455d8181904a0154005839b1832037c335840501ea034c2ba8209047e1c2c386878f0f5614fc31c838f0d6a13b4278818109fa106406781de81a70ea466c80d30832033c1b240878516021a046c46d011905660ac81ac89a7056426944cd82b213521a8c15906a1039e0ac80e680df0564037415782b2055a0a9c15902a50256266809489a3134404a433b867602521bcc69706f113e634b868889ef1a5c27f44f58d2e168a279c6970c450086357802089e31a9c01044ef8d560082276c6a9004113ae356802089cf13d401044cb8c32008225fc4f9004112e630d802086e30dc4010436f86de00821bac37500410dde1bb8020894313dc010448f89f60082246c61d00410d9e1b3802086db0db4010448b8d460082241c617004111c6307802088b317c401044558d4a00821b9c373004110fe341802088571a04010441f8d0a00820a0c5bd02810c3e18c830e83ab16040ea430d85ea0c32183c005060d0276079809c873b01b41ce43c38b0a0f0a06cc00b01b1096e2cc825a881b0c743a343f981661df21eac687136d)) (q (ReplayFast.packedGroup 6 0x307c46f836d13a21e942b584ed09d610fc2db4399855a07b415481310672264409e883c83db0aa4015800f068207b21cbc34105890e4e19c82cb05890e064dc8344858b2644005898c853f00ac15480b50672037c4048424851719b4162424b8cb210fc54c84fc8243001406d87de81bf00ac159800f07020aa419c839301be08d433185a11321037e0fc8895016a067c06f84250ce219cc232828b0242382c46f847312b60db436c8a850f4a1ed412580d117ad0a2e705892a824319a409889fb1c1615e44098969080a03e41d5809d0242266c3ba871f0e4225cc49b899900961aec1af411f823e1e5c14f40df8af2171441d88270fb220f4339804717e612f423287c50f8e1c8c3c484050cca037c24e86310516142409885fb17da27ec418439380160e26015833908490e0e3b28870870300ac15483390cc626444dc866902610ce619c800e86ef0d040074373887e13f217bc48303df0db43d081ef05ee01ca163c6ef058e01fc0c4837286eb01ac20083d886e7123c277436591ba002c46d43638622324418b42b3801e0acc19cc34105510cb633688d08357220c4c580e901e9027e0d58487013d028621f84c1083600840508153095d0c7e10f8de686372aec4b143158cca20ba186c83b15762c7217bc105005a08c4169c2db06250b3e21584cb09d90b36263892085670acc21941bf831206fa004c0dd090e10ac00488028597198c01541ad839603d2046c0ef01f202344b3417188f205c426384c1124210ac26581ac857f19ac01542b395760aca0b8c1e9011a05c429242b39aca0ab451f8131151219c43328473051d0ab6007819f05530f4401542a786ee2c4a151c4cb09e100262638008852b19a4015428f871220f2128c4cb0b7102ae21580aa8057094445e802b1c21093e20785268057241c151824f12fa002c01588090a6e10d4153828f12a627ec4b0868f052a235c54d8163046e13f403e8ae0852b094445e82a7052a20d41a3818d017a0a8c4be828f12a627ec4b088090636384a153c97d04a20ab2151c87d04a222f414a8835063e14dc577897d001625ec15a8b33018223a214ac251117a25f44dc8a26841f083c122417d898606a40be424f852a19ec1e783c512fa1a541a3824f1372134c544424f84a228fc41a897d052a19ec34a84b1068e239c0c68251117a02f4005897b0a6e19ec1e780e9080a11dc43e880913f6258454d8671049e16bc18d88d702c6136413f87810a15093e4b080ef01f2235c1b68163062e13f41278934852b094445e82951a6e0d1c1478953099e1a5429b86ef12fa002c4dc897b106a03a443e8809157627ec1ed429d8cfa322a14ac67d04a222f434a84c5144d0a3e128866d11790a261148162812302446ac428788aa149a128c25112f9097e25a804705620032128c00d04a225fc483819f050e26e441a8abb0016173412f428784a2139212fcad512f509461a08906846f0db4276420388620e8c1e68d32837711640c4814d0375037e20080de84030d5c3b28c4b0bad07ee250849283e3132c21582a90ae907be166837e83db19a44c889b912b5076e2558156837f06ec276837f091a0b3a0ddc45909d906e61b6837e836b0d6c03d41ad83d213c20a1c1e90a19042e08581ac82370bac330410b82160f9c260811a8013130424380dd0012004c008832d028506b61ef813082cb0a9c27a816500be06220c8c837132106261b8836f00e50606328825f082201820b5c235011105561b6837f01d6145424184ea819f14b4067411d825e002c0aa84c1023a25620b1c36d09dd055600583e71242042e2e9800b0215053e4c886c512ce05843598c9a829b195421f842b051e15b20a5c43f0856248208ec00b03d9046e005892082230b0414a40d98a6a2c02063c0d9018d03de02982b30115037e2e784bb00d60e4c37d40d98132002c0f740d7845a09b2069c35b02e61f2c146804f1bea2f0c13380010c110266097806d01b2177c2c58a310c1a0262063c34101e9023620c847903d21172007c00f1219011606b8d66807b0eac23783b680431304507401d8452049a007c673018e243c0a68021003a2404046886d007a034c3cf800f08760112069c021003a24041d180d3008b06ec022403d803a240423d8cd90042163429685710ada031c4878485008e12244128903125206fc0da88cb06ca00f40228555085a23841cf85a90cc22f4421f8b2681a7008400e89010912209424280c701be002c1d1804501ee07ec456838311f60802007c0210b1a0074480847b19b214b42b68571054a031c005800f083a1fcc16e86610b6613cc21f8c6f164e052c1c0800b01a6052a07bc00d08f63364005858d0a5a23540a5856d01a711142d48408811b2024010c0df003a24042428405018e243c0238489104a11ec48184650afa0eac01081630119008606980df003a240424284050912209423d890308ca04740108c24811b119400e890108f6240c04680f384fe1d52046c0df08ca0074480848508f6240c2448825018e243c02383ab01e615f449b808c81e703dc0aa40d381a60074480847b12060eac06f857d090a1014063890f0912209447c87f1022203dc079811b0cc6241c010893712e61b0c2f6804b10da1aec0d787eb1c61008600e890108f6240c1d580df0afa1d544da8be701be00744808485080a) (ReplayFast.packedGroup 6 0x20ec017898b0b920ad435880ab1312379c5eb81c703fa0e3455a80cf15aa336402a80d303ca111425884c1098e19dc00887c90b661c4c6df834281a70f942b8856d045a16cc27940ab85a2072c1f28419015607ac11581c5033a089c197807704e1032e0cf82d107ca0f44177883b019611244c48de717ae0e340d18cd914d2034c2b641a387ca1acc25e818d03461e044e7402b988a00aa101c2030055026604c802a886325b401540cf819e00aa216c9f100550fae1f5802a85df0bbc01543e387c600aa1cec39d005508e611c802a804f009c0154117822e00aa212ccf700550af615e802a805f00bc0154343868600aa02dc05b00550e9646c802a81e303c4015434d869a00aa15cc2b900550816102802a815302a401540c9819200aa13cc27900550c0e1d2802a85530aa4181441f9a7a00aa10ec21d00550b7e16f802a8443088401540b9855202e217fc2ff005501b6036802a84b7096c0154043808600aa1f6c3ed00550fc61f8802a881f2354015440993d200aa1f9c3f300551006505802a87d3163c01543e7951600aa1f2c52d00550f8643f802a87bf189401543db946200aa1ecc8cd00550f462c5802a84df09bc01543cd945600aa1e4c81700550f1e632802a87871f9c01543a7874e00aa1dec80d00550eee70b802a876f34cc01543b1977200aa1cfcddb00550e6e6eb802a8727150c015438d9a2e00aa1c4c8b100550e16691802a86ef297c015436b98de00aa1b4cc5f00550d3e1e4802a86530f94015432598ea00aa18fcc0f00550c1e535802a85fb176401542f78aae00aa176c54b0055079e0f3802a83fb07f401541eb83d600aa151c5e100550a462f5802a85130e7c01541f58aa200aa0f2c54f0055076e2a9802a8377156401541978ab600aa0b8c5490055056e298802a829b14bc01541498b3200aa08dc5df005504360fa802a81a7248430a84c1094a25342088ab2819700ac2c582d1039614b4213832112ce02ac0f5822b0f7607140ce832f0c2a09c2055c02b033e0b446f38bd7065e07f468b8d29021a28341b581da812310fc14440159322003c01580f5015614b400a883b022206ec04883eb001207f40f58ab50235024601581cb110600bc4c584050f72067a00ac02b01ea02ac41d80dd0222032c1f581a9002a07f40318091065e01dc03a837906fd032e01580f50156090441d811101ba1acc40788dd065e220c362835b033e12f40658bf30d1a262c2dd85d10b82205c1d38d1701a61e04081896708d6137c50e89e30fae1cfc03d410388fa040a069c1730f960bda065c4bd0d8a0d6c40786b30f7a1f140b987cb0e46032c027832517860a344fa8dab03ca099c0a483bd1692034c2e883950df5044601580dd0a5a163c53581f507e225d42c840ab81562642057c02b0a5a162c22c82ef029a15b453a8cd8815724340158119060e08d407a88dd063a067c05781bb1316072c1978c87011a05c402a896708de044405880e301a21fbc10480ab0686065c15e4111805604640b88cd9046a06ec296815b03960bcc015865917a633dc1e38111074d08be0158661087e052c637834f0ab1065e246827082b7345c1488a05083a19842a7814b098e1112088c51305461022057c02b033e237418e802f046a14b421381cb065e1b140cb815b0642259c23c81111bce0bc417680af08a61ac43d987c90fae34ec33b82fd13e9044623c88dd071a008425881110d6219dc1b487bc822300ac296898b0222162c0f583ec832f00ac46e802f00561acc25e818d06b60c7440781190a5a12444ff84dd032e29242c58c871315065e02a84bd031a0c7437286f30e121e043de831e815f00ac6f381eb0a5a262c2c583ed102e155c260841b087602bc3238aac8223262c015858b032e0e94088822e863f012419486dd0a221a342e08872837700ac296858b05de11640dd814d0ade15b4278807715e2336425083ec860f00ac08c852d01ea220c2c78a6b03ea2f4c179831f19a50aa629d802b80560aa2084c00308fa042418389a914a50afe46888dd13722082113c2d1027e138c11387a4852b199c00b402b801e00ac0e5415b86b60c7402a846f01f2119c54f87350e761d0453f832502b604aa10cc0fb0a390356066810101a904b6602812d179d084624f820d841a116a0ebccf91742086206fc0e506fd00ae015866307120ec41c9802b0736161415a81d70712037c00785c50d6a08441548295137210141e187a70f661eac3e587130eb20ddc41e88df00aa1b0c11f82090f4a33b41aa813f0d8a287404289d917162e841c2421187360e2400782bf01ea0a544dc8211068220f2108c39301be00ac18e8210873700ac331838907360ec655d829487470d044b4439b855202d41c4880901be003c1548389052a0e4c4fd834106610a56154829502610e661ad87290e5a05cc3e58719019627d434f862b04f90d2e35a84d714390ce615284f285ef27d40278bc309ba0a344d840d384d6054406986c485970d1c16242b38cce0b1214fc43f094213ba125c9b9051507be0f782f700fa08dc12584ea81bf0b2c06f829f001a264406f834a853f00ac14f866b11890ab609e8990853f003c06f853683db0d54543818881bf00ac331829f07260ad4015858503ae0aa406f800f056607b415683990672264441e86710d7a01540c689fb12d2)))) (q (q (ReplayFast.packedGroup 6 0xb2411c8597066a00bc32986c5086e10541ad807513e6381427b80ef187902b61a98c2c81570d1c0c840a383b227f413440a18332037a04cc015142234a2017c06d0236165c0ed829d005d01ce15284f480b71ac44c54051994a0052021c015063a084c3de89b3060100be32a865d029a296200ac26f00290066036829114b5005600a8b890031005600a8a4080430ac44c5401983e6005600c89b9002a01b401080ab064a239c010802f015e2432017c0150042016c02880d300da036c66c80ab064a028c4c5840512ce11ac1f2890d0d6a137c01780430962080c45a8a01069606ec2fc83551872035a021c01500da008405583250d2900be19a80148043005400c83e500e600bc24380a100320054039802f0992121c1cd80f50132262c55480d311ba249c407806d121a239c0d48347073a05f419a85bb0a4a008466c86c509b202c4021888303a60c641cc8d1e80e72e2400a402f802a01b405b802f064a01cc0568cd9025222d434a40ad802a02dc017832500da0f9453a890d002a0cd40b64073802a0c94069806d07ca0fa40a283e707c2088420f836b05c2132c08885b8805f02dc00a80f50132262c20288dd01a601b400c83e50836041c66c8073110602b401781d306320ad4650841b002a01b400c83e50b760bb453680b11b020ba406c872d0aea1c8c11d4073816e005400c83e5020e01cc48640b7802a03d404c898b080a034c46e8927101e243435a80bf068e0334441802f056a02dc4b38109120a18e42fe85cb1a5e137c18c86b506b632b44e6834b0fae082c2598146816f034c00a80f50132262c15a831903a600bc35a8927101e006423e8419019e1b1414083610e121c5439487a7177609141128d1f120a014c02680b70bfa06d44398a45166e1d14259849a819b00544868325068e02644c586b5124e203c06983e907ce0f8420f836b019a16944b3833509be11ac362835b195a0d2c3eb87d509761cfc3c489e300f502fe00a80f50132262c35a890d080a2374493880f01a6125c080896709be02fc441802f06320ad408489050c7217f42e58347066a1b1465689cd0fae082c0a3c731028e347a084c2b50632074c23584df0f4e1ecc3d889b3040e1f2c389878914aa05a41078268817f33641e7890d002a02641ec8339017d040600a84c5079e243446e80d3003211f40678d6702021b14058888306b60c6468f899d0e51014600a80ab00a1035e2dc80d70ae9036e00c83e518d611f420c8a7506ee320a057c0150156016c069806d003204240b184fd02ea01d40df40ab80da006420d84c5128e088416e80db071502861ce80af045202ac0cd80a1034104a61f282fd03e102b61f280ac81b7036c212411187ca0fa41ef8274808b13440224107883211f426284a1015601143a981070e99010e1f483cf0716010c10f81e70251041e22e810702a5031e057839c815b15c406c80ac80e7005406380d300da00641f2811107d20c1c19a834719b20f6c2b8806f0ada104c1528529099606240398423097e13ba0b6c0d3002a01b41f286951942133c21184cb059e06542dc410187d2006408880c700da0f9453a80cd05c6079c0b640cd8032033423e810082db2a8410f812989e60a6c12c410195ee05b409440cf80320f9423e841901560ddc06740d3921a14dc00a40cf80320f9423e8177041902fe1f4801907ca15b42b78aa119b2088c05f40ab88360f540558377071502be11484c10a4902b61f287f280b7016c00c40a3879207fc1e1401984de0062028c32500a1005649380148033249c00c82f5002a01b40c982b907ea24341a080c701ea1ff44c58537018223aa028c06d0572033c20e82ff077a100200cc92701a60f9400c8991107601b408082e5121a031c29b834703560fa4183814500a2028c110832504520efc05740a38032034c4c88101121a0b941f283e9060e05141108051064a0efc05182e3043e107c66940a3898a02b4051874d03f6283a028c06d07d20f6c29b83e507ce0f7c19a841f04ea01420a2c3e507d20c1c20d8ab5064a0f7a080c0d301ea04dc48640af89de1d340bc80ae80a301b41f28ca104a2004200cc01500da040446e880f121a20ec00c84c911ce0d1c1a08325066a074407a80c1014e1b144b3835b01f211bc2818e0512361cd40c5804b0e82247a00cc015121a0d0400a890d018e262c35a883b11ba040403683e503a203d4060805107d200640e3841f05d21ca40a2896714ea292417086c480a320ec0d583468033030423b890d018e262c20286b5101e01b41f2823507d20f341f38307071e0c94262801912ce051407c8bd10dca00fc19d86c48033106c1f28a75077e1b141ad8a49113e1ca43aa83a905d20ed400c81cf00a2067402783af04c61f5c4eb86fc833b1d0c3a087370f9e2edc0eb40a7883611e4053414983f2078446041018a6e2432069c9270d160052065c149016502be056815281571a1c16f4015824609bc4868991002a03d40cf82d101560db43d28313045602bc06e840902020f041c581c90f6e133400440af86da1e9411582d1015e072c0cf883b1316379c2e48bd715aa07f40488ab5059e0dac16684448157005407a819f05a202ac06e840907962f5c197807503d62ad406780d309f2055c065833281a71024256838b0197040450640ab8396067c1f980b50196) (q (ReplayFast.packedGroup 6 0xe741cf841b0439006600a80f511ba019c2ff857d00d60c3c00d805f00ce20dc4c8862911060064520401f80ee01d41bc4019803206a4243801f0992027c20b852a80d714dc0914067803603d44c5812f0245017e07a801b1076017c0448837132204bc29b834701d2262a02fc015107603d400d88dd106e2644036812f13160cd42ff857d0d8a0d6c52084c911ce0c9405389670756140c5fc855e80af121c063405386da13ac0b184710caa0dac0dd403f8546193a011c2c9031210441d28651023a0a1a00fc17d0739006e00a8023016618a4407892701ea15f4202803f032201b429b83350d8a006c11a82b5003e259c235866d12b2013446e836d02c608dc05084d909fa17e414e80930b760402026c0150756074c2be8319042630bc067826918a6013402987090366086200fc0150036064429b803f016615f407a83ad003e290201cc31705b60fba00fc01518d631a446e8d0501de084c051401b8322008c07a80b3007e02dc06c866d002a0cd436285370afa0eac08f846b07ea02244418347080a249c4078959003e03b401c8085031e062400d844b0a15006e00a857d0756047c26c84db09d617e406f8015031e019c15b84050afa1b2c392808b02be095400d82e70172172c13e87170c6900e600a857d080a0eac08f80ed08d601c408c8629020e04243cd87b10e360f4c03585cb0826044401c839500ae0dc40c4807f00be069c04d812100dd00e600a85cb04aa1d641ba401f802a256419a86c50a6e15f41d5811f08d60fd41a38119080a249c40780d7007202543c0878d0f0a081c39886f90e3a1d6456c8c2504aa0e3c00f80db01720adc033818f07a6172c13e815f038e02c41c28a6d124100e600a846b075601c41aa8189010a041c39d872f0072030c6f9407186b203f202bc01500e217b43688057184a1d5410381170bf218ac275827d09b2073c52a86ba822f00541d5857d05f209fa088c015055e180431a4109802a041c3a2879b0afa0eac08f829900f5041e00a857d0756047c23584050e4a1d6c612825515b2006c02b80b90da21b4c2e5876501fa01c415782630c02085c37081018f4e18d2076c015075611ac25984bb0a0a189c3a78acf0551025600a83350d8a14dc2be83ab023e11ac1fa834702321014493880f01ae02543cd872f0abe17e427584d90a161dbc569818f0eea007c06d8c34812b005419a86c50a6e0eac23583f5068e01b408c8405124e203c3928c2504aa006c06d818f012a142a06dc01500ae1b4c3b280fd0bda00e415782630c02085c36f873881af00541d5846b124e12cc25d85050c4e1d3c154893f0ea902de0c8802301ea02cc01f80d90cda005419a86c50a6e15f41d5811f08d60fd40448883068e04642028927101e256406b87810f0a1e1c10387590e462b64612825508d2006c05c85cb093a02da06bc0150a6e15f41d5811f08d60464202862901a61ec423480d701da0d541b8818900fe017c0d3812101fa036c2848bed07a6104c037809a81fb03f40b740d780da035a076c0150afa10143d88469023e03b42fc84eb09b2142461084b30976061c3b140ed802a037e3cd855e81b300fc0c8802319ca03644ac40db896612ec3b140d9802a220c03683ad12ce0c84163847d18d234741bb84210942107c3d68431064a2c0c33086950762095c0e188b5087a04cc08b84b90ef5035e24e8a3707ed034e00a857d0756047c20287250eb6309412a8ad9003602e425d840307ee061c02b86d10da601c43b282af04c61804234821705261eca067c01506ae18045fd403f802a02cc202857d01ea249c4078023075a20ec248819100da14dc1a380c1031a03a404483f503a20cd436280cd12ce290420c803f0e761d143d8872f05d207740e781ed028213b42fc8635056e09dc1c18439064d00fe0c6806d14fe1e2401f80ef08c61364250850b064a28d2066ce13002902de02b86d10da601c407e835e8167008c0c880f5131602cc0448045016e064a059c01501ea008c0c8898b066a1b14216806d11ba02cc4418a41116a11c408b826109da0d546878d14817f0c0c1b58196808b00541b6800303dd00de00a80cb059200dc0e684830f4100de00a80cb05920dfc0e6847102c9008e6728022805f00542be86b50eae1e0c3d487cf002a17fc2548405185a00dc31b84690b9616f415b8c090ec62cdc0b38c20805b101c45f402392b200540c8802f05ea0eb40228c6b07ea259c15d8a9b09be262c21683350a6e22d401685f91272008a049c93f002900b600a806d0b2e10b408d8003022e23b401680790c9e10540498077034e0ff413681b7070901160c8802f05ea20ec07a80b707e900be00a8191005e03d4022880f124e23744418d05068e0cd429b86c503a60d6c6c487350e72267c3a086c91a3e29cc0618053123d011600a80b30bfe1ad4407892712b223742be8a9b080a14dc4b38045066a1b141ad805113b21f5c3e985cb0b7a1cfc39181b5056e18da059c0150166032c08d842d0592194c1ee81bc805f064401780f51076220c05bc34703c214da017c01503a2064405580f5101e249c41d895911ba11dc05e818d005e17fc35a84050afa14dc05780ed0c6e11a42e585bd056e09ec59b88ff05d102be00a87a70f6626d43e586cf0ac21a6c17d803e805f005423b806d075a02cc065811b085a) (ReplayFast.packedGroup 6 0xe401288de80730d040004025802a00041208039056a17fc4c88a89065e1ad447286c5004a1e9a014c005000200a41a088de8053005400f800500020b94014821300860a3c0d6831d056a070438489b3124a2252027c015132222cc01d4043802a17fc00086b5068200542bf8213132220f4006831d00aa0ad412188fb11c900e600080b5005b0c7c09b402980020d040028001016a0c7c4c840258f96014200fc005072e0002002c015000a007c2bf80290002009446e800d1166172415a88d307560caa012c005003e000412080150002029443d401f802a001411a80290002009454481a906ca0cbc4c582130d8a00b40fe82f1071a03fc4d6801f0106018c23284810276259c07783ab089e2f6c647402d8052009400083eb0cca148a012c00500020d940b08019065e00e2002c0290002001454480b5021a0fac0474005802a005c00080050d6202d4197831f0d8a2374407892700a215f43eb87cf0fa61cfc4dd8723009e02040e585c904ce0ecc0da4005805200040fc80b5021a032c078836905920eec0168181000a0094013834c805b01cc00a4029802a1acc0148581002e12f400c82b1005200b434583650086002c1c04043846a1acc000832f0d8a010c047805f92ce000421380dd064211f41a7837702060e32021c01509be365c656402d802a00a42c086b3002e12f40168041880a057400c402d802a005c25e80290d6600640a8836502c2084c18e802d081a07040ea827b00861a32016c01508ee0c7425e85810d661c2438889b50f9629fc3c48041138a00543028607097a1acc0c68ba7005a144463987628073005418e82130d8a24941ad87350e7220ac3a086c9009e09dc0e04029802a1acc0148017097a00e4026c015000202d41f8810d03f2032c12d843105ee0e241c380dd04f20b541024029802a1acc00b84bd005200e600c805f0ced00a60008017067e07e400c80b506ca058400a8927101e063424884bd0d661a2c00083ad065e032c1b482090d8a053c1ad89ff09b200a464780ef08c2125420784628053063435984bd06b627fc39a873b0e6e1d043c487d1009e0a346cc83a08033072c0004017833e0006000801700ce00645448abb0ce200e4034828f005203a429b8c948073000400b831f00322aec5cc401980ce00640348087007201b452683508073005400c804d06da000418f806b0016021c05080390ce6058c11b84fd079e184c2ae82a506fe04d418b40878002005c03589b900d2022a035c06b00720004026867308ca01a40338017010e14dc0f08192810f0054162883d12d2101402a89ab11ed01ae01c80010032013433984650ce215dc034831f110a21e40368163046e13642fc8057802a0eac446403980020134338806900ce2a4c4fd803900da325441e4039802a000400c867306da0c7c0b18237010e115c01c404d802a000400b806b0112160402689b9049619cc02b832d002a0c6410982690e1219b41418d5e80af000402b804d802a0224035806900ce000418f801700160fe401d853701d2209c3ec883110421014235804d1a5d0226035806700020c7c00b887910d2022440d89b917310226668818d017a0332035c001002e2a4c0358b1d00d2000403580890052019c00b80e9011714dc5a140898002005c035808880cf0054000831f01160d1c0338a89012a0a5401d4095802a00040458a8900ce06941428019063e002c1b681b901ca0d8c14b83370462044c169408b8002005c04589b90129024e1b984ea811700540348093050a022c000801700ce0d1c41e89690756078a033c06b00cd02561a38a428127000418f8b62811b077c6c9408b8002005c33382ca80d727ec0004019802a000400c8a891372005c1258a931536102a02fc5c90615015e4dc8056805f005419882c48033000400b8019061a00bc02f80010032005c034806b068e03a455d8089863e2e62035c001002e2aec5a1402f803200bc0358315051d01ae0008285005e14dc034813d12b501a614a800080bf000400b828b005f000455d8019802a000400b802f0bfe15f402f8667003220f418f81931036208415a81d304260c6411e89048033017c01780190002005c033866d01d20c7c43b40678002005c33383470362256a02fc0190002015e00b8537148500be00c802980020a2c00b4019802a000400b83ad0032006c02f8057153620c448b8477005200bc4cf86670662030418f82e903a60cf202bc05f0002002c41c805702920d1a02fc015075a000400c801b002e14dc02b86670661015e00082b3002d012e00a84df040e364a00dcb91083211ec424820d0422129c096839280330054000801700160eb400c8d9f07f217fc35a801b00962a6c202857d1062245c23b8029017a00bc4cf80af015a0ba2025c0150002002c1d6801907f2005c33383470661006e00a800100160eb400c83f9002e199c29b83308033106423d8211183a1102000c001003203d400d8a410352015c091400181ea20ec03380010112338c074806a8003290400a80f5107602ac05e88dd03a2019c2be8019124e203c00d83ad028602344b383ab08de315c10b821500d616bc0c2818b0d7e1b343bf8837132201b419a88e70d8a0c9404e811f092e000436b84e903ba012c034839508a2081c360401981ea006c02f80190246290403684870992))) (q (q (ReplayFast.packedGroup 6 0x54000800505a200341b687a5062603bc0038409000601146f782c3020a002c00e846b04fe1d540138341054a1ed44c683fb15c209741d8400b8002001c00589b912c5002e00a8001000a072c0038017097a00340228003016a16046908020800f0054002800d00020b441b6831301de001c0058671063e19cc1a080b508ca067c009898d107a10142398055026227ec4b480f312e5004e0008007033e0c7c05a86710aee072c02384bd056200540008005001a001c0cf84bd008e19cc232831f016a19c41a0857700160b441b6831301de072c41c8345031a015421389fb12ca09fc37287550f021ef4092803d0a22265c34680bb0b8202e2003c001026e0054002800d00020b441b6831301de072c17a819f07ea20ec2c08477190e063402a80070926259c13f86e50eaa049401e866501620e3c0548522800f00540068001000a067c16881cb1076321c4c582f507ea08d41b687a500520a9c3b0829f17ae01e4181837f02b2025c03b864f046211c4003801307620a24073400d802a000400680190036002c4dc8a9306922a6c00e401b804a006600a800d002e00040028003016a072c34586b3097a006400589b90b020ac41a24019802a003400b84bd000200143598003016a10241d68581057600644b384df07562a6c63d8665009631044c585f90a461e043de83ff01ba26fc3468bd7030616ec1c680ff0c9d006600a8001000a0eb46358962801b000400c800d0ce20d0441e802f002e27ec2398130801b006400081cb008e0c7c33880b50aee067c25e82b1002a006400080050016008c0cf84bd075a006c023816112ca0634006402392c6000200cc001026e00040cf883b031a1acc25e80190002001441d832f0d8a00a45eb802312c500a600282f507ea08d400081eb03fa02641c64023802a1064002847705ea0fd402a8927101e00040cf82d103960eb40588de702b606bc113808500ea008c0778463094a13da011c4bd0d66063409286e50dce05cc3e586f5051a175a00cc967001b273c025878080130ca403740058002003400c8a89004a0014004896280330054000800d0482046400c88dd05ae0d9415f8039063e02d425b857d080a237c023815c80330054000800d0482001400c8023016a084c012800b13722a4c1a48581026234c42028017003a0eac014835506ce0dc40c486c5010a069c038811f0072204c495837b005600b427881270bf205341e2856500ba104c3cd80590e4a01bc4de83b8805b00544958813085610fc5d983d300f61d0c3a089c9011900ae00a83ab080a136427e8dbb15a2125c3ba83910ec61c842144029802a001400c8025001600340008a93003a0eac00b8241004602d44dc8349056a34c40988581042602841a0832f102624ac362811f004e17e4609856501f61e543cd8797018a1c943ad80f704aa36ec56c839117da09941ab86e2804f024c276401d8746000200cc0150002003400c800b13720c7c05a8349026215f400089b90016097c1a44019802a00040068241023200140cf880f124e0cbc25e86c50032259c1d5846b00e200744c584050b921adc5f9857d02ba31043e187c50f8e047c26d87590e461e2401880d2803b18a43328523002a0034314804d0426001401b8dbd0032259c1d58001065e067c06e801d06aa0dc40c4837d005a03bc02c8bd305e607ac1c68ab51412055c21f84a3179205c4222401d802a003400080dd000a18a401b8dbd0032259c00e84d902f6009c2fc84ed0cb210fc17984fd071a05fc504402788d6015a00ec00d000a13bc27586550296120c17787a10c820dfa00cc015001a00040cf84bd048200744c584050d6e15f40ae8018803b0014224800d000218a401b805f12c5006605a810d069e023a006c0010032237416b83651042003401c88df190e0c6a00cc001003200740118341009d007600c800106360054002801900020eb441d801d005202d200ec02b002e00640138665003a2562016cc550029007641d896701f211bc0028019005a0d541b8818906de0df408a801d0296122c263824e803b00541d58001065e1b140868005003a055c506803b09b211443bc89d70e7e0c14191820904c209cc15e403b802a001400084f1024e2b840a683c5074e06ec5e983b70e960bca00ec015079e0072016c0050002072c197810d005a195432c86570856052c21f82f3045e0dac17b825304360dfa016c01500020cbc00284ef09da08a427382a100fe04540ab837f141a269428c82a504f2038c15e4027802a000400283ad004d00ae00a883b000a006400083ad0c52007c1ae802991e6259c013c14312c5006600080190046005c01286710682005441e803b08e6333a012c1370001008e0168000803300540128017097a00642bf86b70081006600a801702c2063423b8025063a09ac0a884bd00020064011832f0d8a2a0453b87ed0e121c2c38881b30dea29fc07b80490401009600a8005000202d40868017063e072c41d8c8703f2032c1b482c9039a120c119802b004a001c1c44025802a00041b48005059207342418233021a03c405f843f08360322004c001001203741f5848705b207ac0fe8ab505d60edc2214023802a015439c873b0d9229fc0ea812a803f000408680cb05920eec00f80eb06fe01dc09c8061004e0bca00fc37d00450016002801f0052) (ReplayFast.packedGroup 4 0xeb40a1800b00120bc40688b6b0862386427383ed03721914029400b80020f1c1d34009802a000400282d106da0c440018bd703d60fec55a82c102aa006a003c00300020c6c00080171076001c004847508de04c40058966800f005400282f507ea1604001800103960eb402d80231316172415a832b13b60eac26c80068013005c009808f000a000400481fd0b4d002600a89670756000400282f507ea20ec02a8581046a019400c8209004a1d5401e838f003a0bc46f380d102b60ec400482f7001a1914010401d800a00045eb801d083a0e32012c001000a081c217801d05e2379c0ad8009001a0c22004c0010012072a010c247000900760018001000a072c5eb838d152e01e400d810b098e13040378921001a0f5c1bf401b800a00045eb80030882111429081e503ea194a00cc015000a0bd41fa823500ca259c0018001107601542c081cb00321c243aa803d071e006c1788de701a2056c1d882f705461914037800d01d60dfc70c8dd88037000c000800503962f5c05481c703d608fc55a82ab088a131c126806f0019006600a83ab000a0bd41fa858103ed004e00b800b011d00360018005027e0dec1be803480170014000802917ae0bd41fa82350006072c20c84791bce038c08783e3044e019403c806f01c1001e28689668007)) (q (ReplayFast.packedGroup 3 0x1e002800300022aec09b40058006001c544808f0006000400280dd07d6121c06a80a903d600ca003c00300020c6c0008963000e00140b5801500060eb40a18009000a0004168836d0626072c00580d116d6386407281b880170054000800505a20db4188800317ae07ac0fe83fb156a0a5c15281b909d6145428c8440801300540008003000a0db40cf82d1062218a400f800900160fec118833704922f5a005c00b000a0004168836d0626000c048807d0582120c08981b9046e13ac215851b007e0042005c003000a0db400082d103d20a9c2758079090603aa004c0150c52000c00f800500020b441b683130122) (ReplayFast.packedGroup 1 0x780010682001c002800315122642003c00500060a3c000800702620d0400282ad002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h32 h36 h58 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z912,(R u36 Z2022 36),Z2813⟩,⟨⟨(R u71 Z332 71),Z3995,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1120 94),Z2256,(R u121 Z3142 121)⟩,⟨⟨Z522,(R Z4070 u32 32),Z522,Z522⟩,(R (R Z1365 u25 25) u59 59),Z2434,Z3477⟩,⟨⟨(R u71 Z751 71),Z4157,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1659,(R u36 Z2657 36),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,(R u121 Z2106 121),Z2855⟩,⟨⟨(R u65 Z418 65),Z4013,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),(R u101 Z2310 101),Z3251⟩,⟨⟨Z560,Z4094,Z560,Z560⟩,Z1447,Z2479,Z3539⟩,⟨Z797,Z1757,(R Z2696 u100 100),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3960,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z994,(R Z2166 u122 122),Z2892⟩,⟨⟨Z456,Z4030,Z456,Z456⟩,Z1217,Z2356,Z3329⟩,⟨⟨(R Z597 u92 92),Z4124,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1539 94),Z2568,Z3591⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),Z2762,Z3875⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3978,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1023,(R Z2221 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z485,(R Z4050 u32 32),Z485,Z485⟩,(R u121 Z1280 121),Z2389,Z3403⟩,⟨⟨(R u94 Z694 94),Z4141,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1571,(R (R Z2616 u49 49) u59 59),Z3663⟩,⟨Z883,(R u101 Z1936 101),Z2791,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,(R u36 Z2030 36),Z2829⟩,⟨⟨(R u7 Z341 7),Z3999,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),Z2265,Z3155⟩,⟨⟨Z529,(R Z4074 u32 32),Z529,Z529⟩,Z1379,Z2456,Z3508⟩,⟨⟨Z765,Z4161,Z765,Z765⟩,(R u101 (R u65 Z1698 65) 101),(R u36 Z2666 36),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,(R Z2139 u41 41),Z2859⟩,⟨⟨(R u65 Z427 65),Z4017,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1177,(R u101 Z2317 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z570,(R Z4098 u60 60),Z570,Z570⟩,(R u94 Z1475 94),(R Z2486 u128 128),Z3563⟩,⟨Z803,Z1765,(R u101 Z2729 101),Z3827⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,Z999,Z2170,(R Z2906 u128 128)⟩,⟨⟨Z467,Z4034,Z467,Z467⟩,Z1226,Z2367,Z3335⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,(R u94 Z1543 94),Z2577,Z3612⟩,⟨Z865,(R u101 Z1896 101),Z2768,Z3879⟩⟩,⟨⟨⟨Z264,Z3982,Z264,Z264⟩,Z1038,(R u36 Z2225 36),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z489,Z4057,Z489,Z489⟩,(R (R Z1309 u25 25) u30 30),Z2406,Z3434⟩,⟨⟨(R u7 Z714 7),Z4145,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1584,Z2624,Z3675⟩,⟨Z897,(R u101 Z1940 101),Z2795,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3934 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z2057,Z2836⟩,⟨⟨(R u71 Z366 71),Z4003,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1149 7),(R Z2273 u100 100),(R u94 Z3194 94)⟩,⟨⟨Z540,(R Z4078 u32 32),Z540,Z540⟩,(R (R Z1389 u92 92) u123 123),Z2461,Z3514⟩,⟨⟨Z776,(R Z4165 u60 60),Z776,Z776⟩,(R u36 Z1723 36),Z2678,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,Z2148,Z2880⟩,⟨⟨Z440,Z4021,Z440,Z440⟩,Z1189,Z2329,Z3266⟩,⟨⟨Z576,Z4114,Z576,Z576⟩,(R u94 Z1528 94),(R u121 Z2523 121),Z3570⟩,⟨(R u1 Z814 1),(R Z1814 u100 100),(R u101 Z2738 101),Z3831⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3970,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1006,(R Z2195 u59 59),(R Z2910 u128 128)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u121 Z1265 121),Z2374,Z3351⟩,⟨⟨Z638,Z4133,Z638,Z638⟩,(R u94 Z1551 94),Z2586,Z3641⟩,⟨Z871,(R u101 (R Z1904 u69 69) 101),Z2773,Z3883⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3986,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1073 u69 69),(R u36 Z2234 36),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z496,Z4061,Z496,Z496⟩,(R u94 Z1331 94),Z2414,Z3449⟩,⟨⟨(R u71 Z736 71),Z4149,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1589,(R Z2644 u123 123),Z3718⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),Z2799,(R Z3909 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,Z940,(R u121 Z2093 121),Z2843⟩,⟨⟨(R u71 Z370 71),Z4009,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),(R u37 Z2285 37),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,Z1396,Z2468,Z3531⟩,⟨Z790,(R u36 Z1727 36),Z2686,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z976,Z2156,Z2885⟩,⟨⟨Z447,Z4026,Z447,Z447⟩,Z1201,Z2343,Z3319⟩,⟨⟨Z583,Z4119,Z583,Z583⟩,(R u94 Z1533 94),Z2537,Z3577⟩,⟨(R u65 Z845 65),(R u36 Z1843 36),Z2748,Z3866⟩⟩,⟨⟨⟨Z178,Z3974,Z178,Z178⟩,(R Z1018 u92 92),Z2205,(R u121 Z2941 121)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R u121 Z1274 121),Z2382,Z3385⟩,⟨⟨Z652,(R Z4137 u60 60),Z652,Z652⟩,Z1565,(R Z2592 u122 122),Z3654⟩,⟨Z878,Z1931,Z2784,Z3895⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3991,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1083,Z2250,(R u121 Z3132 121)⟩,⟨⟨Z503,(R Z4065 u32 32),Z503,Z503⟩,Z1349,Z2424,Z3458⟩,⟨⟨(R u71 Z745 71),Z4153,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,Z2648,Z3724⟩,⟨Z908,(R u101 (R u71 Z1997 71) 101),Z2806,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z913,Z2025,Z2815⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3996 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,Z2259,(R u121 Z3143 121)⟩,⟨⟨Z523,(R Z4071 u32 32),Z523,Z523⟩,(R Z1366 u59 59),Z2435,Z3479⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),(R u36 Z2659 36),Z3759⟩⟩,⟨⟨⟨Z61,Z3944,Z61,Z61⟩,Z950,(R u121 Z2109 121),Z2856⟩,⟨⟨(R u65 Z421 65),(R Z4014 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1172 71),(R u101 Z2311 101),Z3253⟩,⟨⟨Z563,Z4095,Z563,Z563⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2482 u128 128),Z3540⟩,⟨Z798,Z1758,(R Z2698 u100 100),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z995,(R Z2167 u122 122),Z2897⟩,⟨⟨Z457,(R Z4031 u60 60),Z457,Z457⟩,Z1220,Z2358,Z3330⟩,⟨⟨(R Z598 u92 92),Z4125,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1540 94),Z2570,Z3593⟩,⟨(R u65 Z854 65),(R u101 Z1891 101),Z2764,Z3876⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3979,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1025,(R Z2222 u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,Z1282,Z2392,Z3410⟩,⟨⟨(R u94 Z697 94),Z4142,(R u94 Z697 94),(R u94 Z697 94)⟩,(R Z1578 u32 32),(R (R Z2618 u49 49) u59 59),Z3665⟩,⟨Z891,(R u101 Z1937 101),Z2792,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,Z2031,Z2832⟩,⟨⟨Z360,Z4000,Z360,Z360⟩,(R u7 Z1139 7),Z2268,Z3158⟩,⟨⟨Z531,(R Z4075 u32 32),Z531,Z531⟩,Z1381,Z2457,Z3509⟩,⟨⟨Z769,(R Z4162 u60 60),Z769,Z769⟩,(R u101 (R u65 Z1703 65) 101),Z2674,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3949,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,Z2144,Z2868⟩,⟨⟨(R u65 Z428 65),Z4018,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1182,(R u101 Z2320 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z571,Z4099,Z571,Z571⟩,(R u94 Z1477 94),(R Z2487 u128 128),Z3564⟩,⟨Z804,(R u36 Z1773 36),(R u101 Z2732 101),Z3828⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3965 u32 32),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1000,(R (R Z2191 u41 41) u59 59),(R Z2907 u128 128)⟩,⟨⟨Z469,(R Z4035 u32 32),Z469,Z469⟩,Z1227,Z2369,Z3337⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,(R u94 Z1544 94),Z2579,Z3613⟩,⟨Z866,(R u101 Z1898 101),Z2769,Z3880⟩⟩,⟨⟨⟨Z267,Z3983,Z267,Z267⟩,Z1041,(R u36 Z2228 36),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,(R u94 Z1319 94),Z2409,Z3436⟩,⟨⟨(R u7 Z723 7),Z4146,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,Z2627,Z3708⟩,⟨Z899,(R u101 Z1941 101),Z2796,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,(R Z2058 u100 100),Z2837⟩,⟨⟨(R u71 Z367 71),Z4004,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1151,(R Z2274 u100 100),(R u94 Z3204 94)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,(R (R Z1390 u92 92) u123 123),Z2462,Z3515⟩,⟨⟨(R Z779 u32 32),(R Z4166 u60 60),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u36 Z1724 36),Z2680,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,Z2150,Z2881⟩,⟨⟨Z441,Z4023,Z441,Z441⟩,Z1194,Z2333,Z3267⟩,⟨⟨Z577,Z4115,Z577,Z577⟩,(R u94 Z1529 94),(R u121 Z2525 121),Z3572⟩,⟨(R (R Z833 u25 25) u49 49),(R u36 Z1839 36),(R u101 Z2740 101),Z3832⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3971,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1009,Z2197,(R Z2911 u128 128)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R u121 Z1268 121),Z2377,Z3353⟩,⟨⟨(R Z646 u69 69),Z4134,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1552 94),(R Z2588 u122 122),Z3651⟩,⟨Z875,Z1905,Z2780,Z3884⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3988,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1074 u69 69),Z2236,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z497,(R Z4062 u60 60),Z497,Z497⟩,(R (R Z1338 u92 92) u122 122),Z2415,Z3451⟩,⟨⟨(R u71 Z739 71),(R Z4150 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1592,(R Z2645 u123 123),Z3719⟩,⟨Z904,(R u37 (R u7 Z1973 7) 37),Z2802,(R Z3910 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,(R u121 Z2096 121),Z2847⟩,⟨⟨Z386,Z4010,Z386,Z386⟩,(R u71 Z1165 71),(R (R Z2299 u41 41) u61 61),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,Z1397,Z2470,Z3533⟩,⟨Z791,(R u36 Z1728 36),Z2688,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,Z2158,Z2886⟩,⟨⟨Z451,Z4027,Z451,Z451⟩,(R Z1203 u32 32),Z2344,Z3321⟩,⟨⟨(R Z593 u92 92),Z4120,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1536 94),Z2541,Z3578⟩,⟨(R u65 Z847 65),(R u36 Z1844 36),Z2753,Z3868⟩⟩,⟨⟨⟨Z179,Z3975,Z179,Z179⟩,(R Z1020 u92 92),(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,(R u121 Z1276 121),Z2383,Z3386⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,Z1566,(R Z2593 u122 122),Z3656⟩,⟨Z879,(R u101 Z1932 101),Z2786,Z3896⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3992,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1089,Z2252,(R u121 Z3136 121)⟩,⟨⟨Z509,(R Z4066 u32 32),Z509,Z509⟩,Z1358,Z2427,Z3463⟩,⟨⟨(R u71 Z746 71),Z4154,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1634 94),(R u36 Z2650 36),Z3735⟩,⟨Z909,(R u101 (R u71 Z1999 71) 101),Z2807,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z914,(R u36 Z2028 36),Z2817⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,Z1129,Z2261,(R u121 Z3144 121)⟩,⟨⟨Z525,(R Z4072 u32 32),Z525,Z525⟩,(R (R Z1367 u25 25) u59 59),Z2438,Z3500⟩,⟨⟨Z759,(R Z4159 u60 60),Z759,Z759⟩,(R u37 (R u1 Z1672 1) 37),Z2660,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3945 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,Z952,Z2112,Z2857⟩,⟨⟨(R u65 Z422 65),Z4015,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),(R u101 Z2313 101),Z3257⟩,⟨⟨Z568,Z4096,Z568,Z568⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2484 u128 128),Z3543⟩,⟨Z800,(R Z1760 u100 100),Z2700,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z996,(R Z2168 u122 122),Z2898⟩,⟨⟨Z458,Z4032,Z458,Z458⟩,Z1223,Z2361,Z3331⟩,⟨⟨Z599,(R Z4126 u60 60),Z599,Z599⟩,(R u94 Z1541 94),Z2571,Z3595⟩,⟨Z859,(R u101 Z1892 101),Z2766,Z3877⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3980,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1028,Z2223,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z487,Z4055,Z487,Z487⟩,Z1288,Z2394,Z3432⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1580,(R Z2619 u59 59),Z3670⟩,⟨Z892,(R u101 Z1938 101),Z2793,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,Z2051,Z2833⟩,⟨⟨(R u71 Z362 71),Z4001,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1145 7),(R Z2270 u100 100),(R (R Z3182 u30 30) u61 61)⟩,⟨⟨Z535,(R (R Z4076 u32 32) u60 60),Z535,Z535⟩,Z1384,Z2458,Z3510⟩,⟨⟨Z771,Z4163,Z771,Z771⟩,(R u101 (R u65 Z1704 65) 101),Z2675,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,Z2145,Z2873⟩,⟨⟨(R u65 Z430 65),(R Z4019 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1183,(R u101 Z2322 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z572,Z4100,Z572,Z572⟩,Z1499,(R u121 Z2516 121),Z3568⟩,⟨Z806,Z1791,(R u101 Z2734 101),Z3829⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3966,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1002,(R (R Z2193 u41 41) u59 59),Z2908⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,Z1228,Z2371,Z3338⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R u94 Z1545 94),Z2580,Z3620⟩,⟨Z868,(R u101 Z1899 101),Z2771,Z3881⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z3984 u32 32),(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1070 u69 69),Z2230,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z492,Z4059,Z492,Z492⟩,(R u94 Z1320 94),Z2411,Z3437⟩,⟨⟨(R u7 Z725 7),Z4147,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,(R Z2641 u123 123),Z3712⟩,⟨Z901,Z1957,Z2797,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,(R Z2059 u100 100),Z2839⟩,⟨⟨(R u71 Z368 71),Z4007,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),(R Z2275 u100 100),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,(R (R Z1391 u92 92) u123 123),Z2465,Z3527⟩,⟨⟨(R Z782 u32 32),Z4167,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u36 Z1725 36),Z2682,Z3786⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z970,Z2152,Z2882⟩,⟨⟨Z444,Z4024,Z444,Z444⟩,Z1195,Z2341,Z3272⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,(R u94 Z1530 94),(R u121 Z2529 121),Z3574⟩,⟨(R u65 Z840 65),(R u36 Z1840 36),(R u101 Z2742 101),Z3854⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3972,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1012,Z2201,(R u121 Z2939 121)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u121 Z1270 121),Z2379,Z3382⟩,⟨⟨(R Z647 u69 69),Z4135,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1553,(R Z2589 u122 122),Z3652⟩,⟨Z876,(R u37 Z1906 37),Z2781,Z3885⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3989,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u36 Z2238 36),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z499,Z4063,Z499,Z499⟩,Z1341,Z2418,Z3452⟩,⟨⟨(R u71 Z740 71),Z4151,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1597,(R Z2646 u123 123),Z3721⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),Z2803,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u121 Z2100 121),Z2850⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4011,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1167 71),(R u101 Z2304 101),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z554,Z4091,Z554,Z554⟩,Z1402,Z2474,Z3534⟩,⟨Z794,Z1737,Z2691,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,Z2161,Z2888⟩,⟨⟨Z452,Z4028,Z452,Z452⟩,Z1213,Z2345,Z3322⟩,⟨⟨(R Z595 u92 92),Z4121,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1537 94),(R u58 Z2561 58),Z3579⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2757,Z3873⟩⟩,⟨⟨⟨Z181,Z3976,Z181,Z181⟩,(R Z1021 u92 92),(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z482,(R Z4047 u60 60),Z482,Z482⟩,(R u121 Z1277 121),Z2385,Z3390⟩,⟨⟨(R Z675 u30 30),Z4139,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1568,Z2594,Z3658⟩,⟨Z881,(R u101 Z1933 101),Z2788,Z3897⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3993,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1102 u30 30),Z2253,(R u121 Z3137 121)⟩,⟨⟨Z512,(R Z4068 u32 32),Z512,Z512⟩,(R (R Z1363 u25 25) u59 59),Z2430,Z3469⟩,⟨⟨(R u71 Z748 71),(R Z4155 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1635 94),(R u36 Z2653 36),Z3739⟩,⟨Z910,(R u101 (R u71 Z2000 71) 101),Z2808,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z916,(R u36 Z2029 36),Z2824⟩,⟨⟨(R u7 Z340 7),Z3998,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),Z2262,(R u121 Z3150 121)⟩,⟨⟨Z526,(R Z4073 u32 32),Z526,Z526⟩,Z1378,Z2455,Z3501⟩,⟨⟨Z762,Z4160,Z762,Z762⟩,(R u101 (R u65 Z1692 65) 101),(R u36 Z2663 36),Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,Z2117,Z2858⟩,⟨⟨(R u65 Z424 65),Z4016,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),(R u101 Z2316 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z569,(R Z4097 u60 60),Z569,Z569⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2485 u128 128),Z3545⟩,⟨Z801,(R Z1761 u100 100),(R (R Z2722 u49 49) u61 61),Z3826⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z997,(R Z2169 u122 122),Z2901⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,Z1225,Z2366,Z3333⟩,⟨⟨Z602,(R Z4127 u60 60),Z602,Z602⟩,(R u94 Z1542 94),Z2574,Z3596⟩,⟨Z864,(R u101 Z1895 101),Z2767,Z3878⟩⟩,⟨⟨⟨Z261,Z3981,Z261,Z261⟩,Z1032,Z2224,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,Z1302,Z2401,Z3433⟩,⟨⟨(R u7 Z713 7),(R Z4144 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1583,Z2623,Z3674⟩,⟨Z894,(R u101 Z1939 101),Z2794,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3933 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z2052,Z2834⟩,⟨⟨(R u71 Z365 71),(R Z4002 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),(R Z2271 u100 100),(R u94 Z3193 94)⟩,⟨⟨Z538,(R Z4077 u32 32),Z538,Z538⟩,(R Z1388 u92 92),Z2460,Z3512⟩,⟨⟨Z773,Z4164,Z773,Z773⟩,Z1712,Z2677,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,Z2147,Z2879⟩,⟨⟨Z436,Z4020,Z436,Z436⟩,Z1186,Z2325,(R Z3263 u123 123)⟩,⟨⟨Z573,Z4102,Z573,Z573⟩,(R u94 Z1527 94),(R u121 Z2519 121),Z3569⟩,⟨Z811,(R Z1813 u100 100),(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z1003,(R (R Z2194 u41 41) u59 59),(R Z2909 u128 128)⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,Z1231,Z2372,Z3339⟩,⟨⟨(R Z621 u5 5),Z4132,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1546 94),Z2583,Z3635⟩,⟨Z869,(R u101 Z1901 101),Z2772,Z3882⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),(R u36 Z2232 36),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z493,Z4060,Z493,Z493⟩,Z1322,Z2412,Z3439⟩,⟨⟨Z728,Z4148,Z728,Z728⟩,Z1588,(R Z2642 u123 123),Z3716⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),Z2798,Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z935,(R Z2060 u100 100),Z2841⟩,⟨⟨(R u71 Z369 71),Z4008,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2276,Z3211⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,(R (R Z1392 u92 92) u123 123),Z2466,Z3528⟩,⟨Z787,(R u36 Z1726 36),Z2684,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,Z2154,Z2884⟩,⟨⟨Z446,Z4025,Z446,Z446⟩,Z1198,Z2342,Z3278⟩,⟨⟨Z581,Z4117,Z581,Z581⟩,(R u94 Z1531 94),(R u121 Z2532 121),Z3575⟩,⟨(R u65 Z843 65),(R u36 Z1842 36),(R u101 Z2746 101),Z3861⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,(R Z1017 u92 92),Z2203,(R u121 Z2940 121)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R u121 Z1271 121),Z2380,Z3384⟩,⟨⟨(R Z649 u69 69),Z4136,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1564,(R Z2591 u122 122),Z3653⟩,⟨Z877,(R u37 Z1912 37),Z2783,Z3886⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1077,(R u36 Z2241 36),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z500,Z4064,Z500,Z500⟩,Z1346,Z2420,Z3456⟩,⟨⟨(R u71 Z742 71),Z4152,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1598,Z2647,Z3722⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),Z2804,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3942,(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u121 Z2102 121),Z2853⟩,⟨⟨(R u65 Z415 65),Z4012,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),(R u101 Z2307 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,Z1408,Z2476,Z3536⟩,⟨Z796,Z1755,(R Z2694 u100 100),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3959,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R Z2164 u122 122),Z2889⟩,⟨⟨Z453,Z4029,Z453,Z453⟩,Z1215,Z2349,Z3328⟩,⟨⟨(R Z596 u92 92),Z4123,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1538 94),(R Z2564 u49 49),Z3589⟩,⟨(R u65 Z851 65),(R u101 Z1889 101),Z2760,Z3874⟩⟩,⟨⟨⟨Z184,(R Z3977 u60 60),Z184,Z184⟩,(R Z1022 u92 92),(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,(R u121 Z1279 121),Z2388,Z3397⟩,⟨⟨(R Z678 u30 30),Z4140,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1569,(R (R Z2615 u49 49) u59 59),Z3660⟩,⟨Z882,(R u101 Z1934 101),Z2790,Z3898⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3994,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 Z1111 94),Z2255,(R u121 Z3138 121)⟩,⟨⟨Z520,(R Z4069 u32 32),Z520,Z520⟩,(R (R Z1364 u25 25) u59 59),Z2432,Z3472⟩,⟨⟨(R u71 Z749 71),Z4156,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1657 u92 92) u128 128),Z2654,Z3757⟩,⟨Z911,Z2011,Z2811,Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
