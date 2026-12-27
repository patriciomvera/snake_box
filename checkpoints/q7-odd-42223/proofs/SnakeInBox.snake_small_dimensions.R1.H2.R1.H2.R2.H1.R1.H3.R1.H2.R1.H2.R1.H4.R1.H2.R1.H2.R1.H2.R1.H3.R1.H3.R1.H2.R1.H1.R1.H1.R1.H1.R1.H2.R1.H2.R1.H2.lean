import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2401418 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 663631) (lf 1657385142991847472)) (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 119311441764505) (lf 14093884496544902529118)) (node (node (lf 100615985488019) (lf 138553766936676) (lf 100615985488019) (lf 100615985488019)) (lf 3557105689) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 14966595743) (lf 581699) (lf 7047274537) (lf 3482023))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 1728595) (lf 16779067602)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 104576584825608357357961242) (lf 17249067233)) (node (lf 88520954912905) (lf 12685107357) (lf 8302034753247350751392) (lf 3162443)) (node (lf 88521223381137) (lf 15369543813) (lf 16040943787) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 1044928033423917192) (lf 12544200349672429731860) (lf 8389615723)) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 53332555702301) (lf 3178761)) (node (lf 102815008792731) (lf 139100905906333) (lf 1876069) (lf 3539287)) (node (lf 1351717) (lf 972891882010476680) (lf 68726792429613) (lf 12080701492))) (node (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 103367511405016791359471638) (lf 16846119099)) (node (node (lf 117108525670533) (lf 117661971955796) (lf 117108525670533) (lf 117108525670533)) (lf 12148048020) (lf 121510330736797) (lf 3522851)) (node (lf 121506840682645) (lf 17114325151) (lf 1892455) (lf 3457381)) (node (lf 99517413499043) (lf 1925315) (lf 8523735143) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 1712335) (lf 974931)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 14564384921) (lf 14093884494345342271550)) (node (node (lf 6715326495144419672198) (lf 139654889193596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11585104751532957909034) (lf 9371950412022486253726) (lf 3522875)) (node (lf 14966579351) (lf 1630403) (lf 1908967) (lf 3539315))) (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 26940786663461) (lf 6107619411) (lf 7986798679)) (node (node (lf 14161191059) (lf 14227767363) (lf 14161191059) (lf 14161191059)) (lf 3288719405) (lf 14832853147) (lf 2105569)) (node (lf 972865490711134356) (lf 139100906021045) (lf 6913040483) (lf 3490125)) (node (lf 10805780625) (lf 12027664488512300269574) (lf 1941613) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 98967589650476) (lf 92919001391241) (lf 92919001391241)) (lf 58827026571307) (lf 121510330785989) (lf 8523833435)) (node (node (lf 99516071190675) (lf 14362001487) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 68725718491165) (lf 3211535)) (node (lf 837756402579759250) (lf 69823216705567) (lf 59930162274341) (lf 3277151)) (node (lf 55528894275619) (lf 1044953874766004360) (lf 139104127639725) (lf 12483354682))) (node (node (node (lf 647185) (lf 12080242740) (lf 647185) (lf 647185)) (lf 11068532859376786243596) (lf 999917878962176198) (lf 208915598884972)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228309031) (lf 8265136760400524181660) (lf 3440941)) (node (lf 8117414157133615890572) (lf 17248542897) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 95119098552453) (lf 5436448837) (lf 140203773452463) (lf 17046757502)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1712209) (lf 1007667)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 14564368537) (lf 1153061709118554334)) (node (lf 18143619768341) (lf 138001260044443) (lf 53332690018385) (lf 3350935)) (node (lf 18144022470681) (lf 55531042086981) (lf 15638241449) (lf 3219847))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 89464347790445215167578120) (lf 14295916691) (lf 17181769944)) (node (node (lf 46730922074131) (lf 15033172035) (lf 46730922074131) (lf 46730922074131)) (lf 3288702993) (lf 68725987057755) (lf 3227907)) (node (lf 1269787) (lf 12685058205) (lf 6913024035) (lf 3424597)) (node (lf 1335331) (lf 14564253893) (lf 59930565189677) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 11543371820) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736881380318601250) (lf 990910679573217476) (lf 17114833147)) (node (node (lf 117110136283283) (lf 15301640271) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 121510733455517) (lf 3522835)) (node (lf 18143888236557) (lf 12819325111) (lf 13134568224772871192612) (lf 3408225)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 139104127393965) (lf 14228185172))) (node (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (lf 130303739125925) (lf 999917328870719638) (lf 208915598770268)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 12752183462) (lf 1826911) (lf 3211569)) (node (lf 4228112411) (lf 17248428193) (lf 1071984270166999238) (lf 3539303)) (node (lf 125905424130181) (lf 14027432133) (lf 7449976913) (lf 98966247473176)))) (node (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (lf 100617059360931) (lf 12396644407632502292496) (lf 13651140118577370775602)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 15101272217) (lf 17249067261)) (node (lf 84628054144109948558278664) (lf 1126003273486385306) (lf 12986944728738332016672) (lf 3211591)) (node (lf 10625473221738958618640) (lf 14295867589) (lf 16040960235) (lf 3441021))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 1744981) (lf 17181769944)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 11879702701) (lf 68725718605853) (lf 3449251)) (node (lf 50031738724379) (lf 16980091037) (lf 15772475619) (lf 3408215)) (node (lf 15235063971) (lf 15637995657) (lf 8389501005) (lf 11275395112))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082649251) (lf 990910679573102740) (lf 17114816747)) (node (node (lf 99516071190661) (lf 16912449615) (lf 99516071190661) (lf 99516071190661)) (lf 3557072917) (lf 123709890928797) (lf 3326235)) (node (lf 88521223397517) (lf 12819292335) (lf 1062977070778040516) (lf 3514795)) (node (lf 55528894275589) (lf 1925325) (lf 1135037413527748780) (lf 15033491552))) (node (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 53332287348761) (lf 1139548160517701820)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 53332690001951) (lf 3473717)) (node (lf 6375858207) (lf 1153025970829394080) (lf 1071983720075411622) (lf 3375473)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 7315529777) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 647239) (lf 1657384043480219696)) (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 15101272279) (lf 14093884496544902529086)) (node (node (lf 118208171532435) (lf 139653278580836) (lf 118208171532435) (lf 118208171532435)) (lf 171527438237736) (lf 140202833862875) (lf 3424567)) (node (lf 10671579287) (lf 680003) (lf 7047258153) (lf 3359091))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 5839167571) (lf 8523800679)) (node (node (lf 82814444134824463330082835) (lf 138550948364346) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715651750) (lf 14967087323) (lf 17249050849)) (node (lf 119307817394325) (lf 16980091067) (lf 9445746397716005126304) (lf 3195211)) (node (lf 10805813401) (lf 125908377182341) (lf 15772442795) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 12544182333624451366932) (lf 8389615707)) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (lf 11879653521) (lf 68725987057693) (lf 3178765)) (node (lf 102814874558611) (lf 1564735) (lf 57731139264581) (lf 3359067)) (node (lf 29139809902627) (lf 1044949476048404616) (lf 59930162339885) (lf 12214255623))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 122610110882003) (lf 9372081034554964132026)) (node (node (lf 117110136348821) (lf 123159530176596) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 139103053717661) (lf 3227943)) (node (lf 6936696433977169445004) (lf 140200551833759) (lf 108203214782563847118798918) (lf 3506533)) (node (lf 125905692565667) (lf 1925339) (lf 7449927727) (lf 16912449543)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 1695943) (lf 974899)) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 15101272277) (lf 141304358985951)) (node (lf 7895918115861830975622) (lf 11585104751532957909018) (lf 1843297) (lf 3277119)) (node (lf 14966841503) (lf 1728707) (lf 15638257833) (lf 3252619))) (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 2751782949) (lf 5839151123) (lf 7986798647)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 9224371956933029675162) (lf 3162371)) (node (lf 972861642219094152) (lf 103916399599773) (lf 7181475939) (lf 3178833)) (node (lf 15100813465) (lf 12027736546106338197510) (lf 7315742821) (lf 3506559))) (node (node (node (lf 10268844169) (lf 100067101294636) (lf 10268844169) (lf 10268844169)) (lf 32438613270563) (lf 117112149942421) (lf 8523833403)) (node (node (lf 117108257235091) (lf 14362992726) (lf 117108257235091) (lf 117108257235091)) (lf 3557187619) (lf 139103322218715) (lf 3244303)) (node (lf 981871590655615122) (lf 69823216672815) (lf 13134568226422340206660) (lf 3318163)) (node (lf 29140078370853) (lf 647245) (lf 139104127590605) (lf 1597575))) (node (node (node (lf 385031) (lf 13893009460) (lf 385031) (lf 385031)) (lf 97318390292645) (lf 999917878962176150) (lf 208915598884956)) (node (node (lf 7822230218758660702340) (lf 139652204838996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228309015) (lf 9298167940976811344028) (lf 3457325)) (node (lf 2214846487) (lf 17248542881) (lf 108203214782563297027211302) (lf 3424615)) (node (lf 125905692598437) (lf 5436448781) (lf 1144045712696983758) (lf 85772107743256)))) (node (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 6510223437) (lf 811091)) (node (node (lf 10805715081) (lf 13087752250) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 14564368537) (lf 1153061709118554302)) (node (lf 1677910037) (lf 855787295844155546) (lf 53332689952801) (lf 3547567)) (node (lf 53328528777241) (lf 55531042021381) (lf 15638241449) (lf 3375485))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 14698602707) (lf 2097384)) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (lf 3288670225) (lf 53332555816989) (lf 3252619)) (node (lf 32437673631771) (lf 16980091061) (lf 15504023779) (lf 3473749)) (node (lf 87650737709102135901454371) (lf 15638077639) (lf 8389501029) (lf 10469212167))) (node (node (node (lf 24740957921293) (lf 13892943916) (lf 24740957921293) (lf 24740957921293)) (lf 102816082665643) (lf 990910679573217428) (lf 16980599019)) (node (node (lf 86321931657349) (lf 15302516836) (lf 86321931657349) (lf 86321931657349)) (lf 3959840787) (lf 139103053766813) (lf 3408153)) (node (lf 10478164982626875818004) (lf 12819325103) (lf 13134568226422339960868) (lf 3440993)) (node (lf 55528088969221) (lf 1695949) (lf 1135037413930598572) (lf 14362001415))) (node (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390243469) (lf 1777753) (lf 141304224768221)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 12752183446) (lf 53332690034775) (lf 3260721)) (node (lf 6375596059) (lf 104466222547104) (lf 1071984270166999206) (lf 3359083)) (node (lf 99517413499013) (lf 14832771277) (lf 7449976881) (lf 100065759117336)))) (node (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 15101206733) (lf 2056419)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 1777817) (lf 17249067261)) (node (lf 88520954929301) (lf 1126004372998013082) (lf 12986944727638820388896) (lf 3227975)) (node (lf 10805829789) (lf 15369609413) (lf 15906726115) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289445) (lf 48933972254741) (lf 17181769944)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 11879702697) (lf 53332555767885) (lf 3482023)) (node (lf 50031738707987) (lf 103915996946589) (lf 15504007331) (lf 3424599)) (node (lf 11476983971) (lf 15637979273) (lf 8389500973) (lf 11543085063))) (node (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 129205167022243) (lf 1761367) (lf 17114816731)) (node (node (lf 117108257235077) (lf 16913129596) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 123709890863261) (lf 3473693)) (node (lf 121506840682651) (lf 12819292319) (lf 1062977070778040484) (lf 3375461)) (node (lf 95119098552483) (lf 1794255) (lf 1957999) (lf 15301640199))) (node (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 53332287332377) (lf 1153060608667254972)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 3691421737) (lf 69825498701855) (lf 3506485)) (node (lf 10805829787) (lf 140750240481440) (lf 1908841) (lf 3408241)) (node (lf 8412490009117514285188) (lf 14832738445) (lf 1657385143260479568) (lf 10201194520))))) (node (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 778319) (lf 1007735)) (node (node (lf 3288473613) (lf 116560447045686) (lf 3288473613) (lf 3288473613)) (lf 7449485359) (lf 1777879) (lf 14093884496544902398014)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 171527438139416) (lf 8265145767599913156766) (lf 3277113)) (node (lf 12819095707) (lf 811075) (lf 15638257893) (lf 3391859))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 6107603027) (lf 8523800663)) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 14832853203) (lf 2105597)) (node (lf 720660063086346376) (lf 103916399665325) (lf 9445746397715736690848) (lf 3244363)) (node (lf 10805813393) (lf 8412670172895966150788) (lf 16846250155) (lf 3408255))) (node (node (node (lf 10268778629) (lf 138549740404776) (lf 10268778629) (lf 10268778629)) (lf 1044931881915941000) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 46732801122309) (lf 14227767375) (lf 46732801122309) (lf 46732801122309)) (lf 797232803100295312) (lf 68725718556749) (lf 3195149)) (node (lf 120409073885339) (lf 69823216705591) (lf 59930162520133) (lf 3490139)) (node (lf 55528088969251) (lf 1044953874094915720) (lf 139104127639781) (lf 12214919222))) (node (node (node (lf 774704907479523460) (lf 102266661453876) (lf 774704907479523460) (lf 774704907479523460)) (lf 11068532859376786292772) (lf 119311441748119) (lf 2072701)) (node (node (lf 117110136283269) (lf 125358553464916) (lf 117110136283269) (lf 117110136283269)) (lf 103366241058964) (lf 139103053652125) (lf 3522857)) (node (lf 8117414157133615939732) (lf 9371806279240076607646) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 125906229436579) (lf 1053962173398220994) (lf 8523735087) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (lf 96218610196643) (lf 1827023) (lf 1007715)) (node (node (lf 9731940489) (lf 126456051843126) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 15101272277) (lf 141304358887615)) (node (lf 7896026205551422750854) (lf 105015911211163) (lf 53332690051161) (lf 3309887)) (node (lf 8191210140627843104918) (lf 1859779) (lf 15638257833) (lf 3449251))) (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 3288670247) (lf 14430150867) (lf 7986667575)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 26941055115281) (lf 1810525) (lf 3187075)) (node (lf 972865490711134344) (lf 139100906021037) (lf 6778806307) (lf 3375445)) (node (lf 15100813457) (lf 15503909063) (lf 8389501035) (lf 3539327))) (node (node (node (lf 11342585993) (lf 102266124582956) (lf 11342585993) (lf 11342585993)) (lf 58826892337187) (lf 121510599237781) (lf 8255266875)) (node (node (lf 99516339626131) (lf 15033172047) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 123709890977949) (lf 3260687)) (node (lf 981886983952621714) (lf 69823216672799) (lf 13134568226422340206628) (lf 3342687)) (node (lf 55528357437477) (lf 745551) (lf 139104127590573) (lf 1695879))) (node (node (node (lf 385055) (lf 116560312827956) (lf 385055) (lf 385055)) (lf 97318390292621) (lf 972895731106496662) (lf 1711436586065690716)) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730988573316399126) (lf 9298167940976811278492) (lf 3522861)) (node (lf 4228128799) (lf 17248526513) (lf 131407277777123) (lf 3457383)) (node (lf 99517145063557) (lf 5167947789) (lf 1076488969238724782) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 5436448785) (lf 811059)) (node (node (lf 11879456905) (lf 12482895930) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 1843417) (lf 1153061709118423230)) (node (lf 2214797335) (lf 1126004373065261226) (lf 12986944728738600517712) (lf 3178821)) (node (lf 53328528777233) (lf 11953868503918561476612) (lf 1908905) (lf 3391869))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 14430134419) (lf 2097368)) (node (node (lf 46731190509587) (lf 15301640259) (lf 46731190509587) (lf 46731190509587)) (lf 11215841098488869093392) (lf 68725718605909) (lf 3326211)) (node (lf 32437539397651) (lf 12684992669) (lf 15772459235) (lf 3490133)) (node (lf 11208532131) (lf 15638143175) (lf 7315693645) (lf 10470088732))) (node (node (node (lf 24740957888517) (lf 116559775957036) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 972894631594852500) (lf 16980599003)) (node (node (lf 99516339658901) (lf 15435874383) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 123709890928845) (lf 3522841)) (node (lf 10478164982626875768844) (lf 12819325087) (lf 130307766132901) (lf 3473761)) (node (lf 29140078338053) (lf 1679555) (lf 1067481769849749676) (lf 14362402902))) (node (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (lf 130304007577765) (lf 53332287348821) (lf 1153060609606910140)) (node (node (lf 47832446984211) (lf 139652339056726) (lf 47832446984211) (lf 47832446984211)) (lf 12282282134) (lf 69825498701915) (lf 3375413)) (node (lf 4228112407) (lf 140750240579760) (lf 1044962122311188646) (lf 3457387)) (node (lf 125906229502117) (lf 15906513101) (lf 7449747505) (lf 102264782405656)))) (node (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 15101206673) (lf 2056403)) (node (node (lf 14027202705) (lf 123157785346106) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 6376104027) (lf 17249067233)) (node (lf 84122774184073) (lf 12685107381) (lf 123710025212121) (lf 3260743)) (node (lf 10805829785) (lf 15369674949) (lf 15906726059) (lf 3506557))) (node (node (node (lf 9740061023700435124228) (lf 117659019165736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 792726454291169416) (lf 51132995510293) (lf 2056315)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 68725987057749) (lf 3514795)) (node (lf 10404369013426501156891) (lf 139100905971885) (lf 15772442787) (lf 3473751)) (node (lf 15235080355) (lf 15638077577) (lf 7315497005) (lf 11543830572))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 103367511432038939215151174) (lf 17114816699)) (node (node (lf 117110136316053) (lf 17046683727) (lf 117110136316053) (lf 117110136316053)) (lf 12617949348) (lf 139103322218653) (lf 3522845)) (node (lf 86322065875085) (lf 17114325175) (lf 1044961022799544484) (lf 3391845)) (node (lf 99517145063587) (lf 1925327) (lf 7449960551) (lf 15301927012))) (node (node (node (lf 1433735) (lf 12214362166) (lf 1433735) (lf 1433735)) (lf 8707709974640019669132) (lf 14564384981) (lf 2089087)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 3691421721) (lf 69825364451415) (lf 3522869)) (node (lf 10805829783) (lf 140750106263712) (lf 7047274597) (lf 3441009)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 1657385143260479536) (lf 13892780056))))) (node (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 56628540137507) (lf 909391) (lf 974947)) (node (node (lf 5435957261) (lf 117659958689846) (lf 5435957261) (lf 5435957261)) (lf 4228243499) (lf 14564384921) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 9371954918371161129118) (lf 3359035)) (node (lf 12819095703) (lf 1614019) (lf 15638257893) (lf 3424627))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 5704933395) (lf 8523800631)) (node (node (lf 10403094675) (lf 1695939) (lf 10403094675) (lf 10403094675)) (lf 26941189365801) (lf 16846135515) (lf 17249050849)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 1859683) (lf 3342667)) (node (lf 15100813469) (lf 1630279) (lf 9224444023324234498218) (lf 3441023))) (node (node (node (lf 11342520453) (lf 139649252048936) (lf 11342520453) (lf 11342520453)) (lf 32438747504683) (lf 12544200349672429617172) (lf 8523833451)) (node (node (lf 86321931657363) (lf 14228774996) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 68725718556701) (lf 3162383)) (node (lf 120409073868947) (lf 69823216705583) (lf 55531981545509) (lf 3211615)) (node (lf 55528357404707) (lf 1044953874766020744) (lf 130307900350637) (lf 12482723847))) (node (node (node (lf 918820095555379332) (lf 13087703092) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421184014633310388236) (lf 119311441649815) (lf 1711436586065690716)) (node (node (lf 6641530511650192507012) (lf 126458065109076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 9298167940976811344076) (lf 3195179)) (node (lf 8117414157133615939724) (lf 17248542909) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 99517413531813) (lf 1679437) (lf 140203773485287) (lf 17046683655)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 1958095) (lf 1007699)) (node (node (lf 10805715085) (lf 138550679928886) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 1777877) (lf 140204578824415)) (node (lf 1253401) (lf 138001528610971) (lf 53332690051153) (lf 3326271)) (node (lf 1318945) (lf 1613893) (lf 1908965) (lf 3187075))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 3288670245) (lf 14698586323) (lf 17248887001)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 53332555817045) (lf 3195139)) (node (lf 972865490711117960) (lf 12685058221) (lf 7181492323) (lf 3391829)) (node (lf 8264866511433774596240) (lf 8486466157489704943750) (lf 68726792478821) (lf 10200743943))) (node (node (node (lf 11342651529) (lf 13087637548) (lf 11342651529) (lf 11342651529)) (lf 58827831877675) (lf 119311307415701) (lf 8255135803)) (node (node (lf 117108525670547) (lf 15034081376) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 139103053766869) (lf 3326223)) (node (lf 1286173) (lf 11732412989545260630046) (lf 13134550210374361710628) (lf 3375457)) (node (lf 29139809902597) (lf 876623) (lf 130307497500845) (lf 14227767303))) (node (node (node (lf 647199) (lf 117659824472116) (lf 647199) (lf 647199)) (lf 103915460059301) (lf 999917878962077846) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 9298167940976408625308) (lf 3178801)) (node (lf 6375612447) (lf 17248526497) (lf 128108608643239) (lf 3506535)) (node (lf 125906229469349) (lf 100344827939109294114897932) (lf 1144045712696787118) (lf 94568200896536)))) (node (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 6510223377) (lf 679987)) (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 15101272217) (lf 1153061708313116862)) (node (lf 2214797333) (lf 1126004373065261210) (lf 12986944728738600517664) (lf 3227973)) (node (lf 53328528744465) (lf 11953940561512599404548) (lf 109412288176133265261609002) (lf 3416479))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 8043744303020015894674) (lf 1900760)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 51133398294557) (lf 3350935)) (node (lf 50029725442067) (lf 16980091053) (lf 15369789603) (lf 3359063)) (node (lf 11476967587) (lf 14564253833) (lf 7315693613) (lf 11274616839))) (node (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (lf 129205167038635) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 117108525703317) (lf 15436734566) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 139103322218709) (lf 3293467)) (node (lf 88521223397525) (lf 17114325179) (lf 128108474179749) (lf 3490145)) (node (lf 55528894341157) (lf 1794253) (lf 1135037413930401964) (lf 15033171975))) (node (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 6936768500368374268044) (lf 48934106603545) (lf 1153060609606779068)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 69825498701911) (lf 3424565)) (node (lf 6375596055) (lf 140750240579744) (lf 1071984270166769830) (lf 3285391)) (node (lf 125906229436549) (lf 15906480325) (lf 7315726417) (lf 10201096216)))) (node (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1008921229322190992) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 125356808634426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 6376087635) (lf 2105599)) (node (lf 119307280507029) (lf 12685107373) (lf 123709890961569) (lf 3342663)) (node (lf 15100813471) (lf 14295801989) (lf 16846282987) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 123156577386536) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 12544200349672429731908) (lf 8523849851)) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 53332555767837) (lf 3547567)) (node (lf 10404369013426501148690) (lf 139100905971869) (lf 8634112179769926238370) (lf 3490135)) (node (lf 1017906985415508131) (lf 1044953874766020804) (lf 68726792429645) (lf 12080021511))) (node (node (node (lf 112710479126669) (lf 138550008840236) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 103367511432038939215151126) (lf 16846250171)) (node (node (lf 99516339626117) (lf 17047347326) (lf 99516339626117) (lf 99516339626117)) (lf 12617949332) (lf 139103053717709) (lf 3178785)) (node (lf 121506572230805) (lf 17114325167) (lf 1062977070777794724) (lf 3424613)) (node (lf 125905424130211) (lf 1794243) (lf 8523735147) (lf 15435874311))) (node (node (node (lf 1433759) (lf 13087719478) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 14564384981) (lf 69826438225983)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 3691323417) (lf 69825364418591) (lf 3359031)) (node (lf 12819112095) (lf 565315) (lf 57731273498665) (lf 3457393)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1657385143260282928) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ce25984f30a2d 0x130620984c10a35 0x82610485e30ac9 0x9ea1f0c3e10029) (w 0xb72186c32b061a 0x1e3c377490b83ce 0x191433446ef8d8e 0x243e35c86f6921b)) (q (w 0x1c92488c3330ce9 0x41e886b10f16 0x24563cb872e9227 0x1be448bc7810ec1) (w 0x435986b09233 0x1abc3c886c88d63 0x4cc359c00100e6 0x5540a98055026a))) (q (q (w 0x24760dc853e9237 0x247e002800f03f5 0x5411180a505e9 0x1bfe3d186fe9243) (w 0x1d6c491c7a30ecd 0x8142a68565124b 0x249e3158529039a 0x1e52494c4930c69)) (q (w 0x6dc12f492b8f2e 0x1cd212fc27f04f6 0x243c3cc46bd8d7a 0x67c0d68082925b) (w 0x24c60dd8224925f 0x1b3a499c4c30a2d 0x1c7c35bc0730d6e 0x24d602e827e8d9f)))) (q (q (q (w 0x1b02171c0e305c5 0x1cc01e86c70f1e 0x1b063c18618807b 0x114a3c1c4c70cd5) (w 0x1bea49bc0cb0862 0x1e8c3c949398d7a 0x1bf635f86fc9277 0x1cea49ec42f0c41)) (q (w 0x25063d3893f8f1a 0xa842f7494388be 0xbc42ba85770a72 0x1e343814945842e) (w 0x13dc28b47038f4e 0x25262f085fc928f 0x1d6c3d0c7a30f41 0x25362c8855a9297))) (q (q (w 0xb7a3b5c78d0ed5 0x1e843bc494f81a2 0x254e2fe868112a3 0x11b24aac92b0ef5) (w 0x1e5c3a84957885a 0x145c3cac79512b3 0x2576249863692b7 0x155e317855708a9)) (q (w 0x18ca3abc7590ead 0x194433a495f8b0a 0xbd40c3810a92c3 0x1e44391496385e2) (w 0x259603983d10d92 0x1a124b3c5e30bba 0x1e8c3bc4969868a 0x25b623f863492d7))))) (q (q (q (q (w 0x1a044b7c7a10e9d 0x25ce2c8863a92e3 0x4aa4bac49b0c75 0x1a9443b497781ba) (w 0x25de24d897692f3 0x125e24b81ab0259 0x524bdc58f0c75 0x1d7a449c8930f92)) (q (w 0x231c041475f8f1a 0x1a9431d497d8fa2 0x22ae455801492ff 0x1b9a31dc5950c75) (w 0x163c31b46e78f22 0x260e2e686749303 0x1cba4c2c0c905bd 0xccc16f472f92b2))) (q (q (w 0x261e239863692b3 0x55437587810db5 0x262624d89808db7 0x18da4c5c4230885) (w 0x130c0aa498d8936 0x263e35c875282ab 0xf1c1e283f10749 0x264e21784529323)) (q (w 0x126c4cac5950c6d 0x266619982dc932f 0x170426386db04d1 0x266e1ab83168db7) (w 0x1d724cec1dd05b9 0x267e3bd875d8f2e 0x1baa4d0c2bb0105 0x1b72375c79b0f02)))) (q (q (q (w 0x126c4bf46dd8d7e 0x102420583c692ff 0x26960bf80829347 0x1d643ce49a78526) (w 0x84c1ac82f69353 0x1d843c087329357 0x26be1aa8082935b 0x9dc13c83fd00cd)) (q (w 0xe1c1c483c480cf 0x26ce1ae86929363 0xf1c1e28399083d 0x26de106823c936b) (w 0x15724dcc20f05e9 0x1a9431949bb873a 0x18da4dfc809137b 0x270e2ca89c1891e))) (q (q (w 0x19a24e2c7810f35 0x2642375c2690dd6 0x191433549b5936a 0x18fc2e08668938f) (w 0x272e1d6846c9393 0x107a38ec7770e39 0x268c1e283c70736 0x273e19e82dc939b)) (q (w 0x273a4e8c36305e5 0x1a9431a49d383c2 0x24e649c82da93ab 0x1d9a4ebc35105e5) (w 0x12f428d476792d6 0x90c0da824492d7 0xd7c1b0808293b3 0x27763d0879293b7)))))) (q (q (q (q (q (w 0x125431b49df8d0a 0x49a4f1c59513c3 0x25d2093c49101ae 0xadc04144918b2a) (w 0x279627b8684856f 0xc624d7c353135d 0x76c11e49e784aa 0x27ae37e82da93d3)) (q (w 0x19da4f6c1ef05c1 0x1c8c1e849ef8d32 0x27c62ca89bc8e47 0x25824f9c3ad08e1) (w 0x17842fd49618d36 0x27de14e824293eb 0x1cc24f4c2bd13d1 0x27e63cc87318f1a))) (q (q (w 0x182e30586110d09 0x1a1a4fdc64b0611 0x117a343c6890c0a 0x187c2ba46898846) (w 0x19a24fec3ad1396 0x24b616482db125a 0x180a4ffc63f0cd1 0x14a42a64a01882e)) (q (w 0x178427b86869407 0x1ab439083d0940b 0x26414a80828e43 0x167e2cf8620940f) (w 0x20a49dc93b0e0d 0xccc33b4a0981f6 0x258619989609417 0x604506c0990105)))) (q (q (q (w 0x1b343bb870a941f 0x1ab439584188e17 0xb7220cc0730d8e 0x12a40a546ad863a) (w 0xd4418b472b814e 0x1cde3d187369423 0x1984509c1830295 0x284a50ac3150626)) (q (w 0xc6e310831b085e 0x12f434289dd0cd5 0x284e312863f09ee 0xd1431389df0cd1) (w 0x16244fe49df8c8a 0x285e07f82f493fb 0x2866337860d0a99 0x1ae435d87990ec2))) (q (q (w 0x157235cc6f70df2 0x60c0a646bb8742 0x286e031827e8def 0xbca50ec0bf0885) (w 0x1a9433d4a1f81fe 0x126431a4a21866e 0x28962c7855a9447 0x18d24bdc49512f5)) (q (w 0xd0c1784a278912 0x28ae2c886329453 0x18d2351c6a31445 0x121431a4a2d8936) (w 0x153c3098442945f 0x14a42db854c9463 0x1bde05586f69467 0x202c51ac301108d))))) (q (q (q (q (w 0x18d4319849b0b2a 0x194443c86510d4a 0x1c9639283d0946f 0x28e6077834305e5) (w 0xb7a51dc1ef05b9 0x163c2ac4a3d814a 0x28fe30d85cb0736 0x1532520c0af0881)) (q (w 0x146c22085f90c26 0x290e0c980bb097e 0x248417a829d05e5 0x258a490c00f014a) (w 0x248400a8a45836a 0x126c40582ff1122 0x18cc31a8589090a 0xb7416f80230d4a))) (q (q (w 0x19443f488c3044e 0x211a51bca370666 0x28de3288a3713e2 0x18d2523c21705e1) (w 0x16243184a49892a 0x293607182de9497 0xb7a48cc91905b5 0x14a42b14a4f81ba)) (q (w 0x294e247845094a3 0x18d2364c6c900e5 0x1afc36a4a55891a 0x1b562d986688d7f) (w 0x18d252bc32f05b9 0x1d8252cc48d0d52 0x27163338761938a 0x1bbe15a86ef00e5)))) (q (q (q (w 0x296e16082b90105 0xd5452ec1410625 0x297e107896286ab 0x298633489550c05) (w 0x298e35484830c69 0x19bc532c9f90881 0x29a6307844094cf 0x244a535c4bd0881)) (q (w 0x13c1e24a6d8bba 0x1532537c49b0b2a 0x18543378a718ec2 0xcc41724a738c22) (w 0x29de32f8a1094eb 0x29e653589f90cd5 0xbd4179829d1349 0x29ee24780e8934b))) (q (q (w 0x19aa1e8c72707a1 0x29f632287278986 0x224253fc2bd06e9 0x142540c9070c56) (w 0x2a0e049801f0242 0x11b423784330a0d 0x1cee4c7873a8867 0x3cc0c9845f0a2e)) (q (w 0x2a160278242931f 0x238bc78b0e2d 0x1a12355c78f0d56 0x13cc22e4a878c7e) (w 0xb2416d4a898852 0x2a3602682429517 0x9da547c255037d 0x972548c1db04aa))))))) (q (q (q (q (q (q (w 0x1f2404145a18b42 0x13bc1eb84ea9527 0x13be299857089d7 0x19c2230c42308c1) (w 0xc5a39ac7351352 0x3fc09649a98642 0x268616189a0952b 0x2a5e01a80370aed)) (q (w 0x2a660eb81cb1081 0x2a6e1ad83590105 0x3b21aac32106a9 0x102c2bb4a9d8046) (w 0x108c2204a9f881e 0x2a8e07c846a9543 0x226a1d2c3870749 0x2a9644e88a509ee))) (q (q (w 0x2a9e25384a9062d 0x1ca366c7770d99 0xeb4237470b8e16 0x2aae31f866a9553) (w 0xd92556c5e11141 0x1b7a557c07900ee 0x1cc0cc86c70f1e 0x1b7e3bb86f28333)) (q (w 0x2012379c14b062d 0xc523bbc7ed03a2 0x1a42558c65f04ae 0x225c5494ab38b32) (w 0xcc01a82ee9527 0x299433542ef8106 0xfe41fd827a956b 0x129c2518694956f)))) (q (q (q (w 0x2ae600380ec894f 0x11a2083c10705e5 0x197c18a4abb89e2 0x2afe12a8314957b) (w 0x20a360c7a30d81 0x4141794ac1857e 0x269e04c89a69587 0x1c22383c7a30e0d)) (q (w 0x1244f447098e26 0x1abe357800093d3 0x5e4159870b069d 0x17f415586810bfa) (w 0x1b34039470b8d06 0x108c079845e8d9b 0x2b1e1d68570958b 0x1592564ca690cd5))) (q (q (w 0x2b362f08acb8a52 0x2a0a395c15f0e55 0xa6c2d04a838062 0xebe1c483ae8537) (w 0x1422282c40d0a09 0xe3429f4509881a 0x16861c6891c8a7f 0x17aa2f7c40f0bdd)) (q (w 0xe2c21b45eb881e 0x141e2068506886f 0x882112c0350449 0x103c2f64221806a) (w 0x88e01a82228bdb 0x42248ec2971261 0xcc08641098066 0x42e019810a821b))))) (q (q (q (q (w 0x142204c409083d 0x103450740518062 0x24c62078a06883f 0xeaa1d4c02f0751) (w 0xdfc1ca43ab805e 0x14062028500872b 0x82a1cbc37f072d 0x12144fe420b805a)) (q (w 0x26a61a889a893fb 0x2b12104c62b0411 0xa401e4a0788ee 0x249e2bf8926807b) (w 0x24824c8c9b11321 0x26c44da49218022 0x26d623d8a429363 0x283e34685990bdd))) (q (q (w 0x1ca000c6b50001 0x1b1c03946b58d96 0x28e36880a280e7 0xfba0d9c6e10365) (w 0x1d1425043ef8e52 0x12863a184a08d8f 0x165a365c7750b2d 0x1e1430c45978ee6)) (q (w 0x1b863c386188da3 0x128230cc7890c31 0x1e8c2cb44a18f46 0x1ca63c0876c8b2f) (w 0x1b2a3a1c7810efd 0x1d6439f46cb8f02 0xfbe3ac83ee8e7f 0x1b42363c7590d8d)))) (q (q (q (w 0x1e3437046d18f2e 0x1bb638986ec8dc3 0x28a372c7130dc9 0x1c4c0d940a38e26) (w 0x1ce3c780728367 0x1aba362c7910d89 0x1e4439146af8f22 0x1c6e3c5871a8e27)) (q (w 0x1b5a371c78b0dc5 0x1c4436c46d78e96 0x1c3e388870e8db3 0x52000c7110001) (w 0xe1c00a438d871a 0xf561ea8014870f 0x521c5c38b0029 0xf7c00a43898712))) (q (q (w 0x1c46453801487bf 0x52391c84f0029 0x230c00a4745906a 0x1d6645b80148e97) (w 0x523b6c8190029 0x22bc00a47739176 0x1dfe43380148eeb 0x523c0c87f0029)) (q (w 0x22fc00a47858ff2 0x5645980148f0f 0xf92008c01107c9 0x4c1f240098012) (w 0xf963e583e48027 0xeaa1d4c3810751 0x100c1d443ab8702 0xeae20183aa8753)))))) (q (q (q (q (q (w 0xeba388c7cd0e21 0xd448e43af8816 0x1e2e1508a0e8f13 0xf921c4c0370711) (w 0x1ef439143e58f9a 0x1d163dc87448e47 0x1d623a5c7e90e95 0x1ed43b647598fba)) (q (w 0x1dce3f087728edb 0x22aa3bac7d50ee9 0x1f043bf478d8fa2 0x1e063e287808eff) (w 0x1e1a3c2c7b10f09 0x1f6400a47878fca 0x1e3e3168a06802b 0x24823c8c6451259))) (q (q (w 0xcac55347978016 0x1ed64e689b08f47 0x1e3222bc38708ad 0x51c1ef47bd8022) (w 0x20340e888228f97 0x12a433083188f9b 0x26bc52e80828ff3 0x20d62d988409033)) (q (w 0xc7c15c82c11031 0x219e32e899a909f 0xc5a43fc65d0629 0x26a23e5c6610f96) (w 0xffa453c1450cc2 0x13561cc841b09aa 0x27a455c6610955 0x2ac4008441d883a)))) (q (q (q (w 0x95455e8012915f 0x22de15e83729167 0xdcc52d80fb05e5 0x169a45dc351063e) (w 0x9da2f3c5e70a72 0x43245fc32b00ba 0xb12461c1830156 0xa4c1b2891d80ee)) (q (w 0x19dc1bb837d0ca2 0x28ca490c3330d4a 0xccc439492d839a 0x266e2d485b70cf6) (w 0x23ea359c2470d65 0x26c631a86a50d52 0x1ef24e6c4851079 0x19542e887bd8026))) (q (q (w 0x281e33b867b0ca6 0x283e00980110ed9 0x290e00980111125 0x19ec32986550ba2) (w 0xeb41e04a5d8cee 0x4c0088784954f 0x194c32a85d11563 0x2a92562c6770cf6)) (q (w 0x12144794acf890a 0x44009872295a3 0x59c066814c95a7 0x17440044ad582d2) (w 0x19dc33d86530caa 0x2b66209896495af 0xb7a56dc5890ae5 0x2b5c5624add819a))))) (q (q (q (q (w 0x297656b8a5c958b 0x23ea56fc1e105b9 0x12143184ae1892a 0x2972571c5890c63) (w 0x120c31c4a5d912e 0x1ff419b8ac495cb 0x248417d87f0958b 0x2b9e17386a5158a)) (q (w 0x19ec1be8275139d 0x443bf4ae9867a 0x17242e886550026 0xcdc510867715ae) (w 0x1dfa575c97910d6 0x2bb600980110012 0x2b4a577c4270881 0x2b5c5034ad38012))) (q (q (w 0x2bc64638337140f 0xab6156805304d1 0x2592573c2ff15cd 0x290a579c4f509f6) (w 0x121431b4a438012 0x2bde19882de95eb 0x2be605780bb104e 0x2bee35a871b0755)) (q (w 0x2b9c57ec2ff1011 0x188c2f0868295cf 0x2c062c4863695ff 0x18944f24b03890a) (w 0x7ec0078a4493cb 0x19ec16e80230aaa 0x2ba41998a4592b2 0x1fc43528633145e)))) (q (q (q (w 0x17f2582c7f30f62 0x1a945174b078bb6 0x2c2e4a0845c9613 0x163c3194b0d8d02) (w 0x2dc0628912961f 0xb6c30183eb0496 0x1934327826904ca 0x1b0437686fd0ef6)) (q (w 0x15343ad87650eba 0x162440386290a52 0x1fbc31982af0b6e 0x1ebc3fb8583158a) (w 0x1ddc21182c90ff6 0x2c244008b0f100a 0x3163fa8b050d4a 0x15c42ba829f0bdd))) (q (q (w 0x19362c78af487d7 0x3a23b2c64b15fd 0x15623bbc00f000e 0x16142ad4ac58762) (w 0x192c4f24b058a66 0xbd414e82229623 0x12fc2204b1385e6 0x17f258ac47b0176)) (q (w 0x6d41114b17933e 0x2c5258cc2f5053a 0x443c04b1b922a 0x2c7644180130012) (w 0x61c58fc0a50215 0x17b2590c2f105ea 0x7342a64b238b32 0x17144358aec964b)))))))) (q (q (q (q (q (q (q (w 0x29745224aed8b96 0x2482522c6330f92 0x2c9e431892195d2 0x3a417a86f702cd) (w 0x7ec1fe800f036a 0x19542aa80230baa 0x19dc16e82df0ca6 0x1532594c6330cf6)) (q (w 0x14a40e68b15135a 0x2ca61998b289657 0x2cb65938ae995d2 0x1e9443a875d1405) (w 0x148c43889e50b12 0x734242886f0a12 0xd6c576809d10e6 0x28dc14982c50686))) (q (q (w 0x16a431e86510caa 0x19ec33b837d06ee 0x18cc2bd86351092 0x266c595887295db) (w 0x21c42c4858f10ea 0x125443784230af6 0x2bb419c8811090a 0x2bac42486350c66)) (q (w 0x2b9c0628b27165a 0x15fc2a6499b8d4a 0x176c2b84aeb8a52 0x245074aed874e) (w 0x2c9e2118b14941f 0x28da595c57911ad 0x19ec33b85a91292 0x222c519888c965b)))) (q (q (q (w 0x2c9c4784a339096 0xc040624b2791f2 0xddc1ad8a5a818b 0x3144cd4b2f86fa) (w 0x2c0c47340c595ce 0x281a4cdc76511c2 0x1a9459488c7067a 0xcfe19f8676940f)) (q (w 0x1ef2594c30110d9 0x281c59447bd8012 0x2b9c06287ff110a 0x281e4a885fc818b) (w 0x254e2c085e112a5 0x17f2594c3490d09 0x1102598c5df0b56 0x1532599c425095e))) (q (q (w 0x15e259ac5ab0a56 0x188c3404b37875a 0xc0443b4b398bc2 0x2c0c4794b3b9012) (w 0x192c3b289e5120a 0xb74197885e967b 0x28f259fc1c1039a 0xbc417a896306ce)) (q (w 0x1a2451c8b3c947b 0x13dc31287370f42 0x2d0e06687869683 0xb7416f81f703ca) (w 0x16dc42f4b458662 0x1d743c3854d03c2 0xb7416f87a50046 0xd0c1b38105167a))))) (q (q (q (q (w 0x1aa447d82f105ea 0x18dc2c489050a52 0xd1c5794b47890a 0x2cf434085b5082e) (w 0x1ea459a854d0c02 0x248c394875d0ef2 0x2d1c0ff85650ed2 0x24142f086230a52)) (q (w 0x1f8c24286370b12 0x23ec32588d9117a 0x8c5a14b478d52 0xcc416e82df036a) (w 0x2d043968b15104e 0x2d1c4798a3d0846 0x1aa447d847b0fca 0x2d0e2c18b3f1012))) (q (q (w 0x13dc5a0874f0a2d 0x64c25f864d11e6 0x2d0c4808b45104e 0x202435488fb08f6) (w 0x1d743ab89b49687 0x2cf43d287ab122a 0x1e1c2c180cd104e 0x7cc0f083431202)) (q (w 0xdcc47d81c103ea 0xcbc35482dd05be 0x2d0c15282af10be 0x1a7c48449b59012) (w 0x244a4dac9b5167b 0xe441c982d105a6 0x110c5998b350da2 0x1a04396875b0f4a)))) (q (q (q (w 0x14a421184f71682 0x241447985e10c46 0x22f43f18589090a 0x192c239857b11b2) (w 0x2402169cb3f15c2 0x18cc1698ae18b1e 0x42a169caf90c6a 0x16242428223001e)) (q (w 0xa4419782c500ee 0xbcc1bd82f106ee 0x2024169890906ba 0x23a44da86330c6a) (w 0x26d62c4890485a7 0x223c45182d31675 0x2032062cae7018a 0x2c5459682d38672))) (q (q (w 0x1bec37c86bd0e86 0x2c54169837c95cf 0x1bec57386bd054a 0x2b9e19b8b2e85a7) (w 0x20fc16d842305a5 0x125454c8843107a 0x2fc2c78589090a 0x18cc164857b0d4a)) (q (w 0x1a94573882b0c6a 0x1d12169c7b91072 0x2a6600480130022 0xb4e41d82d30fd9) (w 0xb4c41686a515d1 0x7cc17242d39062 0x1e9a57cc0df15d3 0xbf44164b2d8dc2)))))) (q (q (q (q (q (w 0x20bc35287ed1242 0x20e454c42d385a6 0x31416988449243 0x154c1c88712818b) (w 0x179434142d3966a 0x2cee32583471533 0x2ca632584fb1651 0x2d061c183850d81)) (q (w 0x2d0e20384050d01 0x5be0b6816f0d09 0x109425784f50941 0x109424e8440968b) (w 0x2d1e3538888893b 0x12825a4c34315fd 0x109409c84b7093a 0x10042028518893b))) (q (q (w 0xe2c1c68620896f 0x100420386008a33 0x12be25785169697 0x21f65a082cf10f9) (w 0x2d3642c81f511ed 0x2d3e06680df0f09 0x2ac25a8c1950a35 0x2ac63fe86530caa)) (q (w 0x1b225a9c1c50a99 0x148a5aac34d0696 0x2455845238a06 0x2ac632a86530ffa) (w 0x1c4a3dec8c70f79 0xb4e59a82d30b6a 0x158a1c6c5370719 0x1f6c4b245dd8bba)))) (q (q (q (w 0x2d4a5abc8d1116a 0x101c2fd4b538a5a 0xdfc21f4b598802 0x101428a4b5b8706) (w 0x37c00a4b5d8802 0x203a5afc821019a 0x1a0a5b0c331065e 0x74c5184b63868a)) (q (w 0x28c63ae89150726 0xea25b2c1f514ad 0x1c9438d896509fe 0x2d5454c896496cf) (w 0x14b43584a998e26 0x19143c14b698e4a 0x37c066878c8f07 0x5ac0bb851696d7))) (q (q (w 0xdf416089da82d7 0x14ac592417786ee 0x24d6160893496db 0x2dbe41280cd0ee5) (w 0x2dc63cc8731088d 0x29aa5a2c1391689 0x2bc2214b7388f6 0x152c0e0861305ca)) (q (w 0x2dd6398875f0aa6 0x15925bbc58910e9 0x178431185fd0452 0x15343098a6a96f3) (w 0xb7416f81c1015e 0x199c3cc87310ebe 0x1a7c3194b7b897a 0x117c088851696fb))))) (q (q (q (q (w 0x108c31284f714d6 0x104c4b34111897a 0x259e30185fd082e 0x646099819102a5) (w 0x11ec20b819712d5 0x2dfe23b8aa0832f 0x11ec25e8b710ccd 0x262e23b898a9703)) (q (w 0x2e0e40980df0f01 0x2dbe41280df16dd 0x2e164078add0e45 0x2e1e47c8a6311e1) (w 0x204640883351091 0x110408880bf10f1 0x1e7439b87310eae 0x12f433387930f32))) (q (q (w 0x14525c4c42308ee 0xcbc0bb497192e2 0x16ec1578a6082ef 0x20a40578af69717) (w 0x108c0888b7f162a 0x1e4c39b84bd08f6 0x1e743ab87990e62 0x2e3e2e08b24971b)) (q (w 0x2ec2638b710f05 0x1174576868096e3 0x2bb631287370f42 0x2e4633489550bf5) (w 0x2e4e31284f70d01 0x2e5648b879b0cd1 0x2daa5cbcb8f0b82 0xcec16f82dd03c2)))) (q (q (q (w 0x2e6e4aa85fc9733 0x2de42a64b9d93fe 0x248c3af8b798e86 0x199c3c987990f36) (w 0x227c45085b30a52 0x18fc2bd858f0b12 0x229444e84bd173f 0x17ea5d0c69f0d52)) (q (w 0x2e8e340895192a2 0x2e9631f85e10c46 0x11525d3c3311029 0x2ea61ce855d0c3e) (w 0x28222d8c5b116d9 0x2a6c17882f3043e 0x28265bf8ad0843f 0x25925b6c17d0211))) (q (q (w 0x12cc2b284f90406 0xe442f884170a2e 0x153c59a854d0a36 0x1cc449189170ea6) (w 0x2cfc314872d0e66 0x240447985291412 0x16242c78485120a 0x22f43f1830110ee)) (q (w 0x11ec05d857b11b2 0xbca259c4bf0326 0x12cc4224a099632 0xea2259c8fb0b2a) (w 0x80453646cf8d9e 0xb4a536c5670ac6 0xea438c86af038a 0x14a41c9839114da))))))) (q (q (q (q (q (q (w 0x1594116860094db 0x1d3c3aa89230e86 0x29b23aac57b0a36 0x2c545998b7f084e) (w 0x248c48a875d088e 0x11ec05d874f0ea2 0x80c3674a6d897e 0x6ca367c5650ac6)) (q (w 0x2bfc0008203050e 0x183c21383d115e6 0x1e9c58a8b350c2e 0x1dac48a875d1462) (w 0x13dc36787710ed2 0x29b428b84f509f6 0x188c3aa8413082e 0x1a7c59f89090bc2))) (q (q (w 0x211418088770c6a 0x22f43f185290b2a 0x11ec05d857b11b2 0x12cc47d84bf0326) (w 0x1c920d9c9b515c2 0x28a2143c3a90e36 0x29240d944b383fe 0x26d63578b548eab)) (q (w 0x1d52518c02301d1 0xb720d9c1b30d52 0xc5a3aac1e7064a 0xa7c3494a6d8286) (w 0x29943c14ae1853a 0x223a532c0bb098e 0x17fa58cc87b0c8a 0x11522ffc66d12aa)))) (q (q (q (w 0x1a6431a466d873a 0x2eae2478634967f 0x1a4a5d6ca071725 0x163c44f4baf8d32) (w 0x2ece34c86329763 0x1882529c39d14a5 0x270444c4bb58ca2 0x3440728892976f)) (q (w 0x290e3298a429127 0x26b62a589ad087d 0x21925dcc9150e71 0x2eee05780bf12b2) (w 0x19d426984e51485 0x20c2521c8970cf6 0x273c4324bbd8b2a 0x2c940e081d1109a))) (q (q (w 0x183c5c94bbf8a9a 0x2f0e1af85ec9783 0x20c25e2c49b13a9 0x21944de85950602) (w 0x2f1e5e287f50666 0x16a4521879701d1 0x2dfc3998917177e 0xb7c16e84ad0046)) (q (w 0x226c2bd8bbb148a 0x89c44c8bc70fea 0x2f142c488a10a52 0x227c4de86a51612) (w 0x1e5c17f887a8f2f 0x21923cbcbc50fea 0x2f143fa87970602 0x26f45de89bd0b1e))))) (q (q (q (q (w 0x290e3b385628f2f 0x1e5c522c48f13a9 0x2eee2bd86328f2f 0x292a52eca5d1099) (w 0x133c33b4bbd891e 0x16dc2fe4bbf8caa 0x2f265218600978f 0x18ca5e5c58b0c65)) (q (w 0x7445754bcd8b2a 0x2b6620b8ad895d7 0x1a025e7c39f08a1 0x35416f4bd18c92) (w 0x2f56324896497a7 0x2bfc343864715e5 0x10b42284bd78bc2 0x2f6e07f889a97b3))) (q (q (w 0x2f525eec42308b9 0x1b0c02c4bd58c8e 0x12141d7407380e6 0x3bc4a186868d87) (w 0x250e17882f50686 0x273a397c72f0a2d 0x62c0834bdf83ce 0x1a0a219c46f0866)) (q (w 0x2f862fa8ad90c8e 0x19ba5f1ca5b06e9 0x1e4c16d84450a92 0x186436086fd0e5a) (w 0x2e7c2618814888b 0x165409688310346 0x227421988a50772 0x225c31a8a630d3e)))) (q (q (q (w 0x152624487971146 0x1ea43ae872916f1 0x178431f86810f4a 0x1aa434f88a5154a) (w 0x227c31a85290b66 0x16542c7849b1062 0x15ec2a4889b0c52 0x21922a4c7971146)) (q (w 0x21340e081d114ae 0x1e5c4518b8f0a9a 0x178431f870a8c33 0x2de634f8634912f) (w 0x1df444b8be5914a 0x18643ad875f0f42 0x126c2bd87c7112a 0x16cc29485951062))) (q (q (w 0x228c314858f113e 0x2e7244bc2e70f2e 0x1d843384be78bc2 0xb840e0854d17d3) (w 0x18644a5868097d7 0x188c29485b30bc2 0x16242ca88a11062 0x193431b889f0af6)) (q (w 0x1e5c45188a50c7e 0x11e4286889b08e6 0x143634f86a9113a 0x22942ca8b9f1061) (w 0x1e5c451850d0d3a 0x228429486188d3b 0x16542c4889f1062 0x227423c889b0c9a)))))) (q (q (q (q (q (w 0x1e643af857b0d3a 0x1e5c451850d0ce2 0x227a286c4730c6e 0x228c28685b31302) (w 0x2f6a286c4730f2e 0x16244508549112e 0x1fd423985498c6e 0x16cc44f450d8a1a)) (q (w 0x225e2be8acc8d3b 0x15f431185e114a1 0x1cee39d845c94a3 0x1e5633387950a29) (w 0x27fa2a4c49b0a91 0x12144ca4acd93ba 0x18dc5d08830973f 0x1e5c4518485173e))) (q (q (w 0x1df43854ba19136 0x18643ad875f0f42 0x16cc29485e10c46 0x162444f88311142) (w 0x1f1c44a864d173e 0x1e5c451863f05ce 0x229423f86370af6 0x2262385c89b0d3e)) (q (w 0x15da385c70b1742 0x1e8457f47c78b16 0x2f6e2be854c9743 0x16cc4268b65113d) (w 0x2fb63cb88a30b76 0x20545f7c1931265 0x87444982df0662 0x22645c985e11142)))) (q (q (q (w 0x1e745c687a10eae 0x19a4452863f0f26 0x15243fa850d17da 0x116c3548aa5113a) (w 0x1a7c452863f0e16 0x114a449c7971146 0x27fc4514bf1891e 0x16444e04bf38f2e)) (q (w 0x22645f985b3113e 0x24ac39f87570222 0x2e4c3d287ab122a 0x20c410b88a10bc2) (w 0x143444988650602 0x227438585490fea 0x1a7c452863f0d52 0x8fa449c7971146))) (q (q (w 0x2a1a5f9c59103d6 0x18943cb88a31452 0x1d5c0888bb697eb 0x1e9448a87ab0e7e) (w 0x116c552889317ea 0x1fd43cb88a30e16 0x2294354889d0a92 0x20c42ca850d0d3e)) (q (w 0x224c51e88650602 0x116c2a487f50f92 0x256c335450d8e16 0x108c05f8a6a8e17) (w 0x224e25e8a788f93 0x177c4b2495b8846 0x22625dbc5e514f3 0x270c4184bf59386))))) (q (q (q (q (w 0x16042f1860097ef 0x2fee16686ae97f3 0x22725fec50d0c69 0x111c44d84bd0906) (w 0x11cc3cb88a31316 0x1f2425e873497ff 0x125444d87f5113a 0x228c2d984850936)) (q (w 0x2ff65fe84730f2e 0x2ff444f850d161d 0x30062dd867097fb 0x6940cd8a9b17c5) (w 0x300e0be82f297c7 0x2eaa4e8c18913a1 0x2ff65fe88990a1a 0x280e2d981d11405))) (q (q (w 0x2ec2602c50d1799 0x18cc3cb88a30b66 0x245c30c4bb18a1a 0x2fac0578b7f0e66) (w 0x228444d84bd0a52 0x121444e8899113e 0x1254247858f0b12 0x20c42a487f51762)) (q (w 0x18d43cb88a3180a 0x2ff443286330af6 0x13cc4b2450d8a1a 0x1cec28a44f389f2) (w 0x186634f89288a93 0xdca39dc5850c6d 0x4a25d8c343031e 0x2ab25fec1a301ae)))) (q (q (q (w 0x1a0c31b8aad8b16 0x1e5c45188a50c7e 0x301e2c88636980b 0x1e5c45185910d39) (w 0x30264cb87f48d3b 0x226a605c98d0fe9 0x1e845c94c0d973e 0x1da44958668981f)) (q (w 0x8142f085290aca 0x162444f88a10b66 0x189c605857b0b1e 0x21ec3cb88a30c7e) (w 0x2f9460488310a1a 0x19c25f2c7f50936 0x178450344b18962 0xbfc5f24c0995fe))) (q (q (w 0x152a605c50d10f6 0x1a0a608c7a50eba 0x25bc28b4a07940e 0x624084496f8d0a) (w 0x304e23986348313 0xdf260ac6a90c71 0x302c5fb4c178662 0x2ec57b881497ef)) (q (w 0x305a60ccbe5015e 0x227440a86a9034e 0x228c5bf8b73098e 0x30642118be50f2e) (w 0x306e3b089fe982f 0x307635481a706f9 0x20c45f2847b17e9 0x15f46044bf59816))))))))) (q (q (q (q (q (q (q (q (w 0x19645e585ec983f 0xddc20f86950d2e 0xb0c15d869f13b6 0x2a965cf8aa49843) (w 0x308e216847f08a5 0x2e72612c69f1799 0xa945f685e11776 0x2f2c45087971146)) (q (w 0x19a2613cc0b1062 0x18fc60588310d3a 0x303234ec7971146 0x30365fb88990222) (w 0x123444d8c171131 0x19f42858ace891b 0x1aa4572848c982f 0x2a1c6028c17113a))) (q (q (w 0x1e4c3cc87a10e62 0xbf44328c0b1062 0x1e5c451867d17ca 0x1236286887b0c4e) (w 0x1234572cbed13fd 0xbf443287971146 0x1236286887b17ca 0x2ab434e89dd0d05)) (q (w 0x228c5528a868d3b 0x19f460588310f2e 0x143443d86a90c4e 0x16ec334892b0f4a) (w 0x20c415e8c27109a 0x2f9417e88651816 0x228c31f850d10f6 0x1a742464aa58f2e)))) (q (q (q (w 0x18fc6058831154a 0x21ec31387971146 0x24ac572448d8a1a 0xbf443287971146) (w 0x1a76286887b17ca 0x2f9417e8bed10c9 0xf2552c50d10f6 0x2ffc0cb8119002e)) (q (w 0x63c5fb88991832 0xbf44328c0b112a 0x1b4c1a5834d05d6 0x18cc354889d17ea) (w 0x2a9433487990e62 0x1d443cb88a30c7e 0x21ec5f2848d0d3a 0x2b3c5f740178a1a))) (q (q (w 0x5c1b98331102a 0x22745fa82fd10ca 0x1e5c45186330d52 0x12341a1869d0ea2) (w 0x143443d8be50cfa 0x2b2c44f40178c6e 0x162c2c88aad1142 0x1a743b480170af6)) (q (w 0xba43138c0b1062 0x5e286887b091a 0x1cdc39887571819 0x2fd43c987990f3a) (w 0x1aa42dd889d0cd2 0x5c15e8c27109a 0xbf44328c0b1062 0x18fc286887b17ca))))) (q (q (q (q (w 0x229200bc7971146 0x302c4188017184a 0x129c5e18690802f 0x300c498403d8946) (w 0xd2e1ae837706ea 0x20a246c1a306f9 0x154a286c1a50336 0x724358469d83a2)) (q (w 0xa1414085648da7 0x20c637186b48f2f 0x145c04581790d69 0x4aa432c2830a36) (w 0x4b244ec12f02fa 0xd7c34948a581f6 0x1c541ca4aa58bd2 0x29c44e443958d56))) (q (q (w 0xbde07d82f694e3 0xb0c15d8a9b0106 0x2b3e2f08564955b 0xb8a572c52b16d1) (w 0x29a433342e38676 0x2f0e0f282dc96d3 0x282c26784d301d1 0x2f96003800f0caa)) (q (w 0x6fe14c829d037d 0x18da506c17b1419 0x206c5074bed8b16 0x64c27b89329037) (w 0x24ce40288f711de 0x272433584c310b1 0x1eac49587571266 0x28f2499c63f0f4a)))) (q (q (q (w 0xcc5e5810501ee 0x258a507c21705ea 0xbd4019858b131a 0x25125fbc21717eb) (w 0x2fdc23387c70d1a 0x2a7c17a82f1141e 0x162c31b8bcb042e 0xa840208082928b)) (q (w 0xbd41788519030e 0x1f1c2ba861b0a76 0xc410b858b153e 0xbc434685ee8083) (w 0x167c2f745398a72 0x1a3417a80ad0a72 0x1c9a056c2f10542 0x130c38545398c7e))) (q (q (w 0x2b45e5459f8c7e 0xa4c56045ef842e 0x14cc120824303fa 0x17bc3e38573076e) (w 0x3c17a82f1030e 0x85c54f80050016 0x17be4a2858b0c6e 0x162c54b849b12c5)) (q (w 0x2e43ff468d842e 0x17bc5fa47278186 0x7f22f7c2171606 0x90c002800f057e) (w 0x119c1db89630482 0x2dfa120c03705ea 0x1e2c5624467898e 0x1f1e29985750ae6)))))) (q (q (q (q (q (w 0x243c35e87991591 0x87417a49458df6 0x27d42888680941f 0x1e4c3d0857d0bc2) (w 0x15e254bc79b0e86 0x42a1dac573076a 0x17d42cb4ac18306 0x1341224ac595b2)) (q (w 0x9125fbc59517eb 0x26525ffc595009e 0x270c4424c0588e6 0x3054444847b1817) (w 0xbca606c4730fe6 0x30542044c178202 0x200c23a88009833 0x11dc4764c278ffe))) (q (q (w 0x11e44704c2988f6 0x309e6138c2911c6 0x159260ac473182a 0xbb2615c5290afa) (w 0x117a616c2cf068a 0x1dac39f87a71782 0x13dc2f08c2b0ede 0x1e4c4918c2a9783)) (q (w 0x2e343334c2f8bc2 0x221431f84bd1712 0x30c64438889111e 0x2722619c4bf131d) (w 0x64c38549c99256 0x305c0414c358986 0x30de5328016982f 0x30e6198831d1052)))) (q (q (q (w 0x23ac2118c3b85ba 0x30f65cf89c311ea 0x84c54d8c170e95 0x21e417e8891041e) (w 0x237c3528909187a 0xd45fb8bcd0d3e 0xa941228047047e 0x305a61ecc050b2a)) (q (w 0x1f244634c179536 0x1e9431b8915091e 0x18fc08288cb1726 0x284c4654c3f8bc2) (w 0x30fc1798b9f0686 0x233c46b886b118e 0x16541098217182e 0x30fe35489c3006a))) (q (q (w 0x310643582fd1105 0x2e2439685f3181d 0x303e31f867d0f92 0x89404181031395) (w 0x30ba081c435006a 0x31163338c438c46 0x222c10a85b3111a 0x221c242864d0206)) (q (w 0x221444484bd181e 0x310431f81ff05fa 0x21d46178666988f 0x40c43982150b66) (w 0x18fc0ff84850c9a 0x25c2081c8630c4e 0x2e242f982158bf2 0x189c081886f09ee))))) (q (q (q (q (w 0x21b44388863097a 0x270c61f8c41188e 0x40e31f86a90cfa 0x10243ba8485077d) (w 0x541c383d5181e 0x40c3bf83890f1a 0x270c02380350b2a 0xbf443741038d52)) (q (w 0x303c4444c2f910e 0x852620c2fd110a 0x12f45c484f70bc2 0x3104436887110ea) (w 0x8445cf8c2f0c4a 0x18fc33e89c3041e 0x21cc2d98b88842b 0x311e436887110de))) (q (q (w 0x8fc5fb82150205 0x1aa42ca82a5048a 0x84c60b87868207 0x21dc17e888f041e) (w 0x232a10ac03511b6 0x312646788c7181e 0x40e2ca81030c65 0x2944c782f3111d)) (q (w 0xd9c41380e9097e 0x23ec16e82e10662 0x13dc47484230d52 0x1aa447988fb0c4a) (w 0x270c10a8633173e 0x27924c7c595137a 0x3cc1a28c2d0e06 0x16ec42547038c4a)))) (q (q (q (w 0x1e0a618c67d1862 0x1c044718b5f1256 0x18940798c2d0e06 0x2f8428d47018c7e) (w 0x13ec3d087570a37 0x277c3c9879d093e 0x16ec3c1819314ca 0x215c40f84bd0552)) (q (w 0x1f4c46488ed11c2 0xd143808627115a 0x3c05282f31862 0xcbc198836701d2) (w 0x1aa400b82dd05c2 0x40c3198b9f0d5a 0x7fc5fb89bd131e 0xa941228047047e))) (q (q (w 0x30f44e18c050b2a 0x13dc261896e8207 0x189447188e9103a 0x45c48a8b7e893f) (w 0x12f44f2896f0f4a 0x1c06312863f09ee 0x2002381c9c30ffd 0x188c44b498f973e)) (q (w 0x16cc31f8c4497c3 0x199c2fc8514985b 0x1e943d5892b0eae 0x17d42f98794987b) (w 0x12f42f9cc3d1726 0x20242fac63f09ee 0x200c34f86a51016 0x265424784950ffe))))))) (q (q (q (q (q (q (w 0x40c6028b9f1002 0x18fc27b85f28207 0x165408186328be7 0x1a2417589e48207) (w 0x189427b87370f42 0x200c2fa8800980b 0x18dc2398495090a 0x30f64e187ff0b2a)) (q (w 0x30f4622c6a51011 0x14a45ed4c3d979a 0x1b2427d868497b7 0x2f6a5aac62716aa) (w 0x30944054c4b8b66 0xcc456e4c3d987a 0x1e1c58a8827189b 0x1ce40ee81ed122a))) (q (q (w 0x13dc17e878f10ee 0x23a447d888f0846 0x1ce2627c90911e6 0x18fc5334b1b9636) (w 0x314e25e8aaa98a3 0x30d262ac7310f32 0x315e31f8c3589ee 0x316647588e1103a)) (q (w 0x90a62dc6fd1515 0x222262ec031006a 0x21b262fc87105fa 0x972630c88505fa) (w 0x18842d18c638532 0x29c05483170632 0x18f43228519002e 0x168e16f80af12b6)))) (q (q (q (w 0x2d7c47e84c718a1 0x170416f869f015e 0x108c2d1885911ee 0x1abc126859698a3) (w 0x13ec5aa8965176e 0x1e4c1c983910c26 0x2c54599870b1266 0xaa40c9866b1702)) (q (w 0x207c31f8c550562 0x1a7c05780cd11ea 0x12f42e080a105be 0x23b4477877510ae) (w 0x22b43e988c9110e 0x127428d4b3398a2 0x2ec0c98b29068a 0x1d5c31f86270552))) (q (q (w 0x207c00b87a10e62 0x1e4c3cc879d11ea 0x19c434f8331063a 0x23bc42b84bd0b82) (w 0x1f4c464888711da 0x2aac61c449d915a 0x12f4211869f171a 0xc7461b88208a37)) (q (w 0x1274211851b0662 0x7bc0f681dd1666 0x1a9447d449d83ce 0x1a9434f8c4e9667) (w 0x1254242849d0872 0xa9462e8c3d08e6 0x18dc0818bcd0b2a 0x3441c3449d8b2a))))) (q (q (q (q (w 0x31625c6c45308a2 0x238c34f8c37989a 0x11cc24784850f1a 0x23a2628c6a90c6e) (w 0x31444e18c558d4a 0x7745e68595187a 0x127624e810303da 0xf141df804d1831)) (q (w 0xa8c2864c198b2a 0xbf44484c5186e6 0x31046174c6590f2 0x223c4ca848f090a) (w 0x1a942ca82fd181a 0x2f3434f8c650d52 0x30ba620cc3d093a 0x123c2428c610bea))) (q (q (w 0x31044bc899508e6 0x1a7c63286a918be 0x127661e849d179a 0x17cc620cb9f10dd) (w 0x1aa4438847b097a 0x21e2633c9c310da 0x319e4bc8c670d3e 0x1f245dccbb90d11)) (q (w 0xb6a634c47b09ee 0x26a400b4c6b928a 0x2e4c413863d0c96 0x24fc48a87a7162a) (w 0x13dc21186890e72 0x11ec08280ab11e6 0x1d745ed49a981de 0x217c61585b70ed2)))) (q (q (q (w 0x1e1c0f881e91202 0xbcc0ff81b51352 0x178431181c105e2 0x1d944f587ac9353) (w 0xd0c1a880170592 0x27ae05f81c11352 0x90c0268a9b05e1 0x27ac482821718db)) (q (w 0x1a9435488db1666 0x270c62a859518ba 0x15dc056804093d7 0x18dc10b8243076e) (w 0xd0c50240418b2a 0x3bc3d380ad85e6 0x18946158bc10ed6 0x1a9459e43b78bc2))) (q (q (w 0x300443049eb93d6 0x1e64625890303d6 0x7043998731122e 0x312c3b08b68967b) (w 0x23d432689030b66 0x2fc0e08b3d0f92 0x241a59ec4bd08f6 0x23ac47e8b3d0082)) (q (w 0x2cf6354869f1386 0x31aa637c9451515 0x16cc5338c718c2e 0x85c478864d11fe) (w 0x31bc00b835105e2 0x2fc23d84bd181e 0x239a607c63f0382 0x23e2637c9c30082)))))) (q (q (q (q (q (w 0x1aa46378c0f0082 0x1eb2607c2a5167a 0xd4457f801718b6 0x23da62dc63f0686) (w 0x16ec2d9885903d6 0xc84286837298e7 0x19345bf88ec98eb 0x30b43cc88f70e62)) (q (w 0x31d441084c70cd6 0x5c17881ff0426 0x2fc62d8c730f22 0x31740e088cf11c6) (w 0x31ce31f89c30b2a 0x4fc1a786d70e19 0xa0c0bc84f5059a 0x2bfc34082db02a6))) (q (q (w 0x1e7c3d086fd0dba 0x64c261866b0f26 0x4fe2f086230c7e 0x30b440f864d1045) (w 0x188c40e84bd18d2 0x11cc2428c488daf 0x4fc36b8c751346 0x7fc11a821301de)) (q (w 0x317400b82f105e6 0x31cc4e182e70b2a 0x4fe0e08c5b054a 0x8d6472864d11c1) (w 0x1e645c989c7097a 0x16cc37a890f0f42 0x70409f87911516 0x31cc2f0863f1386)))) (q (q (q (w 0x306c625413f854a 0x16ec56646d78b66 0x7ac47088551726 0x2fc36b88e50c9a) (w 0x303c2f08c73027e 0x7043548b3d0c7e 0x319c15289eb1386 0x1af43cc8b68827f)) (q (w 0x312c3b1875f0e1b 0x4fc0814acd8b66 0x4fe24e8bcd187a 0x23c259ec0af17d5) (w 0x241c63788f90bea 0x2b325f5c69f054a 0x15f429485b3167a 0x20845af8af6967b))) (q (q (w 0x303e59e84bd098e 0x23ac47183b711c1 0x2e7c4e18beb181e 0x165431b849508e6) (w 0x2fae34f82a50082 0x23dc47285f511dd 0x28f40ff8beb1206 0x270c62e81c10d3e)) (q (w 0x2e7c08181ef03ba 0x165431b849508e6 0xa945e6849d027e 0x24140ff83b68beb) (w 0x2ccc484890111e6 0x28f634f86a5147a 0xedc2f081ff1285 0x2fae211862909ee))))) (q (q (q (q (w 0x317402085f51479 0x40c0f78bcd054a 0x18dc24a8473173e 0x40e2ca813f093a) (w 0x2dfa09fc3f70749 0x1cdc48a86890226 0x44e28b874f0ea2 0x2daa24ecb9f110d)) (q (w 0x17d63e880cd14be 0x44e23c84bd0225 0x1e1a61ec4c30fd5 0x1f9406680df14be) (w 0x4545dc8a6a94bf 0x44e2118113022e 0x7740f68c370f19 0xb7c0ee8b82822b))) (q (q (w 0x45e4098add05ba 0x208a5dcc1ed05c9 0x2ad261bc759019a 0x1102624c0bb098e) (w 0x1cd605d84c70e6a 0x23ba62dc32705bd 0x2cf60e081ef167a 0x2e725cccb9910a9)) (q (w 0x26f44474c678b66 0x2c42639c59518d3 0x5c3d38b11868a 0x313c3c786ad127e) (w 0x10e433e850b09ee 0x108c6194c4f91e6 0x2ccc4de8c4e9867 0x18cc4ca8c55092a)))) (q (q (q (w 0x2e7c2ca8c731386 0x31de27b8112989f 0x1dd263cc0df1771 0xcc456e8c79133a) (w 0x65c2608a7898f7 0x1e843ab8b3b0d06 0x1e4c3ce842509f6 0xd143c18a6512de)) (q (w 0x64c25e86270c7e 0x165c12689b4832f 0x13ec5db8a990d06 0x2843c98613084a) (w 0x24cc02b805300aa 0x1dd44ff8a670e16 0x7b447785bb0db6 0x28ec42b81c103ba))) (q (q (w 0x5c18e87550d5a 0x207c05d8193032e 0x22b43e988c918f6 0x189c31f84bd18ee) (w 0x31e44ce8014832f 0x165e19884c195ba 0x23b42118c491042 0x40c4f0863f032e)) (q (w 0x16545cf8439182a 0x15f46334197989e 0x123c62c88e28db7 0x454471493388e6) (w 0x270c3198c150d52 0x45633e8b9f0b2a 0x20744718193093d 0x127c19882dc893f)))))))) (q (q (q (q (q (q (q (w 0x278c4e18c1511c2 0x4543568017068a 0x19945cf8595032e 0x302a08acc4f0c7e) (w 0x1894606888918ee 0x313c08a888713c6 0x168a08acb9f0b2a 0x30ec0ee81ed03ce)) (q (w 0x1fa447e84231872 0x2df44f188f511d6 0x30540cbcb9f0b2a 0x4545cf85951386) (w 0x2df44de89088b47 0x4562ca81150b46 0x2d7c2d1c62518ed 0x53c2fa8a5f18f6))) (q (q (w 0x17d616e81dd05be 0x1c0425e8b3d11e1 0x23e460788f68e03 0xbcc49983430e02) (w 0x3a400580a5147a 0x7740f685f50bde 0xb7416f8a3b0382 0x11cc31989c3173e)) (q (w 0x26f433e8637092a 0x31222fac595022a 0x238c59988210846 0x248c2b5470191da) (w 0x178439a87930c26 0xea433585bb0c46 0x12f442b88f1103e 0x192c19783310a36)))) (q (q (q (w 0x1a0228dc31d002e 0x13dc2f086891282 0x146c47989050c4a 0x146e18e80170c96) (w 0xd244b884170d99 0x13dc2f084c3068e 0x239c40e849f0c4a 0x23a447088c50f9e)) (q (w 0x3bc0ff87010a36 0x5c17982f10c96 0xcc418e83670bde 0x270c5cf89bd0bea) (w 0x18dc24a84730c66 0xc0c382871d0b2a 0xb54113811505ce 0x2df40cb8908822b))) (q (q (w 0x270c23981150d4a 0x4562ca86330c6e 0x199c28a85f11725 0x18fc3cc87530f4e) (w 0x65e23a84bd09ee 0xd0c17582f30fe5 0x24fc34480ef1426 0x13dc3128475032e)) (q (w 0x202c5cf88010e06 0x307a175c115184a 0x200a181c63f0b66 0x26fc08a82eb13c6) (w 0x29aa08ac1150b2a 0x12f416c867113f2 0x127e1fa840885d7 0x7c602381f10489))))) (q (q (q (q (w 0x309c404863f1809 0x16544e189bd0ffe 0x2004612880b0a16 0x10405688068a37) (w 0x1654319864d1002 0x146c34487f301de 0x13dc31287370f42 0x1ffc612880b1002)) (q (w 0x142c32689c3184e 0xb3416586aa815b 0x1c54390852f0dc2 0x314c4df42cb872e) (w 0x270c3ff80ad0f26 0x2b62ca8c251016 0x16ec4ff851b0f25 0x1fbc4df8c251016))) (q (q (w 0x2b43268595057a 0x165431f89be815b 0x17843e388068ad7 0x17d6312894305e2) (w 0x24ac62989f11011 0x201c2f08b930f4a 0x28ac27b85f5042e 0x108c2858c270c6e)) (q (w 0x1ffc2b5864d1002 0x1fcc612880b1386 0x2eb2056c595015a 0x314a2b5c57d0bc2) (w 0x270c28d87ff0f26 0x2e7c5e686a51012 0x146e3f98c251016 0x17f42fac9550ccd)))) (q (q (q (w 0x2faa355c5b3097a 0x142c5cf8801184e 0x250a381c9c30ffe 0xa4c04147158c4a) (w 0x90417a82f10202 0x1c542ed868d0aee 0x200461384f70846 0x2e7c31986370082)) (q (w 0x142c3fe87b10b2a 0x201c10b89c30ffe 0x2b428d88050e06 0x10608a8c251016) (w 0x165402089e11005 0x248c0ff8c2a8083 0x17f41a1877905e2 0x17842d9857d0606))) (q (q (w 0x178436d40ad8c46 0x16544de88fb0203 0x60c53b825c8483 0xaf416180831032) (w 0xbc4109820f18ea 0xc0e1a8832105e6 0x75439882cb1439 0x16ec4ff87910f32)) (q (w 0x2ad425a84c50c46 0x305c00a41d5817e 0x7c4109820f17ee 0x216415e8bf303d6) (w 0x1c04181801703aa 0x28ac61388ed0846 0x23ec12088f70c9a 0x233c46687d7137a)))))) (q (q (q (q (q (w 0x21c447187d91162 0x454081859513c6 0x278462f41d58082 0x90602081150b2a) (w 0x7544f085ef11f1 0x75612089c30b2a 0x31aa120cc5d18d9 0x239a165c0bf097a)) (q (w 0x146e47088e5076e 0x256c47780ad11e1 0x24041db89048aef 0x2fc2bb43b791e6) (w 0x15de285867d188e 0x23cc4808beb1209 0x2b4473468d8aee 0x1a3634688e911ca))) (q (q (w 0x2fda055c0ab1581 0x20c47786db83d6 0x168c46588f1015a 0x8544f58bf68e03) (w 0x1c0e2ca89bd10ee 0x1c0428d86db12f9 0x5f408580050e06 0x29dc12e82bd06e6)) (q (w 0x10408a81030626 0x85c01a81ff1386 0x2ac178820f0426 0x2072085c35105e6) (w 0x146e47488e1186a 0xe3c20880390785 0x1afc5c085ff0232 0x2fc2f085bb0326)))) (q (q (q (w 0x23c442b881f0f3e 0x12f42d1866b10de 0xedc0f887028bff 0xc8418f851b0bfe) (w 0x40c1d7810b06da 0x270c0ea8041022a 0x7fc5e68595137a 0x3bc1788217006a)) (q (w 0x2fda085c35105e6 0x241404189a90586 0xd42ca89bd11b6 0xd441788213042e) (w 0x70430b82ca876f 0x208c2ffcbf71892 0x21cc46983030106 0xd441788213006a))) (q (q (w 0x20c2ff88248db7 0xd443a88d70606 0xd441788213042e 0xede1db86db015a) (w 0xb0c11c89a305dd 0x2b447242ef8426 0xbbc1db88e918de 0x42c242864d020e)) (q (w 0x75402081150206 0x2f342ca89bd1386 0x261c00b835105e2 0xcd41b9410b8b2a) (w 0x27fc2dd8855057a 0x2e4c28687a51256 0x193461388e10a36 0x239c05685e111ca))))) (q (q (q (q (w 0x142c17882170426 0x270c46387d111d2 0x27fa177c595137a 0x7ac49588550b76) (w 0x2b457f88e50f4a 0xda454d8c6f17ee 0x1f4447482ef0686 0x16544de89c3118e)) (q (w 0x166c1fa85d685df 0xe842af83c30aba 0x85c119868d075e 0xc0238b9f05e2) (w 0x8ce23d89c30b2a 0xf0a10ac21505e1 0xe241ea83870812 0x4144658c16876f))) (q (q (w 0xd41078239076e 0x8542d182f105e6 0x11ec2ca89bd0a16 0xda411982bb0586) (w 0x8562ca89bd057a 0xb2a119c9eb10ed 0x21ca11cc47b0592 0x1d7c11c88751896)) (q (w 0x8cc25e866b0f32 0x91412181c1042e 0x7c62ca804703e2 0x7f43bf8bf7187d) (w 0x21bc120864d041e 0x30620fec59510d6 0xe241ea82cb890a 0x2fdc1078c3f0eea)))) (q (q (q (w 0x111c0e0838f047e 0x1cc40fe80bf0472 0x12f42d1866b0f32 0x26f40f88c5d08f6) (w 0x8cc11f41fd8b2a 0x8ce2ca89bd0e06 0x16544de81f103fa 0xf541c382ca83fb)) (q (w 0x83c61f87750712 0x165462e823f17ee 0x2e7c2bb42398466 0xbbc23d89c3042e) (w 0x41438842cb83d6 0xb2c12082f51196 0x168c0fe823903b6 0x11ec10a81f10466))) (q (q (w 0x16544de810b05de 0x75402081150206 0x31c455a4103979a 0x7c623c85a28217) (w 0x7c40fec9bd10ed 0x270c43642158b2a 0x7545cf8c2f042a 0x85602081150206)) (q (w 0x270c63081f118d1 0xbf424e82fd0b2a 0x4540ea8103042a 0x2c6c41341038082) (w 0x3bc18184f70d12 0xbcc3f288db11e6 0x142c6148351137a 0x2e7c30786050b2a))))))) (q (q (q (q (q (q (w 0x40c31f864b002e 0x18fc63941d58082 0x26f447442158206 0x8e64de88fa8467) (w 0x8cc0ea859513c6 0x165417e82151386 0x756081863f0082 0x1654081863f03f9)) (q (w 0x3192081c1d5022a 0x10408a859516fa 0x309443c41d58206 0x17f208ac1150206) (w 0x17dc2b241fd8ece 0x25ac314860d0be2 0x64c39a890712b6 0xbc441485ef03fe))) (q (q (w 0x271c00b830306a2 0x12f405f87e911be 0x1e6439689230846 0x24243e487310ea6) (w 0x121461288eb11ea 0x454020810308e6 0x165431b81d51386 0x30944f188fc8083)) (q (w 0x16544de81030082 0x40e0f482448083 0x4562d98b951895 0xd6019803505e9) (w 0x1a4c348818b0a09 0x85652185fa83ab 0xb2e40f833510ad 0x2f6a177c1d705b5)))) (q (q (q (w 0xc0e2db81d71232 0x108c26380bb14cd 0xdd41af850c876f 0x37c61b449d86fa) (w 0x24942b1451b9046 0x17be31f86808aef 0x17c617a818705e1 0x41621a810508e1)) (q (w 0x1d922fbc9c90f49 0x70462545ff93ba 0x21cc17d888a8d1b 0xc0441746db9082) (w 0xbfc416470185fa 0x1432381c70110c6 0x1c561ba83770576 0x43c38ec0410e05))) (q (q (w 0x1d9e19b8a7e8e43 0x1f1e0eb85b717b5 0x2dfa3e4c10f0081 0x20ec41e80b9097e) (w 0x2f8c2478485101a 0x1a9419b8ae70c6a 0x27fa3e8c8390f72 0x20ac3e88845106a)) (q (w 0x1cb43ad87930f8e 0x2bfa3e8c5410602 0x5a3ecc63f1452 0x2fac41e48358c96) (w 0x11cc24784851076 0x1f6442286a50c6a 0x248c3d08c2b03fe 0x178431183010fa2))))) (q (q (q (q (w 0x2114089883a8fa3 0x26f4239848f09ee 0x19342c78637107a 0xc0431187d11082) (w 0x7c4581883c8227 0x26f442289c11076 0xc0408988430b12 0x30b411686aa8227)) (q (w 0x18d44bc863f097a 0x163c5bb88730bc2 0x44c41686370af6 0x312a3e8c7c90e42) (w 0x8b411585fd133e 0x8bc2fe422b8b66 0x248c3ae87791896 0x16cc1158c2b0ed2))) (q (q (w 0x25e443986230bc2 0x18d42bd858f16ee 0x20b43e8886d1382 0x8ae3e487210226) (w 0x163c5bb8beb10e5 0x21bc2d189790c66 0x11cc247848510da 0x1c843e481130456)) (q (w 0x284405582f28227 0x41c041422b8646 0xd44b141079536 0xd4432b822a845b) (w 0x1f1c4cf89f48457 0x1e9c3b245a38b6e 0xaa42fe47d18ed6 0x163412047d98b6e)))) (q (q (q (w 0x13d41434241842e 0xaec083428789ee 0x1a1a083c2410586 0xd44178424192a2) (w 0x24ce1618bf49233 0xf8c3e58c630631 0x51e0a3800f000a 0x27c1ff815b0295)) (q (w 0x9bc1358271062e 0x16c00280270042 0x9be2fc8ac480b7 0x237c00980110e95) (w 0x1f2e086812c8bf3 0x19d24a0c0770092 0xbfc42349438b92 0x255612b831892a3))) (q (q (w 0xb82086c89d0219 0x1d6a44ec0d903da 0x29409649638d82 0x25c62c7890292d7) (w 0x1c7c1e883a90bb9 0x25f60dd82228bbb 0x109421380010bb9 0x107602e841c8bbb)) (q (w 0x17e646f80090bf1 0x59403081430e95 0xeba4c3c32b02d2 0xdc36143af806e) (w 0x267e4298ad28d87 0x2d3a2f3c6590bcd 0x38c5b549a981aa 0x20465b08810936b)))))) (q (q (w 0x51a49ac3351269 0x193c5a241478cc2 0xd8e1b18c028c9f 0x26924dfc2ab17f1) (w 0xc8440c49a5806a 0x272611380c49033 0xe524f0c69f02ed 0x1604501439586fe)) (q (w 0x256e23a895a93d7 0xa1a501c00b182d 0x268c3da4287880a 0x28462028af28f6b) (w 0x254a509c6251619 0x101427949538c46 0x28762008ad889e7 0x514c407176d)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,1008895386771816544),(11,1523770),(26,1499271),(30,77380661420842424192442587),(32,1384600),(40,756688309946753156),(45,2787889910604369205882404728529762579614146693),(51,465518653890705178656339263620),(57,1582216129874555527191914881269764),(81,130869245464505973024653331),(85,117658147291287),(86,6752080356856761720880),(98,66498742336053757865033852),(128,572025879065829424),(129,8560081978854747472005),(130,999917328065290387),(131,8523364149235677470854),(132,819742003801809042),(133,309521885453440587977176940564),(134,534854781217937638013594124424),(136,58492969240458362000006767995570003993),(137,98964570120217),(138,563017030543646756),(139,6936795526364116992028),(147,7859033637662579933320),(159,1067478470241067140),(163,8080520683830610387078),(170,85838345315523856779345932),(181,12986944727638819987479),(183,14093884496544901898271),(187,77380661222654899704299654),(196,1004402782663532690),(200,85837127659277656353087508),(203,15495837047794686419029),(204,193132549993065123368197554182),(217,9298208420038216753177),(223,1017918530891579555),(234,77380661420844622813020374),(248,4686035998007800537113),(254,1616852746614145072),(260,13208337187768711438383),(261,10846928735012546469922),(266,292187098716354298092433571910),(271,8523323604192633946246),(272,819750800968704162),(273,1035923583082487970),(274,1035927981531652258),(277,1139528366019764376),(278,963870936712544402),(281,127557576917076),(282,116554944135252),(284,127558382223456),(288,38387453542906633067823166),(303,584378427639960483573290868876),(311,37726371492467848492218452397408734933237830500358),(323,38387305919409498479976514),(333,131403183644834),(342,90673421170501635002310673),(347,62266210636771150550663302),(357,963874229877833756),(361,7971868418978875625020946746196004),(369,959366238043406493),(373,309517654397539377514107281445),(375,11363649242107862163476),(379,855784545655709849),(385,3800484171886946000916),(390,584365431650461100515561529484),(397,5071162014192985097364679685234834),(415,9445872513898734067869),(421,9445881515048527388806),(426,102815747006621),(433,140200014782623),(451,887298196832829572),(452,109412279795844),(453,950348591616016516),(454,1031449119036588164),(458,25390246427773483714920452),(459,1459221259950268420),(466,1026937276964839556),(468,21878194247),(469,21878325319),(471,15436792007),(474,1071983720075567270),(475,309521886043736399437541646361),(488,15053020595190753755202),(490,923326993851793540),(495,986377388634980484),(496,1058434982672908420),(498,128657491853447),(501,9371999959316109738182),(503,129661279064764051601522700),(516,123159329734800),(524,237708971168674583382570696710),(526,68008571386447543841988744),(527,1004400035360940166),(537,628941247772833425907936321686),(539,981902380739747986),(546,170161456580979378439659007933887854034964),(555,544758000333823975430472908932),(560,103367511405016791560798230),(563,102763306745121806009704468),(582,1153024870512304281),(584,17181253785),(587,123705327009928),(590,77380661222658748196298886),(591,130307161989264),(592,124826092304153396034289690),(595,1153061707172241598),(599,106389051217826065685323808),(600,1711436585126076507),(601,12281438247),(603,1585320401054588960),(608,8264988121268969775200),(618,1062973221413429388),(629,1135030266232471708),(631,1071984270167023814),(633,2150175607069896720337866078683142),(640,12913153249393756520478),(642,1008928926708973726),(643,1144037465621479582),(644,1144036915530088606),(646,927837191555752070),(652,1125988977083465860),(653,8412530538214551486492),(657,77380661308244736188481696),(668,1711437685778554909),(671,1053968771944571042),(676,2393564522011669832017055712936006),(683,77682081124419699876339860),(693,314473646200945482228935876656),(699,107900983327660189825122374),(715,1008905833675989088),(719,38388006895683750492110877),(720,1053968771944571045),(721,38387232159458100209164333),(728,13134563722822712401961),(750,267898183850559459647635643346037609508232057520701444),(755,1148547663124029610),(757,139654017663206),(758,131407344877742),(759,14093884498194169970782),(760,12282282143),(761,38388006895682650980933681),(762,1661896990164615260),(763,1724948484660699181),(764,1144042962843959422),(767,1715941283929243707),(773,1720444882952634419),(780,17114505369),(792,17181769943),(797,17181638825),(806,1876183),(807,124826276785104381853261853),(822,1031443076219551892),(835,1720444884026638398),(836,103367511432038939215175702),(838,1603372185442639973),(846,107598382910851808959569961),(849,16980385945),(853,309521886117595441023804940336),(854,12550840484),(855,14499438098204019703812),(856,14647012050793696116740),(857,106179065807071620372715647736749119029252),(858,14610172612439680614406),(859,15089787958356128956422),(860,93394131737694472273362980),(861,1044961022799282309),(862,3514709),(863,3547417),(864,15237560108916392214578),(865,15436816583),(866,3219725),(867,129661795582611912733114394),(868,14462598659850004201478),(869,128452869835063674763231274),(870,14794640053176776130566),(871,3991994022093162792976291258330381132134219782),(872,15385134061506068627506),(873,982954919004746136508650536964),(874,208915598884965),(875,572025879065829412),(876,3350811),(877,1026920782679572580),(878,3547421),(879,3285297),(880,15532708014095745040434),(881,3252519),(882,3547433),(883,3219755),(885,37783433354926297895436300),(886,3547437),(887,193133457167108237248782532614),(889,619035913110468662294100541586),(891,119859250946199),(894,3547445),(895,3383607),(896,100066832850969),(897,100067639099417),(899,3383611),(900,3547451),(901,37783433305411993916342304),(902,1062279495530088269697377804308),(903,3350847),(904,113810326306948),(905,14499618272979467206722),(906,77378853369681930152550534),(907,3252549),(909,3252551),(910,100067638968345),(912,12215287833),(913,774708206148550700),(914,14610298737421724516418),(915,954846687443263509),(916,3481959),(917,121506639339669),(919,12581116359116990382112),(920,3449173),(922,37782916756040584928665625),(923,3383639),(925,15504023768),(927,3514711),(929,3481969),(930,756693807639068712),(933,1144003375592931454),(938,102816485318825),(939,3514721),(940,1026909785281298532),(942,3416421),(943,3449189),(944,3121509),(946,1720444883556614203),(947,1153060605579862185),(949,3449191),(950,729668911339962396),(953,1035916984536039526),(954,963859390498111574),(955,954852741670437013),(959,810737003167514676),(960,819744202422255670),(961,1711436583582261277),(962,729666712316706840),(963,1134996176338190460),(964,126456052408487),(965,141303285129407),(966,954852191243370580),(967,12617996332616766644249),(968,4612172439626294001684),(970,309521886043776935682948923472),(971,108203214755541699262816303),(976,3383679),(977,8154447273364171366557),(986,70125962651879894840049796),(990,1053962173800874068),(995,1603338098971156525),(996,1384473),(997,534854781217969167059611959432),(998,8412471988114417819676),(1000,1616862092127092795),(1004,13577299091390623768621),(1020,995415926790119594),(1032,103907338846236),(1036,62266579576156774057771142),(1037,1053962173263609884),(1048,10883930309550351187974),(1050,12483289211),(1063,62266579589669223079846022),(1074,65803925439721997258920861099498930182),(1075,140200350539930),(1086,15237830327094399754299),(1087,1148522371202113706),(1097,37783433305408694911647764),(1099,13208440778806814089254),(1102,99517144965253),(1106,7969817686545936883848),(1107,120409074098333),(1109,8191345281055680061594),(1111,539804124335263322627856769171),(1113,539804124335263322627856769187),(1115,855787294904623264),(1117,62266579616690820172947590),(1119,56523776100114064710279313),(1121,117659959255191),(1157,103366241132713),(1158,208915598770235),(1159,3449141),(1160,1153060609606910133),(1161,2150158270771006118228631549427716),(1162,3416405),(1163,3481957),(1164,12550856870),(1165,25942680003081725013854013281011702741382419578886),(1166,797232803100295327),(1167,1026915284316102803),(1168,1053962173263708200),(1169,3383655),(1170,2941285),(1171,33249445000048514215288873),(1172,17181614233),(1173,3416445),(1174,13134550211474074476585),(1175,1013423177534283910),(1176,1076457628526428294),(1177,127554691563665),(1178,1062944630822379665),(1179,990910679572750483),(1180,1535756613347213332),(1181,3121467),(1182,137454121869525),(1183,3449175),(1184,534854781218009700555769921681),(1185,9445872513899740758189),(1186,11400650838089365364756),(1187,106390158035981836896362528),(1188,13577375654783514107952),(1189,3137893),(1190,1062975421308805284),(1191,117110606307475),(1192,1144006672785006617),(1193,38387896264763852340985897),(1194,9224430486133851660442),(1195,972895731307823254),(1196,16980025492),(1197,4612235510914080219156),(1198,15571001497),(1199,17181761765),(1200,140204713017525),(1201,13171524772660922433586),(1202,2150158270771006118235229424582662),(1203,500913590795190158330010026867103191252998),(1204,115457101795695840444506167),(1205,7969714099905545527432),(1206,17181630677),(1207,2576168112700238546999185020272672),(1208,139653614125156),(1209,140752858054825),(1210,17181769881),(1211,959366236701114504),(1212,141299324780596),(1213,17181745377),(1214,1035923583283822759),(1215,16980443289),(1216,1876184),(1217,9445872513899338105005),(1218,103366240968851),(1219,5152276789468475225108085965226110),(1220,1876121),(1221,12544177830023884120084),(1222,1900697),(1223,92918933798936),(1224,70126110225840184721735812),(1225,990912329042010260),(1226,1769641),(1227,1384601),(1228,16980025508),(1229,115460237764688776348024891),(1230,103366241099939),(1231,1053962173263740972),(1232,927838841360072838),(1233,127557846032520),(1234,927842139358019728),(1235,927846538478362758),(1236,815240603533221912),(1237,100617059377302),(1238,2190757759251544686370865824809028),(1239,927846539149312134),(1240,14496530528),(1241,1153061709118554295),(1242,815240603533221972),(1243,6494042136800291741832),(1244,100616656674966),(1245,1044961022799683748),(1246,2072808),(1247,1657381293090267177),(1248,1900757),(1249,1745065),(1250,1607853794636169308),(1251,208915598639163),(1252,66498742336049359281422377),(1253,1040450275608510614),(1254,119308286607400),(1255,139100369035428),(1256,140202699317407),(1257,139100369035427),(1258,2072792),(1259,12550856854),(1260,1044931881915932808),(1261,1148531167496110214),(1262,3137917),(1263,4686036004055584038967),(1264,9408767318632523104390),(1265,1843369),(1266,14093884496543493054526),(1267,9224218816400669827226),(1268,6383334649110935576721),(1269,13134644787066249322537),(1270,125906229469332),(1271,1148557009979408572),(1272,2072745),(1273,1040453574143393942),(1274,13577375654783514107984),(1275,8560149534498828394632),(1276,3121493),(1277,11585127269531094761514),(1278,127008022773910),(1279,208915733127276),(1280,13577290084191100600337),(1281,927842140230410384),(1282,14093884486098132590654),(1283,314473646569911892749278756912),(1284,1035928530884796566),(1285,1153060609606779061),(1286,7600855791170697257094),(1287,127005875265686),(1288,2576128492272046993798200480104454),(1289,314473646274691918979631038534),(1290,57430913249733199866814610),(1291,118209782268057),(1292,940942028867007175288410570788),(1293,71334187369106840803901597),(1294,262472608100405034160608231430),(1295,118210252169369),(1296,139104060407981),(1297,17181712537),(1298,129757741858980),(1299,17181630617),(1300,314470320990737138909272211462),(1301,17181745321),(1302,2097305),(1303,2097367),(1304,7822162666963474751634),(1305,881482829618353644214438772772),(1306,1144006672784990233),(1307,16980598910),(1308,12281438231),(1309,125906699329705),(1311,139105067114701),(1312,12544457057050414456914),(1314,2072789),(1315,127006345191593),(1316,2097377),(1317,17181761752),(1318,117110606307485),(1319,117110606307481),(1320,1612358492500041798),(1321,125908847075538),(1322,17181712597),(1323,12148121764),(1324,1843413),(1325,927838841628508294),(1326,77380587498732848811556908),(1328,4612235516962534981680),(1329,1843415),(1330,37782178872765186853543961),(1331,309521886043754414385807376404),(1332,12544339963460102823956),(1333,102763306790159455309414420),(1334,9224227824150619857043),(1335,108864805871769),(1336,314474552895314696800511041572),(1337,37782916828106975730884644),(1338,99516809453716),(1341,8006589573104699326596),(1342,1711436584387567645),(1344,1144040761404145783),(1345,92369782481033),(1346,1044931881915957401),(1347,14093884498194169839678),(1348,103367511445551387431854150),(1349,1387141124380196884),(1350,1044931881915957393),(1351,8338770589565932830883),(1352,56826413396899792099238028),(1353,837765198806908986),(1354,7969961814378463568008),(1355,7727912532637856334406703783878745),(1357,927846538880876678),(1358,7822230225905956069522),(1359,127558852665510),(1360,12544200349672563974164),(1361,8191327264458147045523),(1362,1153061709118496943),(1363,8523368657784785109128),(1364,1040453574210543766),(1365,208915733127260),(1366,62266432015714434111709318),(1367,1144019321196298385),(1368,1139548708125474840),(1369,9445881521099130101982),(1370,37783433282890696774795284),(1371,8154384221869138354346),(1372,7822230224806444441746),(1373,972895731106496607),(1374,1058450378654703786),(1375,9224227824150619988131),(1377,118210252169363),(1379,1071984270166999255),(1380,114860497212360430954651668),(1381,108203214782563847118823462),(1382,309516143387856827865293422612),(1383,108203546859985970909691942),(1384,138553028739158),(1386,4462669911486872444990746554245260),(1387,77380587498742744551366789),(1389,130857387704486),(1390,103366241001619),(1391,103366241132707),(1392,1153061709118038183),(1393,17181761751),(1394,2048768509300306193827614299308036),(1395,77380587435679704377720966),(1396,846776247359012997),(1397,13134568225872584024105),(1398,68626101373420936270873794360755544146),(1399,12544200349672429223955),(1400,9445872497405522714708),(1402,1900759),(1403,12147990676),(1404,846776247359086725),(1405,30830486412029406969200646),(1406,1134990677303025705),(1407,1720444884832018494),(1408,1892568),(1409,1892567),(1410,129757876101284),(1411,1657456061760471088),(1412,2072791),(1413,115759001083088888255889478),(1415,2097381),(1416,14093884482798926389303),(1417,1035928530884771990),(1418,12544222866021097381913),(1419,1607845547359404080),(1420,1135009372893569078),(1422,1053962173263822902),(1423,963857191877664917),(1424,963870936712544405),(1425,131407546204334),(1426,107598382910851810972770345),(1427,841868748213791599531883995161),(1428,14093884494344469569567),(1429,8781668106414274691174),(1430,14130755464493819117618),(1431,77378853360671982387200134),(1432,13577375654233758277680),(1434,1603340298196131876),(1435,1071983720075550886),(1436,1720444884832018526),(1437,1720444884563222575),(1439,17114833112),(1440,1860053724232704050),(1441,1720444884832141391),(1443,1157564204669730870),(1444,1720480069539807335),(1445,202317119479856),(1446,8264956587270854148140),(1448,106389051208817216625811473),(1449,13134568226422339739683),(1450,65139919988403118505392991128179048454),(1451,564532698138107373520033136656),(1452,202317388120143),(1453,1531274456747122755),(1454,1585320401323098191),(1455,8264956585624875040796),(1457,115457101795695841518247991),(1458,15369412781),(1459,172881056593832654705548042119690953293830),(1460,940937193163728710173769506836),(1462,819743653069250706),(1463,8486317514509389709340),(1464,37782178872757490272149529),(1465,102763306790157805840179220),(1466,8539359963300002854176938770735172),(1467,128105185067060),(1468,2089176),(1469,31240529326605670009394665098037624917),(1470,2089192),(1471,12544200349122673451028),(1472,309521886043776930733535469588),(1473,55012803243485373355442204),(1474,56826192017950459277180956),(1475,126450683084886),(1476,5152177735525100379534804260659225),(1477,4612235514761900826665),(1478,544758907139085341769740632196),(1479,107599010100150317097525289),(1480,4612235518062315241552),(1481,14093884496544365551703),(1482,196271215165548),(1483,37783433336941040000933929),(1484,954862637341638700),(1485,1715931938416295984),(1486,4686036005156035559472),(1487,1761449),(1488,1860056473280503870),(1489,314473646569911892749279019088),(1490,38388006945228844958466128),(1491,851282596301586460),(1492,8560320693277451124884),(1493,2097365),(1495,1148557009979556030),(1496,103365904687137),(1497,17114833128),(1498,140204712935634),(1500,846776247090577541),(1501,2097257),(1502,17181761749),(1503,1153060607526346940),(1504,2576158204646600027863315890094102),(1505,125906699329699),(1506,2072729),(1507,13577299091390623776813),(1508,292187098568775839153142677552),(1509,17181761705),(1510,2097321),(1511,990910679573217413),(1512,14093884494345342271579),(1513,103366241001625),(1514,2576170576490284032236265043787782),(1515,519972560238955430832119850388857202802694),(1516,990910679707459780),(1517,1603340847884836900),(1518,103367511432038939215175750),(1519,139100369035433),(1520,1612358492500041766),(1521,633887566730624879716010795142),(1522,77380587494225399350755477),(1523,4686036004056255488048),(1524,196271215050844),(1525,453124441573706141168128680021),(1526,15503917225),(1527,106390084249006641569308697),(1528,120960574963860),(1533,118779396986073866154590212),(1534,972894628037730454),(1535,96768365985945),(1536,208915598639149),(1537,104465886879903),(1539,15369699497),(1540,38387896264764402700894256),(1544,14130692406402655993924),(1545,2097241),(1549,196271349407852),(1550,123707676033181),(1552,9408767322481082310790),(1553,120960709206164),(1554,2089129),(1555,1008923978503487577),(1558,4686036001307275001894),(1560,41875225656878484568616751379765444633),(1561,2393564522011522253559765085167641),(1566,5756068766866727477272),(1568,98967388602420),(1569,1715941283929563174),(1570,141297445732376),(1571,42207613810222534498982483866289602585),(1572,37783433264874648796110873),(1573,1603350193733672996),(1574,12147990675),(1576,4827723574396196337766308882129030),(1578,141301472264276),(1579,38388006895680451890094105),(1581,102816485187732),(1583,1008906384169500697),(1586,1144014372990861337),(1587,4686036005155767099440),(1589,309512818362205997277420748820),(1596,846776247090651269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401418,get4 s2401418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf251ec33517c5 0x11ec619403d87c6 0x44623a81109487 0x2f0225bc4b710c9) (w 0x10145b348658c52 0x259e5a5896694bf 0x223a137c40104dd 0xf642ec4a779862)) (q (w 0x17841d545d38ba6 0x145404486b50e36 0x5d4203802b0a2e 0x1d5c4f2828d0d12) (w 0x189427b845d0f3a 0x2e4c23a87370846 0x18fc33587930f42 0x2c0a345d9897a))) (q (q (w 0xa1e1c08286828f 0x290a01ec65b0079 0x188c54b4a438c5a 0x297e1c08a5e94f3) (w 0x49253fc47517d5 0x187c2ac4a978092 0x22ae0a288aa9533 0x2a3e29d81db151d)) (q (w 0x2b060f081f30f0d 0x70e0e781c30d61 0x198a0e7c0d518b5 0x2b1628c83e107be) (w 0x2cda21ac4351545 0x1d0c51985fd0bb6 0x2a8e3cc879b0ebe 0xc5a2cec59d1579)))) (q (q (q (w 0x9da55ec661028a 0x7843c04ad384a6 0x197c18c4781819a 0x133426d8b1c95b3) (w 0x24544958b6895e7 0x1a141468680961b 0x17040e686ea9637 0x96e12d8ad89667)) (q (w 0x2cde4468b03110d 0x222259ec2c506e5 0x184c5334b458d52 0x2c645a7c4bd172e) (w 0x2d1423d86a5111e 0x2d162c185b7015e 0x160c2db8645169d 0x2ed42428436969f))) (q (q (w 0x223c5bc843917ca 0x2e0c057847b169e 0x1fcc5a2887b029e 0x28dc33b4b6181aa) (w 0x148c56a44dd89ba 0x1e643af8a328a47 0x12b4579866f0bce 0x223c58c85d30a46)) (q (w 0x19f45b0888909ba 0x1dc04e8091155e 0xdf41bb8293058a 0x160c2db81b9036e) (w 0x2e0c5e1888b168a 0x1fcc06f87811096 0xb7c08b882f01aa 0x53c56e82dd0382))))) (q (q (q (q (w 0x189458589e48123 0x221c1d3842309ee 0x302444689f30af2 0x18d226ec3430542) (w 0x178458b4523876a 0x148c4468a330bcf 0x141c26e83751262 0x192c33b8be50c3a)) (q (w 0x2d845a78891111e 0x584084888908f6 0x2440cd81a70a1a 0x1f14441887b168a) (w 0x3543f980af0382 0x16dc15781b50372 0xb7406f87811096 0x222c08b882f0b06))) (q (q (w 0x2b7416f8b831786 0xd4c1894091829e 0x148e286815709bb 0x29dc25e8aa30ccd) (w 0x27ce31e8657111e 0x212c2db8439062a 0x27ca519c50b1116 0x222c42585b70872)) (q (w 0x27f444649f38a16 0x19da4fec8911812 0x18fc4478a778d4a 0x18844fe84369547) (w 0x1cac0a28aa313fb 0x28cc1a189f30632 0x16dc15784391122 0xd5444585831096)))) (q (q (q (w 0x21fe1ab887e93e7 0x27f2519cb470ced 0x223c31f85830872 0xd0c39581451466) (w 0xd5408483150632 0xdda395c87f1122 0x26ba187c30f0d52 0xc3c189816700be)) (q (w 0x197c3308af3163a 0x21fc4f988890e56 0x2441aa81090a46 0x212c44582af0b6e) (w 0x6dc5e181b9036a 0x2e0c41787810fe6 0xb7c08b80df01aa 0x220c56e82dd0382))) (q (q (w 0x221202fc14f0f8a 0x284202fc05f149a 0x2bba048c2b30556 0x2fc22041098162) (w 0x51433089e6822f 0xfe433b430f8656 0x1a6432883558cea 0x86c45f88188a47)) (q (w 0x11420ddc1b50376 0x154a10dc39909c2 0x15f4421472b8b66 0x160447f47819082) (w 0x18823c0c7810b06 0x86c009853d0cbe 0x173c009421b861e 0xb8e0f082e28a7b)))))) (q (q (q (q (q (w 0x20662e885c90025 0xcac32b84e30cf2 0x1744d748bf861e 0x171c29e49e7801a) (w 0x10b423f821a8a7b 0x27ce31f89e48b8f 0x9f60f1853d04f9 0x1126225844902d1)) (q (w 0x27042c483af0782 0x2760418095013a 0x3413b81bf134e 0x279c18c81850b8e) (w 0x187c12a861d062a 0x6fe195848f0436 0xf241e08589075d 0x269c149809c8897))) (q (q (w 0x15cc1d7409d891e 0x13dc5d243b38766 0x20f442288471086 0xbec44649fd907e) (w 0x1ea43a189f510ea 0x200a519c63f13ca 0x258a519ca3318be 0x312c31382c70a52)) (q (w 0x221c43788ef11e2 0x202a4b1c63f1466 0x902519c89112a2 0x23cc48284f70bc2) (w 0x27f4519896311f6 0x230c09383570382 0x26bc20e83510686 0xecc1e285790af6)))) (q (q (q (w 0x10441fa80130b32 0xb8c21088bf0896 0x187c4e1830f04fa 0x9ec2d481bf036a) (w 0x171c18c8185013a 0xc544f38449001a 0x123c10d82550c3a 0x25c4d741278656)) (q (w 0xece26c85208483 0x1fc420ec2fb0fe5 0xd444d787030096 0xcac18a89c3024e) (w 0xb8c10d861d04aa 0x312a171c48f001a 0x211c42189f31296 0x20fc41e8841108a))) (q (q (w 0xd0c28483b305c6 0x6fc0e081270482 0x6144f3827d1386 0x95419583150632) (w 0x171c247821b0c3a 0xd5c006830f117e 0x123c10d861d062a 0x15ca093c2550656)) (q (w 0x9062c48bbd0f16 0x9ec120836b024d 0x342e38185013a 0xc540df81b513ce) (w 0x86c30e83190c3e 0x18d41958255091e 0xafc15b409d891e 0x2a3a093c00d1522))))) (q (q (q (q (w 0x279c45941bf8422 0x846187832b00c6 0x2aea10dc485154d 0x1e845288b39074e) (w 0x213c13d42419246 0xcac00682550422 0x3412a884e856f 0xb8e17d888e857f)) (q (w 0x6d40f088771232 0xafc5488277108a 0x95410882b71032 0x1fc215bc32b061e) (w 0xbec44442bf988e 0x17cc35543b3907e 0x20043ff8583097a 0x20f2224c3011016))) (q (q (w 0x112e41d87ed1712 0x23944028b8911dd 0xafc1d9844b0892 0x86c05582f9184e) (w 0x2afc18985db0c7a 0x127c02883530546 0x69c0d1850d034a 0x16a40dd887f056e)) (q (w 0x9f404e827b027e 0x6fc108827703c2 0x1c1878255109e 0x2b6a055c32b001a) (w 0x14ec1be83730f16 0x844427827b0376 0x2ac00682550656 0x4fe10e82f08157)))) (q (q (q (w 0x160c0e983930e55 0x23fc0e888748377 0x18fc5d0875a837f 0x2234448821b9896) (w 0x21c425e8c2c857f 0x21d443c8c1d040a 0x1b6c15f82fb10da 0x213c43f80ab06a2)) (q (w 0xd0c15b809d04fa 0x2b640a081271166 0x4c195821104aa 0x9da15fc00d061e) (w 0xafc19581c1109e 0xafe1088255001a 0xafc0f0832b05b9 0x210c0e0821a857f))) (q (q (w 0x21fc0558277108e 0x9f415f8841109e 0x49c4598343056e 0xc3c0098ad90282) (w 0xcac1088255001a 0x12f423d8b0c824f 0x9dc0da8c508437 0xcac108800d109e)) (q (w 0x12c075427d84aa 0x26bc0d2809f02d2 0xfd40f085eb04fa 0x21fc13d8277156e) (w 0x954108800f109e 0x274195800d000e 0x2f6a003c12707b2 0x2ac003409d8bce))))))) (q (q (q (q (q (q (w 0x2ae2c48ac6800f 0x2532075cb9f11e5 0x15f458b412783be 0x49a108c5b70f8e) (w 0x29438841278a6e 0x103c277427d85ea 0x13c4d142b78816 0xbe61ae8696857f)) (q (w 0x15c454f853b0441 0x8862058081081e 0xb842278465086d 0x14dc0da855d0c42) (w 0xbcc1788223001e 0xadc1ed80810c6e 0x103420782f8861f 0x27945d8851685f3))) (q (q (w 0x28c416f43b389ee 0x1c42224c33305ba 0x2bda225c1e103e6 0x1624110444f81c6) (w 0x1624319422191ae 0xade2c282b6893f 0x235a26cca49119d 0x1ff2277c8d314fe)) (q (w 0x12144654509945a 0x162427788c68a43 0x18d4319848f0b1e 0x13bc17c88de89df) (w 0x199a17cc6350a42 0xbfc28444ef93f2 0xbe626c82f91106 0x13660da84850459)))) (q (q (q (w 0x160415785bb1739 0x70408a45098bc2 0xcbc5b282dd11a6 0x236c31f850910a6) (w 0xbe434f88df0d4a 0x88617382270442 0x2dea290c0d905c9 0x160c2d988c7184e)) (q (w 0x234c4c280d1020a 0x102c2068b650896 0x236c31f86a9119e 0xbe434f88df0d4a) (w 0x88444182df05ba 0x6d40dc8b2a820b 0x103c46981fb022a 0x9f2206c1c10816))) (q (q (w 0x103415b8bc30446 0x20416e82df0046 0x235c2bd89488103 0x15c213ec2b7061e) (w 0x2e5c46b85270b12 0x9f44698583015a 0x130c338879b0e86 0xc7419886631036)) (q (w 0xabc2dd808106ce 0xf741e9840f10a6 0x233c113840b07b6 0x1a9446d863f0d52) (w 0x220c17c869f11be 0xcbc08240818442 0x10c41c540818102 0xb842ab81e503ee))))) (q (q (q (q (w 0x1c92056c0dd131a 0x162446b41058386 0x163c46981d10dae 0x70e040886b0c6e) (w 0x8860698045025d 0xbe40e186a511b5 0x70c34f88de8387 0x2ce20e1c49b05f2)) (q (w 0xc043fe427d8c1e 0x206040886b0386 0x225a0e1c1a306e5 0x16ec33442b7840a) (w 0x4162dc810485f3 0xc3e23b84231569 0x1242040c0811071 0x122460343d38d3e))) (q (q (w 0xf760f6852087b7 0x2d42205c0010e3d 0xc8c33a440d882e 0x1d743e3440f8d4a) (w 0x165424d82be8897 0x10404042bf8102 0x162c4ae4081857e 0x23c461188e6857f)) (q (w 0x16dc2c18b248aaf 0x16162c1854c8af3 0x23c22bcc6070af1 0xdac17945c78c9a) (w 0x20f45f688f08bcf 0x198e60388fe8c3f 0x18941808b030c3d 0x1a94482461f8c46)))) (q (q (q (w 0x1e2e5cf88f08e23 0x1ff618088430c4a 0x2dca30fc6230c3e 0x18944e6483989de) (w 0x26f2429c61f0602 0x224a429c8530b16 0x211423f883b017e 0x1824302883d107e)) (q (w 0x187c23983010c4a 0x2704470486b90a6 0x1214435858b0c4a 0x224c479458b8c3e) (w 0x1894304860511da 0x121405f861f08e6 0x12542c588530c3e 0x121447840bf8c3e))) (q (q (w 0x188c05f87fc8b17 0x2adc0118168817f 0x153230fc06304ee 0x5322a6c1d10b66) (w 0x12a60b181690952 0x26ba041c0810105 0x20449747fd8102 0x21ae04089a490a7)) (q (w 0x269a441c08113b5 0x20454d48938102 0x22ce04088ba912f 0x213a009c0810025) (w 0x20452d484f8102 0x22be04088ae9177 0x4245fc08115ad 0x20400440118102)))))) (q (q (q (q (q (w 0x230e0408ae68013 0x278210fc081043d 0x2040bb48c78102 0x232e0408b2e82ef) (w 0x10ca286c0810a19 0x20461044338102 0x234e0408a3c919f 0x1c5246bc0811405)) (q (w 0x20455647158102 0x237e0408a0c91b7 0x14f224ec0810939 0x20440c453d8102) (w 0x24be04089a09033 0x1a083c081020d 0x2a6452940078102 0x6242344081873a))) (q (q (w 0x2c140f588588313 0x20f2234c5a90b76 0x28d24a4c8430c52 0xc0441d40bf817e) (w 0x2fe34f80be9297 0x23f24a6c62911e9 0x2fa4aec6a90d3e 0x253448340bf8f92)) (q (w 0x134c2e48920929b 0x268605f849e92c7 0x19dc2e484d30f79 0x26962ca88469347) (w 0x252602084851291 0x18d24d3c8d31195 0x43c4d083011292 0xd2c4d940bf817e)))) (q (q (q (w 0x20e625e88388697 0x8b24a4c39f08b1 0x181c2a649a1843a 0x4c00487728a9b) (w 0x4c1c349af8022 0x276e1f289cd8022 0x520fcc00903f1 0x278600880090026)) (q (w 0xd2a4f2c4d30ced 0x201a4f3c69b0ca2 0x23c24fcc80b0c46 0x25364a686230c4a) (w 0x1cea4fec49b1601 0x18944004a038936 0x189c4464a0d9016 0x28ce5408a318c46))) (q (q (w 0x4ba51ecb9b0cd1 0x12c04141a18342 0x68602581a09493 0x296e4008629100d) (w 0x2eba318c5950c61 0x258c4154a818ca2 0xcb433a4963901a 0x1e8e3d188aa951f)) (q (w 0x2400880130eb1 0x3f402480829157 0x1e1254cc129025e 0x126c5064a9b8022) (w 0x1a7c326873b141b 0x18944794a9f817e 0x16cc60d4aa39212 0x23d441e88ef0a9a))))) (q (q (q (q (w 0x2ab62d98b94954f 0x189448188470a9a 0x18dc5f6857b154e 0x1894476454d8c0a) (w 0x2a7c2a64aa791fa 0x153634f86a51546 0x153254fc0ff13ad 0x2c0c506454d9606)) (q (w 0x153605f869f0a9a 0x18dc1dc85e70259 0x1aa434f80ff0866 0x27e44a68a330912) (w 0x153605f869f0a9a 0x2fc24f8a2f14b5 0x20a05fc54d145a 0x90a24fc1a9033a))) (q (q (w 0x9a22a6c21711b6 0x2a6a2dec5bd00ae 0x137c46dc0090026 0x268600789a0929b) (w 0x27e641e85d91075 0xac01784610fa5 0x28362018afa8057 0x2a82519c4f717b9)) (q (w 0x5252dc4bf0186 0x6140b14a9b83e6 0xc45244aa38952 0xa5e14b897c9493) (w 0x2a3a4bec31505e2 0xe2c22b4a8f8cae 0x2afe06c82e088af 0x2b1e0ee81ed0f19)))) (q (q (q (w 0x2b560ee81ed0029 0x12ba56bc7c710c1 0x24c43544af89ea 0x24e07f812b0252) (w 0x2e3a56cc32905b9 0x117a573c5290afe 0x3fc2194af382ea 0x2ae60078ab88867)) (q (w 0x2bee1ce85930789 0x117a580c15f0631 0x15ec31b427d84fa 0x7dc0f287449617) (w 0x2cae1c9854e962f 0x52597c5550ce9 0x102c1d54b4583ee 0x7940fb87728817))) (q (q (w 0x74e0e98b2a968f 0x2cae4c880270789 0x1802565c2051595 0x25540084b4f943a) (w 0x36457449558286 0x2d460c2814a95d3 0xc6205bc0b715dd 0x1a7218cc31516a2)) (q (w 0x16cc2c186670ec2 0x2b7454d82e48d3b 0x842577c82116be 0x10143434b518bc2) (w 0x2b1c2904b61880e 0x14864ce89850f1a 0xb82563c1810a0d 0x3643a54b678192)))))))) (q (q (q (q (q (q (q (w 0x7dc1724b698192 0xe841c64b6b81b2 0xe362c7855f0ab6 0xe8627285d10cf1) (w 0x19e627284d311b5 0xe325b9c391088d 0xa2c2b2438d8b52 0x2e0e02087ec8acb)) (q (w 0xe141bf85511169 0x19dc32b8a5c9713 0x2e56020882a94bb 0x1e1a577c9d315dd) (w 0x17644c74b9b81be 0xc940fa82dc931f 0x2e6e5cd88269743 0x525d2c0410f6d))) (q (q (w 0xbc401180a5036a 0x2eb616e82f305be 0x1d125d7c041107d 0x2ec641581f303c2) (w 0x79c0ee81ed0e45 0x15fc59247239762 0x7bc58b4b258a52 0x7342db809c962f)) (q (w 0xf8c32f86f29763 0x2ede05280e88de7 0xe061c083850ac5 0xf02024c049025d) (w 0x16045d843a5874a 0x2ef62948b969763 0xcec56e872305b9 0x197c0084bc19056)))) (q (q (q (w 0xec20c495592aa 0x10663308a6c8077 0x29b61bf83850a95 0x2e6e41380cd1735) (w 0x100c20384051425 0x2c72509c8c90846 0x16fc3334b1d8ba2 0x14a460844c5898a)) (q (w 0x195c20745bf95fe 0x2f8e199899c881f 0x17a54bc1a9152d 0x163c040405f8662) (w 0x255619589548103 0xe82506c02f1419 0x188c15b43a18682 0x258e1fc8962856f))) (q (q (w 0x2b2a519c6251465 0xcf45774acb8afe 0x168e2be85a295df 0x288a4c3c007130d) (w 0xe145724a238d52 0x297e0178a5e95cb 0xea04ec57d0139 0x2fc222403b8052)) (q (w 0x16e03b805a888b 0x28ca2eec6090bb9 0x11d452d4a3388ea 0x18ae3158aca94b7) (w 0xea565c2af1761 0xf5c02d403b8802 0x177621185dc80b7 0x1462363c4250d8d))))) (q (q (q (q (w 0x2dba28cc0090026 0x2dfa5d8c843133a 0x3fc4044be5895a 0xb42b34beb91e6) (w 0x163c472402f805e 0x2ef62bf8bbc8acf 0x1fb25f9c58f1009 0x3843c24bf59386)) (q (w 0x1e8458d4bf7819e 0x9e013838697f3 0x29c24a4c0db1291 0xc9c5264a718b82) (w 0x2e365e78b8c864f 0x52560cac110bd 0x29c2068c0e501a2 0x109455a4c0583ae))) (q (q (w 0x182c1854c0b896a 0x182e325813309f6 0x2aac2d484ad0101 0x16fe2be85be8103) (w 0x2702606c63f0da9 0x2c7c1794c0f8b1e 0x2c7e590807f053a 0x144010801f1751)) (q (w 0xe741e283bf012e 0x11441cc89da8043 0x163c0104051979e 0x2b741164021891e) (w 0x276e0038016812f 0x2c824a3c479128d 0xc3c24ba9836a 0x1c3b94bcf8016)))) (q (q (q (w 0x305632a80109823 0x92e168824b13f5 0xb465a1863f11b1 0x1b1e32184b50d8d) (w 0x22225a1c4c1107d 0x1f4c4b24bad975a 0x2f744644c17915a 0x232460b4c198806)) (q (w 0x30662028c18982f 0x14661f280110a31 0x88a4d2c9a50c65 0x16044964b1f963e) (w 0x306e23d8516925b 0x21ee16382c910f5 0x119a25dc4bb16e5 0x1b0c23844678176))) (q (q (w 0x10442fd447188d6 0x1c6c1d5846096e7 0xeae572872501e2 0x1186333860d0b09) (w 0x1d2a60ec0df1709 0x1b4a60fc0df019a 0x191417c46d383b2 0x30864e1884485f3)) (q (w 0x19d2614c5b311c9 0xe861a083a11346 0xe2a4d1c1b50459 0x4aa615c1f703ca) (w 0x19540a6410d821a 0xa0c5ea414d8cae 0x2bfa343c6810d0e 0x248c3d08be10966)))))) (q (q (q (q (q (w 0x91c15382648967 0x1b7437682ad1236 0x1704322866f0f3e 0xa9e0c984c3048f) (w 0x19da5eac47f17b1 0xf8c2ea4c2f8cae 0x18542c24c3187ae 0x2062619c2db0ebe)) (q (w 0x206633d86770caa 0xd1c18482890d05 0x2c7e58f8b20868f 0xcac286825309b9) (w 0x16763fe859c89bb 0x1a12267c4cf1299 0x5ce1a4830b02e6 0x1ff422b8abd115d))) (q (q (w 0x1c031805d00c2 0x1a1600387ee88af 0x22be48a892b1591 0x16be32085af0ccd) (w 0x2592056c0ad1251 0x2b9a4a6c2b30556 0x5fc5514abd8ec2 0x2b263a989469547)) (q (w 0x14a42bf857715d5 0x1af42234577817e 0x131c333879d0176 0x2d8e3258b62888f) (w 0x80e2f182030ad1 0x189439b87a104f9 0x9a41f6855284fb 0xe2c22843ed8b86)))) (q (q (q (w 0x4c0048011070e 0xe644e643e587ca 0x2945b6439f873e 0x19444f7411b8236) (w 0x1e9449585388ad3 0x17044e245c393e6 0x17de2fb89f28bc7 0x27ec09981350d65)) (q (w 0x1ff2312c64b0616 0x1ace1be83750352 0x30022f1c5e315cd 0x24ac50c49cd8986) (w 0x3c420549ef8eba 0x1e4a22ec45f08ba 0x286631f8aab17f2 0x2bda5b6c0411085))) (q (q (w 0x197c4d74bf981aa 0x13740b34c358cc2 0x1a7c34a4c378656 0xc2c49d86689873) (w 0x7cc0f087729277 0xb9406c87729877 0x1dcc4ce8a08987f 0xb7c4c28023023e)) (q (w 0x7743b9411f85ba 0x4e4250489d913a 0x2ca450889650c26 0x17942ef8b8f0af2) (w 0x23fc48384170826 0x163c5bc86030bfa 0x1d0c4e0848f0af6 0x1e643cd87a10ebe))))) (q (q (q (q (w 0xabc4e685bb0f26 0x191446a88b90fbe 0x2284412885d0986 0x210c18e8331065e) (w 0x311e19989c3120a 0x126c2428b27100d 0x27343cc8731189f 0xd243054c518a16)) (q (w 0x1c1c3d0864f143a 0x28f42f287930bbe 0x1e0c15785bb1716 0x18dc5bc857b120e) (w 0x22e43ef884318a2 0x313c4ca4c518c8a 0x31444e687990e62 0x2284412890510ba))) (q (q (w 0xc741988333065e 0x311e2858c4711ce 0x191426385bb14cd 0xcbc450890510ba) (w 0x2ec211831d0666 0x1264241880711e2 0x313e62388f908e6 0x18d462783311049)) (q (w 0x313e62388f90d52 0x313c52cca5911cd 0x2282623cc4711f2 0x1a9448c8905054e) (w 0x8b422d896d170e 0x2f0c0da884311fe 0x201c42e81b1133a 0x3744128c3b0ee6)))) (q (q (q (w 0x22e43ef8a4d129e 0x8c05781c111aa 0x8b662382dd05be 0x217447f85f70b15) (w 0x8dc4858a3b0c6e 0xbcc17a8a090686 0xb7c01180e9014a 0x24141168c4705ba)) (q (w 0x23c22c5c14f0d4a 0x282407f85f78bb2 0xb742c58985113a 0x241411688e7188e) (w 0x16cc5bd458b8d4a 0x201c47f878108f6 0x2dbc5e982271786 0x18fc2c588251762))) (q (q (w 0x311c16f86a5120a 0x13622c5c22d11ce 0xb744128b6f15ba 0x311c31a811f05be) (w 0xbd411b8a0889b3 0x13640a780e9014a 0x8c3198635023e 0x8b462382dd05be)) (q (w 0x1aa42c588f8823f 0x47e08f869f120e 0x2b22116c1cd054d 0xa9e25f82378e62) (w 0x63c42988f9164e 0xa9a26cc8f10fc2 0x23c447c8b270326 0x1a9c26b8a0a854f))))))) (q (q (q (q (q (q (w 0x1dc0ce8b3c89af 0x198406a814b00fe 0x6dc18981dd1876 0xb7416f80230ee6) (w 0x1dc0bd8b3c8b17 0x23e20a5c14b00fe 0x22765c0817b8d52 0x180c47c821b0ef5)) (q (w 0xe3c1ff84110836 0xa943c085d3113a 0x57c473837706e6 0x52c526815702ba) (w 0x1704189858b100e 0x23fc42e81dd036e 0x18f45a38c3b0ee6 0xb7416f8023015e))) (q (q (w 0x195c4828661186a 0x9ac147825c8297 0x1fc35481ae82bb 0x97612e821b80f2) (w 0x13644298ac708e1 0x18743f0825d04a6 0x1974483865f0cc2 0xdcc1ba880711ce)) (q (w 0x2945b7831302ba 0x3244a78add014e 0xb7432f814b001e 0x13c4238414b85be) (w 0x12fc4ad870b11e2 0x23e4388815d88f6 0x63c31e861d0d52 0x253c5b7880711ce)))) (q (q (q (w 0x46c057800f0192 0x91a007c2df023e 0x209447c88e7097e 0x201c5e9849701ba) (w 0x2a0c352890505fe 0x21740d881dd1086 0x2d1c61d877311fe 0x22e43ef8375001e)) (q (w 0x2bc0e0888d11aa 0x52c45082dd0046 0xb7c08f811b031e 0x201c0918634801f) (w 0x8ec319411b85fe 0x3c1b8811b1086 0x47c44682df05ba 0x46e17f8842801f))) (q (q (w 0x2dbc06a81dd100e 0xb7408f888d104a 0x64c0ae412385be 0x3a423380a5170e) (w 0x1cc40a780af100e 0x57647387830f32 0xd1411dc69f120d 0x2ccc12381510616)) (q (w 0x1dcc47f885d0362 0x5744c28b471876 0x1e0c26387930e0e 0x70446a88b90fbe) (w 0x22341678023015e 0x187438888e7023e 0x228416f82dd0c7a 0x8b40bd41518246))))) (q (q (q (q (w 0x5ee352890502bb 0x201c47f885d0362 0x3745a38c3b0ee6 0x22e43ef8151129e) (w 0xb7c01180af11aa 0x48e09188a105ba 0x1a2c48389df0e21 0x2942db818d09e2)) (q (w 0x23fc3b9885d014e 0x28ec4ce81e7125e 0xdcc15281231086 0x52c450800f06ee) (w 0x1f8416e82df0046 0x30fa007c11f111a 0x1dca091cb471786 0x99a0a5cc79133a))) (q (q (w 0x1b1c02c813b04a2 0x1b1437386af0e26 0x179420b8b551422 0x1cac35586030722) (w 0x1e042d881bb16a6 0x1d7c3a1814b1086 0x1e6c3ce87a10dda 0x199c3c9879f0f32)) (q (w 0x30ec25e863f10ba 0x23e42d989070382 0x1aa434f82dd15ba 0x235445c87df104a) (w 0x1a94482811f111a 0x239c1bb8373054a 0x4dc36340598a82 0x2d5450886af0e26)))) (q (q (q (w 0x180c2f284170826 0x6ec5a986ab1662 0x235445c87df0b06 0x1d7c3c987a10f3a) (w 0x199c3cd87430f32 0x4de2d984c70c7e 0x4dc42185d90f15 0x1aa434f88f9120e)) (q (w 0x164152811f111a 0xddc1b986a5120a 0x17642e3405991ce 0x1aa434f88f9120e) (w 0x2d1a09dc6a5120a 0x23fc41282dd15ba 0x16409d88fe8297 0xb9202cc37711ce))) (q (q (w 0x1dcc0f6813b81ca 0xb7a0a8c94f133a 0x6364a7877301ca 0x201c18a817b1141) (w 0x2bc06e81b7104a 0xb7452688ff10ba 0x6c45e18adf05be 0x1640a88843031a)) (q (w 0x235445c87df06ee 0x1f7c0ae4059801e 0x1c440d888d51172 0x6bc03f82c482bb) (w 0x241a0bdc09909ae 0x12ac278850313be 0x169c26a89af085e 0x67c2e982950292)))))) (q (q (q (q (q (w 0x91c47c84ad10a6 0x5ec48285c1045a 0x5741ba809900ca 0x6dc0dc83151142) (w 0xb7447f885d0382 0x201c0d88bc315be 0x38c06e8773104a 0x1f843ef80af01ca)) (q (w 0x47c44688d51172 0x253c02c818f001e 0x3e16f81511086 0x4dc032cb79120d) (w 0x47c44686a5120a 0x23e424d8635055e 0x210c0d188250356 0x52602c800f11ce))) (q (q (w 0x22340a482ff100d 0x22320a4c843023e 0x546421811f05fe 0x261456f8c3b187d) (w 0x21740a8880702bb 0x26dc3b941498292 0xb9406c80c90242 0x7744c287728243)) (q (w 0x127c15d812103da 0x4860a480590fc2 0x7743b98add0435 0x4840a4805903da) (w 0x86c0a78bb082a3 0x4840a4822700b2 0x5461ba815105ca 0x1a7c4838b9f054d)))) (q (q (q (w 0x5442868853104a 0x239c02c87e106ea 0x4844038149001e 0x241c31882a682a3) (w 0x1c540cf8825119e 0x201c0a88371125e 0x1643f081490242 0x23fa02cc00f11ce)) (q (w 0xa9a090c059161e 0x48434f89070c9a 0x23fc0a5800f11ce 0x25ea007c50b00b2) (w 0x23fc00788f90d52 0x2614091400f80b2 0x23fc00788070243 0x48447f400f80b2))) (q (q (w 0x26741ee877280b3 0x1dc04a87ca8243 0x12641be8293058a 0x1de0d586a914c6) (w 0x2092091ca2d100d 0x2414473813717a6 0x1a9452782af120e 0x1dc47c81230d3e)) (q (w 0x57442e81211086 0x3c08f888d130a 0x241a007c80700b2 0x191431f88a106ae) (w 0x46c3e4800e80b3 0x3e007811f111a 0x23c203bc58f0ab9 0x74134411b944e))))) (q (q (q (q (w 0x1324158841507de 0x438986cd00aa 0x1d1c3a4874d049e 0x14044fd824b068e) (w 0x4e438387a10dda 0x1e7c3ce8133026a 0x27fc4ef893b0f26 0xd142dd8645059e)) (q (w 0x1e045c588428003 0x4e450e864d173e 0x27ec1a3830b049e 0x1e4c38387a10c16) (w 0x28c41a28b87139a 0xcc441288b90fbe 0x191408f888d059e 0xccc482831d1142))) (q (q (w 0x23c4007832f10ba 0x241c34f8a2e8243 0x2de2090c8f10242 0xedc4738123891e) (w 0x1914198882508f2 0x24142dd831d1142 0x3c197885d0666 0xedc47341338242)) (q (w 0x1a845bc8a5508e6 0xcc4412813311f2 0xcbc42e85bb0242 0x241418e88a10c8a) (w 0x2962099c00f0666 0x16ec0908807076e 0x2284322832f10ba 0x20941998905063a)))) (q (q (q (w 0x25ba09bc00f0662 0x23e426184f70326 0x19141988825026e 0x22841a281210c5a) (w 0x241c08f888d063a 0xccc48288070266 0x296447c4133801e 0x201c099847908ee)) (q (w 0x4de51181338242 0x23e44e689dd13e5 0x47c4468345026e 0xcc4412831d1142) (w 0xcbc42e8333120a 0x126c0328121001e 0x192c4b4400f8266 0x94c0ac827a80cb))) (q (q (w 0x70a08fc50d09ba 0x3042090c32106a2 0x44a099c0e1019e 0xc7c4338907001e) (w 0x4de0658807014e 0x223434f865d0695 0xc7c08982fd120e 0x201c00788750fc2)) (q (w 0x1a9452e414981b6 0x52e1308307065a 0xc7c4eb83511429 0x1bfc176415184aa) (w 0x1e4c0ff834301de 0x14e44f488b7025a 0x241c033808f011a 0x186415e81db1522))))))))) (q (q (q (q (q (q (q (q (w 0xb1c17d8843063e 0x24142498151111a 0x1dcc07382550296 0x4cc4128149026e) (w 0x19e0078875017e 0x1ff424f8b9f1281 0xa8a073c49306a6 0x83412c86f30bd6)) (q (w 0x3be1b9849f033a 0x15742ce83f70bad 0x70429b8591024e 0x1bf417782db11fe) (w 0x1a9448289cd0f3e 0x24bc161819d06ee 0x21d441287e101de 0x198a077c85d001e))) (q (q (w 0x27343cf86fd05de 0x39c0778323120a 0xbec42186190926 0x21d43f082e7058e) (w 0x1dcc412885d001e 0x3be107891881cf 0x198432f839f08a1 0xa5c0de831b0c3a)) (q (w 0xd44249891905e6 0x1f84073888d01de 0x1dcc06b8067015e 0x29da033c0db0196) (w 0x2db206dc6570646 0x201c00788750602 0x26ca033c06701cf 0x177c50e40ef8d36)))) (q (q (q (w 0x28345c985151512 0x65439b87a10eae 0x28643c9879d0692 0x130c53e85c30b3e) (w 0x49e27b864b017e 0x2414099c6a51251 0x18644128907024e 0x21d445c87df01ae)) (q (w 0x39c03388a1001e 0x4de4cb8842824f 0x16544218a53037d 0x29f43cf86fd1516) (w 0x20944c686a5120a 0x3c43a80d71252 0x2284478842d015e 0x304c09380e700ce))) (q (q (w 0x303c0df8842824f 0x1e7c37e89c31516 0x2094352890514fa 0x2bc007887501ae) (w 0x39c09380671142 0x49e3218c0a80cf 0x52606380d31821 0x1904635810505d5)) (q (w 0x49c25e86110c1e 0x49e32681be820b 0x2ad4478861718d6 0x22e43ef810512b6) (w 0x12f4007887511aa 0x21d409382da820b 0xbec43a4127801e 0x3fc5894151801e))))) (q (q (q (q (w 0x210c4788151111a 0x5762ec823a82a3 0x24140ae8ab902a1 0x546473800f0d4a) (w 0x256c4468a9f11e1 0x1bf416d8611058e 0x16ec0e586710f3e 0x2bc0a8814910ba)) (q (w 0x1a9448288e7097a 0x526421800f10ea 0x1e7c47886fd024d 0xb2432289c712b6) (w 0x2bc42181491142 0x21d43528905097a 0x2642093c8e7001e 0xebc1e28025180e))) (q (q (w 0x49c2ca804f173e 0x28b403380e70936 0xddc16087fc80cf 0x55c26e414986fa) (w 0x19e03380e682a3 0x17f20abc4871529 0x1dca0aeca290d0e 0x127c46b81250086)) (q (w 0x3fc54b89b91356 0x60c49741258fc2 0x4ba0bdc16506e6 0x60e0d1804f090e) (w 0x19c23d84790aad 0x63e10c82f0831b 0x4bc086849f06d6 0xe2c31a86370776)))) (q (q (q (w 0x25246118453126e 0x11cc03387e108b2 0x4aa0cac18d100e 0x223407f84330772) (w 0x18dc34f884305f6 0x3c43a811b173e 0x11cc033850b11e2 0x239c23a818d100e)) (q (w 0x12f44e3411b832a 0x241c24485f6831b 0xdcc0bd88cf0252 0x5ee0d180670fc2) (w 0x23c41a984891531 0xc2c48383b31142 0x1c2434f87a10eae 0x12343c9879f0f3a))) (q (q (w 0x61402c892f0cd6 0x594098817b0686 0xb1c25e811b0fc2 0x21d403382fb1086) (w 0x29ba02cc1a3001e 0x23c4211843f071e 0x1e643988183075e 0x16419088a1031a)) (q (w 0xbec42184bd0236 0x166007887500ce 0x23fc21183db11e1 0x210c2dd82ef05d6) (w 0x30c635894505f6 0x46c1638059104a 0x5ee25e800f10ea 0x5ec42e82bd17fd)))))) (q (q (q (q (q (w 0x20940618c6b0382 0xb1c17d884300b2 0x12f408d800f10ea 0x17641e9890680b3) (w 0x2234033812511e2 0x68c50a412580b2 0x22cc18f829701ee 0x5ee48c89d706a2)) (q (w 0x3ec3b9818f0105 0x4a444b804501ee 0x1f840d181a1025e 0xbac1c681be831f) (w 0xb342138c6b0382 0x209406181050142 0x494421849b031e 0x1f8425e8059111a))) (q (q (w 0x3c43a811b00ce 0x1645e2890480b3 0x308c1dd810c80b3 0x124c4c68459126e) (w 0x286033805911ce 0x1e8422f8a3913e5 0x2092082c4f70e6e 0x4143c98539031e)) (q (w 0x1a9448389050142 0x21d405f89290c32 0x10842ab811b001e 0x239c033849308a6) (w 0x1a640ea405980b2 0x16602c80e680cf 0x250a050c48f0c75 0x1d8c2304105866e)))) (q (q (q (w 0xd4418a410d8f3a 0x63c06b81268237 0xf9c2764125844e 0x2cc22a8395085e) (w 0x10e416d80af0182 0x1854092882509d6 0x1bf43af858516a6 0x199c1c7879f0f32)) (q (w 0x6fc31f869d0b66 0x1a7c2c7890711fe 0x12b43ef86350c6e 0x142c4ea890500b2) (w 0x166585800f10ea 0x126c02c89951085 0x55c4d5849e80b3 0x4da059c04f01fe))) (q (q (w 0x21d402c888d05f6 0x1ff2007c0e7001e 0xc8c35983770586 0x23e451180e680b3) (w 0xd43e2400f801e 0xcc23e8956806b 0x1a6c50540e7806e 0x126c17f8bce824b)) (q (w 0xc4006839b078a 0x2642093c035006e 0x1f043d889770936 0xcc09382fb05fe) (w 0xdc01a80310006 0x2a4c20787e4824f 0x63e17f8034826f 0x1e9c03285ef026d))))) (q (q (q (q (w 0x2f843ea876b09ee 0x163c24d87dd08de 0x1ec424b80150a0e 0x2c2f08205031e) (w 0xc400680030066 0x1f403d8075006e 0x1ee01a87e90c4e 0x49c03d85890fc1)) (q (w 0x126c5bc407b87ae 0x1ec0c787b100fb 0x1ec4f187b880f7 0x1ed424d8040824f) (w 0x1d401b80310b2a 0xc093807b0f72 0x2cfc244806680f7 0x126c1e040678ca2))) (q (q (w 0xfd41fb80370062 0x1ee2093c7b100f6 0x49c1e1859505fe 0xfdc01a80370062) (w 0x3a03dc07b07ea 0x15841d7412792be 0x656299800e826f 0x16820d0c5610a7d)) (q (w 0x15bc00741ab8ac2 0x6fe2b6800e837b 0x3a0eac571001d 0x15cc00741db8aea) (w 0x83e2b08224841b 0x88a10cc5610bd9 0x15843c4421b8ac2 0x8962c3800e8447)))) (q (q (q (w 0x3a116c589001d 0x85c007423b8b1a 0x91e29d800e842f 0x3a125c5e9001d) (w 0x874007424f875a 0x9564e5800e843b 0x3a12ccae3001d 0x87c007425d960a)) (q (w 0x99e576800e843f 0x3a134c73b001d 0x2c0c007428f9796 0xa5e1f5800e852b) (w 0xf2151c5610d85 0x2a94007403d8ac2 0xb061da800e854f 0x1e02083c107001d))) (q (q (w 0x2fb400742c38ac2 0xb3656d800e858b 0x3a175caa9001d 0x4fc00742bf857e) (w 0x2ae055800e827f 0x3a176c54d001d 0x11a400742ef9406 0xc2e4d0800e860f)) (q (w 0x25f218aca0f001d 0x291c007431b8ac2 0xd1e525800e865b 0x2c7a1a5c5611645) (w 0x27f4007436b8ac2 0xdc62b08a08801f 0x1e120bdc56102f5 0xc424b838d85fe))))))) (q (q (q (q (q (q (w 0x3400580030066 0x340058745006a 0x1d121cac9e30006 0xc7400b418f831e) (w 0x1ed42c783a4873f 0x102401b80310006 0xe9603d839500ea 0xd41d2849b0719)) (q (w 0x1d1400680030016 0xe96001800d0016 0xc005874b0c32 0x63c3c243ad801a) (w 0xc006800b075a 0x11e44328758831f 0xeb63c2802101e6 0x2c3a282fb0069))) (q (q (w 0xeb21d7c003001a 0xcc1d7877f12ee 0xe5400a80370062 0x63c1d280e70eea) (w 0x2c3a28035040a 0x1ed2005c003001a 0xe94247800b045a 0x1d401b80310006)) (q (w 0x2e0208003872a 0xdc018849b078d 0x1ec1ca80750812 0xe00185950016) (w 0x2e308861714cd 0xb6c37d890f0e19 0x2e26380c30016 0x17f2006c18908d9)))) (q (q (q (w 0xca46174031855e 0xd631782968067 0xde27d816f0a2d 0x94c188805b0105) (w 0x22ec30f827f061a 0xfe4030814102b6 0x16e001832b07e6 0x1d60ca82250ab9)) (q (w 0x1ff203dc0030105 0xc20f40838006 0x56e001893081cf 0x224a0b7c0031105) (w 0xc44b41898006 0xc3600188b2831f 0x213a188c00307a9 0xc1c543298006))) (q (q (w 0xe2e00183e08657 0xe1a1cac00307bd 0xc45d43878006 0xeb600188c2874b) (w 0x231a10fc003043d 0xc0bb43af8006 0xece00188ca82ef 0x234a1dac0030a19)) (q (w 0xc46f43b98006 0xf0e0018ac48783 0x24ba1eac0030939 0xc08343dd8006) (w 0xbb600182ec820f 0x279a1efc003093d 0xc5c643e18006 0xfae00186b287cf))))) (q (q (q (q (w 0x115a013c003004d 0xc26e43ef8006 0xfde0018c2a87e7 0x2b21ffc003186d) (w 0xc08f40ad8006 0x105600189a6823f 0x5420a4c0030291 0xc0bd41518006)) (q (w 0x2ce00180b282f7 0x59a001c00300b1 0x6741d24059876a 0x1ea20dc14907d6) (w 0xddc148817d0132 0xc62ed80308133 0x21c455682d90aa1 0x131c057882115ee))) (q (q (w 0x5f62d9843f0886 0xa4624282410529 0xb664018301175d 0x305220fc44b0ed1) (w 0x288433b80150ba2 0x10be19b8819117e 0x10ce18089291005 0x200c5e68301107d)) (q (w 0x126c1a34443945a 0x23ec35284428897 0xda417b83dc8887 0xda619183ea85ef) (w 0x18821f5c083062d 0xe9c2b14451848e 0x5456a813a88a7 0xdc418a4457929e)))) (q (q (q (w 0x18845af843708ca 0x2b74260863505be 0x166c271814f05ba 0x21c419986530cea) (w 0x134c4f086a50886 0x18ca18ac8fb09ca 0x11863528437845a 0x19c47e446991f6)) (q (w 0x249c17f85e11006 0x23dc18a888908d2 0x19d42d485c50b32 0x139426989e10ca6) (w 0x21641998b430d4a 0x21c447d814f15de 0x53402c40678886 0x22245d685f106b2))) (q (q (w 0x2d7c1fe81b505fe 0x2fe44ac89e11006 0xcfc33d86550ca6 0x2d0c56e82dd00ce) (w 0x23ec19986a5029e 0x23ea02cc44310e2 0x165448f4067978a 0x19c247802301d2)) (q (w 0xb7431a842f0aaa 0x19ec32989bd12b2 0x23ec19986a50cee 0x19e02c844310e2) (w 0xbfc444836b05bd 0x8b4496885913a6 0x2dfc39989170472 0x2ec256833311ee)))))) (q (q (q (q (q (w 0x28bc476882111c6 0x123c4f8883f0d4a 0x21c403380591006 0x26f202cc8fb0886) (w 0x23ec02c80678b1e 0x28b447d86a50c6a 0x8202cc8fb0d4a 0x2654010414d826e)) (q (w 0x43c134864d026e 0x8b431b4239891e 0x222219fc48f062b 0x267422b43fd85fe) (w 0x82c0bc8830885f 0x2f8457f8b631672 0x1e4c0e389230f42 0x5c42c82b10552))) (q (q (w 0xcbc08089ff022a 0x233441f842f063a 0x16cc311863f0fae 0x342217c5e100b2) (w 0x216419782df15be 0x2de447e842f1596 0x123c19f823911ee 0x8e6612883e81a3)) (q (w 0x10be26384ef08cd 0x110e02c868d05b9 0xcbc1db85c110b1 0x119c39989170886) (w 0x20842398b9f11da 0x18fc06888e30b2e 0x8e44ca88fd00b2 0x16ec2174239907e)))) (q (q (q (w 0x22c446688890002 0x23f4311863f0fae 0x1ab400b859116fa 0x1642cb882103de) (w 0x238c51d832f10b2 0x7c5db43b781a2 0xdb41b3824505e6 0x28ec1db8a2b13da)) (q (w 0x8e447b859103de 0x34441f8597021e 0x1d41c784468473 0x165c41081ef060e) (w 0x257431f82c508e6 0x238c41f8239051e 0x23b2122c05901a2 0x16cc183c295085e))) (q (q (w 0x257431f824511ee 0x165c4108239051e 0x3444718059107e 0x238c18380588473) (w 0x2c4572424581a2 0x12d44c5817d017a 0x1d8c33384c50d7a 0x23345ba872b0f32)) (q (w 0x16cc11c85830fae 0x344471842300b2 0x2f629583aa8163 0x6d442c80310419) (w 0x2bdc5af824715be 0x8b411c85830efa 0x914410833105ba 0x2f2018c0590b66))))) (q (q (q (q (w 0x2d4c2c2845d09fa 0x22c446680310ebe 0x2a9c11c85830fae 0xe441c984230d3e) (w 0x23b40878c270162 0x70421b895d052a 0x914410833105ba 0x34447180590b66)) (q (w 0xec04481188063 0x17f43018b3b1452 0x1b643eb894d027a 0xee46688b107a2) (w 0xec27f8171150d 0x185448980f10146 0x161459a84b5087a 0x1d0c3d3810d16a6))) (q (q (w 0x24fc39f86bf0eba 0xc43a087390e7a 0x108c05883930722 0xa544768aa7184e) (w 0x70421b895d0d3e 0x914410833105ba 0x43c3eb88b1119a 0x238c2d982390b06)) (q (w 0xdda018c05901a2 0xd5c43383750782 0x257400b82a7063a 0x18f431f864511fa) (w 0xa6a018c0590062 0xdd434981b704d6 0xb741ab887f0077 0x18f43228017063a)))) (q (q (q (w 0x21fc32e803a8147 0x2eb201dc2dd06ae 0xd741fe40b185fe 0x2c647e82390162) (w 0x208442c84c70bc5 0x2c405ec331065e 0x16447e895d0146 0xc411c80d111c6)) (q (w 0x2f605e80588163 0x8e40188acb0161 0x2b7454d82dc81e3 0x2714625411995be) (w 0x208426381c10b66 0x2f407888590232 0x8e401880b10c7e 0xb7406888e300b2))) (q (q (w 0x164058863f017a 0x34447182390062 0x8c05280148063 0x89c16f82dd06e2) (w 0xc447b8bc30472 0x193447640b187fa 0x1e64398846701e3 0xc447b85bb0cde)) (q (w 0x5c322832f10b2 0xcc441084c7063a 0x2c406888e300b2 0x2b745a240b18472) (w 0x23dc5e1882105ba 0x10bc07841198062 0x257431f8b4d0b76 0xc447b80b1024e)))))))) (q (q (q (q (q (q (q (w 0x344471811900b2 0x2b0c00a40f185ba 0x40fb81e51112 0x1824211807511da) (w 0x21645b88a65071e 0xcbc1b380171042 0x2574078831d0662 0x2c4134812708e6)) (q (w 0x344471803111ee 0x1643eb88b1119a 0x424d88028003 0x262440140319302) (w 0xabc2f08a068163 0x34631f85810b76 0x200c078c95d1459 0x23dc0e086d70002))) (q (q (w 0x200c007803100b2 0x2afc00a40318002 0x4401803116ce 0x2f431f88fc802b) (w 0x16447b849b16f2 0x23b205ec0011006 0x260423984891542 0x19ac08cc7990e62)) (q (w 0x35441084c7015e 0x200c05e81e505c2 0x4f600a80590002 0xc9442c81191801) (w 0x131c09e8645002e 0xb8405780d51042 0x200c02c80bd03ca 0x24a205ec0150002)))) (q (q (q (w 0x79447b86d712ba 0x238c06e82e10382 0x44018059017a 0x265c4014015802a) (w 0x3c00a883f0002 0xb72000c0011006 0xb6a000c0010062 0x5041ff40158d72)) (q (w 0xc619483a504da 0x75c02c86d70629 0x216416c849b01e2 0x3c61578be6817b) (w 0x2f408cc98911ed 0x13c17640bd85b2 0x6a410f413d8476 0x1260d4804882e3))) (q (q (w 0x2f40bec00110e1 0xaf41978374817b 0x8e60e08bfe841b 0x5f60be899705b1) (w 0xbca122c1eb17fd 0x2f41d280fb06b6 0xbec44483011006 0x5f441f800110e2)) (q (w 0x1a7c1ae837a817b 0x21c418080b0848f 0x2c60be883f0002 0x20fc0e886d70459) (w 0x164000887102fa 0xc04401898d0232 0x4438817d107e 0x222412388fd0233))))) (q (q (q (q (w 0x20fc000887105f6 0x5205ec0bd02fa 0x16cc2c1801594e6 0x30c05888f703a2) (w 0x2f40d18821098e 0x5f441f83011006 0x16602c800110e2 0x238c219811912b9)) (q (w 0x20fc000887100b2 0xd4c1ba400182fa 0x5240cd83b5074a 0x9ac1944059863e) (w 0x2c408f83728163 0xed41d28ad28163 0x9da05ec31f0336 0x260208cc31f0652))) (q (q (w 0x74436b411f8926 0x91e11289c082fb 0x158a135c31f0835 0x85213bc403080e) (w 0x16544bf42158a52 0x8562d982148537 0x163c46885b30aed 0x1522153c4070806)) (q (w 0x232400084bd0846 0x124c2448499118a 0x1014201840108e6 0x10441b42d98c6e) (w 0x2624176c7fb0602 0xca63518000860f 0x1de43e382b51695 0x1b7c3b489230eba)))) (q (q (q (w 0xc14382857d14a2 0x1c40348403044e 0xbb4087830711a2 0xa9c46c430585ce) (w 0x11cc60c88c4854f 0x1a944ea8a271252 0x1cfc3d385ef11b2 0x15fc13b876f0ed6)) (q (w 0x101c05f8305106e 0xc1c4688529080a 0xd0c3b3430585da 0x17bc46c8b610d4a) (w 0x1f1c4288405080e 0x1da43b5875d0f4e 0x220417d883714a2 0x234420180bf060a))) (q (q (w 0x2cfc1534305860e 0xf4c41b849b12ea 0xbb418288dd0d3e 0x8ec05f82d8854f) (w 0x1e8416842d9854e 0x2d7434f874f11ba 0x1aa40008665097a 0xbb64e088c485a3)) (q (w 0x2702182c69f11b9 0x11ec16843078476 0x418388c505a3 0x125400043078d52) (w 0x1fec183828e86a7 0xa3e15380bf05b2 0x8ec14789bd11b1 0x18fc5d1428f854e)))))) (q (q (q (q (q (w 0xb6620284070802 0x2374183c69f0895 0x23442d9858305b2 0x20dc15380bf1312) (w 0x118446c428f851e 0x8b2147c2a7051e 0x216cc633054e 0xbb4168c6a905a2)) (q (w 0x1fec16c86a511b2 0xa9c11680bf051e 0x76e12781da851f 0x216cc48b0001) (w 0x69c00042ed8d4e 0xdc62418000834f 0x21bdc6a90001 0x147400043ab8932))) (q (q (w 0xede26d8000876b 0x21e0c51f0001 0x133400043fd8996 0x67e0cf80008837) (w 0x20d6c1ad0001 0x142c27540018a4a 0x10f628585048867 0x139a204c50b0811)) (q (w 0x142c27444438a16 0x117628584ec88af 0xf7a0d7c50b035d 0x189c032446980f2) (w 0x11be3138b6280cb 0x80a238c17f1805 0x1a7c01d42038b02 0x34631180d08077)))) (q (q (q (w 0xd20b9c64b02e5 0x16cc08640358d3e 0x5765ac815c821b 0xbb61a982ed0c69) (w 0x20da23bc3ab0c69 0x120e23085811386 0x237444a864b1425 0x20dc0f78bb315b2)) (q (w 0x1a42be858116ae 0xf341e5807100de 0x11841538869079e 0x120c46284750af6) (w 0x2f72153c8c905da 0x1016202840308ea 0x1cfc2028a451189 0x234429482770ede))) (q (q (w 0x18a417682a700ce 0x19e58488c908c2 0x85213bc3710c69 0x236420384030802) (w 0xb6431a421580ce 0x23743118294854f 0x18a418a42d98246 0xdc416c8c1686e3)) (q (w 0xf2c038806f00d2 0xb6624783cf079a 0x1934468857f0429 0x123c4ca8837052a) (w 0x15ec10a437185b2 0xc5416c848f0c6e 0x270c0a642d9891e 0xdc416c8b5704d2))))) (q (q (q (q (w 0x1c40378069021e 0x123c1e783cd0796 0x8543028b9080d3 0x23444c6857b0b66) (w 0x1a43fd800f015a 0x19c46c84070802 0x852034c28f10d2 0x163c11688d10c52)) (q (w 0x28bc46486330af6 0x18142fa8b5880df 0x8b446882150b66 0xdec25e857b0b1e) (w 0x231403388d900de 0x284c182407180d2 0x181431b8473090a 0x1c40378069118a))) (q (q (w 0xb444c687fa829b 0x23640378071029a 0x19e03488c500ce 0x2ce2034c05d0105) (w 0x4c0fc406f89ee 0x53603f891c80e3 0x1da0fcc61b1449 0x440098009070e)) (q (w 0x194c30d81f90b96 0x15544de40098caa 0x63c17940138012 0x7e60da821a80ef) (w 0x1ad210ac0671235 0x19c392421b80ce 0xb4603386c8851f 0xf4216cc0670d6d)))) (q (q (q (w 0x19c389430580ce 0xb4e03382d286e3 0x1b3a1e5c06712c9 0x19c03943cd80ce) (w 0xf3e0338bd680e7 0x17721e8c0670ddd 0x19c0cc440180ce 0x100e03389128333)) (q (w 0x1a1a202c0670c49 0x19c4a6440780ce 0x194c51f807080cf 0x9a038c0090caa) (w 0x163c51f85590022 0x2432a86530c36 0x1c40f180138026 0x79400940278012))) (q (q (w 0x26f2004c009004e 0x86a004c0090b22 0x172458e40138d62 0x1c63288124804f) (w 0x287a092c717051d 0x4b40f2c04b031e 0x120e14c807a851f 0x121e3ff80411295)) (q (w 0xe92245c9850f19 0xc940a4837508e2 0xbfc41d447186a2 0x11c44428755091b) (w 0x122a238c26b0ffe 0x1256197848b95d2 0x125e5be81150459 0x125c47586d7086d))))))) (q (q (q (q (w 0x226432282dd0382 0x125e19788e508e2 0x125a24cc1f305b9 0x274c2454497961e) (w 0x1262245c8e9067a 0x6ac0df4499867a 0x6ae4758691176a 0xbd431081f90379)) (q (w 0x5fc0d78079155e 0x6ac33e837d06ea 0x2f7c16f8275014a 0x274c24c878d139e) (w 0x128c1d085cd08e2 0x195433b84a507fa 0x17442e487bd067a 0x125c474848b0c66))) (q (q (w 0x23c0bf84828357 0xdd20bfc27f04f2 0x6fe1ae8363074a 0x188413d85a504bd) (w 0xd640fc81bd011e 0xbcc17a886b0312 0x7cc3c680a9014a 0x221431983b314ae)) (q (w 0x6ac238822705fe 0x2b7c24a87ff05be 0x5fc1be408f865e 0x20ec0f3820d057a) (w 0x23e0d5832f011e 0x6b41d2816f06e9 0xd4c31a416f833e 0x6260fa825c82ff)))) (q (q (w 0x6ae2ea83e308ad 0xdd41bb819f07b9 0x4d409c8402833f 0x8b45de883a826b) (w 0x239404788550b2a 0x20ea0d6cb7d0146 0x18cc2ca822d1596 0x215447281ad11d6)) (q (w 0x19fc25041ad811e 0x1cc20281350972 0x2cec00c81731452 0x2e7430a8613010e) (w 0x16c45a983ed0aa6 0x2e2c5cb8b330af2 0x16dc0e682af0b06 0x663d087070c7e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9445732883617782431840),(1,9445872479260695068825),(3,102815948365981),(4,16980599013),(5,37782916756040582982565917),(6,65289927305006456155340946),(7,1253478),(8,128657491853459),(9,163421989087109479419942584324),(10,309517654655852345187541221396),(11,1523770),(12,562205626884240126045977087195528382717958),(16,1031441425945133208),(19,9335119974267702583350),(21,12618536781614682906631),(23,13208400238713586335751),(24,990894734238392477),(25,1153060607593242805),(26,9482680420458892410982),(27,7748752016770491319457928920629279),(29,140200350539957),(30,1153061707172241511),(32,1384600),(36,972870438513442961),(40,8634067138275356352722),(44,140750039130269),(45,66800715541046731430125701),(47,100067706118198),(50,1720444882952609847),(51,262470491963644311155090112518),(52,860290344776081549),(55,14093884496543895789655),(56,140204712886453),(58,125907236061286),(59,12282151056),(61,11678236816),(62,2089113),(64,14020556937440439279725),(65,12819325072),(71,1153038064987512916),(72,2576128492272046993798200681635846),(73,972895729294188692),(75,64684468149412624390660248),(76,9445588753034463469719),(78,4685959440113609343012),(80,17181614249),(81,1153061704487116923),(85,130857052069990),(86,125908377051289),(88,71333633966790676831314077),(89,118209782292633),(91,12544200349672429494291),(94,6899861496473666691212),(95,974901),(98,66498742336053757865033852),(104,4686036001304657371177),(109,16980345019),(115,122607426191521),(117,138549807513686),(119,1148557009979556023),(120,38388006945228844958064681),(128,572025879065829424),(129,8560081978854747472005),(130,1153060609606901933),(131,118209782292582),(132,12544200349672429264915),(133,309521885453440587977176940564),(134,15790975932580309049380),(136,7140255034235639892578951104208921),(137,98964570120217),(138,563017030543646756),(139,102762089264516544363667481),(140,6899861499772402901132),(141,1126003273486491818),(143,15369674905),(144,842273747444670617),(145,2089173),(146,1463728159052103746),(147,17181745254),(153,16980287641),(155,14362927207),(157,959370086870974597),(158,100616656592998),(159,104465886896230),(163,986391685037916307),(164,1153024871250632864),(165,139102986395821),(166,97318323159199),(168,842268248879898773),(170,85838345315523856779345932),(171,968374535937269896),(173,131403519107230),(174,34897455101274887506303342037412338192672935247878),(181,12986944727638819987479),(183,9445881487009974067296),(184,100616119722086),(185,115464000900497403604779039),(187,1153061704487510176),(189,6899906537418212450407),(190,4686036001307274682409),(191,2097248),(193,968366839154548884),(196,1062975418288939110),(198,1711436584387780667),(199,12819292304),(200,85837127659277656353087508),(202,15369789542),(203,15495837047794686419029),(204,13903864545800483934175238),(207,1153025970829336672),(208,1053967672365301863),(211,10805813344),(213,586852495547404040027497529441),(214,9445759903014711173204),(215,5940563246247708852321),(217,9298208420038216753177),(221,13134644785965663854597),(223,9445881487010645254305),(225,855787295105851545),(231,102816485187737),(233,107598235323386772274356229),(234,1071984269831225446),(237,1044959372793659494),(242,118209782161545),(248,4686035998007800537113),(252,783718705347731559),(254,1616852746614145072),(257,13208400238161615511593),(260,13208337187768711438383),(261,10846928735012546469922),(263,819750800901554279),(264,4058747622506614882349),(266,3166831053069703132748883200831401373210902534),(267,100616656707686),(268,131407344418919),(269,1783450743219552262),(270,100616522457190),(271,100615582777446),(272,972865490979594373),(273,100067035111527),(274,15638241382),(277,1139528366019764376),(278,1908838),(281,127557576917076),(282,116554944135252),(283,103065612032041606598361113),(284,96768365895717),(285,15637749862),(288,1022603762377029074486142230629),(290,1031421083302305945),(291,15369674854),(293,140203772993638),(295,14430036070),(298,972895731106103398),(300,17181630566),(301,1058449279075770522),(302,129757741351014),(303,584378427639960483573290868876),(307,68626101361011614779427016810047397970),(308,15369699430),(309,140750039130265),(311,4605269957576641661647759859619637851299495942),(315,17181630560),(318,124826276812127629086482454),(323,4685950429615417294919),(327,7969961814378463568022),(328,15237978994261219033189),(330,1761382),(331,9371999959315773964390),(333,16979927193),(337,14564253799),(339,17181614176),(342,90673421170501635002310673),(347,13208440770560342286377),(351,117109331009638),(352,1071980970692100198),(353,125355600715879),(354,14496899174),(357,963874229877833756),(358,130857051668582),(360,1765436344710070278),(361,973128469113632278444939690020),(364,1841997538375368710),(369,1135007169977425961),(373,999917878961684582),(374,2072672),(375,15369183334),(379,9482450709936640147609),(380,208915598368813),(385,3800484171886946000916),(386,1837526928123854914),(387,17114013798),(389,963870936511217766),(390,842273747243368601),(391,37783433282890147018514452),(392,112710814679172),(394,1769574),(396,75565907353110006476275858),(397,75564874335441879613898855),(403,117110539198621),(404,16979796064),(405,116009349562500),(406,104465886945382),(415,1744998),(419,17181638758),(421,131407545745511),(425,1777760),(426,1153060609606656188),(436,1153060605378560153),(437,64684283614407446584533095),(440,1769972933713297474),(445,2105440),(448,13208400242012188368963),(451,108312768168068),(452,109412279795844),(453,129203489095812),(454,5977429707298462687273),(458,120407396073604),(459,1459221259950268420),(463,12685058106),(466,11879686302),(468,21878194247),(469,14563876960),(470,1153060605110100128),(471,140199880663200),(473,1153024870982197408),(474,122610379333728),(475,121509793472608),(476,1153022121531941021),(480,121510598811744),(481,9372080998816003801220),(485,262470491963644309505084358662),(486,487303957775044286251988678975066149617670),(487,63473212919794364041416990683211890694),(488,14811038588914364519153670),(489,17114144921),(490,1153061704957296797),(493,125908511170713),(494,11879653534),(495,11678261401),(496,140204712624311),(498,8634067138275356352716),(499,8117540287063797440674),(501,1126003273486254224),(502,881503981245039526144649830436),(503,544757999522279839922570559629),(505,842268248879898778),(507,1031440325292630162),(510,139103053766752),(511,8117409660680814149772),(512,487301631484059934702458344171486427791364),(513,262470491963644302907209203716),(515,519972560543223766163619605086582148825094),(516,114912656490593),(517,30830228135087779023470596),(518,12986944727638819971089),(519,16980476091),(522,1153024870982197405),(524,8080529691580627656851),(525,121510732996704),(526,819738698622246936),(527,1616848897853268013),(535,37783433354947741056475161),(537,1135028616360591457),(538,999917878961709203),(539,2097254),(542,1004422578033639521),(545,9298154428528259072097),(546,20771662138204466030724841440358580244),(547,309521886043736398336889167897),(548,9335007363934308204690),(549,17181122662),(551,14295670941),(552,137453047668838),(553,108206203191135883687157858),(555,8154442781860312612961),(558,9298154428527721807969),(560,2072678),(563,12544348967910376710169),(564,10805780625),(567,1720444884026351671),(571,17181122656),(579,116558433779765),(582,954855485616873497),(584,17181253785),(586,7822234733904032637012),(595,1153061707172241598),(596,465521675725584822268471689356),(599,106390158035981287140532256),(600,1711436585126076507),(601,15237834833443074924645),(603,8032705742153564118512365650313222),(605,102762421346443917250895892),(615,9335106465120168116248),(633,2150175607069896720337866078683142),(644,572025879065370665),(652,137454658732236),(653,8412530538214551486492),(656,7822266263499940503636),(657,140204712763580),(668,1711437685778554909),(670,1067479020399337635),(690,886400735498763035597200678959),(691,128107332534356),(692,140204712886460),(693,314473646200945482228935876656),(700,1603346895064113193),(706,13134568224772870971428),(721,4685936921014551617581),(727,1711436585059000412),(728,13134563722822712401961),(734,11068393247788337758237),(735,38387896264763852810911806),(748,572025878663061589),(755,141299526410390),(761,38388006895682650980933681),(764,1144042962843959422),(767,1715941283929243707),(780,17114505369),(783,507612242114560930430376452229),(789,13208364209366676987945),(806,1876183),(807,124826276785104381853261853),(822,1031443076219551892),(828,9335106465116410019864),(834,6899816456628497383448),(836,103367511432038939215175702),(846,37783433323425291303297065),(854,12550840484),(861,1044961022799282309),(862,3514709),(864,15237560108916392214578),(869,128452869835063674763231274),(872,15385134061506068627506),(873,119989614136321549866778630),(874,208915598884965),(875,572025879065829412),(877,1026920782679572580),(878,3547421),(880,15532708014095745040434),(881,3252519),(882,3547433),(883,3219755),(885,37783433354926297895436300),(886,3547437),(891,119859250946199),(894,3547445),(896,100066832850969),(897,100067639099417),(899,3383611),(903,3350847),(909,3252551),(910,100067638968345),(912,12215287833),(913,815242252061605928),(915,954846687443263509),(916,3481959),(919,12581116359116990382112),(920,3449173),(922,37782916756040584928665625),(923,3383639),(927,3514711),(929,3481969),(930,756693807639068712),(933,1144003375592931454),(938,102816485318825),(939,3514721),(940,1026909785281298532),(942,3416421),(943,3449189),(944,3121509),(946,1720444883556614203),(947,1153060605579862185),(949,3449191),(950,729668911339962396),(954,963859390498111574),(955,954852741670437013),(961,1711436583582261277),(962,729666712316706840),(963,1134996176338190460),(966,954852191243370580),(967,12617996332616766644249),(968,4612172439626294001684),(970,309521886043776935682948923472),(971,108203214755541699262816303),(976,3383679),(977,67103463608376591883018397),(990,1053962173800874068),(995,1603338098971156525),(996,1384473),(998,8412471988114417819676),(1000,1616862092127092795),(1004,13577299091390623768621),(1020,995415926790119594),(1032,103907338846236),(1037,1053962173263609884),(1050,12483289211),(1052,309521886043776930734474993684),(1074,314467903545020866963161006102),(1077,100616119697552),(1085,102266795630643),(1086,15237830327094399754299),(1106,7969817686545936883848),(1107,120409074098333),(1109,1053967671761666148),(1111,15385147558010628513812),(1115,855787294904623264),(1133,1053962173263577112),(1157,103366241132713),(1158,208915598770235),(1159,3449141),(1160,1153060609606910133),(1162,3416405),(1163,3481957),(1164,12550856870),(1167,1026915284316102803),(1168,1053962173263708200),(1169,3383655),(1170,2941285),(1172,17181614233),(1173,3416445),(1177,127554691563665),(1178,1062944630822379665),(1180,1535756613347213332),(1182,137454121869525),(1184,534854781218009700555769921681),(1187,106390158035981836828803097),(1191,117110606307475),(1192,1144006672785006617),(1193,38387896264763852340985897),(1194,8043699253277296402579),(1196,16980025492),(1197,4612235510914080219156),(1198,17248010336),(1200,140204713017525),(1201,76473302842704113206362140),(1203,61146678563865986124268795509522808838),(1205,7969714099905545527432),(1208,139653614125156),(1209,140752858054825),(1212,141299324780596),(1217,9445872513899338105005),(1218,103366240968851),(1219,628940037776913478527738871934),(1220,1876121),(1222,1900697),(1223,51082724260942368998072344),(1224,70126110225840184721735812),(1225,990912329042010260),(1226,1769641),(1227,1384601),(1228,16980025508),(1229,115460237764688776348024891),(1230,103366241099939),(1231,1053962173263740972),(1233,7896030713000146174098),(1234,140754535039016),(1236,815240603533221912),(1238,2190757759251544686370865824809028),(1240,14496530528),(1241,1153061709118554295),(1242,815240603533221972),(1245,1044961022799683748),(1246,2072808),(1247,1657381293090267177),(1248,1900757),(1249,1745065),(1251,208915598639163),(1252,66498742336049359281422377),(1254,1711436584387452957),(1256,140202699317407),(1257,139100369035427),(1258,2072792),(1259,12550856854),(1260,1044931881915932808),(1261,95118695833658),(1262,3137917),(1263,4686036004055584038967),(1266,9445872513898667016349),(1269,13134644787066249322537),(1271,126035128867289459990429732),(1272,2072745),(1274,13577375654783514107984),(1275,8560149534498828394632),(1276,64685353525544478472675368),(1279,208915733127276),(1280,13577290084191100600337),(1282,14093884486098132590654),(1285,1153060609606779061),(1286,459406197741830160),(1288,2576128492272046993798200480104454),(1291,118209782268057),(1293,71334187369106840803901597),(1294,262472608100405034160608231430),(1295,118210252169369),(1296,139104060407981),(1299,17181630617),(1302,2097305),(1303,2097367),(1305,12618144956902162473030),(1306,1144006672784990233),(1307,16980598910),(1309,125906699329705),(1310,4612235518062315241520),(1312,12544457057050414456914),(1313,29319919505400515398967321),(1314,2072789),(1316,95668116070537),(1318,117110606307485),(1319,117110606307481),(1320,1612358492500041798),(1323,12148121764),(1325,12544222867120810532893),(1326,9445872497403911159852),(1327,314468810017993117254992379920),(1328,4612235516962534981680),(1330,37782178872765186853543961),(1332,12544339963460102823956),(1333,102763306790159455309414420),(1334,1603340847951945795),(1335,108864805871769),(1336,38388006927212796845596708),(1338,99516809453716),(1340,943348697831724533325943808089),(1341,8006589573104699326596),(1343,55313042184290300435554389),(1344,140204713033918),(1346,1044931881915957401),(1349,1387141124380196884),(1350,1044931881915957393),(1351,1153060608666984621),(1358,7822230225905956069522),(1361,472949921383442106664977842316),(1365,208915733127260),(1367,1144019321196298385),(1368,1139548708125474840),(1369,9445881521099130101982),(1370,37783433282890696774795284),(1371,8154384221869138354346),(1373,972895731106496607),(1374,14056981990751726837801),(1376,9297974255401676275756),(1381,572013784303247401),(1382,309516143387856827865293422612),(1383,108203546859985970909691942),(1384,138553028739158),(1387,107603769666379853054386229),(1390,103366241001619),(1391,103366241132707),(1392,1153061709118038183),(1395,13134644787066249257001),(1397,13134568225872584024105),(1400,9445872497405522714708),(1401,846786653651262990050518360095),(1402,1900759),(1403,12147990676),(1404,846776247359086725),(1405,8449581680389763965064),(1406,1134990677303025705),(1407,1720444884832018494),(1408,75566018033574448733593749),(1411,1657456061760471088),(1412,2072791),(1414,126035128867282862048190484),(1415,2097381),(1416,14093884482798926389303),(1418,12544222866021097381913),(1419,1031423831544315944),(1420,1135009372893569078),(1421,14093884496544902397999),(1424,963870936712544405),(1426,13134568225872583958569),(1428,14093884494344469569567),(1429,70126110225840184721973384),(1430,14130755464493819117618),(1431,77380587633865579531042981),(1432,13577375654233758277680),(1434,1603340298196131876),(1435,100062403936310),(1436,1720444884832018526),(1437,1720444884563222575),(1439,17114833112),(1440,1860053724232704050),(1444,1720480069539807335),(1447,500913923142756399646360110374221294845958),(1448,4685936921012739637293),(1449,13134568226422339739683),(1453,1531274456747122755),(1458,15369412781),(1460,9371761230047717007486),(1461,1031427680908812421),(1464,37782178872757490272149529),(1465,1657439569220305000),(1467,128105185067060),(1468,2089176),(1469,31240529326605670009394665098037624917),(1470,2089192),(1471,12544200349122673451028),(1473,10200875032),(1474,56826192017950459277180956),(1476,1603406818917769252),(1477,4612235514761900826665),(1479,107599010100150317097525289),(1480,4612235518062315241552),(1481,14093884496544365551703),(1482,94568200896552),(1484,954862637341638700),(1485,9297974253752610160668),(1486,4686036005156035559472),(1487,1761449),(1488,125906632220845),(1490,10200875015),(1491,851282596301586460),(1492,7896030713000146174101),(1493,2097365),(1500,846776247090577541),(1501,2097257),(1503,1153060607526346940),(1504,815243902067245096),(1505,125906699329699),(1506,2072729),(1507,13577299091390623776813),(1508,292187098568775839153142677552),(1510,2097321),(1512,14093884494345342271579),(1514,120960709206212),(1516,990910679707459780),(1517,1603340847884836900),(1518,103367511432038939215175750),(1519,139100369035433),(1520,1612358492500041766),(1521,139100369002659),(1522,12544781313474604245012),(1524,196271215050844),(1525,9297983254902872915992),(1527,106390084249006641569308697),(1528,120960574963860),(1529,128103306002456),(1530,117108189233176),(1531,7859042644861767557144),(1532,12147990681),(1533,118779396986073866154590212),(1534,972894628037730454),(1535,96768365985945),(1536,208915598639149),(1538,38388006927212796845662253),(1540,38387896264764402700894256),(1542,208915733127269),(1543,1876181),(1549,106389051217826615239376921),(1550,465520165011050176149608300572),(1551,9371761230047985442942),(1552,138552760303656),(1553,120960709206164),(1556,1026937271662518356),(1558,4686036001307275001894),(1560,130307430506668),(1561,1042438604351352130534952435732),(1564,140204511576254),(1566,5756068766866727477272),(1568,98967388602420),(1569,1715941283929563174),(1570,141297445732376),(1572,37783433264874648796110873),(1573,1603350193733672996),(1574,12147990675),(1578,141301472264276),(1579,38388006895680451890094105),(1586,1144014372990861337),(1587,4686036005155767099440),(1596,846776247090651269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1654039c3530c71 0x25c17f8884810f 0x7ec0da883b145e 0x8c51680e90ffe) (w 0xccc16e891f12b2 0x2f3404781ad11d2 0x124441d408f961e 0x26145b5878c826b)) (q (w 0xfc41e241ad9786 0x31c3a541bd878e 0x11a443540d381a6 0x21a106c15701fe) (w 0x265c020408786f6 0x9ee4e188ea84eb 0x202a19ec5931375 0xe8651683638602))) (q (q (w 0x18821f8c2ff1121 0x26f44e9822d0342 0x17e425283a110f2 0x19dc082898306aa) (w 0x6864d28909146e 0x45c05782df10f1 0x2c943b186bd16fe 0x11cc47a89030846)) (q (w 0x18d4517858f045a 0x21845d588eb137a 0x19dc2d484ad0342 0x242451b89a50cea) (w 0xccc1808878822f 0x45e4d28909022e 0x95c3a584190bf1 0x286c13f827900c2)))) (q (q (q (w 0x16c3a541a1800e 0x2c202dc0070286 0x16c2fc40b1863e 0x3194405405b828a) (w 0x8c3a580c704f3 0xd4402e8163183e 0x1c18f80b10106 0xd8a058c05b07e6)) (q (w 0x58c60f887901a6 0xc4c15e826d108e 0x2c449a80830342 0x16c1f98007063e) (w 0x307c06982788163 0xfe42fc88a7000e 0x1a40b140d38162 0x129425180d30f46))) (q (q (w 0xfcc05883f90bf2 0x21e202dc31f00b6 0x1d2c0f981e9146a 0x5644058143017a) (w 0x1c4c381a307e6 0x27c03d406980b6 0x7c13f825307ea 0x5043a580230c3e)) (q (w 0x1c03181670286 0xffc02e83ea803f 0x7c2fc8661028a 0x16c018806902a2) (w 0xbec423401f863e 0x197c08d889103d2 0x4640f98879063e 0x25543a5825700c2))))) (q (q (q (q (w 0x1c00f83d907c6 0x74c1c88402800f 0x2d4c333860d0a96 0x7dc53a401f8b5e) (w 0x2f0c56e8c1f0e96 0x16e10b89188063 0x218c031c05f1025 0x27e148879280d3)) (q (w 0x22628b80890a29 0x2e9a058c2bb07bd 0x1a145fb40bd863a 0x117a069c7f50fd6) (w 0xd2a07ac42b01ea 0x10c419541198542 0x50626388ae8237 0x226a0a1c4a30879))) (q (q (w 0x8f20a2c8f50eca 0xf720a8c2f7009e 0xf7c0278bff114a 0x124424d81510426) (w 0x5662ec890082a3 0xe54188845d07c9 0x4dc59541678716 0x16544e189890936)) (q (w 0x54409e804f0166 0x4f625e8acc8167 0x42a0a8c2c90605 0x2b5c43c410b8c7e) (w 0x10e02181028343 0x462e585c50021 0x24e2012c025025d 0x2a32081ca5b0186)))) (q (q (q (w 0x74e1ad818f07ba 0x315a0f4c5ff05f1 0x310c606423d88f2 0x1a5c32d843c84a7) (w 0xdca12bc35d1366 0x9b61a18345073e 0x1e64376875f0031 0x6660687930f3e)) (q (w 0x83414e818b1491 0x10b42358a1f142e 0xd1a13cc0ff0902 0x13dc133427f86a6) (w 0x216a133c42308ea 0x2e4c42b429d9312 0xbde43085e104f2 0x212a181c6a510bd))) (q (q (w 0x19f43d082f705f6 0x27ac08f885a85ef 0x20ac00782f70eb6 0xf3208fc37b0c7e) (w 0x4045c98b290566 0x248c2f086230a52 0x18fc36a87930f42 0x216c1a5c00f05ef)) (q (w 0x21344c6857b015a 0x47c4248a4f063a 0x265c41587bb06f6 0x1864430411f8606) (w 0x1fbc49487ef023e 0xd6e51687ee823f 0x196410c829f05e1 0xa7e1ae8c390d2e)))))) (q (q (q (q (q (w 0x36c20783f90355 0x1a440c581428357 0x134c4cf85991502 0xe7e2b485230cea) (w 0x2f8462582290bf9 0x1d7c3a183150bc2 0x1e643cd849b1246 0x16cc2c186670f26)) (q (w 0x215425e89971056 0x218431f87ef023e 0xa741ad83030d3e 0x47e1ad837b0fde) (w 0x2bda039c37b00e5 0x21244078811183a 0xd6e1bd8634853b 0x27c441543a186a6))) (q (q (w 0x19941818b0e87cb 0x19941818bcc87d7 0xfcc180882a87e7 0x268c14e43f3823e) (w 0x53c08f810f1332 0xfd61f98849189a 0x21944308a37073d 0x216c4de822d040a)) (q (w 0xe8423c833307d6 0x215c1fa884b01e6 0xc0c1f98849145e 0x2e12079c11f0cca) (w 0x53c1998be318f2 0xe7c079882a873f 0x29ea079c3f31092 0xb7c16e89d5123e)))) (q (q (q (w 0xfac07982270666 0xfcc424811f021e 0xfae17f884a873f 0xc0c0878bab0891) (w 0x3cc1f988490cca 0xf941cf8005023e 0x3ce5d58854800b 0xb7414e81b5012d)) (q (w 0x2044407811f021e 0x47c18083eb1092 0x1cd204bcbcd1056 0x1442f85b30846) (w 0xa761d0811f08f2 0xc0e31f85f30ad5 0x215c04b829d01e5 0x2c3c42d4097945e))) (q (q (w 0x12cc42d4097812e 0x215c3c9864d052a 0xe8425e85d90cd6 0x25c34f88610c7e) (w 0x30b2079c00510be 0x216c63386d70452 0x15ec2c7882b0bc2 0x123c4e089c3062a)) (q (w 0x203c261800510be 0x2184002885f0742 0x3cc42a80970d3e 0x142278112800b) (w 0x1a7c43080f310aa 0x1604b83a1023e 0x8144f5892517c1 0x43c17f8b94812f))))) (q (q (q (q (w 0x16002884b023e 0x2c6c04480370331 0x3ce27a8649095e 0x47e29b81df0679) (w 0xa0c0ccc08b07a1 0x74a0efc5fd0bf6 0xdd20e9c2170476 0x6642fd40998132)) (q (w 0x1b8c10d41998bfa 0xa0e28785fa842f 0x10f2001c0b10005 0x2c6348869306c2) (w 0x2802028c48f00a1 0xa2c105429d8562 0xe7e1468564867b 0x228a1f2c4f517a1))) (q (q (w 0x240a1f5c31f066e 0xd841ee41a18342 0x10021f9c37706fa 0x121fac5290722) (w 0x44441443f9866e 0x21e40eb811487ff 0x85c10544058c8a 0xd141a481c70116)) (q (w 0x94c5c887bf0516 0x30140f48a710202 0x16cc32284050bc2 0x9ea045c57d0a52) (w 0x248c08a801d07ea 0x29b4294854b0f26 0x15f436a87990ebe 0xa9a00ec7e70b66)))) (q (q (q (w 0x74360420b86f6 0x21e405f82c90392 0x45429486d50f26 0xd240cc401d8c8a) (w 0x188c3418b3b005e 0x1e843a1801d0bc2 0x1b543c9879b1246 0x89c294857d0116)) (q (w 0x1ea00ec5b30c8a 0xdf455781870526 0xaec1ba408b86ee 0x61e1f983df06be) (w 0x12b425e8bd910d9 0x1e4c2a58667071e 0x14a42d984b30eb6 0x8a45f0427b8c7e))) (q (q (w 0x1ea43ae87291896 0x21bc2b58b930f4a 0x21e431f85e104f6 0x16cc2bd869f06f6) (w 0x21cc31a89d510ee 0x2ddc2ca858f105a 0xadc43942298c6e 0x18dc2ca858f105a)) (q (w 0x9ee5c987a90e52 0x21b42a5838f17a9 0x1da425684bd0eba 0x14a42d982b7185a) (w 0x20b41618873040a 0x9ec4378c410c9a 0x18fc1bd822910c6 0x1a7c43c85e112f2))))))) (q (q (q (q (q (q (w 0x7a114c3150c6a 0x1d7449581090962 0x86a00fc4bd122a 0x7f431541098e36) (w 0xf1404d802483fb 0x12012c3c71322 0x26e2d485b7151e 0xa7a10dc31f0009)) (q (w 0xbfc431825713a2 0xbc212bc82d0d3e 0x10f41f1821915c2 0xd7414f868f13a2) (w 0x95c381827b8d3e 0x95e242869f179a 0xd4c12b8b7716f9 0x126c11442578452))) (q (q (w 0x95e12b87f1053f 0x21e414f81130fe1 0x8a6114835304ae 0x75212bc4bd0ccd) (w 0xeb400241d58b32 0x14c41008ace853f 0x2c6c04482d08403 0xc14387834e8113)) (q (w 0xf941cf81750c96 0x14a4502827d1672 0x13dc3d089230bc2 0xaee27c8af284fb) (w 0xcbc31a83c10765 0x2aac44842d186f6 0xdec256816f060b 0xc120b7c14f0866)))) (q (q (q (w 0x1cc43cc816f02ee 0x2ec17f888716fe 0xdec13b832f095a 0x10e40a7843305a2) (w 0x41de863882df 0x9fa000c3ab025a 0x2aac3c987a115fe 0x12b40b786451016)) (q (w 0x62c0008343002e 0x22c1be8377074a 0x5be197814902ee 0x5bc40482ff111d) (w 0x22c0a784330002 0xe940c5814902ee 0x23c197837706fa 0x62c00087ed0fd6))) (q (q (w 0xdf415e8377074a 0xcbc0a481770116 0x236c030838a82df 0xedc62689a91546) (w 0x2b7c000816f0836 0x62c0a481770116 0xcbc1bb837d074a 0x2a8c13982e48003)) (q (w 0xcbc56f8c4d1352 0x10cc0004061874a 0xddc1be814900c2 0x2ec1874001865e) (w 0x223c03488871632 0x2dfc0a2827e80c3 0x1e4c3cc87a10e62 0x22e00b80bb0f06))))) (q (q (q (q (w 0x22e04581b30c65 0x12b404582ff1019 0xb9413981628117 0x22c17f8bc0828b) (w 0x984256827700c2 0xd0c0a4817705aa 0x23c1be82bd06ee 0x619783b30002)) (q (w 0x18618883950885 0x10cc626814501be 0xe940c28adf0002 0x6197837706fa) (w 0x59a045c0e30289 0x2b7c16f80e5089a 0x404582a7129e 0xdf41bb83a5030a))) (q (q (w 0x11741534001865e 0xb940f98311072a 0x22e197894f15be 0x22e045844d0c69) (w 0xb7439181f30719 0x253c04583b900be 0xcbc56f8261149e 0x7cc030405f8002)) (q (w 0x69c626816105ca 0x18d2045c32f15be 0x17c04584330782 0x2be403040018002) (w 0xcbc56f8433189a 0xe54227845c80bf 0x253c16e81f30622 0x2b7c000837b00be)))) (q (q (q (w 0xa241844001865e 0x1864ec820e80bf 0x12045c5b30605 0x1054002414583d6) (w 0x14a45968b388293 0x59e059804082c7 0x1220b7c72f14b5 0x10240d489410196)) (q (w 0x29bc0278399078e 0x1022065c48f0b2a 0x13c01283c7037a 0x16544e180410936) (w 0x25044b58048804b 0xe6c1e384090352 0x165424d8a6f009e 0xdec01280410093))) (q (q (w 0x9622d813702ce 0x120bbc58303f9 0x624002418583c6 0x28cc07a840a8313) (w 0x19e43f5418b8c4e 0x78e4c48902837b 0x2d3a0f5c0bd05bd 0x80a0fec5ad00ce)) (q (w 0xf342978a11050e 0x105c20984f709f6 0x17ea101c5810bc2 0x1aea107c603050a) (w 0x12139c1f7044a 0x74c19641f583ea 0x9fe0c7837483a7 0x542142c2af178d)))))) (q (q (q (q (q (w 0x1fc400287eb0e4e 0xccc19b83390fea 0x29fc405422b8456 0xa2640082ed07c2) (w 0xb7416f8ba906d5 0x1ffc1158288854f 0x8ae31a8485091e 0x2fca077c27b01dd)) (q (w 0x1a9421b86330456 0x28cc1d382968457 0x133c15b87ff045a 0x1ea4510873f0e52) (w 0x2c244008b110f56 0x194c30d822b0fe6 0x195c3fa8009100a 0x19444058ab10ba2))) (q (q (w 0x6bc1bc427b85da 0x97c03c807f0532 0x19cc33c83fb156e 0xcdc32b865305da) (w 0xaf45108ab10ba2 0x2ac42e8827b0fda 0x1fb4565846080f3 0x194440586a5179a)) (q (w 0x244028079000a 0x9c43fc845680f3 0x6ac20780db0ba2 0xd5422b407f85ba) (w 0xf405840db9416 0xadc315880b0bb6 0x7045ed875b1246 0x282c1768a2f1332)))) (q (q (q (w 0x1e419986750b52 0x1fb20d7c22b0fe6 0x163c40281af179a 0x1a940d7c633045a) (w 0x9c65b482e484bf 0x37417083f708a9 0x9ee047886c81bb 0x2f0c06e83a3070d)) (q (w 0x37618e81ad130a 0x5ba001c00306d1 0xa0b7c4bf09ee 0x1f445f040038d4a) (w 0xa5e20f8be08513 0x1214cc3ab06b5 0x3e409442d18eaa 0x31e0d180c70912))) (q (q (w 0x2792065c1370195 0x276c00242e18caa 0xccc01e80da85cb 0x86201ec69b1416) (w 0xd4418d42198542 0xc0e55e822c8543 0x12182c32f0009 0xcd400243098676)) (q (w 0x79e0f38004861f 0x120f9c1f30009 0xc9400241e183c2 0xc962e88004863f) (w 0x7ea196c5cf0009 0xaf400241fb84c2 0xcbe1a08004857b 0x1219ac2610ba9))))) (q (q (q (q (w 0xae400243378b92 0x17602e80048573 0x1219dca210009 0x2bc4002430d861a) (w 0xd3e1d280048683 0x121a8c8b70009 0xebc002436996ca 0xe1e1d9800486f3)) (q (w 0x121c6cbdf0009 0x295c00243998ece 0x51e13081468747 0x121d2c53d0009) (w 0x242c00243a79742 0xeb61f780048757 0x121d7c261123d 0x52c002417b82f6))) (q (q (w 0x41608280048297 0x121d9cadf0009 0x164002426b84d6 0x536130814c80b3) (w 0x121dbc4950009 0x6fc0024027804e 0x1e0038004837f 0x120d0c2610341)) (q (w 0x9840d543b987d6 0x9861308c308357 0x12021c0430009 0x91400240018002) (w 0x49c08c8690800b 0x115c13084a3094e 0x4662b485230cea 0x211a122c3a50ab5)))) (q (q (q (w 0x45419f43a584ea 0xf062d9842e877b 0x2e6a082c6530209 0x24f21e3c8090366) (w 0x30f440443cd8cb6 0x7cc0f0811a87c3 0xfae18f82dc87c7 0x130c4a387570219)) (q (w 0x11fc40d87750326 0xc441c58785149a 0x1c8c3ac874b072a 0x293c4a783e71582) (w 0x7841f183050002 0xe8c0e081f503e6 0x7860918a450742 0x2102188c39307e9))) (q (q (w 0x2f6a1cac1f503ce 0x199c00787990ebe 0xb7a1f1c4bd0b66 0x121400643e7860a) (w 0x1d2c3c381f10eea 0xe24195869f0d4a 0x3a418483b3136a 0xb9c1f381e10742)) (q (w 0xbfc422400d821e 0xc2635283a303ce 0x25421f7c2ff1079 0x12f40c983ef128e) (w 0x20a40f8881e87e7 0x79c566829507e6 0x1d4434f83a30382 0xc2425e85b3161a)))))))) (q (q (q (q (q (q (q (w 0x11ec1f380cd015e 0xbfc1ca43098742 0xc2618483958746 0xc241d181e70919) (w 0x7cc1d1430983c2 0x20e2006c309001a 0xa52184c6450b66 0x1a7c40583450eca)) (q (w 0x256c3c988010f42 0x1a9440486450f06 0x37c06c87eb0ffe 0xf9c05781e10742) (w 0xa4440043f3801a 0xda44ad8793100a 0x1fac054863f0f06 0x1e143ff880b1012))) (q (q (w 0x26a405781e10742 0xfde1f383050766 0x1e842448abb00c9 0x1e0c4ad87930eea) (w 0x1e1c1c4832b0eda 0xedc5b489850c96 0x1a941d989a907ee 0x7841d083050d3e)) (q (w 0xfcc00683e7015e 0xcae4c4890080cb 0x2d4c23a84f70315 0x1d7c15b88010376) (w 0x1e4c3cc89230522 0x2a408686670e7e 0xf8431f85830b66 0x20243f688050f0a)))) (q (q (q (w 0x1ffc3d787f71016 0x1d6431f83e28153 0x26141db87870317 0x1a7c35280a916d2) (w 0xecc0e081f31352 0xb4418f83a707d6 0xe840068065002e 0xeda006c3e703c2)) (q (w 0xecc5b481c10316 0xc1434f83a306d2 0x36406481e10742 0x2b041d1406587ce) (w 0x1a941f380c900ca 0x11cc53c831480cb 0x16cc2c1866716f6 0x263c31f88050fda))) (q (q (w 0x202c25e830506d2 0xe843ff86a51012 0x2a603281e10d3e 0x2dfc5bd85831079) (w 0x32625e847b14d2 0x434333863f108d 0x32439886bd0f32 0x11ec2d98acd052a)) (q (w 0x8f447740c9897a 0xbd41ac81f9052a 0x240c28d80a505e6 0x70405780c90eb2) (w 0x275c2f380c48193 0x7cc0648787014a 0xe841d183ab06d2 0x2a4032869f07ce))))) (q (q (q (q (w 0x78418283b30002 0xf0459b40018d4a 0x7040fa888b159a 0x18fc23d83e7015e) (w 0x1a41d183a1097a 0xb540008891111e 0x1a94054869f001a 0xd0c4cd80168003)) (q (w 0xbcc4eb89470f42 0x199c05287570f26 0x2394614878d021a 0x7cc41d81930986) (w 0x18fc40e83690382 0x23ac5cc83a30756 0xecc000888518aa 0x341f383a1060a))) (q (q (w 0x605481e10d3e 0x28b2006c23716fd 0xfc442340658002 0x43c319822d06d6) (w 0x1da40e28400814b 0x4541c983910fa6 0x2dc41c184230282 0x15ec04780a314ca)) (q (w 0xf2051c5290c66 0x28c41e403d946e 0xf1c1848423103e 0x8b423d80af007a) (w 0x23c08780a50c66 0xf540cd834e8147 0xde401d80170146 0x7841f383a1014a)))) (q (q (q (w 0x9d400083050766 0x28c0008a2e8147 0x29617f888a8147 0xde40df858f1082) (w 0x9d40008633060a 0x18cc05189710146 0xe341f740a38002 0x16cc0008a2f11e6)) (q (w 0xcec48a8be48153 0x290c3c78b9b0e72 0x2bc1d080a909ee 0x28c18283b307ce) (w 0x16a40f08001011e 0x64c00640a98b66 0xdac4438069018b 0x26f4256838d045a))) (q (q (w 0x2bc1d082d50676 0xecc0f0808f07ce 0x28bc051810f060a 0xf1c31940698002) (w 0xf9c2d980a900d2 0x23c08783050766 0x1a62d481e10002 0x30b444382051079)) (q (w 0xf1c1b584bd0116 0xf9c319822d0b2a 0x11ec08783050766 0x4051808f145e) (w 0xdd2054c3a103c2 0x1d6c15287a11692 0xe8a064cbdb013a 0x26f411680c90382)))))) (q (q (q (q (q (w 0x40518069060a 0x16403f40698152 0x2a4034864b002e 0xc1400081e10742) (w 0xe5402cc5410146 0x222c1b5843680d3 0x1a41d1836903ce 0xf9c0878a2f00b2)) (q (w 0x16618283b30002 0x4319806517e5 0x4f4404406580b2 0x2bc31981af045a) (w 0x23c517880108ea 0x41d083e700ca 0x1641d181c103c2 0x2d6a000c001145a))) (q (q (w 0x110202ccb410e5a 0x2012032c427016a 0x184121406985fa 0x1fb417e882e80c3) (w 0x28e0ac890280ff 0x202a054c0010451 0x266411440b5822e 0x4fa06cc1c103ae)) (q (w 0x48425483c306ce 0x87c04a803f011a 0x27343b6408d8346 0x4bc186803f011a) (w 0x87407d80f70352 0x5c48c89d7043e 0x1a7c1bd8665121a 0x5c4186403f8c6a)))) (q (q (q (w 0x1b543b08584811b 0xacc27940958b66 0x4865308795041e 0x2f7422f816b1419) (w 0xa3402f413f89e6 0x105c09f82ab147a 0x1c1c25e86450242 0x1e6c3a187930e6e)) (q (w 0x17e0c6879d0eae 0x2c05b80f30805 0x6400082290602 0x6c1c8805f11ea) (w 0x10fc2a185450a8e 0x18543228ab50056 0x14a41c286130c0e 0x1cdc25e852d0a56))) (q (q (w 0x1e6439887930f42 0x6e0c6879d0eae 0x103c19181470021 0x1f244cb87ea8023) (w 0xd40ea825c8057 0x17e0ca8269024e 0x2034079c3010fd5 0x4fe4c481218056)) (q (w 0x207a0a0c2a30c6d 0x1f3408a41478c9a 0x18fc09f88230056 0x486090800f1052) (w 0x11dc4f584bd17d1 0x16cc015880d060e 0x208c30c881d0d3e 0x20340798121027e))))) (q (q (q (q (w 0x1af41ff40f38056 0x43439c87510d3e 0xd4c40f84bd003e 0xc5414a881d08e6) (w 0x16ec40b87b3067e 0x8a400081cd0b06 0x10dc015880d01e6 0x48400787ea8243)) (q (w 0x205405e803a8243 0x312c3af879905f2 0x4845658829039a 0x203407982290002) (w 0x13dc0a340bd8056 0x2034157863f12a6 0x8a400085bb0056 0x48605e882301e6))) (q (q (w 0xdec090869f1051 0x2f458788228243 0x99c0a341218242 0x91c40e82570f26) (w 0x42dd88290c7e 0x8940ca80f30452 0x208c090826906a6 0x484093869f017a)) (q (w 0x209a05ec0bd1046 0x10dc079c0bd0d4a 0xbec07788128243 0x123c517803d0452) (w 0x484079802b101a 0x209c3288b3f0cfa 0x209c59f8353017a 0x3cc0bf403d817a)))) (q (q (q (w 0x2f4522882681df 0x49e0798b0e817b 0x1fac17f8a7f1025 0x208c5178a2d103e) (w 0x3bc05e881d024e 0x3cc090803d1052 0xdd2015c02b101a 0xa7c1ef83590572)) (q (w 0xaf4002403d87f2 0x1be31f806e800b 0x240a05ec37b04ed 0x23d4326829515ce) (w 0x413a884708ce 0x211c573800e81df 0x1d7c0f1800104ea 0x3ce00089cd0f32))) (q (q (w 0x9845e1855504e1 0x293c51b867501b6 0x242419986a5137a 0x36e0a7800101e6) (w 0xa6406d8bf90055 0x3ce57b802a81b7 0x8b2090c665022d 0x18cc0908909027a)) (q (w 0xb02090c47b015e 0x4f418a877b160e 0x4843528909003e 0x11ec16e81b9036a) (w 0x2bc0718c1f11d6 0x7342c185b701e6 0xac19880311206 0x211c15788c10fce))))))) (q (q (q (q (q (q (w 0x23aa00fc00104ea 0x1d7c0778ae7067e 0x273408687990d7a 0x73435289090986) (w 0xc613a88470002 0x18cc08b83031399 0x413a88470062 0x270447540f3803e)) (q (w 0x1cc43af858f01de 0x1a9448489cd0f32 0x40798903161e 0x25740bf401f803e) (w 0x202a00fc01f01df 0x36c40540f39312 0x69c015401f803e 0xabc0e585bc81b7))) (q (q (w 0xc045e2880a821b 0x2d208bc01f10f2 0x3ca05ac665145a 0x3ce00f88790602) (w 0x48626380c30029 0x1e643af89eb067d 0x24a44ae84c30ce2 0xc04405812111d6)) (q (w 0x240c2c181d10b66 0x21e408b890901e6 0x1a9405a40f3803e 0x126c0d08314816b) (w 0x7c3cc875f1312 0x35c249803e822f 0x18f447583210542 0x243433484bd002e)))) (q (q (q (w 0x28b44ae81170ce2 0x2d448485bb044e 0x10ec14a801a807f 0x1a7408a8095002a) (w 0x7c43c858303a2 0x257447581e30c8a 0x70c02e818e802b 0x3dc07d834f0952)) (q (w 0x68c06b84930252 0x5400b401b861e 0x1c00d88eb097a 0xfc187814912ba) (w 0x1e01580b51212 0x242400385b303c5 0xd8c43c4007816a 0x3cc4488007003e))) (q (q (w 0x22440b38846800f 0xc3c0154007800e 0x116406b802a802b 0xe9201fc4ad0986) (w 0x7c43c800705f6 0x144c38d84b6800f 0xf942fd89670752 0xdc2b1868115fe)) (q (w 0x1e843a187570116 0x1e7453c802d1246 0x199c61687930f36 0x18fc1c7837f007e) (w 0x14a42d985e10c46 0xa0c333401f8afa 0x1e843cc877d0d02 0x7c2a5875b0ebe))))) (q (q (q (q (w 0x18fc2d985290afa 0x32a00fc5e10c46 0x1765cf82bf0166 0x248c3a182030c01) (w 0x178431187930f36 0xeb437b408b8b02 0x2560b281691326 0xb2c0d18aab095a)) (q (w 0x14e401580d717fa 0x16e42d680910116 0x2463e988ad0b76 0x17ea05ac39d007d) (w 0x1e6c49187430406 0x24405a86670f26 0x188c3e988ad0c7e 0x24613485810bc2))) (q (q (w 0x20431f80b50ccd 0x24459c87a51256 0x18fc41e88ef04d2 0x2ff418780948103) (w 0x130c01580d70346 0x1bc19f4091895a 0x25600387930f42 0x18fc2dd80910cd6)) (q (w 0x2543334091800e 0x263204ac0070c7e 0x35c0d1812f0776 0x2d4261802a816b) (w 0x24404a403f807e 0x1740038081007e 0xdbc13680d0807f 0x8a4527800106da)))) (q (q (q (w 0x9e4420888b05f6 0xfc57a822d1312 0xcfa01fc05d000e 0x7e01f8007003e) (w 0xd2a01fc31d149d 0x1c00f87cf0b06 0x1744c488e480bb 0x239202ec01f1076)) (q (w 0xd1400e81e9000a 0xb1400380b3110a 0x1600f805d05aa 0x11bc26189dd1801) (w 0xcc444285e10056 0x429080b3058a 0x22c4e6802a80bb 0x9a40d689530662))) (q (q (w 0x20ec157801911ca 0x8a400085bb00ba 0x22a43e7863f000a 0x3a002c007003e) (w 0x23940e0805d8dae 0x20611480dd0d5a 0x1d7c03789eb0469 0x1be3c987990f42)) (q (w 0x1bc4c48c0d11c9 0x5c040883b062a 0x1be003801f000a 0x1f1c10484fb0331) (w 0x17842be85291672 0x1e843af8743058a 0x1e4c3cc879b1246 0x18fc4728c29181a)))))) (q (q (q (q (q (w 0x2cc44282270f9e 0x50402440818102 0x204177859107b6 0x1400b806f0166) (w 0x2392002c007003e 0x9ec4b9823b0f8e 0x20ec0788314803f 0x27fc3cc875f003e)) (q (w 0x18e42bd826b0b76 0x1f3c17b8566803f 0x5c31c822d0af6 0x1260028007003e) (w 0x25cc11d801d11c9 0x7c00b80491076 0x14003808f0c72 0x9ea002c0051252))) (q (q (w 0x24a200ec37b1252 0x5f4472401f86f6 0x7c003822d0b1e 0x1400e837b0c72) (w 0x141bd8134803f 0x141bd8929003e 0x7e0bc8198800b 0x3aa002c49b0009)) (q (w 0x24a415f8005004a 0x124c4ea8005108a 0x23a414d883a804b 0x28b2012c005004a) (w 0x1f8a024c00518aa 0x16d4201406f978a 0x2bac59a82010182 0x1bf43ae87291516)))) (q (q (q (w 0x1e943d484290856 0xac5c981630f5a 0x5c00d864b0592 0x23cc56584f702f6) (w 0x223c31a827906f6 0x140038133117a 0x74405f80490926 0x150401282270586)) (q (w 0x1401282fb00de 0x12419f80070bc2 0x6c099832a8037 0x223a00dc049000a) (w 0x5dc4798343143e 0xcfc2f0856b1812 0x5c32585b70b06 0xccc00082af007e))) (q (q (w 0x2b4480403f949e 0x293c00e8333007e 0x94024801b0452 0x7f2002c007000a) (w 0x114a00dc9bf0b72 0x95423685e10586 0x2bc53584210c26 0x760968129009e)) (q (w 0x9631f8b390629 0x4a40c180ff0db5 0xb9201fc1a305aa 0x12f412b89c70b76) (w 0xf9400d89f48093 0x144417585e10586 0x13c08e8841003a 0x13ec27888b50fb6))))) (q (q (q (q (w 0x8b412789908037 0xf7417d8840803b 0xd0c00b832106e6 0x742f08aff08de) (w 0x55c096888b01fa 0x1cc43a180250036 0x1e643cd89230f42 0x1d6401f80490f26)) (q (w 0x10e406381a30442 0x2754480863f017e 0xf745ff401b9312 0x2a7407e86db003b) (w 0x10e40ab812f025a 0x70400e403f85aa 0x222c16382db0db6 0x67410680c305aa))) (q (q (w 0x10d40158005007e 0xbec049888a803b 0x13c022884101da 0x942788435003a) (w 0x1e4c3cf87a10dfa 0x23bc00d802b0a72 0x26244ea89010146 0x1c002843905aa)) (q (w 0x95c04589528037 0x76157863f0b76 0x210400e89d51201 0x44cb87db116a) (w 0x6c1148989001e 0x126c14c8007000a 0x3c56588448037 0x9ba012c001132e)))) (q (q (q (w 0xf942fe826309f6 0x2bfc0178381073e 0x17845ed89f51672 0x3c16186230a52) (w 0x1e843af8743132e 0x1e4c3cc879b1246 0x1504012863f04ae 0x9614c80010b6e)) (q (w 0xfe47981e50419 0xfc21184f702c5 0xb2411682fb111e 0x9411480bf0c96) (w 0x1400d8299108a 0x5ec171403f800e 0xfc00b822d108a 0x1400d80250452))) (q (q (w 0xfe4cb898d000e 0x211415285951509 0xa5c565821103fe 0x3c01282290bc2) (w 0x1c002801b007e 0xe7c20b83d0807f 0x2bfc4fa85fd09f6 0x1f1c4f5802f1672)) (q (w 0x3c294857d0bc2 0x248c3d0875f0e86 0x95c3c987990f36 0xa6401f863f0b66) (w 0x1c0128229017e 0x1c62012c01b000a 0xfd41d486c117f6 0x14a4311892314a2))))))))) (q (q (q (q (q (q (q (q (w 0x1de40ef403f8afa 0x152c0ec81c9007e 0x14a43e38bdb14da 0x42201fc5e10afa) (w 0xe7c4fa83a9082e 0x1d7c491877d14a2 0x15f429486230eb6 0x114575803e808b)) (q (w 0x1a0427d86831726 0x20f201fc5e10c46 0x2f22022ca270732 0xdfc1438067143a) (w 0x15f429486230a9e 0x2942024c4fb0bc2 0x1243ad8923050e 0x5c59d804503a2))) (q (q (w 0x16ac2da809b0b6e 0xf945c986a5007e 0x188c34183430d02 0x289c3e9403f8bc2) (w 0x1a942f08b93007e 0x18ac14d883c807f 0x1a94513803d110e 0x2f6c16b8440808b)) (q (w 0x5c52e809b095a 0x1b8401582c9065e 0x114211847514b6 0x24543ae87290f8e) (w 0xfc3d287a90f4e 0x178429486230d4a 0x1a9406c80c8807f 0x8a400083330b6e)))) (q (q (q (w 0x73c0d5403f807e 0x11d434440458002 0xf3c38c81750752 0xe0452f8371143a) (w 0x1cdc49187a114a2 0xb415482b10826 0xa5c10885a30eb6 0x17842be86230f8e)) (q (w 0x145c23a83a88093 0xf3c1b8816d0e32 0x287420b841309f6 0x29441c0879713ea) (w 0x1e843ab877d005e 0x1d6c3b1875f1246 0x14a43118bdb013a 0x9f2033c5e10afa))) (q (q (w 0x2dc396873701ea 0x11d44d683910806 0x19c0e481d909ee 0x17841c08529005e) (w 0x20f2037c6230afa 0x183c513806f0006 0x52c256806703a2 0x1924352809b0092)) (q (w 0x5c02282290c8e 0x1504012803f0c96 0x6c00380050872 0x101c28880b68007) (w 0xad4035806d0806 0xe4420b83710de2 0x29b42a589f50bfa 0x24543ae87790f4e))))) (q (q (q (q (w 0xc3b489230ed6 0x19c0e881d90392 0x26c024814b095a 0x5c02282290d4a) (w 0xfc323864b0c92 0x9400285410872 0x6c2be85290c46 0x9419480070bc2)) (q (w 0xe01286a50896 0xa002c4bd0ce1 0x904018402580fa 0x28bc14a8b791082) (w 0x108441e84850c9a 0x1fb423d8c4908ce 0xac00b8645004a 0x1cc43c98331063a))) (q (q (w 0x16ec25e86710f32 0xc619988450002 0x1cc423382990fd9 0x131c322866f0f32) (w 0x2f40158017107a 0x16ec0188331063a 0xc60008333108a 0x116216847d0cd9)) (q (w 0x16ec4ef84f70415 0xac41a482168093 0x1240f4833d0516 0x4541298101038e) (w 0x116c09b80211082 0x12619f86450f6e 0x10b44e6809f1081 0x12441e80bd0c9a)))) (q (q (q (w 0x19140128123000e 0xc74422802b002e 0xc441d83330662 0x1a9433a40318002) (w 0x16dc42288410012 0x1d12024c5a90b76 0x253c5e18b170276 0x40419f40678062)) (q (w 0x291442280671082 0x852035c123000e 0x1d140c984c30362 0x2bc07180e50056) (w 0x1b7416f87b71066 0x1c4228c0d0f3e 0x1fb434f86a506f6 0x253c15882a9149e))) (q (q (w 0x1ac03388410062 0x1ae00b8bab0002 0x1c1e6865d0631 0x211436b833e80db) (w 0x6e40db806d0d4a 0x210407281c10e8a 0xb7c19382dd1756 0xc4035894f00ce)) (q (w 0x8b40ed883c80cf 0x211423d813d03e2 0xc3f686a506f6 0x32421b406b8cfa) (w 0x1ac00080490c7e 0x6e40da8bc31082 0xb7c05782dd0382 0x1b6033883b0062)))))) (q (q (q (q (q (w 0x211401986571601 0x6dc420806b00da 0x1ddc5e181b9036a 0x19f400180671076) (w 0xb740e082df015e 0x193441e406b8062 0x211431f806d885e 0x7ec62680110056)) (q (w 0xb74011806b0e8a 0xc4000804905be 0xc3f680671076 0x1b401540118cfa) (w 0x1243a281fb189a 0x19f400187ed0062 0x400880170c96 0xd4a035c0671076))) (q (q (w 0x1b5c14a831513f2 0x1ac0fb884100db 0xc416e80670382 0x1be01882dc80d7) (w 0x1182004c009165d 0x124420807d8192 0x5c32580310002 0x1bc0e086a50022)) (q (w 0x18ca040c06b108a 0x1a9403780810012 0x26018806b108a 0x192c000804900f9) (w 0xb740e08011002e 0xc40048bc31082 0x1b442240118d4a 0xb7442081c10022)))) (q (q (q (w 0x19c01880091786 0xb7a008c0ef0013 0x28bc41e40498062 0x124057895b00d7) (w 0x19c41d869f0022 0x1c01d80170c8a 0x2482008c0310012 0xee1fe83b51566)) (q (w 0x24842cc8a2f0161 0x1c401d811905c2 0x211451b89610a46 0x1c5bc869f0022) (w 0x19c00080310012 0x46071802a8013 0xaa018c67d0005 0x134c015403b89a2))) (q (q (w 0x19e2c188048093 0xc4003869f030d 0x6e1e9801a8063 0x2fc32282c91681) (w 0xbc404c82f280db 0x1c34c867480df 0xe30c800280e3 0x91203ec19504e5)) (q (w 0x160c1424081830a 0x17e112805e8117 0x5ba048c0b302f5 0x188c0b1409388ea) (w 0x2663118202812b 0x1a044c0370111 0x1a7c003409b8cba 0x28e34d8006813f))))) (q (q (q (q (w 0x1a056c35d000d 0x92c00340af86ae 0x2d61af80068163 0x1a060c361000d) (w 0x1a5400340c78d26 0x1e34880068193 0xaa065c67d06c9 0x138401540d789ca)) (q (w 0x35606a802a81b3 0xaa066c0cd0055 0xcc401540cf819e 0x38e19c802a81bb) (w 0xaa075c3210055 0x68c01540ed89c6 0x3ce0d2802a81e3 0xaa07ac1610055))) (q (q (w 0x38401540df81be 0x3de0af802a81c3 0xaa07dc19b0055 0x53c074402b865e) (w 0x3f60a7845681d3 0x42600382190191 0x2bfa08bc6a5068d 0x1d0c1048b39003e)) (q (w 0x1e4c3cd89230f42 0x134204401f8bc2 0x19ea026c3c5077e 0x3a208cc0e301ae) (w 0xb744ac83af0046 0x3a605680c88047 0x2d606080b500f5 0xb1c451805b111d)))) (q (q (q (w 0x2b4063405b8592 0x7b40ee8758823b 0x222c1ac806e8247 0x3ec079807b05fe) (w 0x201433280331392 0x2104352801101aa 0xb744ac80cd0246 0x119422840338666)) (q (w 0x302431a8b2105ea 0x32e1a1864b0196 0x275431084630285 0x32a003c6a5000e) (w 0x16a42cc80071776 0x5341498675113e 0xddc1be865304b6 0x35c07b80f51156))) (q (q (w 0x210415780330092 0x146c09181b50372 0x256416e80d5019a 0xbb435283330002) (w 0x45228022800f 0x1e01280070666 0x1a011c26101f9 0x23ba003c6a5179a)) (q (w 0x11ec39a8423173e 0x191405780168067 0x10bc31f895d033e 0x33401980bd11de) (w 0x16ec4a782df11ca 0x201400080071202 0x119c40240cb8062 0x240405e829911de))))))) (q (q (q (q (q (q (w 0x9440240bd800e 0x1e6439880bd0066 0x16ec47284c70cde 0x227c32280dd0002) (w 0x270c0038901063a 0x37c01988e4817b 0x20143ac8bb901ca 0x16ec018899d0196)) (q (w 0x21c00080071202 0x27c31a4033817a 0x16042fe85e1017b 0x27a065c48f067e) (w 0x23bc5178295003a 0x201406588e508ce 0x1e6c3988743004a 0x22d43ed89cd0f32))) (q (q (w 0xcc42082af0b76 0x32e00389010002 0xa54402811111dd 0x1cdc3988757004a) (w 0x95c3c987990f3a 0x22d43ed863f003a 0xcc42080010b76 0x292003c0071202)) (q (w 0x8b45178805054e 0x1c04f8633004a 0x374019884111ca 0x4416f40078196) (w 0x32c06e80070023 0x3cc03d40078742 0x3cc1a7827e803b 0x1ba019c38701f6)))) (q (q (q (w 0x44c402406f815a 0x296180880480f7 0x28b400388731082 0x35605780c68197) (w 0xdd2065cbcd0195 0x1a9406540e581ce 0x21cc14c80688197 0x36c1c3888b000e)) (q (w 0xd3a034c37b002a 0x3c41be83770182 0x39e04f801501b7 0x201417e80331115) (w 0x1c439809f01ce 0x3fc14740f5802a 0xc447784890db6 0x5400380f10bb2))) (q (q (w 0x32c480806911ca 0x1a407a800700f6 0xce00a80328063 0xc407a800300f5) (w 0x2012018c069000e 0x222c36d82fd0036 0xdda00dc00710e6 0x27c5d54069813e)) (q (w 0x126c28480bc80f7 0x21041808805001e 0x21cc06589010062 0x59c00d4031800e) (w 0x292018c0310037 0x210400388730532 0x27c51640bd810e 0x1c43980a501eb))))) (q (q (q (q (w 0x8bc54540a59082 0x30c04c889f0c02 0x16042f08b390122 0xc00788e50a12) (w 0x1f6c36d8301100a 0x248c31f8841116a 0x1e7c37e87930f42 0x29429c879b0e86)) (q (w 0x24040038873017a 0x1e00d80310196 0x223a00dc3371241 0x16cc09040318066) (w 0x1fb204cc1d10b06 0x166419a40a5801e 0x31a05ec67506aa 0x8ec4de40b18162))) (q (q (w 0x19d40118676818f 0x258c33b402386aa 0x6a015c02b0cea 0x28dc038401b864a) (w 0x32e11587f280e3 0x1242030c9f700c1 0xbec11440f7813e 0x3b6076867681ff)) (q (w 0x44605c8151002d 0x56a090c09f1799 0x3241bb83750302 0x26c05780eb01aa) (w 0x8a408e870081ab 0x38c1918110823b 0x1fb451b811d017a 0x1c090809f01ea)))) (q (q (q (w 0x3ac18d40bd8452 0x5c381863d015e 0x21144e6890d0daa 0x1f1c3af8799017a) (w 0x3bc09087ed0b6e 0x2f6003822901ea 0x3d417d83010195 0x5a065c0bd0452)) (q (w 0x27c404890d01aa 0x1f1c3af87990602 0x273440440e38b6e 0x1f1c3af87990602) (w 0x8a405e80cb01c6 0x2f607a80ef000e 0x256406680df0715 0xd54488833517c6))) (q (q (w 0x11345dc40cb8666 0xcd44a786350716 0x245f180cb0046 0xd54505891101de) (w 0x28dc05e83330146 0x38e17f80628197 0x32c0718bab0045 0x28dc07a80ef04be)) (q (w 0x2f4051833300de 0xdf407980b48047 0x2f3400440b586ea 0x1e6448640cb813e) (w 0x2b9c06a875f002e 0x18c17f88090b6e 0x8c06580dd00de 0x1be00380f5017a)))))) (q (q (q (q (q (w 0x23a06acabd1399 0x18cc31a81b3091e 0x32c03780d51012 0x3bc07a80bd0046) (w 0x2b42011c09f000e 0x75c005805b0206 0x27c21b400b88e6 0x2cc44240238046)) (q (w 0x3ec00e405b9076 0x1be15e80b4803b 0x23e51b80150056 0x27c00a806f1089) (w 0x1be04f8023011e 0x236a047c02301cd 0x19dc024802705fe 0x1c40198325066e))) (q (q (w 0x8c00a8a37011e 0xc40738afc804f 0x8c04f806f004e 0xc602487bc804f) (w 0x422024c0a31459 0x6c33b806f8946 0x27c451b8071066e 0x3f205ec0a307f2)) (q (w 0x31c03f406f80de 0x2c407240cb8452 0x2c6056838701d2 0x3561fc8a370146) (w 0x32a072c0c71075 0x19da05ec0bd01aa 0x1c4192833700de 0x8c1fc80a3146e)))) (q (q (q (w 0x964443406f81de 0x2bc43d810305f6 0x19dc07e84a30192 0x28c0778071064a) (w 0x74401183f9146e 0x1bc058806f000e 0x8c1fc8a370146 0x1bc18087fe80df)) (q (w 0x8c0138229017a 0x27c31940498092 0x23a440481b300df 0x1ec013804901ea) (w 0x1fb2013c0230002 0x5406d80b5057a 0x1e42024c023013e 0xaf406185b30472))) (q (q (w 0x1114188854a80e3 0x1edc00785290afa 0x248c036875f00e2 0x1e443c987990392) (w 0x191416485b3000a 0x3bc26180070046 0x9aa002c0c3004e 0x8c0028017013e)) (q (w 0xc41d40059706 0x282038c00501ee 0x1c43ff87ed013e 0x160248229000a) (w 0x1e643af89eb001d 0x23c26185b30ce2 0x1c114802701de 0x27c019841c8093))))) (q (q (q (q (w 0x2645d587fe80e3 0x8a4024809f00e2 0x1400380270046 0xd3c04f80b4800b) (w 0xdd2024c0150182 0x1a407d834f013e 0x12601180150092 0x259c3cb808507a1)) (q (w 0x1e4c49184370a52 0x16cc338879b0e86 0x64409c8bbb0986 0x54c3c980bf00da) (w 0x2e40c986dd02aa 0x130c2d986710f3e 0x26c10d831680d3 0x2b45d28069002e))) (q (q (w 0x54c098809f0e42 0x16cc338879f0dba 0x2e40c984c3021e 0x3bc00380490602) (w 0x8a400280270046 0x20a002c0230002 0x8e1be837501e6 0x3a013c0c71011)) (q (w 0x15f401380070afa 0x13ec59c4049800e 0x1c7c1b882d90c8e 0x315401140698e32) (w 0xaec00b847501d6 0x2e4c203860f0c96 0xf3c03483a909ee 0x2944017838107ca)))) (q (q (q (w 0xaa439b89230f42 0x105c209875b054a 0x17842948bdb16a2 0x2fc00285b70b46) (w 0x1b6003822903ae 0x9c0248071801e 0x292013c04900da 0x1c4024c5830afa)) (q (w 0x1072038c027000e 0x29403888090456 0x1c013804900da 0x9e00281130452) (w 0xb7a036c0e511d1 0x16544ce89bd1736 0x97c404407181ba 0xb7c1858b9a80f7))) (q (q (w 0xa544de82ff00c6 0x1c06e8acb045a 0x94038800900f6 0x8a013c005004e) (w 0x5c23c80eb188a 0x101c307864b0576 0x1a41d484f71726 0x29441c083e5079e)) (q (w 0x1cdc49187a1005e 0x104c15282a90eb6 0x15f45a887c7082e 0xcfc2d185e10a52) (w 0xc11480bf000e 0x42011c027000a 0x9c011801181ba 0x3c02040238742)))))))) (q (q (q (q (q (q (w 0x9c08980a4804f 0x1c11481d7022a 0x22013c0050c7e 0x9c01280718082) (w 0x2002041c023004f 0x149c2ed85d90156 0x30145ce8301090e 0xabc0028acb0b6e)) (q (w 0x2902042c0070b06 0x65c21181eb0e62 0x1ffc4008019097a 0x1c00287af0fee) (w 0x18fc2db8b7a811f 0x1406e80070b06 0x7ec18580e28133 0x5c0f586ad01be))) (q (q (w 0x26445487cf0032 0xa5418a8473011e 0x2b2c00780850452 0x8c0038083044e) (w 0x75c1de4083800a 0x2140088228810b 0x8c31f80070106 0x4541a34011800a)) (q (w 0x20e004822903ae 0xd4c0418acb068d 0x18fc008837b010e 0x4600280070046) (w 0x81c36887290621 0xa242df87a50f52 0x192c31385b70eca 0x15f429482cf000a)))) (q (q (q (w 0xba41e74023800e 0x1d6c49187a117c2 0x1f1c20b84130552 0x1400385a316a2) (w 0x23e4878c32810b 0x248c01783810109 0x14a42f087c70eb6 0x1431180070afa)) (q (w 0xa240168022810b 0x8e0038005068a 0xd341d484f702b9 0x27d420983cf00d2) (w 0x1df40178a5107ca 0x1d6c3af89230f42 0x2745ed82a90562 0x8c00b86ad0382))) (q (q (w 0x15f429485e10b6e 0x21411480050c46 0x26f445e88e9000e 0x21411480090b2a) (w 0x20ec02d80408047 0xf9403483a914b6 0x1af40178a510702 0x104c15489230f42)) (q (w 0x2d443ad8763082e 0x14a42f087c70b46 0x1431180070afa 0x12fc05d80c480d3) (w 0x26f4474880911e6 0x940048b9f0b2a 0x4401180690452 0x2c18a4023800a))))) (q (q (q (q (w 0x121408b400b818e 0x296c0058845107a 0xb6c37d806d0d7a 0x8a40eb82c70e4e) (w 0x3c00880070b6e 0x8c00780710046 0x3600688f28017 0x12fc05d8193020e)) (q (w 0x23a44228809111e 0x8b4007800b137a 0xe8400880050046 0x28440c98c1a8017) (w 0x11843f188bd1012 0xa74598810d0bca 0x1d4c3be86e90bfa 0x7342db80c3011e))) (q (q (w 0x2b2c0078583055e 0x12fc002800b000e 0x2ec00640238022 0x1ec14a80698326) (w 0x12fc0118229137a 0x2b2c007822d0022 0x8cc002800b000e 0x140038acb045a)) (q (w 0xd4c4d8400b8016 0x2844043400b8016 0x8a41f486cb0012 0x1f642a582b104c6) (w 0xbc3e38b910702 0x2b9c08a81011672 0x1784294857d0c46 0x1e4c3d089230b6e)))) (q (q (q (w 0x1e6c3a187990ebe 0x1431f80070daa 0x1ffc11e88e08047 0x9e013800a805f) (w 0xdec04383530105 0x2c31f8007004e 0x28440444027800a 0x11cc1a986e70986)) (q (w 0xe400c83c904a2 0xb340ff82310052 0x149c2ed85e5071e 0x2e241f685530822) (w 0x2d4c2d8808b04ca 0x2e2c1568579171e 0x9c0e682af0b06 0x1d0c3ab8023045a))) (q (q (w 0x1e8437686e50ebe 0x1e7c3cc879b0f3a 0x2c31f86d50f26 0x4400385b7000a) (w 0x4608987ec8017 0x1400580030082 0x644ca80088033 0x123c1ad800b091e)) (q (w 0x2b2c00340198016 0xcfc0054023800a 0x4a005c0190046 0x182009c249049a) (w 0x3c41a8804f0b2a 0x2cc00582bd002a 0x5c1dc83128033 0x4ac37e80a71516)))))) (q (q (w 0xe245f080f90ee2 0x26444ec81ff0446 0x1c0218061150a 0x2c15e80010452) (w 0x165402780050166 0x10c4c881c1026e 0x64061859517fe 0x2c15e80010452)) (w 0xcc49b009e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1482796),(1,1745049),(2,1867902),(3,1867876),(4,12148080680),(5,1867821),(6,41875022617354281711918018636162474004),(7,1253478),(8,6641584554844244156456),(9,2170381249277916431331445308440580),(10,12683935772),(11,1523770),(12,68916593898713573795618901),(13,9335119974266762002472),(14,11678261276),(15,518611431156664701987526464166585287639046),(16,1031441425945133208),(18,153),(21,77380587633829832986787868),(23,529902415490964557289451323421),(24,76473192162263870942642204),(25,140749769637916),(26,9482680420458892410982),(27,7748752016770491319457928920629279),(29,121510733455388),(30,1153060605109936172),(31,626443905977025169173282299989),(32,1384600),(34,125908511531156),(36,92366023991320),(38,70125667449931523448709217),(40,1053963273715228882),(44,36876591344227135217229874),(45,954847239279657000),(46,689120570365485092),(47,125907370279014),(49,100067705274396),(50,12544200349672429297683),(51,1026904284970950680),(52,5111697096845005091786867509272601),(53,140748763349032),(55,1900670),(56,12147949608),(57,1900640),(58,125907236061286),(59,12282151056),(60,139105066483736),(62,125906229174374),(63,819747501359145000),(64,8560320698775344799788),(70,842273745900716076),(72,842273745900724268),(73,38386973832974676332380189),(74,38387896242244754692784178),(75,38388006922709194332610601),(79,2105470),(84,426028),(85,130857052069990),(91,12544200349672429494291),(95,974901),(102,99515802738716),(103,117107988783132),(104,4686036001304657371177),(105,64380908375745644525223960),(107,139103053651996),(108,121510330736668),(110,12685058076),(111,99515802624028),(112,117107988668444),(118,9445872513898264363036),(120,10805780508),(127,12080046121),(128,572025879065829424),(129,29319661241958691688972317),(130,140754468823084),(133,314474552304946820048654467092),(137,98964570120217),(140,1153060608667131932),(141,117112149655684),(143,125908376952995),(146,1463728159052103746),(155,14362927207),(162,125905424130092),(185,115464000900497403604779039),(190,4686036001307274682409),(196,1062975418288357420),(199,12819292304),(202,15369789542),(204,7464199113597291759225160383840262),(222,9335106465116073459736),(233,12282306662),(245,99515734900764),(276,1474612),(277,139100503080984),(278,1908838),(284,96768365895717),(286,4686035998007800078361),(295,14430036070),(297,572025879065829414),(299,14020088513050138386517),(307,8377209638795363132254274714263637),(309,140750038966316),(333,16979927193),(339,64684468149412624524836967),(350,11879653420),(361,973128469113632278444939690020),(369,1135007169977425961),(402,139104127393836),(406,130307497500716),(413,139104060407852),(415,1744998),(416,9445872497405521985580),(419,17181638758),(424,855787294636113964),(425,1777760),(445,2105440),(452,109412279795844),(453,129203489095812),(459,1459221259950268420),(464,96),(468,21878194247),(485,262470491963644309505084358662),(508,16980090924),(518,12986944727638819971089),(526,819738698622246936),(539,2097254),(547,309521886043736398336889167897),(549,17181122662),(560,2072678),(579,116558433779765),(601,15237834833443074924645),(603,8032705742153564118512365650313222),(605,102762421346443917250895892),(644,572025879065370665),(652,137454658732236),(668,1711437685778554909),(706,13134568224772870971428),(748,572025878663061589),(806,1876183),(807,124826276785104381853261853),(846,37783433323425291303297065),(862,3514709),(873,119989614136321549866778630),(875,572025879065829412),(885,37783433354926297895436300),(886,3547437),(899,3383611),(910,100067638968345),(915,954846687443263509),(920,3449173),(929,3481969),(939,3514721),(943,3449189),(954,963859390498111574),(976,3383679),(1050,12483289211),(1085,102266795630643),(1086,15237830327094399754299),(1133,1053962173263577112),(1158,208915598770235),(1163,3481957),(1168,1053962173263708200),(1169,3383655),(1177,127554691563665),(1193,38387896264763852340985897),(1223,51082724260942368998072344),(1246,2072808),(1254,1711436584387452957),(1269,13134644787066249322537),(1271,126035128867289459990429732),(1272,2072745),(1274,13577375654783514107984),(1276,64685353525544478472675368),(1279,208915733127276),(1309,125906699329705),(1314,2072789),(1320,1612358492500041798),(1326,9445872497403911159852),(1340,943348697831724533325943808089),(1343,55313042184290300435554389),(1349,1387141124380196884),(1405,8449581680389763965064),(1406,1134990677303025705),(1407,1720444884832018494),(1418,12544222866021097381913),(1434,1603340298196131876),(1436,1720444884832018526),(1437,1720444884563222575),(1465,1657439569220305000),(1503,1153060607526346940),(1505,125906699329699),(1514,120960709206212),(1525,9297983254902872915992),(1527,106390084249006641569308697),(1528,120960574963860),(1530,117108189233176),(1543,1876181),(1552,138552760303656),(1553,120960709206164),(1573,1603350193733672996),(1578,141301472264276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401418 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8e01f826b1069 0x3a013c29b11d1 0x3a00cc0270032 0x211441d86a50046) (w 0x1400580070032 0x1d7c11c8c4a8033 0x1431f82570f32 0x1c2d9800b057a)) (q (w 0x16c00f89fe8047 0x14a42be80230f9e 0x16cc002800b0c7e 0x8e0078019000e) (w 0x144c05b86d3096d 0x2bfc59c8c4b0bfa 0x1d5c4fa85e114f2 0x1e84398875f0e86))) (q (q (w 0x1e6c3ce8049001e 0x12f412b87930f32 0x20cc3db883b0b66 0x8a400c863f0046) (w 0x2c003810f0002 0x35c0184019800a 0x2c00081128047 0x644f88809000a)) (q (w 0x6c08c8920804f 0x6e082802b0caa 0x6c0c9809300d5 0x20ec3f682290d4a) (w 0x2c0138009108a 0x263a00dc019000a 0x2c00080050226 0x9c08987fe804f)))) (q (q (q (w 0x2c00080190036 0x240084027800a 0x460028019004e 0x200cc11b00a1) (w 0x441d040278016 0x17400240298872 0x2c000822903a2 0xefa015c0070052)) (q (w 0x2ac12785db16e6 0x149c1338801090a 0x1d7c4f58585045a 0xe3c3c987990ef6) (w 0x16cc34e825713de 0x1431f802b00ce 0x8a40e883a1097a 0x1c014800b0002))) (q (q (w 0xa400082290602 0xb8c00d40298016 0x8a41d084390052 0x6f2015c00b0002) (w 0x5400b8a5d04d6 0x6a018c6a5020a 0x10e41d0802905f6 0xe600580010452)) (q (w 0x1c3f9803f0895 0xc432586a50742 0xe4002800b0056 0x2c00082290602) (w 0xe8421c80290036 0x1c53f8bea8063 0xe601483a1000a 0xe4096804b00ed))))) (q (q (q (q (w 0xa440480f10936 0x2c01880330d4a 0x1a940148809001e 0xc0400580310066) (w 0x6c00580010452 0xc61d084390052 0xa400d826b0839 0x2c00082290742)) (q (w 0xce21c802b0d4a 0x10341e582fb0f85 0x192c25f80590976 0x1bec3ab86bd0c9e) (w 0x2cec43d870702e6 0x1405f86f50f42 0x2a2c37c8917166a 0xc40618033002e))) (q (q (w 0x411481d10b06 0x10e4014801b0016 0xd1a01cc0070742 0x11cc38c83a914a2) (w 0x245c01c887d05a6 0x1bd437c89230c9e 0x21ec3258a8b0206 0xac3528033002e)) (q (w 0x160c0e880bf000a 0x10e4014801b000e 0x8a401880c30742 0x232015c00b0002) (w 0x12cc00740338122 0xcc00b864b000e 0x2a2c37a80050016 0x7444048033002e)))) (q (q (q (w 0xe8421c80290036 0x8a401880c3000e 0x5e015800b0002 0x5c352803d0455) (w 0x8a4180800b0056 0xa400d800b0002 0x1ffa00bc3a10872 0x6e00b800f067e)) (q (w 0xa647480031011 0xae44280030fe5 0xc63e780030f5d 0x31541a081050045) (w 0x8e33280170016 0x1e407640338006 0x5401180330d4a 0x3c3ff40238016))) (q (q (w 0x8a404b80108073 0x2c00280070002 0x5c44288e90742 0x10e00d8003007f) (w 0x13dc04a842117e1 0x12b40698c231002 0x15f400f8667121a 0x8a416380970b66)) (q (w 0x1ebc294800b0002 0xe84002863f000e 0xfc02188090fe6 0x8a2011c0230036) (w 0x14003800102fa 0x5c474803f8016 0xb9c00d801700b6 0x2fd2021c0030046)))))) (q (q (q (q (q (w 0x202400b87ff007e 0x8aa00dc01b0086 0x6e011801b0066 0x400281130741) (w 0x7a00dc00b0036 0xc431f85390b66 0x5c00582fd0052 0x141d085290036)) (q (w 0xcea00fc0070afa 0x8e005832509be 0x41401182fd11b5 0x7c35283f9177e) (w 0x8a417d80030016 0xaa001c33f004e 0xe8401380030226 0x3fa001c005002e))) (q (q (w 0xc00888850002 0xe00b83a10016 0x1d0c3ab80370331 0xb41408a790f42) (w 0x16cc3c9879b0f3a 0x130c29c810104a6 0x15f45228c210c7e 0xe84003833f0bc2)) (q (w 0x411480bf0036 0x8a200dc00b000a 0x6c00580010602 0x1c36b8028803f) (w 0x74400f8005002e 0x2c00082290036 0x6e522833f000e 0xe8400883010071)))) (q (q (q (w 0x5c00d80010452 0x1b5c002401f8016 0x8a41d0801103a2 0x1c005801b0002) (w 0xf42434005803e 0x8a400288e918aa 0x2c001801b0002 0x162a08003802e)) (q (w 0xa003c58f0005 0xe74001400b8b26 0x5e1cd80028023 0xa00dc1ef0005) (w 0x157c001401f8a6a 0x9e19680028047 0xa002c005072d 0x193400140299476))) (q (q (w 0xb65e180028057 0xa018cafb0005 0x1d400140218042 0xde0ca80028067) (w 0xa01cc1890005 0x47c001403d981e 0x10e03e8002807f 0xa024c0810005)) (q (w 0x114001404b828a 0xe02f8002808b 0xa200bc0170045 0x16ec01c402381ba) (w 0xcfc24340398b52 0x1fcc17d87ec809f 0xec431b40518e3a 0x142001c0330006))))) (q (q (q (q (w 0xce00782290082 0xd2028c0cd05bd 0x18dc028838b0712 0xdc06e8437005a) (w 0xcc01ac043045a 0xe11680028067 0x202201bc5d91001 0xc0440040438226)) (q (w 0x10c2ec89f900b3 0x8a4007802b009e 0xdec04f81d3067e 0xd4019822d0c66) (w 0x23cc0c980928067 0x13c25f810b1012 0xac00187270382 0x8a4019833f001e))) (q (q (w 0x11cc319809f06a6 0x23a201ac22d0c6e 0xd4c019833f005e 0x8b4319809f0c6e) (w 0x492017c02b001e 0x109427d80050026 0x2c540328bef088e 0x22b440087d304ca)) (q (w 0x15c37687310eae 0x1e742ec805300aa 0x2734375879f0f32 0x3c00080390c7e) (w 0x1a44044005897e 0xabc01784bf000a 0xc0e0801b0012 0x4019800f0056)))) (q (q (q (w 0x11cc319809f06a6 0x118411680350c6e 0x186c00f85188007 0x2c0138016800b) (w 0x741a8400f8096 0x8fc4998213031e 0x5400582bd0096 0x1402483888017)) (q (w 0x36401d80e1019e 0x1c09b8bd5008a 0x132002c0030022 0x123c0028021001e) (w 0x1fca002c0070022 0x10403f82fb0602 0x121c1808036801f 0xac007800b13f2))) (q (q (w 0x1602180050452 0xf5c1ec80d90031 0xc4026803f008e 0x1c008848f0042) (w 0x142402089f88017 0x1401581370016 0x1c03780430006 0x13dc06f8774800b)) (q (w 0x18fc1a2895303d6 0xc15785bb01a2 0x401180630012 0x37401680510056) (w 0xa9a000c00700de 0x22005c0030052 0x8c031800115fa 0x1406e802b0016))))))) (q (q (w 0x6012800700e6 0x1ba001c5090005 0x1c015804113f2 0x17643ff4005807a) (w 0xac02c806f047a 0x4003803d000a 0x1bc0018070800b 0x1c00282290152)) (q (w 0xac006806e8007 0x2ec25f8193000e 0xc404803d11d2 0x26f41d080250002) (w 0xe 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  intro h28 h30 h56 h58 h64 h89 h92 h96 h100 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401418 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2253,(R Z3232 u64 64)⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,(R u28 Z1408 28),Z2404,Z3574⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1672 1) 37),(R u56 Z2654 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3973,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,Z2064,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,(R u71 Z1175 71),Z2299,(R u96 Z3300 96)⟩,⟨Z583,(R u96 Z1529 96),Z2483,Z3661⟩,⟨Z795,(R u100 Z1754 100),(R u101 Z2742 101),Z3880⟩⟩,⟨⟨⟨Z179,Z3993,Z179,Z179⟩,(R Z1020 u92 92),(R Z2140 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z457,Z4101,Z457,Z457⟩,(R u96 Z1222 96),Z2344,Z3351⟩,⟨Z628,Z1546,Z2541,Z3724⟩,⟨Z864,(R u100 Z1866 100),Z2771,Z3904⟩⟩,⟨⟨⟨Z290,Z4016,Z290,Z290⟩,Z1076,Z2194,(R u121 Z3150 121)⟩,⟨⟨Z484,Z4132,Z484,Z484⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2373,Z3486⟩,⟨Z691,(R u96 Z1589 96),Z2594,Z3780⟩,⟨Z895,(R u101 Z1899 101),(R u56 Z2811 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),(R u124 Z2259 124),(R Z3236 u64 64)⟩,⟨⟨Z540,Z4167,Z540,Z540⟩,(R Z1469 u30 30),Z2434,Z3596⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),(R u124 (R u100 Z2681 100) 124),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z971,(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z422 65),Z4085,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u56 Z1186 56),(R u101 Z2311 101),(R u124 (R u96 Z3309 96) 124)⟩,⟨(R Z595 u92 92),Z1533,(R u57 Z2490 57),Z3677⟩,⟨(R u96 Z801 96),(R Z1787 u36 36),Z2753,Z3884⟩⟩,⟨⟨⟨Z184,Z3999,Z184,Z184⟩,Z1027,Z2148,(R u57 Z3117 57)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R u57 Z1242 57),Z2349,Z3384⟩,⟨(R Z646 u69 69),Z1569,Z2560,Z3754⟩,⟨Z873,(R u100 Z1870 100),Z2788,Z3908⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4023,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1102 u30 30),(R Z2217 u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,(R u28 Z1346 28),Z2377,Z3530⟩,⟨Z704,(R u96 Z1641 96),Z2619,Z3786⟩,⟨Z902,(R u37 Z1906 37),Z2850,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),(R u100 Z2264 100),(R Z3258 u123 123)⟩,⟨Z547,Z1493,Z2440,Z3613⟩,⟨Z759,Z1729,(R u124 Z2688 124),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R u121 Z2100 121),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z444,Z4089,Z444,Z444⟩,(R u56 Z1198 56),Z2332,Z3321⟩,⟨Z599,(R u96 Z1538 96),(R u57 Z2503 57),Z3710⟩,⟨Z811,(R u100 Z1846 100),Z2760,Z3896⟩⟩,⟨⟨⟨Z188,Z4006,Z188,Z188⟩,(R Z1049 u5 5),(R Z2164 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z476,Z4120,Z476,Z476⟩,(R u57 Z1253 57),Z2362,Z3410⟩,⟨Z654,(R u96 Z1580 96),(R Z2566 u58 58),Z3759⟩,⟨Z879,(R u37 (R Z1888 u5 5) 37),Z2799,Z3922⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1109,(R Z2222 u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2382,Z3546⟩,⟨(R u7 Z719 7),(R u96 Z1652 96),(R Z2641 u123 123),Z3792⟩,⟨Z906,(R u101 Z1932 101),(R u56 Z2862 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3967,(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,(R Z2033 u36 36),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R u124 Z2268 124),(R u124 Z3291 124)⟩,⟨Z568,(R Z1498 u89 89),(R Z2460 u64 64),Z3644⟩,⟨(R Z779 u32 32),(R u100 Z1749 100),(R u101 Z2729 101),Z3876⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1002,Z2117,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z452,Z4093,Z452,Z452⟩,(R u96 Z1210 96),Z2339,Z3333⟩,⟨Z609,(R u96 Z1542 96),(R u121 Z2525 121),Z3718⟩,⟨(R u65 Z847 65),(R u100 Z1854 100),(R u56 Z2767 56),Z3900⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1060,(R Z2169 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z480,Z4128,Z480,Z480⟩,(R u28 Z1302 28),Z2368,Z3449⟩,⟨Z680,(R u96 Z1584 96),(R Z2588 u122 122),Z3763⟩,⟨Z884,(R u101 Z1892 101),(R Z2805 u120 120),Z3926⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4033,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1124,Z2230,(R Z3209 u122 122)⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,(R (R Z1393 u89 89) u123 123),Z2389,Z3568⟩,⟨(R u7 Z725 7),(R u96 Z1656 96),(R Z2646 u123 123),Z3826⟩,⟨Z911,(R u101 Z1939 101),(R u56 Z2875 56),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),(R u124 Z2255 124),(R Z3233 u64 64)⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,(R (R (R u28 Z1416 28) u32 32) u60 60),Z2411,Z3575⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),(R u56 Z2660 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,Z966,(R u57 Z2067 57),(R u57 Z3010 57)⟩,⟨⟨Z410,Z4063,Z410,Z410⟩,Z1177,(R u101 Z2304 101),(R u124 Z3302 124)⟩,⟨Z585,(R u96 Z1530 96),Z2485,Z3663⟩,⟨(R u96 Z796 96),Z1758,(R u101 Z2745 101),Z3881⟩⟩,⟨⟨⟨Z181,Z3994,Z181,Z181⟩,(R Z1021 u92 92),(R Z2141 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,(R u96 Z1225 96),Z2345,Z3372⟩,⟨Z631,Z1553,Z2544,Z3733⟩,⟨Z866,(R u100 Z1867 100),Z2772,Z3905⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,Z1077,Z2197,Z3155⟩,⟨⟨Z485,Z4133,Z485,Z485⟩,(R (R Z1339 u89 89) u122 122),Z2374,Z3501⟩,⟨Z699,Z1598,Z2615,Z3782⟩,⟨Z897,(R u101 Z1901 101),(R u56 Z2813 56),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z344 7),Z4044,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),(R u100 Z2260 100),Z3240⟩,⟨Z541,(R Z1470 u30 30),Z2435,Z3610⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1703 65) 101),(R u124 Z2682 124),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z972 28),(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1189 56),Z2325,Z3317⟩,⟨(R Z596 u92 92),Z1534,(R u57 Z2493 57),Z3689⟩,⟨(R u96 Z803 96),(R Z1788 u36 36),(R u56 Z2754 56),Z3885⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4000,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1028,Z2152,(R u57 Z3118 57)⟩,⟨⟨Z470,Z4117,Z470,Z470⟩,(R u57 Z1244 57),Z2358,Z3385⟩,⟨(R Z647 u69 69),Z1571,(R Z2562 u58 58),Z3756⟩,⟨Z875,(R u37 Z1873 37),Z2796,Z3914⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4024,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1103,(R Z2219 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z490,Z4139,Z490,Z490⟩,(R u28 Z1347 28),Z2378,Z3531⟩,⟨(R u7 Z710 7),(R u96 Z1642 96),Z2620,Z3787⟩,⟨Z903,(R u37 Z1909 37),(R Z2853 u120 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3963,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,(R u56 Z2025 56),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z4052,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),(R u124 Z2265 124),(R Z3259 u123 123)⟩,⟨(R u28 Z549 28),(R Z1494 u89 89),Z2444,Z3620⟩,⟨Z771,Z1732,(R u100 Z2689 100),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,(R u121 Z2102 121),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z446,Z4090,Z446,Z446⟩,(R u56 Z1201 56),Z2333,Z3322⟩,⟨Z602,(R u96 Z1539 96),(R u121 Z2516 121),Z3712⟩,⟨Z833,(R u100 Z1850 100),(R u56 Z2764 56),Z3897⟩⟩,⟨⟨⟨Z261,Z4007,Z261,Z261⟩,Z1051,(R Z2166 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z477,Z4121,Z477,Z477⟩,(R u57 Z1254 57),Z2365,Z3433⟩,⟨(R Z675 u30 30),(R u96 Z1581 96),(R Z2567 u58 58),Z3760⟩,⟨Z880,(R u101 Z1889 101),(R Z2801 u120 120),Z3923⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1114,Z2223,Z3187⟩,⟨⟨Z503,Z4145,Z503,Z503⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2383,Z3548⟩,⟨(R u7 Z720 7),(R u96 (R Z1653 u92 92) 96),(R Z2642 u123 123),Z3801⟩,⟨Z907,(R u101 Z1933 101),(R u56 Z2863 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,(R u100 Z2048 100),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),(R u124 (R u100 Z2269 100) 124),(R u96 Z3294 96)⟩,⟨Z573,(R Z1499 u89 89),(R Z2461 u64 64),Z3645⟩,⟨(R u96 Z787 96),(R u100 Z1750 100),(R u101 Z2732 101),Z3877⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,Z1009,Z2132,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z453,Z4094,Z453,Z453⟩,(R u96 Z1213 96),Z2340,Z3335⟩,⟨Z618,Z1543,(R u121 Z2529 121),Z3719⟩,⟨(R u65 Z849 65),(R u100 Z1860 100),(R u56 Z2768 56),Z3901⟩⟩,⟨⟨⟨Z285,Z4011,Z285,Z285⟩,Z1067,Z2170,(R u121 Z3143 121)⟩,⟨⟨Z481,Z4129,Z481,Z481⟩,(R (R Z1313 u30 30) u58 58),Z2370,Z3455⟩,⟨Z682,(R u96 Z1585 96),(R Z2589 u122 122),Z3775⟩,⟨Z891,(R u101 Z1895 101),Z2806,Z3927⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,Z2236,(R Z3210 u122 122)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,(R u28 Z1396 28),Z2392,Z3569⟩,⟨(R u71 Z733 71),(R u96 (R Z1657 u92 92) 96),Z2647,Z3827⟩,⟨Z913,(R u101 Z1940 101),(R (R u56 Z2880 56) u64 64),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z337 7),Z4041,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1139 7),(R u124 (R u100 Z2257 100) 124),(R Z3234 u64 64)⟩,⟨⟨Z535,Z4160,Z535,Z535⟩,(R (R (R u28 Z1419 28) u32 32) u60 60),Z2430,Z3585⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),(R u124 Z2675 124),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u57 Z2070 57),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z415 65),Z4064,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,(R u101 Z2307 101),(R u124 (R u96 Z3303 96) 124)⟩,⟨(R Z593 u92 92),Z1531,Z2486,Z3665⟩,⟨(R u96 Z798 96),Z1763,(R u101 Z2746 101),Z3882⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3997,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1022 u92 92),(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R Z1231 u120 120),Z2346,Z3373⟩,⟨Z635,Z1566,Z2547,Z3739⟩,⟨Z868,(R u100 Z1868 100),Z2784,Z3906⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4018,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1098 u30 30),Z2200,Z3158⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,(R (R Z1340 u92 92) u122 122),Z2375,Z3515⟩,⟨Z701,Z1605,Z2616,Z3783⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),(R u56 Z2815 56),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z361 71),Z4045,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R u124 Z2261 124),Z3246⟩,⟨Z545,Z1487,Z2436,Z3611⟩,⟨Z754,(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3981,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z975 28),(R u121 Z2093 121),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z428 65),Z4087,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1194,Z2329,Z3318⟩,⟨(R Z597 u92 92),Z1535,(R u57 Z2497 57),Z3707⟩,⟨(R u96 Z804 96),(R u100 Z1799 100),(R u56 Z2755 56),Z3886⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4001,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1030,Z2156,(R u57 Z3123 57)⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R u57 Z1245 57),Z2359,Z3386⟩,⟨(R Z651 u69 69),Z1572,(R Z2563 u58 58),Z3757⟩,⟨Z877,(R u37 Z1879 37),Z2797,Z3920⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4025,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1105,(R Z2220 u123 123),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,Z1367,Z2379,Z3534⟩,⟨(R u7 Z713 7),(R u96 Z1647 96),Z2621,Z3789⟩,⟨Z904,(R u37 Z1912 37),(R Z2855 u120 120),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u56 Z2027 56),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),Z4054,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),(R u124 (R u100 Z2266 100) 124),(R Z3260 u123 123)⟩,⟨(R u28 Z552 28),(R Z1495 u89 89),(R Z2456 u64 64),Z3632⟩,⟨Z773,(R Z1734 u36 36),(R u124 (R u100 Z2693 100) 124),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u121 Z2106 121),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z447,Z4091,Z447,Z447⟩,(R Z1203 u32 32),Z2335,Z3327⟩,⟨Z605,(R u96 Z1540 96),(R u121 Z2519 121),Z3713⟩,⟨(R u65 Z840 65),(R u100 Z1852 100),(R u56 Z2765 56),Z3898⟩⟩,⟨⟨⟨Z264,Z4008,Z264,Z264⟩,Z1054,(R Z2167 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,Z1288,Z2366,Z3439⟩,⟨(R Z678 u30 30),(R u96 Z1582 96),Z2580,Z3761⟩,⟨Z881,(R u101 Z1890 101),(R Z2802 u120 120),Z3924⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4029,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1115,Z2224,(R Z3206 u122 122)⟩,⟨⟨Z509,Z4146,Z509,Z509⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2385,Z3563⟩,⟨(R u7 Z722 7),(R u96 (R Z1654 u92 92) 96),(R Z2644 u123 123),Z3806⟩,⟨Z908,(R u101 Z1934 101),(R u56 Z2869 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),(R u37 Z2278 37),(R u124 Z3296 124)⟩,⟨Z574,(R u96 Z1527 96),Z2462,Z3647⟩,⟨(R u96 Z790 96),(R u100 Z1752 100),(R u101 Z2736 101),Z3878⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3991,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1017 u92 92),Z2135,Z3105⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R u96 Z1219 96),Z2341,Z3337⟩,⟨(R Z623 u5 5),Z1544,(R u121 Z2532 121),Z3721⟩,⟨(R u65 Z853 65),(R u100 Z1863 100),(R u56 Z2769 56),Z3902⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,(R Z1072 u69 69),Z2191,(R u121 Z3144 121)⟩,⟨⟨Z482,Z4130,Z482,Z482⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2371,Z3458⟩,⟨Z683,(R u96 Z1586 96),(R Z2591 u122 122),Z3776⟩,⟨Z892,(R u101 Z1896 101),(R u56 Z2807 56),Z3928⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4036,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1127,(R u100 Z2251 100),Z3211⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,(R u28 Z1397 28),Z2394,Z3570⟩,⟨(R u71 Z736 71),(R u96 (R Z1658 u92 92) 96),(R u56 Z2648 56),Z3828⟩,⟨Z915,(R u101 Z1941 101),(R (R u56 Z2881 56) u64 64),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z338 7),Z4042,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1143 7),(R u100 Z2258 100),(R Z3235 u64 64)⟩,⟨⟨Z538,Z4161,Z538,Z538⟩,Z1447,Z2432,Z3589⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),(R u100 Z2676 100),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u57 Z2074 57),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z418 65),Z4084,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1183,(R u101 Z2310 101),(R u96 Z3306 96)⟩,⟨Z594,Z1532,Z2488,Z3670⟩,⟨(R u96 Z800 96),Z1765,Z2748,Z3883⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3998,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1025,(R Z2143 u58 58),(R u57 Z3116 57)⟩,⟨⟨Z467,Z4115,Z467,Z467⟩,(R u57 Z1239 57),Z2348,Z3382⟩,⟨Z644,Z1568,Z2551,Z3752⟩,⟨Z871,(R u100 Z1869 100),Z2786,Z3907⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4021,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1099,Z2205,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z487,Z4135,Z487,Z487⟩,Z1341,Z2376,Z3519⟩,⟨Z702,(R u96 Z1636 96),Z2618,Z3784⟩,⟨Z901,Z1905,Z2843,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z4048,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u124 (R u100 Z2263 100) 124),Z3251⟩,⟨Z546,Z1489,Z2437,Z3612⟩,⟨Z758,Z1712,(R u124 (R u100 Z2687 100) 124),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z981 28),(R u121 Z2096 121),(R u124 Z3095 124)⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,(R u56 Z1195 56),Z2330,Z3319⟩,⟨(R Z598 u92 92),(R u96 Z1537 96),(R u57 Z2499 57),Z3708⟩,⟨Z806,Z1817,Z2758,Z3895⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4004,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1032,Z2158,(R u57 Z3124 57)⟩,⟨⟨Z473,Z4119,Z473,Z473⟩,(R u57 Z1248 57),Z2361,Z3390⟩,⟨Z652,(R Z1574 u32 32),(R Z2565 u58 58),Z3758⟩,⟨Z878,(R u37 Z1880 37),Z2798,Z3921⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1107,(R Z2221 u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,(R (R Z1388 u89 89) u92 92),Z2381,Z3545⟩,⟨(R u7 Z714 7),(R u96 Z1648 96),Z2624,Z3791⟩,⟨Z905,Z1931,(R Z2856 u120 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,(R u56 Z2031 56),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u100 Z2267 100),(R Z3262 u123 123)⟩,⟨(R u28 Z558 28),(R Z1496 u89 89),(R Z2458 u64 64),Z3635⟩,⟨Z776,(R Z1735 u36 36),Z2722,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,Z2112,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z450,Z4092,Z450,Z450⟩,Z1209,Z2336,Z3328⟩,⟨Z606,(R u96 Z1541 96),(R u121 Z2523 121),Z3716⟩,⟨(R u65 Z843 65),(R u100 Z1853 100),(R u56 Z2766 56),Z3899⟩⟩,⟨⟨⟨Z267,Z4009,Z267,Z267⟩,Z1058,(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z479,Z4123,Z479,Z479⟩,Z1296,Z2367,Z3447⟩,⟨Z679,(R u96 Z1583 96),Z2583,Z3762⟩,⟨Z882,(R u101 Z1891 101),(R Z2803 u120 120),Z3925⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4032,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1123,Z2227,(R Z3207 u122 122)⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,(R (R Z1392 u92 92) u123 123),Z2388,Z3566⟩,⟨(R u7 Z723 7),(R u96 (R Z1655 u92 92) 96),(R Z2645 u123 123),Z3823⟩,⟨Z910,(R u101 Z1937 101),(R u56 Z2871 56),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3972,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R Z2061 u120 120),(R u121 Z2942 121)⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,(R u71 Z1174 71),(R u37 Z2287 37),(R u124 (R u96 Z3297 96) 124)⟩,⟨Z576,(R u96 Z1528 96),Z2474,Z3651⟩,⟨(R u96 Z794 96),(R u100 Z1753 100),(R u101 Z2740 101),Z3879⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R Z1018 u92 92),(R Z2138 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z456,Z4100,Z456,Z456⟩,Z1220,Z2342,Z3339⟩,⟨(R Z625 u5 5),Z1545,Z2537,Z3722⟩,⟨(R Z859 u89 89),(R u100 Z1865 100),Z2770,Z3903⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,(R Z1075 u69 69),Z2193,(R u121 Z3149 121)⟩,⟨⟨Z483,Z4131,Z483,Z483⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2372,Z3469⟩,⟨Z685,(R u96 Z1588 96),(R Z2593 u122 122),Z3778⟩,⟨Z894,(R u101 Z1898 101),(R u56 Z2808 56),Z3929⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u124 Z2252 124),Z3231⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R u28 Z1402 28),Z2401,Z3572⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2651,Z3829⟩,⟨Z917,Z1957,(R (R u56 Z2883 56) u64 64),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
