import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 24741763391493) (lf 125358687682646) (lf 24741763391493) (lf 24741763391493)) (lf 1614019) (lf 15504023779)) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160357) (lf 12175328519692063703106) (lf 1049465172316979368)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 46734814781461) (lf 2007251)) (node (node (lf 981886983952621714) (lf 12214362166) (lf 981886983952621714) (lf 981886983952621714)) (lf 833265998702641304) (lf 6241869907) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 125907840344261) (lf 128108474425541)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 7315497029) (lf 59930565189677)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125460) (lf 9003002017000365523092) (lf 2023543)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (lf 33539064438813) (lf 51133398294557) (lf 3260687))) (node (node (node (lf 581639) (lf 3178841) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 8486430125394151096454) (lf 108203214782563847118569510)) (node (node (lf 5570224147) (lf 12482723847) (lf 5570224147) (lf 5570224147)) (lf 90673421238059478307602444) (lf 1712335) (lf 16040943847)) (node (node (lf 7896026205551489900678) (lf 15033761832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9002857885867424759956) (lf 9076798002144061571270) (lf 1007707)) (node (node (lf 1843359) (lf 15301640259) (lf 1843359) (lf 1843359)) (lf 12684992669) (lf 995415378645057692) (lf 3391779))) (node (node (node (lf 92918464454789) (lf 3539301) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 119310502125705) (lf 7047274537)) (node (node (lf 46732801122323) (lf 15435874311) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 5839167571) (lf 15973810384)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 5973286937) (lf 140204578693311)) (node (node (lf 12013838499) (lf 14362001487) (lf 12013838499) (lf 12013838499)) (lf 105015911309487) (lf 123710025212113) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 55528088969221) (lf 15436873830) (lf 55528088969221) (lf 55528088969221)) (lf 1613893) (lf 15504007331)) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (lf 1044928033423917192) (lf 1925325) (lf 7181459499)) (node (node (lf 117110136316053) (lf 17046896664) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 12544200349672429731860) (lf 2023635)) (node (node (lf 10478164998020038606860) (lf 13893025846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 94905178115550791936065562) (lf 6107586587) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 125908377247941) (lf 9003074085041039229124)) (node (node (lf 5435957257) (lf 10200743943) (lf 5435957257) (lf 5435957257)) (lf 129205167055019) (lf 14027432077) (lf 7315497005)) (node (node (lf 84023517438318590189256710) (lf 17046929436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973740197) (lf 48934106587159) (lf 7986798679)) (node (node (lf 1564831) (lf 126456320278586) (lf 1564831) (lf 1564831)) (lf 4094074925) (lf 6241755165) (lf 3178773))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 40136939708425) (lf 135805726941383)) (node (node (lf 12013707411) (lf 13422878792) (lf 12013707411) (lf 12013707411)) (lf 846771849111306380) (lf 1712209) (lf 16040911023)) (node (node (lf 48929945346057) (lf 98967589650476) (lf 48929945346057) (lf 48929945346057)) (lf 1499191) (lf 9076798002144061472918) (lf 17114816747)) (node (node (lf 1843357) (lf 2080835) (lf 1843357) (lf 1843357)) (lf 34638576148511) (lf 123710025195735) (lf 3408169))) (node (node (node (lf 92919001391241) (lf 3457383) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 29138736029701) (lf 85772107743256) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 5839151123) (lf 974931)) (node (node (lf 50031738707987) (lf 12080144436) (lf 50031738707987) (lf 50031738707987)) (lf 9076653869361651826838) (lf 119311441764505) (lf 1148555360443547838)) (node (node (lf 15235080355) (lf 15301640271) (lf 15235080355) (lf 15235080355)) (lf 140200551833775) (lf 15101321425) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 17047535718) (lf 55528894275589) (lf 55528894275589)) (lf 46734143692805) (lf 55531981545509)) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 1925315) (lf 16846266603)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 117112149942421) (lf 2056371)) (node (node (lf 14832345243) (lf 125356540198966) (lf 14832345243) (lf 14832345243)) (lf 9224227824150620029082) (lf 16846135515) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 8412670172895966150788) (lf 9003074083391570215076)) (node (node (lf 1187977) (lf 11274616839) (lf 1187977) (lf 1187977)) (lf 1053944579064422562) (lf 15906611405) (lf 130307900350637)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 103367511432038939215151126) (lf 17114783959)) (node (node (lf 14966579355) (lf 647235) (lf 14966579355) (lf 14966579355)) (lf 12685107381) (lf 121510733455517) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707747) (lf 57729259970569) (lf 9076843046387410583718)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 1062952877763625100) (lf 14027432137) (lf 140203773452463)) (node (node (lf 1261056275853262856) (lf 13087637548) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 11437260579116744491030) (lf 5973401685) (lf 16846119099)) (node (node (lf 1843345) (lf 116561655005256) (lf 1843345) (lf 1843345)) (lf 12819325103) (lf 123710025162911) (lf 3522861))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112224777) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (lf 26941189365801) (lf 14698586323) (lf 1007667)) (node (node (lf 102814874558611) (lf 13893009460) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 123709622493385) (lf 3162371)) (node (node (lf 1351717) (lf 2080847) (lf 1351717) (lf 1351717)) (lf 1564857) (lf 1013431976714764496) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 97926090784102505085681668) (lf 13134568226422340206628)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 5436448837) (lf 16040943787)) (node (node (lf 30238247673875) (lf 109961632350236) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 9003002018649834406084) (lf 9224480056518695862450)) (node (node (lf 2080595991) (lf 13087752250) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 14967070875) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (lf 8412526037914533249156) (lf 98531217785703672605851654) (lf 56631493189671)) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (lf 59926672416805) (lf 663631) (lf 130307497500845)) (node (node (lf 118209782145171) (lf 11274936360) (lf 118209782145171) (lf 118209782145171)) (lf 134702859460773) (lf 122610110882003) (lf 16577650871)) (node (node (lf 1302685) (lf 14362001475) (lf 1302685) (lf 1302685)) (lf 103916399665309) (lf 121510330736797) (lf 3244315))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 99135754527527676485861384) (lf 7047274597)) (node (node (lf 29138736029715) (lf 1835015) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 14027399313) (lf 130857723298000)) (node (node (lf 14563877015) (lf 116559775957036) (lf 14563877015) (lf 14563877015)) (lf 11437512784544503480342) (lf 5973401625) (lf 761917)) (node (node (lf 6644129827) (lf 126457259802696) (lf 6644129827) (lf 6644129827)) (lf 12819292319) (lf 140202699579551) (lf 3391797))) (node (node (node (lf 24740957888517) (lf 3309935) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331913224) (lf 745551) (lf 15638241481)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 14698569875) (lf 13651140118577370775602)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (lf 12416622761) (lf 1008925627905540248) (lf 3252619)) (node (node (lf 29140078338083) (lf 125358553464916) (lf 29140078338083) (lf 29140078338083)) (lf 565315) (lf 6778806307) (lf 3211583))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 15772459235)) (node (node (lf 918820095555379332) (lf 3424627) (lf 918820095555379332) (lf 918820095555379332)) (lf 128105521160329) (lf 1695949) (lf 1925227)) (node (node (lf 117108525703317) (lf 15033630744) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 51133264076869) (lf 2007219)) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 6241869851) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 129204227498147) (lf 14027432133) (lf 7315742765)) (node (node (lf 47832446984211) (lf 15033663516) (lf 47832446984211) (lf 47832446984211)) (lf 1387137825643986964) (lf 9003002018649834291348) (lf 974951)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 6241869853) (lf 3293455))) (node (node (node (lf 1122439) (lf 3359067) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 8486466157489704943750) (lf 135805726957799)) (node (node (lf 82814444134824463330082835) (lf 12483354682) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739125925) (lf 1695943) (lf 17114718443)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 9002839869819446395028) (lf 8191327264458147414166) (lf 1007675)) (node (node (lf 1286297) (lf 15302418532) (lf 1286297) (lf 1286297)) (lf 851282596235411612) (lf 1008927826794610844) (lf 3522851))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 15944596496389) (lf 15436144742) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 6107603027) (lf 15839592656)) (node (node (lf 32437673631771) (lf 17047060524) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 12691760790363645214744) (lf 140203773386943)) (node (node (lf 15235063971) (lf 14362992726) (lf 15235063971) (lf 15235063971)) (lf 140200551866551) (lf 15101321437) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 2080992) (lf 29140078338053) (lf 29140078338053)) (lf 46734412161093) (lf 15772442787)) (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 1794255) (lf 109412288176133265261609002)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 12544182333624451366932) (lf 2023603)) (node (node (lf 85837127663780156267462668) (lf 116560447045686) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 94905178124557991190806554) (lf 104576584825608357357961242) (lf 3482023))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 125908377182341) (lf 9003074085041039229092)) (node (node (lf 5436219409) (lf 10201653272) (lf 5436219409) (lf 5436219409)) (lf 1053937981860438178) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 84023517546408279781031942) (lf 94569274638376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973740181) (lf 48934106488855) (lf 7986798647)) (node (node (lf 1826975) (lf 17047175226) (lf 1826975) (lf 1826975)) (lf 4094074909) (lf 12839352759550854397980) (lf 3211543))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 48933166964745) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 647175) (lf 10403111059) (lf 10403111059)) (lf 1062952877763674276) (lf 44535388905489) (lf 17114718383)) (node (node (lf 1261021641035644936) (lf 100067101294636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638307680279) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 1253521) (lf 2080963) (lf 1253521) (lf 1253521)) (lf 1432179320012783646) (lf 140202833862875) (lf 3457321))) (node (node (node (lf 110511187435657) (lf 3506535) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 8560226109437932765320) (lf 7047028777)) (node (node (lf 46730922074117) (lf 92369177608216) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 6107586579) (lf 974899)) (node (node (lf 10404368998033204142098) (lf 13087703092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 123709622509769) (lf 1148555359906676926)) (node (node (lf 12013887651) (lf 15302516836) (lf 12013887651) (lf 12013887651)) (lf 140200551833759) (lf 123709890961617) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (lf 88255274414894044026257412) (lf 55530236715013) (lf 59930430971973)) (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 1925339) (lf 15906726059)) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 121510599237829) (lf 1859795)) (node (node (lf 121506572230805) (lf 126456051843126) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150619963546) (lf 14832853147) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 1630279) (lf 9003074085041038983332)) (node (node (lf 14026940553) (lf 11275395112) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 14832738445) (lf 15906676941)) (node (node (lf 118209782161559) (lf 11274838056) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 103367511405016791359471638) (lf 17114783927)) (node (node (lf 12819095703) (lf 1597519) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 123709890928845) (lf 3473689))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 99135754527527676485877828) (lf 9076870068535266164902)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 15101206733) (lf 9372022478413690945710)) (node (node (lf 1261056275853246472) (lf 109962706092076) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 11437512784544503578662) (lf 48934106603545) (lf 1007725)) (node (node (lf 1008893188419813520) (lf 117661166649416) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 12819325087) (lf 140202833862815) (lf 3211569))) (node (node (node (lf 7379382255801213173892) (lf 3211631) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940892388331929636) (lf 647245) (lf 15638257865)) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941055115281) (lf 14295916691) (lf 811091)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 123709622493337) (lf 3187075)) (node (node (lf 24741763391523) (lf 2080975) (lf 24741763391523) (lf 24741763391523)) (lf 1548473) (lf 1859683) (lf 3522875)))) (node (node (node (node (lf 1409359877) (lf 3539273) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 97926681079912863791333380) (lf 13134550210374361710628)) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 47830433718291) (lf 10469629980) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 8117540287063797563540) (lf 16443547861)) (node (node (lf 4228112411) (lf 109963645616186) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 9224371956933029675162) (lf 3162383))) (node (node (node (lf 73735) (lf 3473751) (lf 73735) (lf 73735)) (lf 8412526040113556504708) (lf 98531217821735768159698950) (lf 108203214782563847118798918)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (lf 59926672416781) (lf 647239) (lf 1067481769849749676)) (node (node (lf 118209782210711) (lf 13892911144) (lf 118209782210711) (lf 118209782210711)) (lf 134702859460757) (lf 122610110881991) (lf 206716105719896)) (node (node (lf 15100797085) (lf 14362894422) (lf 15100797085) (lf 15100797085)) (lf 103916399599773) (lf 1008927827197329612) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 1835143) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 15101206673) (lf 15973843176)) (node (node (lf 10268876937) (lf 117659287601196) (lf 10268876937) (lf 10268876937)) (lf 105015777091763) (lf 5973385289) (lf 7315628093)) (node (node (lf 87650737709102135901454371) (lf 17047289928) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325175) (lf 8265145767599913156766) (lf 3424565))) (node (node (node (lf 9887797121270329483268) (lf 3342703) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716168335525) (lf 876623) (lf 15638241449)) (node (node (lf 99516339626131) (lf 10201194520) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 8043744303020015894674) (lf 2023669)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 1008925627771322520) (lf 3260675)) (node (node (lf 55528357404707) (lf 126458065109076) (lf 55528357404707) (lf 55528357404707)) (lf 581699) (lf 7181492323) (lf 3244351))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 29139809902597) (lf 17047404630) (lf 29139809902597) (lf 29139809902597)) (lf 1728707) (lf 15369789603)) (node (node (lf 918828891648401540) (lf 3539315) (lf 918828891648401540) (lf 918828891648401540)) (lf 828755251310133384) (lf 1679555) (lf 7449976939)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 51132995510293) (lf 2056439)) (node (node (lf 51129237069845) (lf 109963377180726) (lf 51129237069845) (lf 51129237069845)) (lf 94905178124558541550665770) (lf 6376087635) (lf 3391749))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 117111478853765) (lf 128108474179749)) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (lf 129205167038635) (lf 14832771277) (lf 7315693645)) (node (node (lf 47832447049751) (lf 125354795368476) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 1761367) (lf 974935)) (node (node (lf 1302683) (lf 15033909306) (lf 1302683) (lf 1302683)) (lf 4094124061) (lf 6241820749) (lf 3326223))) (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 1646665) (lf 131407277777095)) (node (node (lf 10134659219) (lf 1105987) (lf 10134659219) (lf 10134659219)) (lf 130304812884139) (lf 1827023) (lf 16040943791)) (node (node (lf 13745439023113) (lf 126455112319016) (lf 13745439023113) (lf 13745439023113)) (lf 9002857884217955877012) (lf 9076798002144061571222) (lf 8255266875)) (node (node (lf 1286289) (lf 15435874371) (lf 1286289) (lf 1286289)) (lf 1564735) (lf 1826911) (lf 3178789))) (node (node (node (lf 110511187370117) (lf 3408231) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 128107668971721) (lf 7047258185)) (node (node (lf 29139004497941) (lf 2080775) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 5704933395) (lf 1007735)) (node (node (lf 32437539397651) (lf 100067638165556) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651925142) (lf 123709622509781) (lf 1148555360443678942)) (node (node (lf 11476983971) (lf 1835087) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 123710025179345) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 8634112179769926238370)) (node (node (lf 9961593105864873607174) (lf 3424633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044936279962468488) (lf 1925327) (lf 16040960235)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (lf 12148170915) (lf 12544200349672429617172) (lf 2056419)) (node (node (lf 10478164998020038557708) (lf 117659958689846) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 7010609527555859234970) (lf 14967087323) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 7822338331541218279556) (lf 8707908163813707907236)) (node (node (lf 1187981) (lf 10469212167) (lf 1187981) (lf 1187981)) (lf 1053944579064430763) (lf 15906480325) (lf 15906726117)) (node (node (lf 100615582834835) (lf 98967321215016) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 47834326425623) (lf 7986667575)) (node (node (lf 10671579287) (lf 13422362691) (lf 10671579287) (lf 10671579287)) (lf 4094009373) (lf 123709890978005) (lf 3277079))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (lf 88858040197222780681601030) (lf 57729259986953) (lf 9076870068535266394278)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 1062944631225090188) (lf 1513254010252525584) (lf 140203773485287)) (node (node (lf 1261056275853262868) (lf 102266124582956) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 30239992635415) (lf 1777753) (lf 17114816699)) (node (node (lf 15100747921) (lf 13422420040) (lf 15100747921) (lf 15100747921)) (lf 1432179319744348190) (lf 123710025195679) (lf 3522857))) (node (node (node (lf 110512261177481) (lf 3539303) (lf 110512261177481) (lf 110512261177481)) (lf 57727112241161) (lf 8560262138234951729288) (lf 15638257893)) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 123709622509721) (lf 1148553160883421374)) (node (node (lf 15235113123) (lf 15435874383) (lf 15235113123) (lf 15235113123)) (lf 12819341497) (lf 15101305041) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (lf 32438613270563) (lf 1053962173398220994) (lf 16040943843)) (node (node (lf 7822122132367603810436) (lf 10469531676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388627) (lf 119311307415701) (lf 1859763)) (node (node (lf 10537312397) (lf 17047142454) (lf 10537312397) (lf 10537312397)) (lf 9224218816401005428890) (lf 14967070931) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 56630687899719) (lf 1892455)) (node (node (lf 1712273) (lf 11543085063) (lf 1712273) (lf 1712273)) (lf 59926672416811) (lf 15906480269) (lf 15906676909)) (node (node (lf 100615985488019) (lf 13087604776) (lf 100615985488019) (lf 100615985488019)) (lf 134702591025301) (lf 103367511432038939215052822) (lf 16577781975)) (node (node (lf 14966579351) (lf 14227767363) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 123709890928797) (lf 3490073))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 99135754527523827993837576) (lf 9076870067985174806694)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 14027432081) (lf 16040960233)) (node (node (lf 10268893333) (lf 11543371820) (lf 10268893333) (lf 10268893333)) (lf 11437512784544503578646) (lf 5973401673) (lf 893021)) (node (node (lf 1335331) (lf 15034024008) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 140202699612375) (lf 3309873))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (lf 10920940888539839889416) (lf 745549) (lf 15638257833)) (node (node (lf 83418980732527781374738436) (lf 10201096216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1369121227842879504) (lf 14698602707) (lf 811059)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 119311307448473) (lf 3195139)) (node (node (lf 29139809902627) (lf 117661971955796) (lf 29139809902627) (lf 29139809902627)) (lf 12752224440) (lf 6913040483) (lf 3244349)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 97926681115943859833552900) (lf 13134568224772871192612)) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 7315529805) (lf 1941613)) (node (node (lf 30238650343447) (lf 13892812828) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 9003002018649834406036) (lf 16443547829)) (node (node (lf 6375596059) (lf 12482895930) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 1810525) (lf 3211535))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (lf 1368103) (lf 127008023060679) (lf 108203214782563847118798886)) (node (node (lf 5570207763) (lf 12214255623) (lf 5570207763) (lf 5570207763)) (lf 59926403915789) (lf 778319) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 116559507521576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6936804533563976614036) (lf 122610110881943) (lf 2056315)) (node (node (lf 1302681) (lf 1835075) (lf 1302681) (lf 1302681)) (lf 12685058221) (lf 1008927827197329564) (lf 3490077))) (node (node (node (lf 79790579942186610048679940) (lf 3457381) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 119311039013063) (lf 57731273498665)) (node (node (lf 29139004465171) (lf 15301640199) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 8265082710607389065360) (lf 130857723298000)) (node (node (lf 14563877001) (lf 15033794604) (lf 14563877001) (lf 14563877001)) (lf 105015777091751) (lf 48933972287513) (lf 1711434935858593852)) (node (node (lf 11208532131) (lf 14227767375) (lf 11208532131) (lf 11208532131)) (lf 17114325167) (lf 9371954918371161129118) (lf 3473717))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 876611) (lf 128108474212521)) (node (node (lf 117108525670547) (lf 13892780056) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 1744981) (lf 2056437)) (node (node (lf 981871590655615122) (lf 17047126068) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 1794139) (lf 3285391)) (node (node (lf 55528894275619) (lf 17047388244) (lf 55528894275619) (lf 55528894275619)) (lf 680003) (lf 6913024035) (lf 3277119))))) (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 15302656100) (lf 55528894308389) (lf 55528894308389)) (lf 1859779) (lf 15772475619)) (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 1044936279962468516) (lf 1794253) (lf 7449960491)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (lf 3959840803) (lf 12544200349672429731908) (lf 2023651)) (node (node (lf 10478164998020038606868) (lf 12214460470) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 94905178124558541550665754) (lf 6376087579) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 3342667) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063557) (lf 125907571875973) (lf 130307497435301)) (node (node (lf 3288473609) (lf 3383707) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 15906513101) (lf 7315693613)) (node (node (lf 84022336846697872777953286) (lf 126454307012636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136010772) (lf 48934106587207) (lf 974903)) (node (node (lf 1302679) (lf 125356808634426) (lf 1302679) (lf 1302679)) (lf 33538661785629) (lf 6241820701) (lf 3358995))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 48933166964805) (lf 131407143526599)) (node (node (lf 10403094675) (lf 1597575) (lf 10403094675) (lf 10403094675)) (lf 130304812884133) (lf 1958095) (lf 17114718439)) (node (node (lf 48929945346069) (lf 17047027752) (lf 48929945346069) (lf 48929945346069)) (lf 9002857885867424645268) (lf 9076770979996205891734) (lf 8255135803)) (node (node (lf 15100780689) (lf 15436636262) (lf 15100780689) (lf 15100780689)) (lf 34638576148527) (lf 1576312102422429726) (lf 3211559))) (node (node (node (lf 110512261111941) (lf 3424615) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 46731190542357) (lf 2080903) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 6107619411) (lf 974947)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (lf 9076626847213796245654) (lf 119311441764553) (lf 1148555360443678910)) (node (node (lf 12013854883) (lf 1835215) (lf 12013854883) (lf 12013854883)) (lf 140200551866527) (lf 15101321433) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 17047519332) (lf 55528357404677) (lf 55528357404677)) (lf 55531042054213) (lf 1876069)) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (lf 1044936279962452104) (lf 1794243) (lf 15906726115)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 119311307530437) (lf 2056403)) (node (node (lf 10537361549) (lf 15033876534) (lf 10537361549) (lf 10537361549)) (lf 9224227824150620029098) (lf 14832853203) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 8412634141899923931268) (lf 9003056068993060733092)) (node (node (lf 14026940557) (lf 10470088732) (lf 14026940557) (lf 14026940557)) (lf 1053944578930204834) (lf 13758931085) (lf 15906726061)) (node (node (lf 118207768879251) (lf 100066832859176) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 103367511432038939215151174) (lf 17114783975)) (node (node (lf 12819095707) (lf 13423370312) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 123709890977949) (lf 3375385))) (node (node (node (lf 22541666164741) (lf 3342687) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196643) (lf 44535120437257) (lf 8781695141208057757862)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 1062952877763674252) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 10330573011789929414664) (lf 11543273516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307581975) (lf 48934106603593) (lf 16846250171)) (node (node (lf 1843353) (lf 13893173320) (lf 1843353) (lf 1843353)) (lf 12819325111) (lf 140202833862871) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3441003) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 98966247473176) (lf 46731190509573) (lf 46731190509573)) (lf 1071961176664260774) (lf 14430150867) (lf 1007699)) (node (node (lf 120407194837147) (lf 12080242740) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 119311441666201) (lf 9408965512754617893054)) (node (node (lf 8338730055520019054755) (lf 15436734566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564861) (lf 15101272273) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063587) (lf 55531042021381) (lf 13134568226422340206660)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 1679437) (lf 16846282987)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 121510330671253) (lf 1728691)) (node (node (lf 8117414155484147122316) (lf 12482797626) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227823600260169882) (lf 16846151899) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 98530627489893313900199942) (lf 57731273252903)) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (lf 59926403964965) (lf 8707854109071898083468) (lf 15906480301)) (node (node (lf 118208171532435) (lf 109962437656616) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 103367511432038389123694614) (lf 16577781943)) (node (node (lf 14966841503) (lf 14228676692) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 123709890863261) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 15944596496403) (lf 14362402902) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 15101206729) (lf 16040960209)) (node (node (lf 12416393367) (lf 13892943916) (lf 12416393367) (lf 12416393367)) (lf 11437512780695877238806) (lf 48934106505241) (lf 892989)) (node (node (lf 2617548835) (lf 125357748158536) (lf 2617548835) (lf 2617548835)) (lf 12819292335) (lf 140202699612319) (lf 3375413))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929608) (lf 876621) (lf 128108608430249)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 14430134419) (lf 679987)) (node (node (lf 102815008776339) (lf 15033860148) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 1008925627905638600) (lf 3227907)) (node (node (lf 55528088969251) (lf 15034122324) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 7181475939) (lf 3162431)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 117111747322053) (lf 13134568226422339960868)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 129204361732267) (lf 6241755205) (lf 7315742821)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125476) (lf 9002984002601856041108) (lf 16443416757)) (node (node (lf 4228112407) (lf 13893058618) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 6241869909) (lf 3244303))) (node (node (node (lf 319495) (lf 3539287) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 7896134315035445444742) (lf 108203214755541699262988326)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307651620) (lf 909391) (lf 1648378493627121710)) (node (node (lf 7895918115861830975622) (lf 117659019165736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9002857885867424759972) (lf 122609976533143) (lf 1007723)) (node (node (lf 15100797081) (lf 1835203) (lf 15100797081) (lf 15100797081)) (lf 12685058205) (lf 1008927827197264028) (lf 3522845))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 128107668906183) (lf 7047274569)) (node (node (lf 46731190509587) (lf 15301927012) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 1728595) (lf 15973843152)) (node (node (lf 7969822186296669536392) (lf 125355869110316) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 5973385241) (lf 140204578824415)) (node (node (lf 11476967587) (lf 14228774996) (lf 11476967587) (lf 11476967587)) (lf 17114325151) (lf 9371950412022486253726) (lf 3506485))) (node (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160359) (lf 876635) (lf 15638012073)) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 51132995625029) (lf 2007267)) (node (node (lf 981886983952629915) (lf 102266795671606) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416524441) (lf 6376104027) (lf 3293443)) (node (node (lf 29140078370853) (lf 15034138710) (lf 29140078370853) (lf 29140078370853)) (lf 811075) (lf 106993846205060452603936802) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2752509c4230a31 0xd5250ac9ff0aaa 0xd4a50bc5310dee 0x2866123863d0dea) (w 0xaac248c491002d 0x9641464a1b83be 0x6ec0504a1d8cea 0x1d2c24a41bb838e)) (q (w 0x227c3ec41c78e92 0x282510c88b143f 0x227c4454a2387be 0xc3c18780944b) (w 0x28a626d86e0944f 0x1cea515c7890fb5 0x221c4104a2d9116 0x28be00184810eee))) (q (q (w 0xc82518c89f105d 0x13d42a54a3385f2 0x28de43e885c946b 0x1de43bb4a398fba) (w 0x1e723bcc0030eef 0xc04687751132 0x1e40b281631477 0x183251ec18d030e)) (q (w 0x4411b4a3f83c6 0x2cc3714a41800e 0x1f8a521c67b051e 0x229c4314a45914e) (w 0x18f4524c857148f 0x17d410182470c32 0xde41fa4a4b8e56 0x293e5228888949b)))) (q (q (q (w 0x2272528c2291485 0xbec190489d913e 0x29563c6883494a7 0xc8452bca2b1141) (w 0xc7a52cc2fb0eba 0xf6c3b44a5b840e 0x297e35a862a94bb 0x298635a822f0c55)) (q (w 0x1f8439d878f1129 0x29960e880a094c7 0x7140504a678382 0x29ae0f2826494d3) (w 0xea4536c20d063d 0x1dc444b887094df 0xc7a355c0030d56 0x1e0c3d2487183fe))) (q (q (w 0x1e964088783811a 0xd5a538c67b13ad 0x29ce395863d0dea 0x54253ac10f0689) (w 0x169c2844a778096 0x1be253cc55109c2 0x19844ec487f90fe 0x29f60e680a094f7)) (q (w 0x29fe07c84f30a39 0x1ec2540ca550fbd 0x53c541c7d9113e 0xd5c31b8532950b) (w 0x2a262778540950f 0x274a545c78f0fc1 0x16bc24a4a8d8ab2 0x2bc37145b78b6e))))) (q (q (q (q (w 0x18f2547c6b505a2 0x32c09e4a91848e 0x291c4444a93835a 0x1804338864c952b) (w 0x2a66431863c952f 0x1faa446c88f1119 0x223c43347eb8f1e 0xc3c07f834090cf)) (q (w 0x2a7627785469537 0x143e389850f0c5d 0x4fa54fc4090a3d 0x2a861b183670366) (w 0x207a551c4930b7d 0x234240879d1132 0x1f8c45387ae954b 0x2a9e0d8817c8fc7))) (q (q (w 0x2502554c6050c5d 0x29c449b4aab839e 0x2ab60e78a0694e3 0x2abe4cc88c3002d) (w 0x34a42dc88f10b5 0x3e400b4ab189e6 0x234c4ef80a09567 0x2ade3898518956b)) (q (w 0x2ae62fa86590c35 0x222a4dbc9b7002d 0x2af62858abb9462 0xa1255fc37f0509) (w 0x2b0e1108ac186f2 0xd02562cabb0e75 0x10f43284ac781ee 0xeac2d3875c9593)))) (q (q (q (w 0x2b3639885449597 0x1ad4567c4d70dc5 0x1544270850a95a3 0x1814559851e95a7) (w 0x1472559c71b0e26 0xc3419f4ad589e2 0x2b661ea839095af 0x216256dc217067d)) (q (w 0x289442c4add913e 0x1efe3c787be944b 0xa3256fc78b0fb9 0xf5c1b04ae184aa) (w 0xda6385836895c7 0x954571cae307ae 0x217443e883295cb 0xf4e1e980a09067))) (q (q (w 0xb2416584b50105 0x2b9e17c8352896b 0x28e430d4ae98e4e 0x1004201846c95d7) (w 0x1ccc3b34aed802e 0xbe41914aef87b6 0x2bce545832295e3 0x2bd638d84230c5d)) (q (w 0xe5a57bc87d1145 0x1e2c4484af98e9a 0x203643b880c95f7 0xd1257ec6cb0141) (w 0x18043144aff8436 0x2c0e17280a09603 0x142a582c225051d 0x9540504b079502)))))) (q (q (q (q (q (w 0x2c2e1e783649613 0x2c3614681dd051d 0xd92511c3dd1445 0x6a45814b0f87c6) (w 0x694581c391072a 0xf4e1e883d29623 0x1512589c2a10729 0x1cc43b44b158e1e)) (q (w 0x1ccc1b24b178b9e 0x1e363c687bc9633 0x18aa3dec81f0901 0x10f42a5481f8c0a) (w 0x2c7621186289637 0x20c258fc59d0a41 0x2c864508831911e 0x1b82591c2eb0519))) (q (q (w 0x28e418f4b258d96 0xc8437b850a964f 0x114a594c0ed0aba 0x14c2054c4550152) (w 0x16642ee4b2b89c2 0x6bc0bd4b2d8362 0x2cbe2fa8618835f 0x1dce3b9881d0901)) (q (w 0x16cc474855f123d 0x153426985f1039e 0x1b2c1ef8a64903b 0x20740e387650ed2) (w 0x173c48e8917115e 0x1364050481d8e62 0x207640e892294cb 0x1564598c1cf11d1)))) (q (q (q (w 0x1cec40e89211246 0x2cc65988922903b 0x1db240ec81d1251 0x1c842e786c707b6) (w 0x248439189271252 0x207439389110e4a 0x1c343b3481d9246 0x194212846c9667)) (q (w 0x2cde083851e966b 0x1ab459cc6030c51 0x2cf610c862a9677 0x1d9259fc4f10a31) (w 0x17842334b418b96 0x2a2438d84230a32 0x13d42a04b4389de 0x74457e4b458b92))) (q (q (w 0x1b844948b478382 0x135c32b891d115e 0x1b825a4c81d1246 0x2c945334b4b8d8e) (w 0x195c5a58928969b 0x2d2448c865f124e 0x173c3b24b4f903a 0x1d942e7843e96a3)) (q (w 0x1b1c39781c70c96 0x2d3c269892916a7 0x249c33289250c02 0x248c5a489190cbe) (w 0x245c48e881d0cae 0x10ac317481d915e 0x18ba5a4c71b0456 0x2d3e30084230cde))))) (q (q (q (q (w 0x14625aac4f10a41 0x225c3d44b578852 0x3d600180f50ee2 0x1ff63d088770ff9) (w 0x2d661d8830b067d 0x31c5adc59302f9 0x2d7e1d4831e96bb 0x2d8618883cf0721)) (q (w 0xc9a41cc8a71071 0x288418f4b6381da 0x248a5b3c81d16cb 0x198c13a4b69839e) (w 0x91c1394b6b848e 0x1c0c1a34b6d8cba 0xf7c534433d867a 0xd4a1a3c3c107ea))) (q (q (w 0x1942534c72b048e 0x180439a843d0cde 0x6fe0df8a7c96df 0x29f630086711679) (w 0x2cf61cd82fb10e1 0x2dc63ae86ed0c31 0x1e243c588a110ba 0x1ed23c4c7db0fba)) (q (w 0x53444987b590a2 0xb8c0f282b096e7 0x107c2b3851896eb 0xd4a5bbc70f0dfa) (w 0xb425bcc243078e 0x8f431f4b7b8102 0x12043be882296fb 0x80413c477d908a)))) (q (q (q (w 0x211621486309047 0x1b8a5bfc25106c5 0x197c39d4b818cfe 0x2e16391855b1707) (w 0x28425c3c0ed0a15 0x16c0a94b898e46 0xd925c6c55d1717 0x1bcc2854b8f8266)) (q (w 0x4cc2a34b918c36 0x2e5625982d09727 0x2e425cbc5f50c2d 0xe125ccc82f10b2) (w 0x20842404b9b8522 0x2e7639389949043 0x142a5cfc13906cd 0x1b9c374861b1066))) (q (q (w 0x2e643c3888b0e76 0x20ce336862a8f0f 0xcfa5ccc22f0689 0x14225d0c22906f2) (w 0x138455dc73b1576 0x9641b14ba38e4a 0x2e9e444873a974b 0x1b8a5d4ca4f0e75)) (q (w 0x4bc0694bab89a2 0x1e2e3c587ca975b 0x146257dcafb0f95 0x102422a4baf8946) (w 0x2ece08783409763 0xd025b2cb650e75 0x17d431d4bb58212 0x2ee65418152976f))))))) (q (q (q (q (q (q (w 0x1eda3cec79d0119 0x2bdc42e478f8f1e 0x2eee35e86de95ef 0xd525dec4350c7d) (w 0x2a825dfc1210e5a 0x2c842844aa184a2 0x2b7c3e54bc18eba 0x2b7e37b85088f97)) (q (w 0x103c5cb4bc38646 0x294e1cf8a52972f 0x28ea5e2c20715e1 0x2d7a5e3c11d0232) (w 0x1c745d04bc985f2 0x2f2e37785089743 0x2f362fd85fd145d 0x1bd43ae8af70c31))) (q (q (w 0x1c141b14bcf8de2 0x146c380852297a3 0x148e07681528a37 0x147a5e9c3bf0679) (w 0x2f5638f83430e2e 0x1c7c28f87170689 0x2f6606a815297af 0x167443e88a30eb9)) (q (w 0x11842a5485d90ba 0x1c2428c44618a8a 0x2f6e17c83569147 0x2f760a98a830641) (w 0xede18583b70689 0xcf2413c8270901 0x13bc2bc4bdf86f2 0x1b7a5f0c5210a36)))) (q (q (q (w 0x2a042844be38d32 0x56c0394a818642 0x1b8a0adc0b10056 0x1d0c3ae8be58d3a) (w 0x2b961b98ae497cf 0xd6e388835b0ecd 0x2fa639786090e31 0x2fae39786c70c95)) (q (w 0xa323cac8870f29 0x4840a74bed80de 0x2fc61e2835297df 0xa402c8871009) (w 0xc923b8c8970ee2 0xa325f9c2fb073e 0x1b243264bf580da 0x2fde37d86ff04ae))) (q (q (w 0x1b4a5fcc6990555 0x11c25fdc6010c06 0x148c286804b0812 0x227c42887b1106a) (w 0x2ff607687d90fbe 0x71a5ffc5e10dc5 0x2824ccc74d1332 0x17b43714c019186)) (q (w 0x227c445873b0cae 0x2f04284869d105e 0xc8437586f10dee 0x1b8a2f6c3a90b3a) (w 0x18045f54c038cae 0x274c32f8a03180b 0x278c60184d7087e 0x195c50089bb11ae))))) (q (q (q (q (w 0x71c3638764980f 0x150402284030882 0x135c26985eb0a8a 0x301c37187310982) (w 0x15ac5fe4c078cae 0x1424374873b0cae 0x3b43ef8851106a 0x1f6444f888b0abe)) (q (w 0x195c5ff8c0697fb 0x2ff626b8bfc980f 0x45c37185eb0a89 0x1144508814f0e6a) (w 0x1ec45fe89db0cbe 0x1cec32b84df0a1a 0x1f6444f888b0dd2 0x20d428484e1140a))) (q (q (w 0x167407687df10a2 0x1a9c6038bff0abe 0x1cec3ae86570d3a 0x137c37486ef09c2) (w 0x222c45088350a12 0x1f7c44f888f10a2 0x16742f687d90fb6 0x1146076855f0752)) (q (w 0x17ae37586e91501 0x17542dd84a50dc5 0x2ff65c289d48bdb 0x1b1c0508a0909b2) (w 0x1da43b283dd07be 0x17b460184a5038e 0x1d744ff869d0e62 0x142432b86ef09c2)))) (q (q (q (w 0x222c45088350e76 0x1f7c44f888f10a2 0x26fc27e87d90fb6 0x167450589e711b6) (w 0xed40da81d28bdb 0xfd43b48a4306ca 0x1d3434e873306e6 0x263c5038941079e)) (q (w 0x8340ff89a51782 0x1bc437b82f903e2 0xc841938a5305ee 0xea42f58a0b0bda) (w 0x157c07684510b3a 0x121c2de44518286 0x13f40e185bd8b86 0x2ffe33c86288b87))) (q (q (w 0x1b7c33c84a509b9 0x301e05086cb0db6 0x170e22885c31205 0x1216242848f0b75) (w 0x18b2604c4e10a65 0x1b82319c6330dfe 0x1daa605c4c70982 0x2d1c3b5c76d0e0a)) (q (w 0x23f445585e30edb 0x303e1ee8a66981b 0x73c45588fd181a 0x22222e1c5c308a2) (w 0xfac0504c0d9072 0x9545334c1187d2 0x29ec49b4c1386c6 0x1004201846694f7)))))) (q (q (q (q (q (w 0x19ac32f8944982b 0x1c3c3b24a7b94f6 0x306617c8870982f 0x2d4a60dc1cf11e1) (w 0x100c2618b4b09a6 0x18043268beb008e 0x2d4e363872f0cda 0x307610681ff1285)) (q (w 0x27bc3b583c514d1 0x131c26289891276 0x30865568904983f 0x282555caab11d5) (w 0x119a611c3d907ae 0x1502612c4ab094a 0x16f22c7c58f0b1a 0x1252613c1c3039e))) (q (q (w 0x1b8437184b10d1a 0x30ae12a83629853 0x30b650581cf1211 0xd941b181311611) (w 0x30be017862e9613 0x1422618c6bd0dc1 0x170c6164c3389c2 0x1804316445188a2)) (q (w 0x8f45f845c3844a 0x2fc609785448c5b 0x30d637985010c35 0xc8c3e5c7cb04e5) (w 0x30e636186de986f 0xa8c34d4c3b8d5e 0x282c0dc8c06987b 0x2b4426c85bd11b6)))) (q (q (q (w 0x1ad433c86e31816 0x30fe08b8356980f 0x173c2b58b150ed1 0x13f46034b158e62) (w 0x199c1038b649883 0x311617c87271887 0x299c51186cb0ed5 0x178c624c1d1188f)) (q (w 0x1bbc309875c9897 0x20d439d85090a1a 0x223c428888b1142 0x1f643ed87df113e) (w 0x3c417c87270642 0x1abc36f46138756 0x313e0e4891c989b 0x312c46385b7115d))) (q (q (w 0x30ec2ce8613189e 0x27ac62545b789ae 0x16de62085b711be 0x157c27e8c271155) (w 0x313c0c185c098a3 0x312a627c4830916 0x13f462785b718a2 0x1af44538a988b6f)) (q (w 0x1adc18f86df0fae 0x72449485c10756 0x284410382470bea 0x30a433f8673128e) (w 0x2a664e584d705f2 0x73c309855f1211 0x16be2ce85af1252 0x135c61486571531))))) (q (q (q (q (w 0x16dc50785af1396 0x310439384fd189e 0x1b843638a088b5f 0x240a2dbc6570cb2) (w 0x11ac1bf804b0a46 0x81c21984091282 0x17d4597863b0c2e 0x1b1c3658a09068e)) (q (w 0x1b8c370869d0d7a 0xd1e2db89e711b6 0x81c6228757165d 0x19fc33989411412) (w 0x218c3db8859068e 0x222c4538801113e 0x1c9c39d8889112a 0x240a1a3ca0b0b6e))) (q (q (w 0x281c1a3855f184e 0xd1e27e85bd1882 0x16343b581b915f9 0x129426c85bb1446) (w 0x236c4f38a0b068e 0xd1e27e85af0b7a 0x22dc4ab8c4b12b9 0xd1e228834712c6)) (q (w 0x2d2a291c6590e75 0x312c4c745af8ce6 0xd1c4ca88bf1312 0x10c62008430868f) (w 0x1b7a2dbcc151851 0x1c9c4c647b78d6e 0x122c2dd48598e4a 0x164c1c845bb8906)))) (q (q (q (w 0x15444ff48638b22 0x2bf617c8a689533 0xe3260ac55f1205 0xa741c6c3930e22) (w 0x16ec0c881b90142 0x2faa0c8c5bd0782 0x1e821c9c6c71666 0x1ff404647a190ee)) (q (w 0x122c2e047fd8796 0x1c242a44c418906 0x1b343b345438a86 0xa0e14184688a93) (w 0x18ca627c6bd0db5 0x2a5a628c6b5044a 0x156c4ea4c538e6a 0x315e36386da98ab))) (q (q (w 0x16f41ea81c50321 0xe7c2f68a528323 0x240c0768191134a 0x263c5058727184e) (w 0xd1c62a84fd11b6 0x1b7a0c8c45112ba 0xf543b545ed8d3a 0x131c26289f318b3)) (q (w 0x10242e1894698b7 0x143432b866b1422 0x222c41a873b170a 0x1f7c35a889f10a2) (w 0x184c1908a0f0fb2 0x1c9c49483ab01e2 0xe422e1c55b05f2 0x1c2c431883582fa)))))))) (q (q (q (q (q (q (q (w 0x7046258769001a 0x170c1ea874d0bc6 0xecc27e8c410b3a 0x232462589da98bb) (w 0x13f46208c5d18bf 0xeac1cf891298bb 0x318e4458b8498c3 0x31046254c659352)) (q (w 0x318c4714c6789fa 0x237c3ec8b53113e 0x22bc07886130642 0x16742ad85c318ce) (w 0x310462f8c6105f2 0x26522e1cc5d09fa 0x31042e188bf1896 0x6441a384fd0392))) (q (q (w 0x31760e481908b87 0x258262fc6650e75 0x1f645a9889f18c6 0x184c190895f12c6) (w 0x317448683ab01e2 0x252c4a982f90ab6 0x16741a381910b86 0x1ad4319419188a2)) (q (w 0x129425886de868f 0x1b2c3b381c70b87 0x6e450580a10e66 0x13f42dd8485038a) (w 0x12161ed8a0a838f 0x71e46d8191038e 0x16ee3a782a5071d 0x150a309c99f1801)))) (q (q (q (w 0x7240e34c018266 0x317634e8c56838f 0x298a633c6cb0dbd 0x156c3358a530bd6) (w 0x26ac49489db01e2 0x309a634cc61128e 0x195c5f34c6b89fa 0x223c44588a10e76)) (q (w 0x294c3ec87db113e 0x157c07684db0bd6 0x239c48489ab1846 0xf3c63083cf07b6) (w 0x13f462085bd0b3a 0x2f9e38883628fb7 0x11c473873306d5 0x12cc1674c6d808a))) (q (q (w 0x170414e8c6f8962 0xc444318c6d14ce 0x31c662085bd0766 0x301c2f58c43141d) (w 0x31a42af80ed05f6 0x167448489ab128e 0xc82603cc6109fa 0x20be4178adf95be)) (q (w 0x222c400889f0fc2 0x1f6441747e1912a 0x16442c687688fb3 0x227c3d8814c8b23) (w 0x3b457287d9022e 0x239c4848a670abe 0x1c446368c128fb3 0xdcc3ec87330ed2))))) (q (q (q (q (w 0xd8c1f982ce8fb3 0x12cc53382eb05ce 0x1c442e08c6d0962 0x1ccc3b587690b22) (w 0x31842f187d9180e 0x167463587db18e2 0x12ce27e8c410b7a 0xd923ecc7110ed1)) (q (w 0x2402417c7390276 0x12ca603c5510abe 0x258a0e3c191038e 0x7244ae44b387b6) (w 0x17042528c289827 0x258c32b87330b22 0x157c2f587e10e76 0x13f461388ed0fb6))) (q (q (w 0xeac4ab89510b3a 0x71c609890d01e2 0x1ee20c8c4510322 0x71e0b580030eee) (w 0xe3a228c2a303dd 0xa841c745c18e9e 0x1e043ff88548bd7 0x21fa3bbc0030bfe)) (q (w 0x15ac2f84781914e 0x1cea3dcc5cf09ae 0x4e41b247db8cd6 0x21fe37a86188fff) (w 0x1d72609c70d0c99 0x18140f74c279142 0x1fb645387ec9853 0x1fca620c3870fae)))) (q (q (q (w 0x28dc30f47f39002 0x1af431e4c439122 0xa8e15182ca98d3 0x31ae1ab81170a8d) (w 0xa12638c24704e9 0x1dd40014c7380c2 0x31d612b82ee8eeb 0x31de38386fb0c61)) (q (w 0x23263cc12106ad 0x48429847a18f42 0x10f43254c7b89c2 0x197c4cd4c7d8e6a) (w 0x17d431e4c7f9352 0x2a4e0228a929903 0x2d72596c4c51659 0x10c0ad41938326))) (q (q (w 0x2d761738bf882b7 0x1b4a220c4030881 0x100c21f46d3898e 0x110e2018442887f) (w 0x177a2edc4c50bb5 0x101c30645df898a 0x28fe2038a3e8c1b 0x13ea217c401085d)) (q (w 0x13142ee44fb880a 0x2a6654c89f68bbb 0x982132c04704c9 0x11c1314261808e) (w 0x29ae1718a6a84c7 0x4f20a0c0450281 0x11409f413d808a 0x137626084dc827f)))))) (q (q (q (q (q (w 0x1c2039c04300e5 0x100421640718086 0x2a6e38f8a9a885b 0x2fea5a7c71b169d) (w 0x19d45fb4bf9898e 0x298638e8a6097ef 0x4aa094c03d0251 0x12e4266412b807a)) (q (w 0x10de0208436899b 0x10ea21cc0410871 0xec02e443b8082 0x17e01d805e80bb) (w 0x107220cc3f90831 0x12f42e3441d87f2 0x106e1fc841a8b8f 0x17fa35fc4bf0d7d))) (q (q (w 0xff427645ff87fe 0x49e01e812689db 0x2b42126c03f0499 0xdcc5704ad18cf2) (w 0x2c1633d8b0495c3 0x2cd2597c659165d 0x1c2c1ad4b358aea 0x2fd633f8bf486b7)) (q (w 0x292a5fdc55318f5 0x101c5594a4b8cba 0x2c4604e8b109567 0x2e8a5a1c56b1685) (w 0xffc5e64ba38aa2 0x2f1e01e8bc6979b 0x2c222dbcc0b0b6d 0xe8451e4b0986ee)))) (q (q (q (w 0x1dee3bd8002947b 0x9a001c77f0005 0x1e7c04640278f0a 0x1e163cd808c8eff) (w 0x30a046c7a30119 0x1f040ed40c38f4e 0x76e3e181da8f37 0x13b2240c8250901)) (q (w 0x210c2c544ed9056 0x1e7e42a85fe8b17 0x1a2a2ffc8530bfd 0x220437c468b90de) (w 0x1e9e44186f88f47 0x30a37cc8850df1 0x229c2c540c3914e 0x1f0643e88168b17))) (q (q (w 0x20623e1c87d10d1 0x214441e481790a2 0x1fbe44f87ee9033 0x1e6a013c89f004d) (w 0x227c3d1479b913e 0x1e9e44787a68f47 0x1f323e8c8010fa1 0x20040ed47cd9002)) (q (w 0x1fde44b87f683b7 0x1e623c2c8970f09 0x22643ba47999132 0x1ef644c87bc8eeb) (w 0x1dea400c8871015 0x2134407477b90ee 0xe42680029017 0x1202046c84d0119))))) (q (q (q (q (w 0x101c00b4481909a 0x10062008016880f 0x5a202c405002d 0x100c00b43f787ee) (w 0x123e24780168807 0x5a407c9b3002d 0x254400b4825935e 0x20f649a80169057)) (q (w 0x5a421c9cb002d 0x245c00b484d9386 0x214e4e3801690a3 0x5a42ac9bb002d) (w 0x260c00b486992d6 0x21de47b801690df 0x125200bc9bf002d 0x2c24a40138026))) (q (q (w 0x5600a84948017 0x10da24ac8c70929 0xfec21c443787f6 0x10ee1fd843a8873) (w 0x10e221bc4bb086d 0x12ec21d44398976 0x110626184408877 0x110a21fc4c3087d)) (q (w 0x11c53544438986 0xfde46283f690fb 0x203a201c0490805 0x233c24a480f919a) (w 0x20964648824892b 0x20f2415c8b71055 0x239c421483d9166 0x213646f884c9087)))) (q (q (q (w 0x214a428c8af10a1 0x235c42a485391c6 0x220646989b690ab 0x21ba434c8bb10d1) (w 0x22ac43b486f917e 0x5e46d801690ef 0x2c42441c72d17f5 0xcc0414885812e)) (q (w 0x223e2008520910f 0x225e3818717062e 0x123a44cc0131101 0x1c1c329417982f2) (w 0x81c492464f8c9e 0x1c3c28f489f9216 0x5b41c648a78dfa 0x18c20b6c3d30142))) (q (q (w 0x1d3456c48af8e36 0x231e3a6838e918b 0x233625884ad0a41 0x233e17e82ff0ef1) (w 0x284a469c0f91759 0xc5c24748f78e36 0xf8c57c49178632 0x180c38c49358622)) (q (w 0x1cd422049518e36 0x27524b5c5430a8a 0x24024c1c9030ac2 0x23e24d7c5550ac2) (w 0x276a4d7c9af151a 0x23c24d9c9090ac2 0x166a4dbc9850ac2 0x287c3f249bb8ea2))))))) (q (q (q (q (q (q (w 0x27fc2ac8902937f 0x21dc2ac88549387 0xc642dd8012938f 0xa842e080148b77) (w 0x1b34303869a9397 0x29ae26d86e29427 0x26f44f288d91475 0x1bf4387851c951b)) (q (w 0x281c333894095b3 0xd4c372838495f3 0x2c4618082430526 0x18bc31584ad0859) (w 0x12ec3d2843a975b 0x8fc0f982748877 0x90c178827697f7 0x10442864c7b978e))) (q (q (w 0x321611f8bc69907 0x1da2588c3c71621 0x2efc44183c50b8a 0x32161218c84990f) (w 0x10440298201004d 0x2262013c0ef00f2 0x4c4284079802a 0x4c55740ef802a)) (q (w 0x544154411802a 0x1f3c14c48998026 0xd02001c6870006 0x1eca14cc30f01f6) (w 0x86c19f46878f82 0x3b419047b3861a 0x4c00588688f9f 0x13942844869802a)))) (q (q (q (w 0x226600588989913 0xb0617980770581 0x322e27281190185 0x2f1a646c04f04e9) (w 0x323e0a9814d00aa 0x1042648c9bf0645 0x78c38c44118016 0x32562fa863e9927)) (q (w 0x325e39582470cba 0x32663bf88010871 0x326e09d85dd0a81 0x21ba3d7c8390f5d) (w 0x262400a800b0026 0x327e08b814e993b 0x80c30c4ca181aa 0x21a64b888689947))) (q (q (w 0x1862652cadd1029 0x1f72653c5f50cba 0x326c2a34ca98f86 0x3be00580ee9937) (w 0x1e5a655c11706d5 0x1bdc5c347978ee6 0x217c5458a550646 0x1e242fc61b10c2)) (q (w 0x19bc31440798016 0x10845ff4cad8842 0x54009883c995f 0x8b419e4cb18016) (w 0x32c649d8cb09967 0x32d61fe83ff0f01 0x162c271857f0a11 0x162e27181670b42))))) (q (q (q (q (w 0x1ef4284849f0a15 0x32de250850c8b43 0x101e20284070e31 0x32e6184836d0681) (w 0x32ee01e803b02a1 0x260265ec5fd0c7d 0x9d265fccb50602 0x8bc5034cc180b6)) (q (w 0x7413b4cc392ba 0x42c557401d84e6 0xc241b6833e998b 0x33260fb8618998f) (w 0x1f3a665c3c50ecd 0x1c945954ccd85f6 0x334611e863c999f 0x9e2669c05502a5))) (q (q (w 0x277c03c4cd585e6 0xdb41ed836480f3 0xd8a4efc7330612 0xc241b68cd787b6) (w 0xd5266dc73319b3 0x20425b4cdd8792 0x3386302863099bf 0x338e0f9823f04e5)) (q (w 0x1de4411c04f1045 0x1cd458d4ce599c6 0x339e02b81529637 0x2a92674c4f50e31) (w 0x33ae4f489c111ba 0xe2a664c5f91991 0x141a1c5c19f0332 0x21ba676c3fd07f2)))) (q (q (q (w 0x42c00b4cef861e 0x2432678c92301f6 0x2c62679c3bf077a 0x1df42d54b1987b6) (w 0x1df62b089d08b57 0x33d646c89bd1549 0x33de47289c91549 0xbd267cc4e30a0d)) (q (w 0xc0453447d58faa 0x105c1048b9099f7 0x33125c8cadd1462 0xcfc19e830f061a) (w 0x182412e864c998b 0x33fe3398cfd8e6e 0x340645689151549 0x340e41085f90ef1))) (q (q (w 0x341636187490ec9 0x3372683c6f30c7d 0x2de266ec301023a 0xb641394b798602) (w 0x1b1436f42d985be 0x342e2fb8ca29a13 0x214a686c60114c1 0x3012687c92701f6)) (q (w 0x27fc4ea8a09087a 0x275421e89fe9a23 0x33d64f28cf49a27 0x34562e283c50ed5) (w 0x104268bc7010c51 0x1dfa68cc6b30d5a 0x61a68dc3c9078e 0x154c6194d1d82c6)))))) (q (q (q (q (q (w 0x246408588249867 0x249c0858d0e9a3f 0x3486119882a9a1f 0xcf4187830d045e) (w 0xf044a44d238682 0xf044914d25921e 0x20643f44d2792ba 0x185c37985069a53)) (q (w 0x34b620786691a57 0xd1a697c53b0ed5 0xbac1304d31845e 0x34d61df83409a67) (w 0x2f1a69bc6a71945 0xd5c13b820105e6 0x1cac1238b6b17f6 0x34ba69cc05b0cc6))) (q (q (w 0xd4a697cc050d8e 0x91c31e86bd1996 0x1b3c3b34ccb8e56 0x1bfc389851e9a77) (w 0x34fe2e78a889a7b 0x1c6c2118d3d0c5d 0x1ede26a87b69a83 0x4842ac8ba906b1)) (q (w 0xc0c18287749753 0xc4c18a84009a87 0xe2e14a838a9a8b 0xc82350c6a11a15) (w 0x54a685c0e5073a 0x10ba6a3c04f01c6 0x1f9a6a4c51d006e 0x69c09e4d4b8f86)))) (q (q (q (w 0x9143d284369a9b 0x217a3d2c63d0c76 0x2c1c191485f840e 0x81c42f86f50de6) (w 0x2c1e1888b0a90bf 0x2c2e50f8a311651 0x220a155c1e50555 0x17aa594cbbf1a52)) (q (w 0xb8c15545eb862e 0x1dd440484368557 0x1384272863f1a53 0xbac3b34d4f8dd2) (w 0x1eb40944d5185d2 0xd5c1a9877b033e 0x355621584009aa7 0x14726abc22917bd))) (q (q (w 0x18043284d598e2e 0xc3c1868d549ab7 0x12426aac34317aa 0x21aa248c21d0462) (w 0x1ebc0a64d5d9032 0xd43194d5f8a62 0x1e043eb4d618856 0x217e076885e9ac7)) (q (w 0x53a6b2c24718f1 0x296a3f1c3570fc6 0x10d431d4a5b85f2 0x329e1038ca69acf) (w 0x17d46b4ca470c75 0x1bcc30e4d6b90ae 0x35be30387189adb 0x115a6b8c6f30c75))))) (q (q (q (q (w 0x13bc28c4d738096 0x204a6bbc59d1aeb 0x114c31d8d79948e 0x35f6270852e9af7) (w 0x15040da80c50279 0x2ccc32a4d7f8a8e 0xdaa599c72f0d8e 0x3606189873704ba)) (q (w 0x331a6c1c7d906c9 0x102430b4d85877a 0x3626545831e9b0f 0x259c48983091a69) (w 0x34d606a80ed01ce 0x217a668c6bd19a1 0x6ac6c1485f881e 0x21fc18f4d83834e))) (q (q (w 0x2ee65dc832690ff 0x18fa6c5c2d90d7d 0x1cac1238b6b0892 0x363e384851e9b1b) (w 0x329630b8ca508a5 0x10426c8cd4306ad 0x3ac3ba4d938d6e 0x365e0a78d9581b6)) (q (w 0x1cac09084351811 0x1a7c0fb8a2e9b33 0x367637b85329b37 0x194c30482e904c1) (w 0xba6363839317d6 0x14da329cd430f39 0x14de0908bbf0dee 0x13dc09e81b30ed1)))) (q (q (q (w 0x173c2a085430e1e 0xd5c37a863e8367 0x20fc41d87eb0f86 0x352c31f483f8e56) (w 0x14cc37b86f306ae 0x4842ab8435107e 0x102428c483f8e56 0x367e134814e9a97)) (q (w 0x28ee121823f1475 0xbe40768a850f9d 0x185a542c5530242 0x2b74631444f889e) (w 0x19d44d389a9172e 0x54a631c6570cf6 0x173c6244d359a6a 0x34d44bf8d991346))) (q (q (w 0x222444a88390f1e 0x26a43408b850e3a 0x156c222899f1186 0x26ac631893100b6) (w 0x230c6074c49934a 0x2e8c4d14d35933e 0x244c2e785a701ce 0x269469a81c90ed6)) (q (w 0x195c62486c71356 0x1e3c5c64c499356 0x19b44d48b85112a 0x259c076885f134e) (w 0x195c63189311892 0x7244894c498ab6 0x2e143f08c638b4e 0x156c4d2866d1352))))))))) (q (q (q (q (q (q (q (q (w 0x31926d0c96701da 0x103c4988b0b0cea 0x259c6d089a710be 0x34b2632c55b0cae) (w 0x36862ad89a518c6 0x28c428386ef0eb9 0x318c4d24da3913a 0x1cf43768cca98c7)) (q (w 0x1cc4631875d0de2 0x19b44d48d991346 0x2b7444e8da1134e 0x291441c8a471462) (w 0x1c9c39d88891116 0xdb41bc897f1262 0x31242ad86571356 0x73c4794c4998ca))) (q (q (w 0x1db2624c9a51892 0x2d1a631c99f1186 0x364a632c8c3133e 0x28b26c9c99f1876) (w 0x368669b8d9995ba 0x319436f8d93129a 0x172c2e789a30aa2 0x19fc498865718c6)) (q (w 0x16bc4d485f50e46 0x266c33c89a709ae 0x303c4d289ab1892 0x26ac4d2899f1186) (w 0x267c4618b4c9893 0x311a5a6c9ab134a 0x267c4618b4d09b6 0x2d3662489ab134a)))) (q (q (q (w 0x103c2fa84351949 0x1cbc4d389a918fe 0x1b2c36d87670d5a 0x288c05089990822) (w 0x230c26484db09a6 0x311e4cd8551133e 0x14bc41c88891709 0x311c5a589a9086a)) (q (w 0x172c2e985c51336 0x268c27085510e4a 0x36844984c478b9e 0x269c03686590bea) (w 0x253425686b308d6 0x1b2c6c984110142 0x1b8c4d484430d86 0x311c26b85af0dc2))) (q (q (w 0x173c4d187250aa2 0x230c5a685d30b96 0x31244d589a5133e 0x2d360738ba28823) (w 0x110426b8c4b0be1 0x1cc42e785651512 0x267c62589aa988f 0x2cba624c9a51186)) (q (w 0x31961018c639b32 0x364c49889a7129a 0x1b7c32b867f0cf2 0x299c2ac86cb0dc2) (w 0x73c2f888f30b96 0x1c8c2b884d71892 0x268431a8c471346 0x267c4d289ab0822))))) (q (q (q (q (w 0x13243704c499186 0x1a0431f826908ae 0x1c8c30785f5165e 0x291c31a8c7f1336) (w 0x205c4458add1112 0x1daa6d0c2671126 0x369e2e58da5981e 0x369c36f899f1a31)) (q (w 0x228a68cc99f1186 0x1dac3b385e10bca 0x114c51189990812 0x346426484db09a6) (w 0x31fc6d089a70e36 0x268c4cd84350aaa 0x26944d58635188e 0x224c40b88c3133e))) (q (q (w 0xf6c3ec836a9b43 0x25fc2e281170e66 0x8f4123852f0a66 0x1af431d86410de6) (w 0x155463f87231b42 0x311c4d1899b086a 0x267c4d289ab0c6a 0x222452388391186)) (q (w 0x26945a389aa8fb3 0x36925a3c8c3133e 0x26ac4d2899f1186 0x14dc08488f29b43) (w 0x1c7c1268521069e 0x8343ba89670f8e 0x2534204841303ae 0x269c6c98617165e)))) (q (q (q (w 0x23044cb8d190dbe 0x14d44458add148a 0x18fc16f84e909be 0x20e429786f30c76) (w 0x1cec4448a47086a 0x311c4d185550e46 0x75e461899f0c6a 0x10243b386fb0a31)) (q (w 0x17942298a231332 0x75c26484db09a6 0x137c377875d0b3a 0x36842e285cb0a5e) (w 0x227440b87d9168e 0x222444588931072 0x155463f87230e76 0x268c624899b086a))) (q (q (w 0x10444d08635188e 0x230c4cf89a51356 0x1cec57d827483af 0x2ccc02d8203047a) (w 0x266c21f8931129a 0x195c33a89a71b26 0x346436f85af0ab2 0x134c47987251696)) (q (w 0x173c4cc81cf1346 0x230c3b587670b96 0x303c39786c7133e 0x267c46181d71352) (w 0x319a0ebc9ab134a 0x10463b68a670bd2 0x10420b7c16f0b35 0x34d434e899f1186)))))) (q (q (q (q (q (w 0x75e4d289ab03ae 0x1cbc3b281b70ecd 0x1c6c58e45378d8e 0x1db63368c048bcb) (w 0x1d9a3ecc3db07e9 0x14dc53248c38df6 0x8a466245378b5e 0xeb44b3891306f2)) (q (w 0x259a4cbc3990752 0x265e1d489970e3a 0x18045b78d3318f9 0x2c7626b86e094cb) (w 0x1cbc4cc8a230ecd 0x2d1e0dc80a09333 0x2dbe36086070c99 0x31f2602c379050d))) (q (q (w 0x2d1a607c6c10c0e 0x1abc1584b47838a 0x3432623c2d10592 0x8345b24c498cda) (w 0x33160fe877898ff 0x343618f86f50c35 0x173c68cc7310a81 0x1b441ee87669a6b)) (q (w 0x36861d581d69b27 0x10626d2ca250c31 0x2bba6d3c7711006 0x2bec39d4da98d86) (w 0x1cbc6c94dab84e6 0x129c26c89989b27 0x266662b85af0d8e 0x4cc39c85691539)))) (q (q (q (w 0x17de2fb8d029b5b 0x31fa681c23d0509 0x31fe39382f9074e 0x1bac37a8da50e75) (w 0x142c37986169b5f 0xbfc06c83228a17 0x367c1ab4db1840e 0x36ce1de83449b3f)) (q (w 0xa8a6dac42517ad 0x3c45d142a38d5e 0xbe43938b649b6f 0x4c00581129b73) (w 0x13e4063859a9b77 0x1143988a349b7b 0x123e24788550806 0x28d6187837b158d))) (q (q (w 0x2b1e38e821f15ad 0x131c3988c170a95 0x33a256bc4c3098a 0x24a260bc74b0e62) (w 0x2d7a674c9ab074a 0x36fe17d87431882 0x3ba1b0c36906c1 0xc545cf40ef923a)) (q (w 0x3c407288fe86d3 0x1c0088238923b 0x1574334885e8473 0x2e7e189840290bf) (w 0x10c2619c5a71865 0x1d2c3b4402f805e 0x6b409f44318b96 0x3706036828e835b))))) (q (q (q (q (w 0xd926e1c06f051d 0x1a343694135826a 0x288c0d587689b8b 0x13143b24dc78142) (w 0x4d40504dc9898e 0x372e1878842826b 0x4d618a8c230269 0x37361ee86cb0ecd)) (q (w 0x373e1b18255168d 0xf3c1fa4dd187b6 0x10c023828c9ba7 0x146407f84009bab) (w 0xefc65c4dd78a3a 0x2b6e1868ada9bb3 0x376e10b82271085 0xa3a6eec4ad0dc5))) (q (q (w 0x373a6efc0670456 0x308a6e7c311079e 0x37541b1828d00da 0x6b606581ac9bab) (w 0x37861cf83a31291 0x1482683cd070a65 0x378e5a4810d0e26 0x2a825bfc31316fd)) (q (w 0x1a5438c4aa18626 0xa1c016828c8d2b 0x18fc6ae85329bcb 0x357639486ed0dde) (w 0x379e12a83e906c5 0xd9e022804706cd 0x147c28e84ab085d 0x16e42d8800a9bd3)))) (q (q (q (w 0x2d242158de30c06 0x85c11384049bc7 0x37ac38b83429bd7 0x6dc2ed4deb89e6) (w 0x24020dbc7670eca 0x14ec3b24ded886a 0x37be5f586c7087e 0x2284418885b1a55)) (q (w 0xc5409f4d2b8eba 0x169c0738bc09be3 0xf745a34df389c2 0xa5c3454df587ea) (w 0x1d341f187668d17 0x37e6524863a9bef 0x1b8425380b509b9 0x2cb42a54dfb8db6))) (q (q (w 0x10342098a2e9bfb 0x196c2fa8bbc881b 0x37fe204862e977b 0x2a82700c89d0eb9) (w 0x196c64a4aa18022 0x186030828e992b 0xc4412a83e106c5 0x308c41780a087c3)) (q (w 0x24c0398ae09c07 0x10fe024843e9c0b 0x954702802d050d 0x19c46ad4ae195c2) (w 0xfd40e28c229ab7 0x2ce633e8b389c0b 0x19dc6ea4e078846 0x2b2438a870704b2))))))) (q (q (q (q (q (q (w 0x151233bc2590cee 0x19da22fc54b08be 0x1ce40d646778e6e 0xf3c18883629593) (w 0x1c1c37d862a9bab 0x291c6b885329c13 0x196c30c4d719072 0x4c4214e0b8bea)) (q (w 0x20fa706c9f3002a 0x3fc1a24e0f8cc6 0x104c108861a9c23 0x16b42d980148827) (w 0x383e1238e0e9c27 0x147a57bcaf70eb9 0x2cc0384e158846 0xe5615283949c2f))) (q (q (w 0x1a1e22b868702a1 0x1be65df87eb0df1 0xbe40768c9106ad 0x15402786529923) (w 0x38660f282628ca7 0x38364f9800b1c19 0x110a220c0490881 0x12bc44344438092)) (q (w 0x22664ab8898910f 0x34924abc7491425 0x19cc6074a1399e6 0xda639c8368981f) (w 0x234a442c0911109 0x10421d48d389ee 0x333e2a88cce8877 0x32b2657c6b3195d)))) (q (q (q (w 0x1c746914cad8c02 0x20ce30088329a47 0x2d425c9c7391725 0x1ccc6f34b518e62) (w 0x377e33e8dde9a4b 0x381a5cbc65b172d 0xc6444b4de78e36 0x322e1828c8a912f)) (q (w 0xe2a685c2fb1a15 0x19bc5324307860e 0xe4e39783928717 0x360a532c6b716f5) (w 0xe8c4cb43eb87d6 0x2b861b98ae0932f 0x2a826c1c71b1bc5 0xc5c4e54aa1801e))) (q (q (w 0x5b61da816c9397 0x340264dc7391935 0x27c467b4d019236 0x355638d8d5499ef) (w 0xba2697c66d1a5d 0xfe46d342e98e5e 0x378e1b98e049b4f 0x373a09ac00d0269)) (q (w 0x1c7c6eb4dcf86e6 0x19de1b986769baf 0x162a6b8c7291ae1 0x1cb45d4458b8e8e) (w 0x28663958a188e8f 0x285a51dc03f1475 0x19cc4cc4a178e5a 0x10361fc840c9333))))) (q (q (q (q (w 0x3632329c03b0ca5 0x37246e34ba98cc6 0x371e3978dee9b1b 0x37426a7c6f31a9d) (w 0x131c3274dd18e66 0x1243274def8986 0x36c6454e05808e 0xfae39983ea9917)) (q (w 0x37421fec3fd1a9d 0x34f43144d4f86e6 0x1c4c68b4dd18e36 0x1abc360869a9a2f) (w 0x32a431f4e07854a 0x17d43958247178a 0x387636586da9c37 0x329a70dc65d1c35))) (q (q (w 0x186a5f2ca3717ca 0x2b743c587c31752 0x91c1ab87e50fce 0x81c2fa82f90e56) (w 0x387e1ba83649753 0x18245778d9304c1 0x1cbc327864b0e1a 0x8140fa87789c43)) (q (w 0x1e843d6812a9c47 0x2fc627b8bf08257 0x176a2e0c6930b81 0x5d41c84e258e62) (w 0xa741644e278ea2 0x2fcc52b875c9c53 0x1ab43154a578e86 0x1a9c1068a5697e7)))) (q (q (q (w 0x78c11a4e2b8752 0x38be0e4898e9c5b 0x1a9c718c40f1a55 0x38d638687689c67) (w 0xaa61e882a9071d 0x23443c4e378e9e 0x38ee02a81509c73 0x1daa677c30d19dd)) (q (w 0x2bcc44a4e3d8d86 0x103c2ad850a95e7 0x2d2e3368b4a9c7f 0x2cba61cc6ad1871) (w 0x19e468b4e41946e 0x390e38d852117c2 0x1b6a722c4410a95 0x3732253c6e1094e))) (q (q (w 0x1c446e64e478e9a 0x392e14d82c89c93 0x231a726c3d10719 0x36c64448c787aa) (w 0x2e460758b909913 0xc8a727c0ed0a11 0x245c5894e519b5e 0x2c4e1dd81750ea2)) (q (w 0xd02551c4891545 0x2b40424e538616 0x43428f4085832e 0x16e428c4e55884a) (w 0x1ae400a4e57883e 0x3c03e83d29cb3 0x397617c8bbe9cb7 0x211272cc6b11cb1)))))) (q (q (q (q (q (w 0x211610e86b98d72 0xb2434e81f10c31 0x396c4e54e5f859e 0x2458983bb0102) (w 0x1b9c1a949cb801e 0x173c21f4e5b8dea 0x2a0e541814c9cc3 0x36041b18157027d)) (q (w 0x55e39b825d0022 0xd461ac86eb06a1 0xd66506820712f5 0x2458986af0029) (w 0xa844e582cf001e 0x1adc1674b138776 0xeec15089cb1b03 0x3b448249cb9626))) (q (q (w 0xf4c1fa4b1393f2 0x329a731c3b5038a 0x27ca593c207164e 0xe14732c3c50ed6) (w 0x1d0c26284c70fe6 0x17c23f9c39f05f6 0x1d742a689e70b3a 0x1fcc44a88a50e76)) (q (w 0x13141cf86590e46 0x27ac3a1869d0982 0x399e33f815a8fe7 0x39a66028bdf1586) (w 0x279c0e481cf0229 0x39ae19f833d0e3e 0x2b5c1e2874713c5 0x91c26284c70ed6)))) (q (q (q (w 0x4f44f9893b1312 0x39ac1bd836d11fa 0x39a449d865d013a 0x1ad44f587f312e2) (w 0x195439789f2813b 0x7b4162809d13de 0x240f581df03ca 0x267c15882ad0022)) (q (w 0x130c04f848d098e 0x4641ab409d8522 0x131c62c41eb860a 0x316c04e41ed898a) (w 0x1fce33d8c0a813b 0xcfa56bc6751bdd 0x39043ee4c5986de 0x19ec1148c0498b7))) (q (q (w 0x120c3f986ba9bdf 0x9fc60547f3891a 0x27bc12c898884ff 0x39ae0848d549c83) (w 0xd5a3f9c7f31275 0x1c9c7204e6d8172 0x65425a4e418e46 0x241de8bdf0592)) (q (w 0x19d404f809504ca 0x131c26086e104fa 0x39be1de87d8813f 0x27e13f809f13e6) (w 0x185c64a84470e75 0x291456e87c31112 0x9fe2fa87e50fce 0x262413f8e6515cd))))) (q (q (q (q (w 0x195c720823d098a 0x19fc4e7867513de 0x9fe26384c10dc2 0x131c4f983db0ed5) (w 0x25c413f8447898a 0x24ec04e869d013e 0x27e3f986b513d6 0xe7c4b882211cd1)) (q (w 0xe644f981ed133e 0x9fe49d87f3013e 0x342a3f3c1c913cd 0x23f42b08ae794c6) (w 0x12d4014828506fe 0x273c4cf87e701de 0x1b844f9867f03da 0x12342608483098e))) (q (q (w 0x27bc391848b012a 0x39a44b882c915ae 0x27ac56b89ef0cb2 0x1daa014c93b0d6a) (w 0x131426389f307de 0x218417c8d88812b 0x7c41108b2f12e2 0x262413f80950052)) (q (w 0x27c56b89ef088e 0x27ac49d809d0d3a 0x9d2014c7f30d6a 0xc044cf4095840e) (w 0x27cc4c481ed183e 0x2764448a4504ce 0xd4c386823d0ca9 0x267c1e28dc90602)))) (q (q (q (w 0x27cc0f6876b0e5e 0x131c4448a45013a 0x262439384c3098a 0x6ca014c029088e) (w 0x15644f1809d8e62 0x27cc4f381cf11fa 0x1c9c014873b0a9a 0x195c26184471312)) (q (w 0x310c39d40299816 0x32e204fc55b081e 0x1c7c6ec41b38e3e 0x77c16741ed821e) (w 0x130426386de84ff 0x8845ef40298052 0x120e1238350888f 0x189401c8463085d))) (q (q (w 0x1dfa245c5210a3a 0x2e3a246c05f0f2a 0x7fc19344c18e72 0x1316387854a8987) (w 0x982263c71f1765 0x4045e9479583ca 0x8cc27984048fcf 0xc041a947f3843e)) (q (w 0x24ee1038e5091fb 0x25c61b18ac906c1 0x29d24c4c37b1769 0x28ec1ab499f8e3e) (w 0x278e38e8b98939f 0xb424f3c4350a5d 0x15a47354887910e 0x27be513881093d7)))))))) (q (q (q (q (q (q (q (w 0x119a4f9c40f170d 0x23da53ac67309ae 0x1d3c7034ac98ace 0xdc28e4ad78c0e) (w 0xea44b14b878a32 0x1d3418b8be8971f 0x6ee01481ba9733 0xf4a050c0290141)) (q (w 0xa458143d38052 0x299e0148a669607 0x2c220dfc029037d 0xa46254b098052) (w 0x288e0148a229767 0x308a5dac0291821 0xa400a4be98052 0x5b6014816c802b))) (q (q (w 0x4a2ddc0290b75 0xa400540138052 0x2d1e0148b468017 0x104229bc0290a6d) (w 0xa46a744118052 0x30460148de29817 0x380a60fc0291b05 0xa409a4c238052)) (q (w 0x310e0148dce826b 0x36ea4ccc0291331 0xa47094c4b8052 0x353e0148df4992b) (w 0x19da6c1c0291cb1 0xa44e546778052 0xa60148e629397 0x16d46c4c4ef1591)))) (q (q (q (w 0x8943008a5e9b77 0x372618c801694bf 0xe4c363835d0c9d 0x373e08b8a9c86bb) (w 0x19324f9c55d13e5 0x13243714dd98d8e 0x37d60cf81509bc7 0x380e5038b971411)) (q (w 0x251c507885f13f9 0x114023836090bf 0x217e42f89da9c0f 0x282709c4410a81) (w 0x1d9c2ec8e418d96 0x151a728cbb50ed2 0x383272cc0450092 0x10f46078a75083e))) (q (q (w 0x544124e638ad6 0x3996212851a904b 0x39a63c7811702a1 0x39ae36386730db1) (w 0x39c621f876d1405 0x2d42587c311161d 0x13642db4e738d8e 0x1b1c3398e209ceb)) (q (w 0x328428f4e77887a 0x1b345774e79953a 0x5400588529cf7 0x1b1c5774e7d8026) (w 0x4c00a84009cff 0x10a4741c4951d03 0x39fc4c744298856 0x282c39387231412))))) (q (q (q (q (w 0x3a1e73f88589d0b 0x1ad467e800b0469 0x18bc31486c70d66 0x167452b4cfd8cae) (w 0x35d40f8869d01aa 0x34bc3178629114e 0x26941ed839f0cda 0x1c9c39289ff131e)) (q (w 0x10a43a686fd0e1a 0x282c74287490e96 0x275a697c7231412 0x1b7a744c66b0cce) (w 0x97c6554e8b8992 0x27545a3805b02a2 0x1f7c3da8e771306 0x81c1cf8c6d063e))) (q (q (w 0x263c50389a507b6 0x50c375872113fe 0x1d3438887270e4a 0x28246978a0b1d0a) (w 0x30942df4cab8e46 0x19bc5648567087a 0x18bc0f882749593 0x45c1b5866d047a)) (q (w 0x275467e805b029e 0x1ed43c58ac91306 0x39468587df0fba 0x263c49189a507b6) (w 0x50c18d872113fe 0x1c4438687270e4a 0x32ac3a6870f0dfa 0x3a143a4874b0852)))) (q (q (q (w 0x227c5b34ac99416 0x27543da8b8a96cf 0x294c73b87df1306 0x2d9c07289ff134a) (w 0x32ac5048ac918c2 0x1c9439181430dd6 0x27dc5058e850e9a 0x282473b89fe9593)) (q (w 0x282c392872316cf 0x16c1cf8bdc984b 0x3a143a689d5134a 0x157c07686eb184a) (w 0x5a564cac91416 0x3096009800b002a 0x32ae2d383ab1501 0x2c009801510a9))) (q (q (w 0x34be21e809c99fb 0x32ae37486eb1955 0x32ac742c1c91251 0x3a364fe80ed0abe) (w 0x2d0e337843d1685 0x1bac07283ab17b9 0x276c02d81431366 0x2e243928a051686)) (q (w 0x2b247468e850e42 0x3a361ee8a669687 0x3a3e2b28e59162e 0x15042f884cf0881) (w 0x327e64f854a9d23 0x1c8c58b8e871405 0x3a1e5648b430e4a 0xf74749c8bf14cd)))))) (q (q (q (q (q (w 0x2d0c7438e9587b6 0x27d2743c7271592 0x15c47384e978b66 0x2482738c4290a32) (w 0x157c6558e998392 0x2b2473889f501da 0x1d24391870f0dfa 0x1c945a18e870e96)) (q (w 0x39c40c88e969ce3 0x1d243928ac919fa 0x39c65a18e870e96 0x3a5e2b284291ae9) (w 0x262c3688c6d14cd 0x3a5c2e7876b13f6 0x3a760e489269d37 0x3b42af8cab0d8e))) (q (q (w 0x1c4439387231d36 0x3a1c3a587490dfa 0x2d0c73885cf0ed6 0x312c28f4e9b9592) (w 0x16d42b284291d3f 0x1b1c3b54ea18b66 0x3a844fd8ea38b9e 0xc6c7388e9b0322)) (q (w 0x1bf43918ac90286 0x3a1c3a587490e1e 0x2d0c3938e951686 0x26cc5c54b439592) (w 0x1f7c73187b513b6 0x50c3758e638646 0x1c9450282071712 0x39c40728e849ce3)))) (q (q (q (w 0x17c426486869ce3 0x45c4ed89b300b6 0x2d142a28433087a 0x13bc2b28e710b92) (w 0x199c5c481430e42 0x29d2343c725140a 0x15ac21e87870812 0x27f442f80ed0abe)) (q (w 0x199c1038b891592 0x1c945028b43141e 0x24a40728e6290bf 0x217c34385b50b5a) (w 0x283c3928207140a 0x2b240a186eb1712 0x1d2473d46879686 0x3a443688a6690bf))) (q (q (w 0x1b4638785cf0aca 0x134c51b85ed0c31 0x1bac19187dd0d8e 0x33f433382070dce) (w 0x1c8c501885910be 0x17b639287210862 0x28042f680e51d31 0x1b44625485f8e4a)) (q (w 0x1d2472c8ad90392 0x2c5c27785650ed6 0x50c18d885f0b9e 0x17b2368c7210862) (w 0x1c9450089f501da 0x1a1c5a186d11d46 0x32ac74e45ed9592 0x1b442f689fb0abe))))) (q (q (q (q (w 0x2b245a186870e46 0x3b42f689fa94eb 0x2d0c39186d114ea 0x3a4a2f6cac90d0e) (w 0x17b41ed83dd0e4e 0x2a222f6cac90d0e 0x325400580130806 0x27ea368c5b30aca)) (q (w 0x1dac3a486d10d8e 0x10c442f85cf162e 0x217e0c887230e42 0x1b443a486cd0ec9) (w 0x264c4c585cf0b5a 0x64442f83db10b2 0x1a1c2f687230e4e 0x17b63908ac91686))) (q (q (w 0x24bc1ed8ea31282 0x1c943938945127e 0x17b62f689470e46 0x395a343c315173d) (w 0x18ba42fc4ef0ace 0xdaa53ac74b0852 0x114a564c3e30622 0x5d46124b43893e)) (q (w 0x2e7e3a48950968b 0x1a1a64ac6bd1bed 0x1c5412c86511bca 0xd8c3888e7e9957) (w 0x263c12c83db06e6 0x282c2f687210e4e 0x1c8c3928a029bcb 0x310c0238dd49bef)))) (q (q (q (w 0x1c8c5044c4386e6 0xe7c4d04de59bca 0x398e1cf89a29caf 0x39c6006800510a5) (w 0x1b3636686070ca9 0x2d4273dcea11d2d 0x1b1c3274c139826 0x16b43684e858cea)) (q (w 0x304e33a8c128da3 0x304a3bec55f0ef9 0x1d2c73d4c138d8e 0x39ee747871b0e92) (w 0xf6c1b98be70ed1 0x70409e4be784b2 0x10242ce851b018a 0x28dc45086170eba))) (q (q (w 0x1b9c37287dd1456 0x173c2b284ef0a8a 0x174c6f846e58e42 0xdcc5f3836106c6) (w 0x34ba6f8c25907b6 0x34945334d2f8ad6 0x19d45708a669d0f 0x2e745c48a050cee)) (q (w 0x37942f6814311ce 0x37c442c46778e4a 0x7244884df18e42 0x3a3e2e78be70756) (w 0xc84372867518b9 0x24444c880e50cca 0x1bac27781c91cf6 0x3a3c69789850636))))))) (q (q (q (q (q (q (w 0x50c6f885cf17ce 0x1c842f686771bca 0x2d4c4c846e58e4e 0x1f3c3ef8a5513e6) (w 0x261474786e51316 0x37c42e78be71a5e 0x50c37486eb0e42 0x379433b87270bda)) (q (w 0x1c447388e868dcb 0xf6c1b9876916fe 0x1b946fb89930b9e 0x379439187270cee) (w 0x1da22f6c7210bda 0x32bc00546778baa 0x1af42e2876a8dcb 0x254421449f3878a))) (q (q (w 0xd9c5da8b0896a7 0x2dfe3a584289613 0x39425f3c7490851 0x173c2a2870f039a) (w 0x15120e6c1330ada 0x1c4438783650ec2 0x31762d884288ec3 0x2c00980151099)) (q (w 0x379600988769a5f 0x1d926f8c2570141 0x282738c74b0baa 0x1dba73dc1cb037a) (w 0x2823b7c74b0baa 0x1d242a44e878bb2 0x19de3a586768a93 0x16ba613c5a7184d)))) (q (q (q (w 0x10ac59b4e8f89b2 0x39ec12f8ae2966f 0x3a460998ae386ea 0x24244738725140a) (w 0x2cda749cb9d0bda 0x1d2c00a4b378e36 0x546f24e958e92 0x38bc4884de58016)) (q (w 0xdd47038e909c5f 0x17b44818e9307b6 0x1c9c4c7872513fe 0x1c9c2f68c1a9d23) (w 0x3a8c4804c1b9d22 0x3a4460d83db039e 0x306e74987250bda 0x172743ce870ed1))) (q (q (w 0x732748c4550152 0x4cc2e785430092 0x37dc2b687271326 0x2e2439085ed120e) (w 0x73660d87231412 0x17b607f8111080d 0xf40208c0911a9 0x326625d8c989837)) (q (w 0xdac1c782e304c5 0xdac0f2838e9bef 0xf402085349d27 0x3a6621a89189d2f) (w 0x49a6fbce931bed 0xb8c70c41278f5a 0x287c5188ade9c33 0x8cc10f801695bf))))) (q (q (q (q (w 0x223e202888e9d27 0x5a74dcc0d0a69 0x14ca750c217044e 0x2e4a751c4e90172) (w 0x37da343c7170d0e 0x1c6c70a4b938622 0x38562508da69bef 0x3a96211867908cd)) (q (w 0x3a9e2fa865d1a6d 0x1162754c5a919e9 0x1364237405980b2 0x10d44e84eab8cfe) (w 0x19f42364ead8a6a 0x3ab2757c06f0846 0x1f044484b2b9656 0xc9a756c4550f83))) (q (q (w 0xe428f4eb1841a 0x37f40694eb39bd2 0x8cc4374dfd89ee 0x8cc10f883c90df) (w 0x257c20789529d6b 0x192c0ee8d329d6f 0x27bc21c4d338ca2 0x3ae6019842e93df)) (q (w 0x21ba75dc4290a41 0x3c4519486f843e 0x32061238c809d7b 0xc640b883950025) (w 0x3afe1128e08872b 0x141a5dbc659176d 0x35b642d88311ada 0x17726a4cd491ae9)))) (q (q (q (w 0x1c7c6f54ec18356 0x3b0e51384ec9bd7 0x2aca762c7150685 0x205c22b4ec7820e) (w 0x1fce3f9851e9d93 0x2d3a765c42317ae 0x3aea3f9c4230fe6 0x3aee38787510e9e)) (q (w 0xa22766c04f02a5 0xb7431e4ecf8096 0x3b4e17386d29da3 0x63276ac30b071d) (w 0x9e203bca3d00ee 0x151213cc05b0cd6 0x1b8a76bc4f70272 0x3ac7664ed98d6a))) (q (q (w 0x278c38a8a609d9b 0x4ae01e812a94c3 0x207a019c0330859 0x1abc612481f843e) (w 0x8b410d883c9db7 0x89c4154edd9256 0x3b7676e8221042e 0x328a5d2c7371749)) (q (w 0x3ad276fc5f50cba 0x1d3c41a4eb58452 0x279a155c2ab0926 0x18ea2a7c4e10a9e) (w 0x2df241ac3fb07fe 0x1a745974b7d8866 0x19fc6e080a09dc3 0x3b8c12a82869dc7)))))) (q (q (q (q (q (w 0x1d3c0094ee58cfe 0x1bcc31e4395872a 0x16c13b4ee78a12 0x3bae11683b69dd3) (w 0x2096009800b1049 0x1f3a776c69d194d 0x350c1aa4eef85f2 0x11409d80a09de3)) (q (w 0x3bd617f83209de7 0xc2467740e181c2 0xb8e171879499df 0x1f9a3cac4af1d71) (w 0xef422347e786f6 0x1b3639786cc888f 0x2c3a2a4c72f0a91 0x1ccc5644b0f8e66))) (q (q (w 0x39c63988e709593 0x207a3b7c7310edd 0x1ce476b481f8e3a 0x211630288449d73) (w 0x143a52fc66d14bd 0xeec1ca450f8e36 0x2ef63948bbc872b 0x3262755c06d1d55)) (q (w 0x1ca42a74c998082 0x295e1cf8a568a9f 0x2ea2648c1cd1921 0xc4c0ab4ba98cc6) (w 0x304e3988c1282af 0x32aa3b0c7330ec1 0xddc5844cab8e16 0x320632e8c809613)))) (q (q (q (w 0x36fa5b2c1cd16c9 0x1ccc7284dbf8746 0x17de1ff85f69ca3 0x1fca595c7291655) (w 0x197463247f38e36 0x1be639686f898cb 0x2c22422c71b1089 0x1cac6404b098e66)) (q (w 0x31963918c649903 0x101a04fc665013d 0x4aa203c00b002a 0x185a76bc199017e) (w 0x19644eb4ef78d4a 0x16c41ca4ef98cbe 0x1ab42f24efb8b72 0x26fc57e4efd8c06))) (q (q (w 0x1dec09349bf94b6 0x1dee01c8400824f 0x2c32732c1071cc9 0x3b1c6a04b0d8cfe) (w 0x108c33e8ec795ea 0x2fce3018bf29dff 0x15fe2bf84e70a5d 0x2efa780cb871bad)) (q (w 0x1ebc74b4d9d9b3a 0x43400b47af9976 0x20e46ce40fd81fa 0x10a2086c121148a) (w 0x383c50447518ea2 0x36764ea89ff131e 0x3a5e08880ff002d 0x3094781c6b30c51))))) (q (q (q (q (w 0x20a42664f058852 0xee44cf4f078f0a 0x25463a789508773 0x3c2635486a3104d) (w 0x3c221dcc30b0771 0x2a2c1934f0b944e 0x3c3e0728bb89e1b 0x24844888e0f124d)) (q (w 0x3c4e1808bbe9e23 0x3c5638986091e01 0x1c4016802b1a81 0x108c23684670166) (w 0x146420f8e829e2f 0x18142f64e83970e 0x18bc6a087070e1a 0x108c38d867d0452))) (q (q (w 0x92c1248bc68bdb 0x222278cc35306aa 0xdc42604d699ad2 0x1443b44c18612) (w 0x167c67c4877801a 0x233c0fc8b5e99f3 0x358c52948cf8ef2 0x12bc0194d6385f6)) (q (w 0x186c6cd86168067 0x3b92257ccf90bee 0x17dc30d4d9b86de 0x3c763c18f089e37) (w 0x1d9a78fc74d162d 0x23545524f2196ba 0x166455348d59372 0x1d9c2e98e40954f)))) (q (q (q (w 0x35f44f04e418ed2 0x2c547224f238976 0x2c562e787050e1e 0x6ee3b586cb0375) (w 0x6ec36380451629 0x1b7a0ddc5cf0ed6 0x4846af475f8ebe 0x39160908a829abf)) (q (w 0x3c8a46ac9e111a9 0x16642ed4f25897a 0x166649a81b18362 0x1422203c013080d) (w 0x165427d44e389c6 0x13ee00881e90e32 0x1c62203c495080d 0x2dcc39d4f278c1a))) (q (q (w 0x3cae6d78b649e53 0x199439d8a251c7d 0x211c6ca85a0944b 0x67434481d90b8e) (w 0x88462c419d8b0e 0x19e436c41d98612 0x2cc37045a18d66 0x1a26114867b051e)) (q (w 0xe141c38c1b0339 0xffc3f78a311032 0x1be43f287e9097a 0x48418083551652) (w 0x6762a984e10a4a 0x3c1a37cc3e306c5 0x211e22a84570816 0x358a594c5d70ed1)))))))))) (q (q (q (q (q (q (w 0x1b42354c1b8e86 0x436396810c98b3 0x25fe17c82fb12fd 0x117e2a5845f0881) (w 0x358e3998bb51c81 0x2c543b586cb1de5 0x1cea5dac5cf176a 0x13645c04d958cae)) (q (w 0x30ce0738c329703 0x2a5439d4e419462 0x283438e897a952b 0x384e2bd8e129e5b) (w 0x222a2efc5950bbd 0x1994207873b1616 0x1512585c1cd0abe 0x65a797c4f50baa))) (q (q (w 0x360c3184f31815a 0x1cec5278bbe9b07 0x9541f4836a9e67 0x175c0b74f358e66) (w 0x42c07d884282df 0x175e1088cc48217 0x171a662ce451465 0x161629985350b0a)) (q (w 0x103269fc5651a7d 0x10a2722c297052a 0x16c46124f378baa 0x1c3453a4f398b72) (w 0x8641434a758e36 0x3a1612c8e849e77 0x21b2781c4291e05 0x2a0c5194f0d9e1a)))) (q (q (q (w 0x1ffe18a87fe9507 0x317628f8c5d0a39 0x1b8a76eca9b1db9 0x3c8449a4f3d8d66) (w 0x304a790c7330e9a 0x69c22084db1be2 0x341436887b90be2 0x2b343988e591a7e)) (q (w 0x1b462b285cf09de 0x1afa05ec0bd0f01 0x101a566c4bf1c72 0x13bc4a88d890b62) (w 0x2a545de440790be 0xd8a609c5550e46 0x18fa6f8c30906da 0x38e639284350cbe))) (q (q (w 0x7860ee81e106c5 0x299c6b187111a49 0x19ec1474e5983a2 0x6027a0c2291e7f) (w 0x3c9a0c0c4f309e2 0x3c9e2ed85970926 0x31927a1c74b0b35 0x20f44158f458d4e)) (q (w 0x35ba41ec853109a 0x69c09f4d6f8e92 0x87c1198402834f 0x3a546494f47969e) (w 0x214c32c884c9927 0x3d266498236909b 0x14845cf8b7f0e31 0x2e7e3978d3296ff))))) (q (q (q (q (w 0x1cbc7a5c6c70ca9 0x3d3e33a8bea9e9b 0x3d4629a8c0d0e75 0x2d9276cc67b1db1) (w 0x3d563328f538ac2 0x3d5e38f80ff076d 0x333c297812313dd 0x1aea4f7c55109c2)) (q (w 0x35d27acc4870926 0xbc415f4f5b8aca 0x1f441608a3d0526 0x1d0c3ae88a50f7e) (w 0x376215fc3a10d4e 0x376633a8a3d8e5e 0x2ee262fc56118bd 0xa747264bb980b6))) (q (q (w 0xb3a726c3bb168e 0xf4c2e04f5d854a 0x8341cd831e8b83 0x1d2c5a04f5f85f6) (w 0x225c71385ba9683 0x1f403f83d3111e 0x2d7a040c9cb0102 0x7fc17c82470f96)) (q (w 0x1be639986f88f97 0x13bc2798425138d 0x223e2a6851d0a36 0x2bfa3a7c74f0ea1) (w 0x7fc5dc4751861a 0x2bae5758324912f 0x386c5b584490c35 0x1e2c33482070bea)))) (q (q (q (w 0x19a65e287dd146e 0x14d257fc3c515d1 0x20e40868d7113e6 0x37e465349f38242) (w 0x2ee60e685f50cba 0x3ba25aac40916a9 0x3ac6414df98cc6 0xc0466e89ce9907)) (q (w 0x199c5318bc4939f 0x365c4044e1b8e4e 0x68c64c843900aa 0x2efc11f82470486) (w 0x22543c78a4506ae 0x222441c85331106 0x186a6cbc12109c2 0x14cc37986191c2a))) (q (q (w 0x91c3ba88090872 0x20e456e8357047e 0x3a4444888b148a 0x81c70d873b01b2) (w 0x4842ac87270cce 0x14ee29d843e9c37 0x3a0a713c7430f01 0x25d2305c7130c16)) (q (w 0x243a774c1cd0e4a 0x34ea630cc61074a 0x107c7404d3b8e92 0x25fc18f4e81884a) (w 0x5540628d4c9ec3 0x228e37d88a29ec7 0x1d9a566c0a71599 0x119a34ac7490d2a)))))) (q (q (q (q (w 0x67c09442838506 0x382a094c35706a6 0x2bda524cbbd1492 0x129426e4af78d4e) (w 0xfd40e583d29ecb 0x2bde57b8ea69ecf 0x10ac1198ec5115d 0xf6c2604ec58e3e)) (q (w 0x13dc09785468983 0x19d46558ba49ed3 0x3dae11580609957 0x3db60f98201145d) (w 0x3bd264ac7331929 0x1c6c75d4ef581b2 0x3dbe3978d6e9d77 0x4ae21d82470255))) (q (q (w 0x2dc2530c67914c1 0x27ca5b8cadd113a 0x3dc6391865f086a 0x73c0ae8b231bf5) (w 0x2c8e0de81cb0142 0x16cc74fc5ad1d3d 0x13cc6c184049ee7 0x31ea6c1c71b0e26)) (q (w 0x1acc0054c7b97f6 0x1b2c5334f758d5a 0x1d2c3a48e7c9eef 0x2c5c2ac8a029ef3) (w 0x28443338a090e76 0xc9c50f888b039a 0x3941d9896103fe 0xec44bd83b5124e)))) (q (q (q (w 0xc5c1c78399120e 0x3df61d58e9c9ef7 0xcf419f830d1a1d 0x13c42888d829a1f) (w 0x195c57a8a7a8a23 0x13062608a109b07 0x3dfe39c83ef06c9 0x4e43bd8c931421)) (q (w 0x147c28e84ab1efe 0xc244718cb90686 0x13bc38f873906da 0x37c40f487189f03) (w 0xc2450883db1ef2 0x214c277871f0e72 0x3e0e7c0811101fe 0x11045088d3f1411))) (q (q (w 0x3e0e39c8f83083e 0x1c647bc85b31411 0xc241ed8df103d2 0x214c277871f0e72) (w 0x35d4508811101fe 0x3de67c0871f1f06 0x28227c0c3db1421 0x2fa27bccf790aca)) (w 0xefc68781e1038a 0x4400481150306 0x3de439c836d11c6 0xd0f8982))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2251510887994791519974630409420804),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(14,10920940892388331929605),(19,126033652970105136648265733),(20,102816686514310),(23,1026937276964839561),(25,116561655931021),(44,812120101089506725772176728081),(46,9740061028098951421956),(47,9740205143287027277828),(48,8560118005452407709829),(56,756688309946753156),(57,900803498022609028),(59,3166831055063687137960035355019785807245508614),(60,1053962173800874068),(64,40545916528972020640014761036574990470),(66,544755279439118144216222564484),(70,14942214005766452543494),(74,89464348029142592689324040),(78,77077323008161509486805144),(79,4353918045686252249124),(80,95668115996806),(84,99135754527523827993837585),(94,124826092412243082874101779),(97,124824616366432827151122451),(112,1387155418501259283),(119,1053962173263609884),(122,1703885825068828578298268649308164),(126,1008923425392271509),(133,1144013822027341973),(134,124824837894019089818902553),(147,1338772741642229448518014897012740),(148,6288235307460345269194200354848786),(149,14290783158438320202267231978667524112),(154,9076626847213527654544),(158,819742003801809042),(159,963857191877664914),(160,963870386419859607),(171,8523359636839957029022),(173,13422993545),(182,6899866003371560403078),(183,77078245363381793302241437),(188,8080516166485946712196),(192,959382731590189211),(200,14831755317),(201,121506639339669),(206,2474746151792047943833322229522457),(211,117657945956498),(214,117658147291287),(215,860289793879400594),(216,123160269340827),(217,959370087005331604),(219,77078245480485829914345686),(221,9408970004807829405853),(223,123706736320646),(227,1825580282690812405835944039596036),(230,974901),(235,12482740282),(236,9002857885317668905129),(237,130869835760325128897200163),(240,9076653869361651818659),(245,11437512780695071825939),(246,117110270763165),(284,1026919682362613907),(294,10846928735012546469922),(304,819750800968704162),(305,1035923583082487970),(306,1035927981531652258),(316,10920801280799883427865),(319,8707709974639684116620),(321,65289669010057028515078313),(332,9002857885867424587923),(337,1058449278136254627),(340,9224430486133851701423),(341,31572978455940616733660362287638347922),(351,1126312869398135118029405629625075843796729862),(352,742796666782169733297973993489),(364,10920972448372451778596),(369,100067035119783),(372,9408884439712303333544),(387,94905178111039494720577559),(414,846777897163456660),(419,1044961020786090148),(424,1396149973036613654),(428,8486529193584326156325),(429,1148548759279820979),(430,9408884439712303358135),(432,855785096552431766),(435,1107986675685277831),(436,968375087236694163),(453,69823915659915026832359586),(454,855787295844155546),(457,1148545463832068286),(458,8043699253277296402579),(475,9002853380617992962196),(476,959369537115160733),(489,105015910989958),(496,9076640358562769789097),(501,140200082071711),(507,89070240825411),(510,59485062437015105915108400262820184068),(512,887298196832829572),(513,109412279795844),(514,950348591616016516),(515,41543364945225077446666102257808195741),(518,2150185509078721673959301611405318),(520,1148547662452605062),(521,107598235323386771469148165),(524,11953868503918762827780),(525,11953940561512800755716),(526,11953940565911115702276),(532,1053968221517553861),(534,954875284611965060),(535,1026932878649892996),(536,1148553160010981566),(539,179226167279687),(540,179227241021511),(541,3763523139640452431888),(543,14362935495),(544,15436677319),(545,15436792007),(547,99517413531796),(551,881445952805698035491350847497),(552,71032730632416633300484259),(559,74357535124988017411506326),(560,74357129229057803381031049),(576,14942340130748496445506),(577,11437445230550092947478),(578,15033950391),(581,604185167217784900915444359316),(582,1582206226354241226135316910358532),(583,77077212341178725563400278),(584,8671001134076987064454),(586,128657491853447),(595,15973810381),(599,266421884509147857416894484222657335166379216836018180),(601,105015642783788),(602,56825896861039181792673924),(608,8486470648443740299366),(609,11363464594522804396052),(610,9261373532570748764310),(611,7859159753297432559773),(614,184723389906960),(622,1008921229187940496),(625,12544200351321898524692),(630,15052948535398095282194),(637,5071211541164949221318197744296099),(645,7221379650771543236786418746949652),(647,8560320693827207323812),(648,567040921077903856918271672452),(653,990910679573102740),(657,1693418337990385752),(667,9408965504505797263494),(669,122610110759111),(673,999917878962077846),(676,140203505017022),(679,12618036868861838139465),(703,103367511427536988922372166),(706,866661395011171209219940794390),(709,1022641234502095135462077472788),(711,9076793500193768792262),(712,1148553159742546110),(716,77077286146198008965292202),(720,1071982619355881673),(725,262471399174598936929398964252),(727,140203236393161),(731,8560284665580145475785),(733,65893984296366659362726035),(734,123160135106716),(736,71637525628660968320008326),(737,15973720269),(739,192420910940190),(747,119989614136321549866778630),(749,1008928926708973726),(750,1144037465621479582),(751,1144036915261628574),(754,8707908163813708046537),(757,9224227824150619988131),(758,567041827846181654322352562310),(763,250093812170447533423001124868),(767,14905446649199623692322),(773,604183353829078000268958310563),(774,1053968771944571042),(777,837765198806908986),(790,11437841605045889982514),(793,1062977070777794724),(807,1071984270166769830),(809,1582191373794627758048966672064521),(820,31133566426172603503026196),(827,1148553159608295614),(835,7969961814379738636420),(836,8781681604567632257169),(837,1039906509295987820911399493677),(842,77078097897524390775996594),(848,13134563722822712401961),(853,18112881625598445728196437345271070724),(860,73752924623208766164541604),(863,201218077835310),(870,1148547113099509926),(872,1148541614467752105),(873,1144045712696983726),(882,73753109104167449840394373),(892,9408681751889541742758),(931,3837314614587719729177),(935,1130529414847176891),(936,9002857884217620324500),(943,1148555909528281296),(944,77078282238853341443973270),(949,140203706269886),(950,140203236565190),(951,1148548761561784510),(952,14351864145614343290884),(953,14352044320389790793794),(954,14499438098204019703812),(955,2150187987981889525463080228667396),(956,14647012050793696116740),(957,887299847174111366),(958,116561655046169),(959,14610172612439680614406),(960,15237560108916392214578),(961,15089787958356128956422),(962,14351918195407746891782),(963,31435797948646748888268820),(964,93393504530379917767442468),(965,3481897),(966,3514653),(967,3547417),(970,125357748953229),(971,9924825742699498405954),(972,3219725),(973,126034132481866612198375459),(974,14462598659850004201478),(975,15053020601789300105250),(976,14794640053176776130566),(977,15385134061506068627506),(978,32702415028987189600061777988242621852080230498310),(979,15532708014095745040434),(983,4353854988144777306119),(985,9002857885867424719011),(986,3514649),(987,130855642439825),(988,1148541614803312841),(990,14499618272979467206722),(991,3547421),(992,3088713),(993,3481959),(997,31435871586986662495100969),(998,3547433),(999,11363577188362316300313),(1000,3547437),(1002,1819481190579929104),(1004,140200350515383),(1005,1693418336983523369),(1008,113944653095951862753304596),(1009,2393542227302386202213211216969736),(1011,99516809453721),(1013,3547447),(1014,3383611),(1015,3416379),(1017,571997517122971441599870042246),(1019,3187007),(1022,23576378033472625478598662),(1023,9076766462650938220691),(1024,3252551),(1026,3252549),(1029,3318087),(1030,3285319),(1031,89070240825423),(1035,3514697),(1036,3514711),(1038,25234210844),(1039,1062977070777671843),(1040,14610298737421724516418),(1041,89464347790447414392070149),(1042,1053962173263970376),(1043,15053020595190753755202),(1045,774708206148550700),(1047,7932955736791659724959),(1048,3449173),(1049,1099008066954502308),(1050,13208400242012188368963),(1052,3383639),(1054,569521333189429615480280219736),(1055,31435871731112846156939289),(1057,139648849559684),(1058,1031441426414936227),(1059,3657463784646893457203755161957578344646115334),(1062,8486529183691675041897),(1064,729668911339962396),(1065,1035916984536039526),(1066,963859390498111574),(1068,14362787959),(1069,3449189),(1070,1607906571194302524),(1071,9002979499001893167261),(1073,8154447273364238590130),(1075,3449191),(1076,1053962173263806516),(1079,8449428540408032542774),(1080,11363464594523139973161),(1083,89070643503128),(1086,126456052408487),(1087,881506399244266231986502672420),(1088,954852191243370580),(1089,12617996332616766644249),(1090,1126003273486450847),(1091,71333892221200011579588752),(1094,3449209),(1095,604181237950562666751395528793),(1099,217899512024282899731844374548),(1100,1053962173263740972),(1102,3416445),(1103,8412471988114417819676),(1105,1112510068736827588),(1107,1130522268021588116),(1111,8707894651364685938852),(1121,1148555360376570046),(1122,1148521271623303322),(1123,1148521271623303338),(1126,9003078578194030895252),(1127,983017480915911197966488092676),(1129,7933059316282608001171),(1130,529870376669163829950157144080),(1147,8449599696438547857609),(1150,11437512784544772055078),(1163,986391134744920196),(1166,954846687443263509),(1178,1148520721598988442),(1181,762603709034301523601597472788),(1192,74357608907455764484284594),(1195,1148547663124029610),(1205,67103352950441143751065734),(1208,57430765657770610398552216),(1215,102266795630643),(1217,123158725328985),(1220,9002970478057132277913),(1227,1031426580591124525),(1228,1148544912062464058),(1231,7859159751647963676829),(1239,117661167190105),(1241,139651399745625),(1243,900819991233503286),(1245,8191345281055680061594),(1247,31133566376635756515336233),(1249,123159664853081),(1251,7895936130260004798553),(1253,102815948365981),(1255,3456776132010745013923110694575492904293367812),(1263,140200014946454),(1265,8449455562006669402260),(1267,846786653983331405525146026057),(1269,567041525614650189470453932166),(1271,3813588059175486948345042339932361803157258244),(1273,68626567589030498257702515055616516121),(1289,103907338846236),(1290,123159665246297),(1291,846844682090604492249562013718),(1292,886458763938104537795170590761),(1293,52594619603403980974112900),(1294,1040432681274646664),(1295,3416373),(1296,3088693),(1297,140200551514246),(1298,841834894010688850359902347284),(1299,15089733908562725355524),(1300,130857454805137),(1301,3449141),(1302,228706338275416),(1303,2150158270771006118228631549427716),(1304,3416405),(1305,1387141674270367764),(1306,1098981675319369875),(1307,3481957),(1308,2924853),(1309,1582191373794258791636246970105860),(1310,1148545463832297638),(1311,1053968771944571045),(1312,1026915284316102803),(1313,8707894628271988703377),(1314,3383607),(1315,3383655),(1316,32644797613785567904186404),(1317,33249445000048514215288873),(1318,104466222588073),(1319,3088695),(1320,8707894628272794050705),(1321,169328750534676),(1322,3514709),(1323,3984911083526131318804),(1324,36876222409330266118463508),(1325,11363649245956488470569),(1326,1148555360443547831),(1327,1099005318040756393),(1328,8449514112650317242516),(1329,169882466189400),(1330,923341289315139741),(1331,15100919942),(1332,11437445230550093021225),(1333,129757943177361),(1334,11363649245956354228269),(1335,1387164214124494893),(1336,1049448671051579432),(1337,886458763938104537794700689430),(1338,77078282319927483605622948),(1339,1261083218116026390),(1340,1531271707766267924),(1341,126457260343401),(1342,9003074084491282948259),(1343,9003002018649833939091),(1344,227807566732857313112256561172),(1345,26598581888537805231144980),(1346,26297272793356932942602248),(1347,465557787926264815280205399265674623598614),(1348,9076798002144061595846),(1349,3547445),(1350,67701543152012896275398660),(1351,8560320677881603981457),(1352,886400735498763035597200613417),(1353,100065961246871),(1354,197370256883800),(1355,9076870067985375895718),(1356,123159665344601),(1357,959370087072440467),(1358,9076770979996407218326),(1359,9002984002601855647813),(1360,74356833941526190025367704),(1361,129207650459804),(1362,2150158270771006118235229424582662),(1363,122606016749714),(1364,9003056068991047205027),(1365,11274616856),(1366,15302074468),(1367,837758600931737658),(1368,7859114700806403817619),(1369,567045152502920110435027959940),(1370,954858789118541908),(1371,9003033546046450606276),(1372,1603338098971279396),(1373,35667149015778442175201300),(1374,13909241395078958186516),(1375,761199607497826440),(1376,815244452428021896),(1377,815246651652620424),(1378,187474652233816),(1379,1031427681110368419),(1380,1148520721598955670),(1381,14020074994553131016221),(1382,33551602424751258544971782),(1383,129757943177417),(1384,125909182521517),(1385,1531271707766587412),(1386,9003002020299303198868),(1387,129208119943341),(1388,1130524467246309524),(1389,9002857885867424686243),(1390,3416421),(1391,126033911292098154500366356),(1392,8560190070743765426328),(1393,1040432129505411206),(1394,100617059377302),(1395,35667148997748098599198745),(1396,1396149973036736550),(1397,2109620692288900978903601092263956),(1398,574469467638996418572978274436),(1399,140204511707319),(1400,1387138925356941332),(1401,1697886199932551188),(1402,8560320698775009566884),(1403,36876037982439517922369577),(1404,125359359328361),(1405,3088681),(1406,11437445230550093045801),(1407,1396220891536728102),(1408,9003074085041173471428),(1409,75564800543957035399643270),(1410,1031425481348817032),(1411,1107988325019869334),(1412,9408663734191557648528),(1413,3726625148993857298457),(1414,905324691513958536),(1415,1148520721666203798),(1416,777520038636113977860575043625),(1417,8412670144302153113621),(1418,77078282301909235865731222),(1419,1148555359034204350),(1420,1148519072331612310),(1421,8523395679382683590806),(1422,130857454805193),(1423,9002970490152766570589),(1424,3121493),(1425,70125704325397573964865670),(1426,140203303501999),(1427,32644797613770723155132457),(1428,9408965512753342562463),(1429,846815067318801235305653002262),(1430,139653010940059),(1431,1603340847884836900),(1432,10469212184),(1433,1148544911861596326),(1434,8560248627436069265541),(1435,8449581680390569140357),(1436,73753182918166990569373865),(1437,1099007517265797316),(1438,1387141124380270633),(1439,9003002020299303198916),(1440,1148553160883445979),(1441,812120101274010199155186147398),(1442,8634085144975337824411),(1443,11678228614),(1444,8560320698775009304709),(1445,140203236565200),(1446,3837337146331765121049),(1447,1040457422299799716),(1448,1148555359906701527),(1449,619044377030187124733630783666),(1450,9003002020299101339717),(1451,73752924596188818204934349),(1452,1098981125765111972),(1453,995382389537726610),(1454,131403183644834),(1455,1387137825644060708),(1456,1126003273486491802),(1457,11363577188362316185625),(1458,3837319117087701352484),(1459,9408848394420596031574),(1460,10470236188),(1461,89464311009554755215458312),(1462,89464311135655545251635236),(1463,1108014716520554662),(1464,126034501659974905484509220),(1465,1697905439708200980),(1466,128655344099495),(1467,9261256435132012273865),(1468,11437512782895236112425),(1469,8707786544080223502493),(1470,108206203411816663474823266),(1471,42374132442590650273090883088098410644),(1472,129755862343825),(1473,1693418337990279241),(1474,206715098931273),(1475,9003002018649834406021),(1476,17047535735),(1477,10330573038179483590676),(1478,10330559527380601479188),(1479,139649519951925),(1480,1032473428561955796012945842181),(1481,5071211536932491250450796930990230),(1482,8707858611021116973220),(1483,13134568225872584286281),(1484,9408938482908637126819),(1485,94906986175694842307764274),(1486,17047142519),(1487,631419546256495273124151230629),(1488,1031427680909017257),(1489,468424944620576788),(1490,8523251547150365376681),(1491,226507315019864),(1492,31133566426172603503026198),(1493,129757943013577),(1494,604184865318429938479321612420),(1495,73752592536779443454746829),(1496,99139185693987378546917384),(1497,140202833846406),(1498,631425288617240460211600359558),(1499,13208400242012121243718),(1500,33249445000048515221987369),(1501,15839395951),(1502,13208332683068834390054),(1503,11437373172956055093273),(1504,302090013977359655127617077268),(1505,841892317396766186440424194068),(1506,11363649243207575085076),(1507,1582191373794443236556237485244420),(1508,1387138925357015076),(1509,12544339963460102823956),(1510,255045572327589054522597621764),(1511,32644834507276463230050340),(1512,9261121310098747441318),(1513,828761848245624980),(1514,65289853454972069885542548),(1515,65289853454974268908798100),(1516,1261089815185793032),(1517,11437512780696078565398),(1518,26598581879528956708945928),(1519,846776247090708628),(1520,604182447134690762501706154132),(1521,129758144364715),(1522,128456928560109905164804137),(1523,9408970007007054176453),(1524,105015642554502),(1525,1148545463832297670),(1526,8560194574892745932953),(1527,84628054391824420939399176),(1528,9076798002144061104275),(1529,1099007517265797284),(1530,905324691513983121),(1531,134705677983913),(1532,1144045712361414830),(1533,89464347821972611783745544),(1534,1693476618616234069),(1535,9003074083391570256068),(1536,8191327264457341984921),(1537,15839395945),(1538,1044934630695026852),(1539,117657945448533),(1540,103367511405016791560798230),(1541,9408663734191557681286),(1542,3088727),(1543,129208120172745),(1544,846777346602279046),(1545,3837386693624382169126),(1546,123155503587413),(1547,9408938480160462266546),(1548,11363464595622852927529),(1549,4353872999242873085972),(1550,1026913077574344741),(1551,8560320691625230835845),(1552,15301640216),(1553,64986552030362043277246598),(1554,128657894621388),(1555,15495814520449895202845),(1556,8449410519962276364451),(1557,74355948497810652570968233),(1558,2080792),(1559,73753035317191151377784965),(1560,15570960495),(1561,1531271707766267929),(1562,107598235323379625314517013),(1563,257507548283359593711190442004),(1564,140203505000656),(1565,140203504828589),(1566,75566645439072129009426595),(1567,11437661434118532382758),(1568,93394020850040255082283034),(1569,1107988324952645789),(1570,3726638652645578285097),(1571,56826376494404445089841292),(1572,127008962420909),(1573,70730204146705234585125013),(1574,130857655992493),(1575,15839592559),(1576,1044961020786090153),(1577,8781690636508180324518),(1578,123158724812885),(1579,140203572134119),(1580,70125372288515545213771921),(1581,1391671665398423588),(1582,604185469781294710348062105748),(1583,1693418337855938585),(1584,837768497206894651),(1585,35667296643782474791059492),(1586,3984960646214125461545),(1587,140203571937455),(1588,108207678930658481849253926),(1589,51512574844283072868559668243350306854),(1590,104465887019143),(1591,995408230208610474),(1592,89464348038150891455676424),(1593,6789163018732612755589),(1594,8781690615065019236521),(1595,1112518865702125732),(1596,93696104843578564000661529),(1597,3300651859808483069471864088856859972223434756),(1598,8781695141208057897161),(1599,31435797948630255207292957),(1600,13208364209366676987945),(1601,102762089264516543759458309),(1602,1582191373794258791633498526580740),(1603,56830784998207272559928974162472091673),(1604,12544200349672429264915),(1605,15237393441090730926099),(1606,89464347758918368374235141),(1607,381130874041596086948024770287626294034436),(1608,25691703047370651400871958),(1609,631423777976407215946939539619),(1610,140200283398255),(1611,13208332683067693391913),(1612,3763460089245669244944),(1613,628941247846624910751009652919),(1614,1053962173263822902),(1615,46527969874944918816594938571400577032),(1616,10330856806740603904008),(1617,107598382910851810972770345),(1618,2190757759251544668352068463411268),(1619,13134568225872584024105),(1620,2941237),(1621,1040435979876753577),(1622,9003074084491283243209),(1623,1099004218328064201),(1624,1053962173263708200),(1625,6936804533563640938629),(1626,1860053724232704050),(1627,102762716471831098466869268),(1628,1098981675453816980),(1629,153937533673479),(1630,108203214755541697383677987),(1631,15237830327094399754299),(1632,89464347903035205851840537),(1633,1008905833407086636),(1634,26599578035236885074485268),(1635,1098981675453816996),(1636,13134568226422339739683),(1637,487335862188254038473221401601543793688617),(1638,11363577188362718978073),(1639,1540282755446382614),(1640,108207679151342560238952546),(1641,10330573020586223763473),(1642,89464347776934416151093256),(1643,9408947464267556602022),(1644,1148553157192097958),(1645,140200014946470),(1646,11437512782895235981337),(1647,71334740861516989100040349),(1648,9003074083389556687011),(1649,89464347821974261319671843),(1650,540417582215828345356596821566431277760518),(1651,10330573038178409807889),(1652,139650460254269),(1653,564532698138107373520033136656),(1654,1531274456747122755),(1655,99517815881782),(1656,1008905833206161436),(1657,103915995889692),(1658,67703757013528611200942096),(1659,76770700660638330011238416),(1660,1531273906991308868),(1661,11437445230550361497641),(1662,1053962173935091798),(1663,1071983718397567139),(1664,386269332112014665571836854288),(1665,828755251175686183),(1666,140204243247326),(1667,59489889687644719326815724927050891286),(1668,129758144364719),(1669,1387141124380139545),(1670,881506399096678750456002289700),(1671,604184260338817625271976501350),(1672,77077581321130277935431752),(1673,1040454672580264008),(1674,140203705229375),(1675,1062977070777917636),(1676,9408839395470833500358),(1677,119686534117683002794442758),(1678,85837127663796649277497364),(1679,60452969431751204641767452),(1680,69217681669002059599462444),(1681,8449455563656137965612),(1682,9408668240540568248489),(1683,123157986246684),(1684,212947450041573385342862540804),(1685,2474721398129787400523740674031676),(1686,7221379650771432515789579843346473),(1687,1053967671761666148),(1688,1044961020786155693),(1689,609136625549358428175966994597),(1690,9408852906269715611846),(1691,13134550210374361522217),(1692,3457018417210073632517848702781493931560738841),(1693,1148553160681832623),(1694,1022435876964696212),(1695,9408947486809692741830),(1696,70126147119328882098208916),(1697,14499438109751106387972),(1698,887309743919513732),(1699,10330573020586492239877),(1700,4949472510447811757483962417119432),(1701,9003002018649834405957),(1702,100065759912082),(1703,1148521271421804678),(1704,1148555360443162791),(1705,3456776133339972999802994985281808532812906500),(1706,567041827846105093127747567750),(1707,1031427680908943508),(1708,9003002018649834152084),(1709,9076838541686392299686),(1710,304564685535939171768556896278),(1711,292182262275129503885929160724),(1712,8707908163812835106949),(1713,9408965501206054174854),(1714,767558491469035524589785260057),(1715,886400735498763035597200875593),(1716,113945612425733335698653254),(1717,107900983327660189825146950),(1718,1042378157802076468892043608100),(1719,77078097897524392185446578),(1720,1022571721747150195846537592854),(1721,99136972084698533870510150),(1722,9003002018649968648388),(1723,9002984003701568995421),(1724,2941257),(1725,19608344260406572436250161416688418884),(1726,103367511432038939215175750),(1727,609131789255712101706524459157),(1728,923341289315188876),(1729,69521684254557561569968233),(1730,1098978926540464292),(1731,13134969048988400787554),(1732,1031445275377049801),(1733,110627633467188045274226724),(1734,9408965512750322286726),(1735,9113790569483148492948),(1736,7971754532725210308949869229817860),(1737,140204511649967),(1738,206723823353944),(1739,4203851097823481878875399682963338270123171846),(1740,196270745256024),(1741,60755274759210546018631814),(1742,69521499733066483058941977),(1743,421996660355358394052522362193109764456468),(1744,102258474131485),(1745,126034501605924562660786236),(1746,13909331477518141374500),(1747,207996898847158477818741964804),(1748,140204511682743),(1749,35667148997742050480013348),(1750,968391031162069145),(1751,3984965149813752881188),(1752,11363649242107258019859),(1753,9002826357370961297556),(1754,534854479687616651637969551493),(1755,3837337146331765317661),(1756,3837319117087835594788),(1757,8449622213886928822429),(1758,9224371956933029175443),(1759,2287662006658077589530),(1760,8560194574892745916561),(1761,8560194574892745916569),(1762,1144045712898310318),(1763,631424986459599560496505225350),(1764,1008909132882002052),(1765,1144013823168233604),(1766,140204511772847),(1767,9076770979996407218199),(1768,71335183677956398759051412),(1769,103366643876023),(1770,1107988325019869350),(1771,544758907139085341769740632196),(1772,1148544913740472486),(1773,1144013822497169554),(1774,127557309145285),(1775,1031434827935850629),(1776,98967589724219),(1777,15839592529),(1778,1053962173263577112),(1779,8707921674611717644457),(1780,604183655912936430039030988932),(1781,64383085249239957564981382),(1782,7895891067320796766232),(1783,125906229469350),(1784,1107989974220185766),(1785,302090013829781198936836644889),(1786,10330573032681254363144),(1787,8449581680390569533588),(1788,89464311009550906924777497),(1789,130857454797000),(1790,5152341173534631584959373908279443),(1791,9003056068993060470853),(1792,1878068122071302204),(1793,107602884474919770533830729),(1794,130857454854279),(1795,104465954168967),(1796,1112518865903722660),(1797,13134568225872584187940),(1798,139653681987788),(1799,3800421132487614603289),(1800,73752334156244027620753555),(1801,4990042282624419420395920449667224),(1802,269896318663066720822047588356),(1803,941344691298836612),(1804,126455314186407),(1805,137488533294413990221023984883129714417670),(1806,140203572134063),(1807,9076653868811560362134),(1808,9408911461862038093992),(1809,119988322805682997972582406),(1810,9408951989860101210270),(1811,15237542083521692524594),(1812,6936818041063988297868),(1813,3726656666494197669908),(1814,8375632551966338752644),(1815,12214255644),(1816,2474721398129787400523740674072636),(1817,2474711493702446693361194245783597),(1818,1148553160145223870),(1819,1058449279075893423),(1820,13208332681419566948390),(1821,10330573020586223779857),(1822,140203504943294),(1823,881516070650823149021578207252),(1824,1878048879073796121),(1825,584376917811004681323682136212),(1826,16783329056789603116392428547187294214),(1827,140204242854063),(1828,140204242788527),(1829,6936763996768344236172),(1830,842268248611438726),(1831,102762089264516544363667481),(1832,9408965495708496035974),(1833,9002857887516893552788),(1834,73752444949314405024374917),(1835,954865381221572661),(1836,9408852888675381747846),(1837,1396170314471628838),(1838,11437373172956055117849),(1839,881470133868051781712339574882),(1840,1148541615004516551),(1841,963872580610531381),(1842,8117540287063193231493),(1843,128104447254665),(1844,1950141657685106696),(1845,1148547662855405769),(1846,93696104699460626340290579),(1847,1148519072331636909),(1848,140203706245335),(1849,1148555359436939479),(1850,8560284665580145418385),(1851,1148544913002537128),(1852,3122439206189172847555971344294500068038483976),(1853,11678195846),(1854,1053968771273293926),(1855,140204511649975),(1856,8634058128326315778182),(1857,604185469449262325870014120137),(1858,1148544911861538985),(1859,631424986976036317172239302790),(1860,125357748199465),(1861,15973843025),(1862,140202833600646),(1863,140203236335761),(1864,54503702640835042062978554688285376516),(1865,1031447472118210706),(1866,140204578537635),(1867,1008923426667380885),(1868,7379400247656378327068),(1869,113945612353666944493731862),(1870,126458937524252),(1871,2721009455905194350496805312209032957884858520),(1872,1008905833676054674),(1873,103367511405016790553763859),(1874,8449581680390435315910),(1875,1603338098971090985),(1876,554629177565569897795158253584),(1877,972888033719558289),(1878,113945095817803035383988232),(1879,69218973125754597615673497),(1880,11363649245956354187284),(1881,604183655912936430039031128212),(1882,1031423831544315944),(1883,8412616112100734443564),(1884,999917878961954963),(1885,9261296970277437530260),(1886,11363577188362450542621),(1887,9113754549483296104617),(1888,139653010940122),(1889,1825629815405912092242252031639556),(1890,71335072925416768129892485),(1891,4706086069875033720018330048471174),(1892,129661131472797063147208712),(1893,4949474985118853765101300158201990),(1894,10330573044776553357317),(1895,1044928033423917065),(1896,886400735498763035597200678959),(1897,1144045712696983723),(1898,9224227824150620053674),(1899,25994783057009696403808272),(1900,125908041441449),(1901,1067476271620522157),(1902,64382236699012566656319528),(1903,13134568225872583958569),(1904,1603411766384828452),(1905,60755311621173496046141574),(1906,60755311661705892692476038),(1907,487340844014201450079562496967700096794644),(1908,14362771575),(1909,9002853380617992831109),(1910,13135149190224514818089),(1911,11363577188362450542617),(1912,7971754532725210340484412470247428),(1913,968374536876777616),(1914,1387141674135920659),(1915,13134550210374361784388),(1916,125357748199527),(1917,8154420250116200046739),(1918,1058473471150563529),(1919,567041827846181647724343140486),(1920,604181238061297200779406622854),(1921,604185469892033728732838142157),(1922,604185469892033728733240836309),(1923,24483625881570601938845702),(1924,15053034105989635784749),(1925,2211005499581592100043406937473028),(1926,1616825255131906068),(1927,26598581879521260396027912),(1928,569517102317941753621516615705),(1929,11437373172956323569689),(1930,604184563013161039129321316486),(1931,574473397201542202150809305240),(1932,421969743184182849975524084990973204103172),(1933,484579372508107798630940965591815636959236),(1934,2211005499581592104553054684184582),(1935,1148541614467563707),(1936,77076031605454366693408922),(1937,103371053314990781107970127),(1938,12618536781614682906703),(1939,334878395169593665187956620903309435486366),(1940,4353900024136890236948),(1941,32644834507274264206811172),(1942,1103508359388889140),(1943,9408947483511224983702),(1944,8117414155484147122321),(1945,292185284589678529463749853209),(1946,9408663734191960432790),(1947,77077655108106030602166469),(1948,1053965472939810973),(1949,8560320675682312306851),(1950,127558718456013),(1951,1031425481080340616),(1952,1031425481885687944),(1953,9408839397670125191322),(1954,463926292862312489),(1955,69823915650907828718575762),(1956,347128892969700126320788211581398627426436),(1957,9408947490108965699750),(1958,1148544913740710054),(1959,1148544913740710057),(1960,35667149024785641564061718),(1961,31434764804860238193000473),(1962,30528070440149266311970841),(1963,7859155248048000762003),(1964,130307430506668),(1965,9003024538847128756420),(1966,8707921652069984215180),(1967,1387164214527172653),(1968,11364032118995359801380),(1969,12215050389),(1970,1008927826593251472),(1971,846779546632134790),(1972,9076770979995400216723),(1973,8560320675682312134789),(1974,17614096554156082120578501895277133830),(1975,9408938485109069856946),(1976,1022615545271150183461595570201),(1977,332154474597802044738379554708617598042264),(1978,130307497607301),(1979,140203773403270),(1980,8486470664936549163110),(1981,41543040292961199395580122247379853353),(1982,1035951616198942773),(1983,7932951233192032354454),(1984,126456656486502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c5088e591411 0x2ed45044f8386da 0x2ed639c88e30ece 0x37c4131809305d6) (w 0x3e0c7c2ca1107b6 0x2842687c7391a1e 0x98c04982eb176a 0x1ffc0f08853044e)) (q (w 0xdb41a187391be2 0x2ed67c08d0f0612 0x2d845538ee31c25 0x3bcc41781d10ffe) (w 0x3e12417c73906ca 0xafa687cf830e72 0xcf41de89610406 0x60c07385a7022a))) (q (q (w 0x27ec4f689c511c2 0x241c1b687ff1ef2 0x3dec4d481d50012 0x386426089451a1e) (w 0x1bf439c8df11f06 0xc6c5da8f811e5a 0xafc0e28926857f 0x37c4687825b1de6)) (q (w 0x1ce41b68f8106ca 0xce41fa42bf8612 0xdb45da8f81057e 0xdb43ec8a10857f) (w 0x69c3598a408983 0x34ec2088e7d039e 0x7846f8836504c6 0x1ccc1ed8e590862)))) (q (q (q (w 0x13041de8a111412 0xafc1b6830911c6 0xd0c37e8d508983 0x2ed600880c504c6) (w 0x299c04d81cf027d 0x39646f88365176a 0x2844504873307b6 0xafc1b6830911c6)) (q (w 0x233435d42bf8982 0x89c0638a1a8983 0xdb45ac8cb903b2 0x44419e41d98762) (w 0x2ed639887669437 0x1e6c66482b519c5 0x323c64285f90606 0x1f3456e8cd3029a))) (q (q (w 0x225444584170f1e 0x157c333873b0f0e 0xad607382030e4e 0x28244718e8d1421) (w 0xb5421d45f987ea 0xe2472286168877 0x16a42d181850bee 0x1fb456e889d0eba)) (q (w 0x199462f88891116 0x38c06b86a70e86 0x1c246e685de8f37 0x14742f88a670382) (w 0x177e26b857115b2 0x27642ef8bb31421 0x238c47080d50f36 0x27ec393830113da))))) (q (q (q (q (w 0x280c35385591be6 0x224c6ca45df8e86 0x53436587b5163a 0x2c764718a1114ce) (w 0x317a687c78f0299 0x177c58e89d916e6 0x15646f989fb0e3e 0x249c1cc8a030242)) (q (w 0xec44d48743077e 0x1a9c15f89930e4e 0x177e2fc83bd12c2 0x1cc469f8a2513f5) (w 0x317c4458a111462 0x1a9c22089d90ac2 0x1ee65d987b8944b 0x1ee44ec879b1449))) (q (q (w 0x238c47085df1422 0xefc493839913da 0x26a418083bd12c2 0x264c39385f90762) (w 0x159404e45df857e 0x179c7bb876a8f37 0x1b5c2084a2587de 0x39f236bc5f10ed6)) (q (w 0x172c20886b30d5a 0x2ecc47183ef0dae 0x1c1c71a46d791c6 0xd5c136814e963b) (w 0x238c51286d684db 0x28242ef8a0d0bf2 0x73c50445df9422 0x3c7a2efc5df120e)))) (q (q (q (w 0x4740a645f987aa 0x289608e8b728daf 0x1cc42e78b150ed1 0x238c3dc8a10962b) (w 0x1564501856113b2 0x2dce2ef837b120e 0x288c051812b108d 0xd4c08b8119162a)) (q (w 0x205c66e8b7906aa 0x27ec4448893148a 0x29ec3cd805b0fb6 0x28443dc844113b2) (w 0x241c4f688e311c2 0x1c9c1bc894506f6 0xc042928b730bbe 0x4ae15f89931352))) (q (q (w 0x249c3c780e7029d 0x1f6c0dd89fb112a 0x276408b879b00b6 0x1ee458a8b170882) (w 0x238c09583c51422 0xde44a2837b120e 0x177c15f89930e4e 0x17e4508412b96e6)) (q (w 0x15c4752412b8256 0xe8c0ce89fb0377 0x283426b8ad112c2 0x222439d866714f6) (w 0x1c9c4a28bbf148a 0x6ea0cec7430602 0x1e3c13641bb89ae 0x39c4168837148a)))))) (q (q (q (q (q (w 0x27ec0e489271866 0x199c53d8a0d0376 0x2dcc3938379128a 0x4ac50181210886) (w 0x264c2ef837b120e 0x212c2c2426d857e 0x25122c2c7a11932 0x4ac50181211c76)) (q (w 0xde41bd890716e6 0x1e6e15f89930bbe 0x1e6c2c2805b02a1 0x222444a88390f1e) (w 0xf1c1e4826d0e76 0x27b44708301033a 0x2dcc3938379128a 0x4ac50181210886))) (q (q (w 0x264c2ef837b120e 0x238c533412b857e 0x1acc15a8a0c833b 0x172c7808e7d13f6) (w 0x25845d984110bce 0xa9c3b586fb0e12 0x1b2c72382a9053a 0x2714471819d05a6)) (q (w 0x241c1f8894513da 0x264c2ef837906f6 0x2844463874d057e 0x4ac4d4830b0762) (w 0x594645412b9d3a 0x2f1c06b89ce82cb 0x80c66482c1191e 0x222c56e87d10cce)))) (q (q (q (w 0x1c9c4448a4516f2 0xe8444a878f1a8e 0x9b618588c6833b 0xaa6049809b03a5) (w 0x231c1ea86990ed5 0x4ae0958a08856b 0x222a15fc6790bc9 0x15d476342c196e2)) (q (w 0xbec1c443a18846 0x13bc2b4851c8793 0xa740c782ce8b0b 0x3cea2efcb471c9a) (w 0x3924584469984a2 0x1e6e39981cb1cf6 0x19fc3708dc51701 0x3d523e8c4d90126))) (q (q (w 0x3a1a423c6651b5e 0x3d9a470c7311446 0x1e2443849c586fe 0xe7c18f49ed979e) (w 0xdfc1474b0985f6 0x5d40424b1780de 0x2ece2ba8eae96e7 0x107401180250649)) (q (w 0xf3c188838e979f 0x249c01489a89933 0x238c1d5839f0053 0x299a6cac12b12f6) (w 0x135c33f8a11164a 0x2c2c4ec8a0911c6 0x241c095897b1b2a 0x2bfc58a4dc5941a))))) (q (q (q (q (w 0x1f5c5018117148a 0xbe47778a850fc6 0x7344718e591326 0x4ac4bd80ed1412) (w 0x12c50889070abe 0x19ec143828f047a 0x1042542cdc51b2a 0x295a535ca6b1446)) (q (w 0x5cc4d489270b4e 0x172c27c8f4302f2 0x1a7435686b31cfa 0x19ec0c88a1114d6) (w 0x25ec0768a0911c6 0x214c0f889070256 0x3714542822b0432 0x1564662417393f6))) (q (q (w 0x396436889931406 0x3940b988e31422 0x241c50481c9124e 0x25ec7be812b12f6) (w 0x280a0b9ca090256 0x27642ac8a110f72 0x7344718c5f0e76 0x4ac4bd89071412)) (q (w 0x2c24072802890a7 0x214c44a8a8b064e 0x238c50683590cce 0x5cc7be8945120e) (w 0xa6095897b1412 0xfd21acc1c91411 0x264c4b083cf0766 0xc9c51989a903fe)))) (q (q (q (w 0xd6449380e51a16 0x5cc7be8945120e 0x2a2c095897b1412 0x1ee44ec4359912a) (w 0x15642b08a111406 0x28240e688e30e76 0x214e095897b120e 0x16cc2d68efd1cf9)) (q (w 0x6ec21184431eb6 0xd64429865714f6 0x1c6c01481731412 0x169c56f40298052) (w 0x29e474e48538756 0x1ee43ef8a0314aa 0x238c1d48a1116c6 0x2b444b081ff01da))) (q (q (w 0x29ec3338a0d1412 0x157c0e683590e76 0x25ec483802913f6 0xa60b989450256) (w 0x4843a68d631325 0x1e3c685814d1352 0x195c39d88951516 0x17a450186e10ab2)) (q (w 0x249c3b580e50b9e 0x299c0e881c90d96 0x25ec48381cd11c6 0xa41f88a090256) (w 0x4ae17686d28053 0xe42014c0291421 0x5ce0088317154e 0xe3c1c68319154d))))))) (q (q (q (q (q (q (w 0x1d9c3b4817316ba 0x1a9c4f641738e9a 0x28240e7802886b3 0x1ab436186da8053) (w 0x1cec2b088c8920f 0xc8450f888b0cfe 0x249e32b83ab01ca 0x2643098ac911cd)) (q (w 0x1140238097011e 0x2ccc58a4613917e 0x3446d884307b6 0x11c0078005008a) (w 0x239a4a2c8bf0092 0xd861ba836107b6 0x14677836d06cd 0x73c46d4367917e))) (q (q (w 0x1cec33088b292c3 0x2ccc44583730052 0xc841ed8a1f1c0e 0x21dc2a980ed1086) (w 0x11c0078005001a 0x25ee0e688d70092 0xd86023804506c1 0x7fc46f86b91055)) (q (w 0x12545b281f1040e 0xa445986c30cc2 0xdcc1ad87150e06 0x381c63684311666) (w 0x271c46d884307b6 0xe7c1b0897b156a 0x25141b388bb05f6 0x11c0078005001a)))) (q (q (q (w 0x26404b808f0092 0x8ea1adc613117e 0x8ee14682850c46 0x22fc1ad873311cd) (w 0xd864b089c686b7 0x9d21b3c7f5075d 0x16c13c8b6b0876 0x10c602d8c70875f)) (q (w 0x2afa21dc7310a95 0x9d2309c0470086 0x235a35ccdab014e 0x11426f84e10876) (w 0x135c235443b8092 0xd9a235c0490086 0x359445943678ef2 0x3c1bd837910ee))) (q (q (w 0x73c45547f586b6 0x138a45fc0e51157 0x19846dc48e78b3e 0x1b1c5a0494583fe) (w 0x365c39d49618e5e 0x264e35686d892f7 0x213642686c71c09 0x1400681c9002d)) (q (w 0x195c42649a9801e 0x21360078005001a 0xbe4536820d18b5 0x222c1b0873a93b3) (w 0x3c002800d15ba 0x22ca1b0c35b0e4e 0x2cbc76f81f11582 0x276445d80470086))))) (q (q (q (q (w 0x3c4d48851075a 0x27b61ad8005001a 0x2d4446f884d06c2 0x1b3436186ad0052) (w 0x236c4218049008e 0x14006800f0d3a 0xa41b08b2e93f7 0xa3436a867516a2)) (q (w 0x22cc75a88df109a 0x3442180470086 0x3c34e88db000a 0x383c4554a0383e2) (w 0x172c464848f1413 0x188c014849508d6 0x8dc3b686b30c4e 0xd6c0248a0304ce))) (q (q (w 0x3c002800d1086 0x188e45b89fb11b6 0x220406a85a71745 0x166c38b84f10686) (w 0x123c38e8b5902f6 0x214404b85cb1eb2 0x1400688431352 0x280e31188db001e)) (q (w 0x15341b081cf0139 0x1acc46f883d1d4e 0x18d43308a03092a 0x210c1ad83490092) (w 0x236c0078005001a 0xd8613388b713f6 0x17cc2aa8da50fb5 0x195446b88c90406)))) (q (q (q (w 0x39cc33988df109a 0x1db439786c705d2 0x1c9c1a48049008e 0x14006884306b6) (w 0x280e13388db001e 0x1a7450183610051 0xa144594361916e 0x11c021862306c2)) (q (w 0x153404e89c686c3 0x210c1ad83490092 0x236c0078005001a 0x23240dd8ab4813b) (w 0x172c2478e0f1866 0x222c3598a31092a 0x198404e873b107a 0x22cc43b8a030052))) (q (q (w 0x1241b0837906f6 0x1c9c04c8097011e 0x210c4d4885106b6 0x236c0078005001a) (w 0x23e45b89fb0d3a 0x236c1a481cf0701 0x197c464409986b6 0x1db4313802908d6)) (q (w 0x249c39d8289109a 0x2641bf8877013a 0x1c9c02480470086 0x287c44582f91086) (w 0xeb446d88bf1466 0x3c4d48851116e 0x22ec1ad8005001a 0x1411d4099811e)))))) (q (q (q (q (q (w 0x8ee0238043001e 0x25141b0c1cf0139 0x8ec4598a030052 0xeb404788bb0132) (w 0x26a4428835b116e 0x236c002800d001e 0x184c04e408f8d3a 0x222c597873b03e2)) (q (w 0x22cc3ee8a1f146e 0xeac45f8b271466 0x21441ad872705f2 0x14006800f1352) (w 0x3904440409991b6 0x17c439d85711116 0x73c26b8877013a 0x22cc1238c131192))) (q (q (w 0xa404c88bb1586 0x21342e58961091e 0x1adc35a849511be 0x1c9c02380430d5e) (w 0x210c4d4885106b6 0x236c0078005001a 0xd8446d40998d3a 0x1240238f4a8477)) (q (w 0x3c002800d1086 0x27b21b0c7050e1a 0xd84014846b9b32 0x1acc46f884d0476) (w 0x23c3a58749092a 0x1c9c34e8099116e 0x14006884306b6 0x1a9c235408f801e)))) (q (q (q (w 0xd6c39388df109a 0x3c002800d1086 0x197c56788c88133 0x36e2235c8db0cae) (w 0x19ec14488bb03e2 0xd6c02380431bde 0x2abc1e28cfa8c27 0xd6c02285f9162a)) (q (w 0x3c002800d1086 0x236a022c02911b6 0x22022fcc35b1412 0x73c0dd88771866) (w 0x11446b85f91192 0x291451886131166 0x26439d88891116 0x236c1ad87270092))) (q (q (w 0x3c4d48851075a 0xa42358005001a 0x280c4594099811e 0x237c32786a70cea) (w 0x2643b686c706c2 0x344218049008e 0x26611d800f000a 0x195c2358c5711c5)) (q (w 0x3c002808f1086 0x22fc1904361801a 0x21441ad82f90756 0x14006800f1352) (w 0xf141fa45f991b6 0xef453487f50c27 0x22cc02288d70052 0x2a2c2fc88bb1586))))) (q (q (q (q (w 0x1404c882b112a 0x10c023800d001e 0xd8439d8889148a 0x188e11d835b0e4e) (w 0x1af446484d70dbd 0x188c37a863d1c72 0xa4123804511ae 0x291c522808f11b6)) (q (w 0x22ec56188b31112 0x1cec44a8a8b0bf2 0x8ec1ad872706c2 0x3c00280991056) (w 0x10e0218047001a 0x258436f84d30929 0x23c02186cd0d8e 0x344218049008e))) (q (q (w 0x10e46d800f000a 0x1b1c4b085c30929 0x210c02480470d9a 0x236c0078005001a) (w 0xec446240458086 0x39c45540478616 0x3400789a910a2 0x11aa024c8db000a)) (q (w 0x1245d18bc10d3a 0x11c5578743074a 0x10ec0c885511176 0x16b42c68881091e) (w 0x3c002884310a2 0x10c5ad859d11b6 0xa404b89a9001a 0x1ab4235408f808a)))) (q (q (q (w 0x140068843109a 0x1160228029001e 0x1d2435789fb116d 0x3c002800d1086) (w 0x22243f68384812f 0xc043a183a50522 0x1554557869b0e76 0x23241e283d50e0e)) (q (w 0x178426b8e3d1a0a 0x235c02280970dbe 0x1c9c3a486c316a2 0x210c4d4885106b6) (w 0x236c0078005001a 0x10ec55d40458086 0x235c0e785cf013a 0x220460180491746))) (q (q (w 0x12542d984a50962 0x10c2ce808f008a 0x34393884311b6 0x161ad800f000a) (w 0x361ea874d1769 0xa2007c66d0051 0x18d42204043943a 0x12631a86d2808b)) (q (w 0xa2047c6350885 0x181c01440978c02 0x27631a860c8133 0xa20c8c635147d) (w 0x190c014423b8c92 0xd86363802886b7 0xa221dc64b0051 0x193401444418ca2)))))))) (q (q (q (q (q (q (q (w 0x11ae32780288887 0x992247c6550051 0x18d413142658c6a 0x125631a887c84c7) (w 0xa22fcc6730051 0x1cdc01446018cde 0x183631a86808c0f 0xa2311c6710051)) (q (w 0x1cd401446438cea 0x192e39780288c93 0xa2322c6450051 0x1824014425984b2) (w 0x191e32380288c13 0xa2326c6c10051 0x10f4014464f8d92 0x97612e8028887b))) (q (q (w 0xa2129c2530051 0x97c014425784ae 0x19465a7802884bf 0xa232aca7d0051) (w 0x16bc014466d97d6 0x19be31a8a7a8b5f 0xa2338cc750051 0x255c014467397ee)) (q (w 0x1a0667f80288ceb 0xa2360cc570051 0x344c01446c7995a 0x1b363b680288d93) (w 0xa2369c8330051 0x303c014472f96de 0xe2e1c580288e6b 0xa21c9c3930051)))) (q (q (q (w 0x31f401442e985d2 0x14de29b80288e6f 0xa23b6cc490051 0x266401447f59b8e) (w 0x20f66c980289067 0xa2426cd5b0051 0x2c6c01448519696 0x21f656b802890ef)) (q (w 0xa2440ce210051 0x55c01448ab9732 0x22ce31a8e1882af 0xa21aec35d0051) (w 0x39dc01448b79cfe 0x22fe73580289177 0xa2464cb010051 0x2b8c01445498a92))) (q (q (w 0x236e31a8b8891af 0xa246fca5f0051 0x18d470148e39d1e 0x255e54b8028924f) (w 0x2e4a4b0cd330051 0x1fcc01449998c6a 0x26a65d280288fe7 0xa24f6cf150051)) (q (w 0x18d478849fb98a6 0x282631a8d9c9407 0x384a506ce850051 0x18d422f4a118c6a) (w 0x287651e802888bf 0xa251ecd6f0051 0x3d1c0144a3f9bb2 0x299e655802894bf))))) (q (q (q (q (w 0xa2535cf4d0051 0x18d47934a7b9ede 0x2a165cf802894fb 0x360a014cf4f0051) (w 0x18d44174a978c6a 0x2abe31a8ed2905f 0x4aa3e8c6350fa1 0x1bdc5e0412b8c6a)) (q (w 0x2f2c3ae46358de2 0x28ac52a88a1156b 0xeac31a83250fbe 0x1daa192c5a701e2) (w 0x28ca55dc6cb07ba 0x2b5e0728ac18756 0x2b7e33f84d918b1 0x153400b8d35138d))) (q (q (w 0x2b8e00284050806 0x28ba57fc5670a81 0x28c45c888e71912 0x7fc3358f529603) (w 0x53a1cdc39b05f6 0x1e3c669805b18f6 0xe9c2614b158f9a 0x2c6e21b8cbc8987)) (q (w 0xd5c6cb8801178e 0x9d417886530efe 0x222452382471b56 0x194e39586610e76) (w 0x27a599c55f0e75 0x2a9c3b44b418406 0x2d3e2aa8b829697 0x169c2a884e11501)))) (q (q (q (w 0x140504b5181e2 0x2ace0028ab28143 0x2c0a1e9c00507a5 0x140df4b03800a) (w 0x288e0028a22837f 0x25aa5adc00517d1 0x140b6496b800a 0x1016002840482db)) (q (w 0x1002576c00515d9 0x1448b4401800a 0x5e60028178922f 0x12425b7c0051aa9) (w 0x146a24491800a 0x2d1e0028b469713 0x104229bc0050a6d 0x146054411800a))) (q (q (w 0x2e4e0028c109723 0x308a5ccc0051b19 0x143fa4b9f800a 0x2e960028dd68feb) (w 0x353a419c0051065 0x144f54bcb800a 0x2fa60028e5093d7 0x39ea46bc00511ad)) (q (w 0x146f54beb800a 0x300e0028eca97ef 0x3b923f9c0050fe5 0x147804c0b800a) (w 0x30460028ee2981f 0x27b2611c0051dfd 0x146cd49ed800a 0x17b600285ec9893)))))) (q (q (q (q (q (w 0x3d9a629c0051cb1 0x143bd4c57800a 0x31660028e808ef7 0x3932040c0050101) (w 0x142e04c6d800a 0x2c8e0028b228b83 0x20ba288c0050a21 0x140ec482f800a)) (q (w 0x1ee600287b883b3 0x177a1d0c0050741 0x143cd45df800a 0x238600288e08f37) (w 0x2622002c0051389 0x192438c49898e3e 0x29c24649c589de 0x67c5b6809505ae))) (q (q (w 0xbe40e6835715fa 0x291c68340a7848e 0x4242c2448d9072 0x8e401a811298e3) (w 0x31d60228a9c8473 0x1da263dc3171b91 0x19e45fe4c7d9446 0x32bc6124bfd801e)) (q (w 0x2ae420b80a69957 0x28dc3c587d7148a 0xe9c7584cad8fba 0xfd41eb8bea874f) (w 0x2ccc31b864a997b 0x222c64383571812 0x1f5c50f8a451072 0x1b02643c1210abe)))) (q (q (q (w 0x11ba67dc6570cb2 0x18ea5f2cbe50d92 0x11a42198cff9776 0x2cbc55c869d0812) (w 0x1ac5f285f90bea 0x28dc48181cd09b2 0x2f962c68c2480d7 0xe42683c9cb01f9)) (q (w 0x317a689cc7b02f2 0x34d66858d339442 0xe7617d839d063d 0x352a6a2c4330c75) (w 0x352e795861f0a9a 0x2ca65118b290141 0x2a6c00b8ea11435 0x35561878ea09a9f))) (q (q (w 0x18463982650c85 0x1484211857880c3 0x356e1b0876498e7 0x1fca55ecabd0e75) (w 0x5a52fca5f01fe 0x25726b1c30d061e 0x32ce1cc83a31966 0x2bda6b2c7b31d2d)) (q (w 0xef4491895d0b4e 0x34e26b7c399077e 0x147a588c3011622 0x2e44674d398ef6) (w 0xea47b083210042 0x2fc754816a9b07 0x1fb41c28387052e 0x1dfc3dd8d830fae))))) (q (q (q (q (w 0x27944de88d90f42 0x5ae4d287430752 0x1eee36084a70d75 0x190c1b089570132) (w 0x92c4a0864b147e 0x310204cc23d0486 0x1dfc0b58d830b06 0xea44f289bd11b2)) (q (w 0x2afa0b5c9a50e86 0x7fc4a0806980d2 0x6644818dbf03e2 0x8f404c816b023a) (w 0x7344ae835515d2 0x269450582f90692 0x71449140998146 0x1fbc1908387030a))) (q (q (w 0xf1404c87e5143e 0x288c17c895d0752 0x282c1ea89a50e86 0x12c1f9828e8133) (w 0x309456a854d02a2 0x19ec60f8bf3010a 0x6644fb80f50e36 0x248c0e384970b4a)) (q (w 0x16742c18185104e 0x58405d875d144e 0xe141c382b7052e 0x27944de88d90e86) (w 0x1fa43da889d0fde 0x82c0f88a6d140e 0x21c44a08b5f03f2 0x1f9450f832101aa)))) (q (q (q (w 0x2164ae83a905f2 0x2ee4c185851429 0x5ae32583610ecd 0x108c6a0850f0a41) (w 0x2ec5c141858e36 0x73438d818513aa 0xfce3a6816a8487 0xa1c6fd82eb17d5)) (q (w 0x390a287c37f162e 0x309421486b30b72 0x121c2d88b728b07 0x1c6c5f98c1f0b06) (w 0x3b44fb45b98cf6 0x39449183b50b72 0x19ec28780d51206 0x7c45368a070642))) (q (q (w 0x287c438894116be 0xbe44ae83a90fca 0x2872042c085134a 0x352a2dcc00f012e) (w 0x1fbe4fb86fd0e1e 0x264281859d0ece 0x1a9c622861f0f12 0xd842dc8a0715f2)) (q (w 0x1f7451b8a0b0c96 0x25040ff8c1914d2 0x8f417c895d0752 0x14da413c08515d2) (w 0x19944ea89579b9a 0x29bc3ee8a370c32 0x17cc38686a7041a 0x192c2dc8a3f140e))))))) (q (q (q (q (q (q (w 0x29b611e8a0b05f2 0x282537c37f17d9 0x288c2ec8c251a76 0x16dc73a854509a2) (w 0x3cbc4fb8d8909de 0x153453789c3182a 0x11454e89f6957f 0x282c55f8c55142a)) (q (w 0x282a55fc54d022e 0x2fb650a8b738e62 0x2fb45378b731385 0x276255fc67b157e) (w 0x2824ecc3a90d4e 0x176473a873d1b9a 0x16742a28f2f0eba 0x1cc46c484ef0ace))) (q (q (w 0x31062538c24983f 0x248a6a0cd3b0d96 0x27dc1928d4b968e 0x240c72e89ff183e) (w 0x1cec32f89d514de 0xea408b867b1416 0x22844ec8a07157e 0x8f44138a6d1456)) (q (w 0xbe4042835515d2 0x25745e48a1f1116 0x39c46a04d83839a 0x2646c18d8d8d96) (w 0x307c4fb80ed156a 0x1f7c52a81170752 0x240c72e89ff0e62 0x1cec32f89d514de)))) (q (q (q (w 0x281c55f8a0b0cf6 0x29b451588a113b2 0xd54574823d104e 0x287c44582f9010a) (w 0x2660e6895d1792 0x1344470874b1849 0x1b8c5c086c30d96 0x27fc04c869d0db6)) (q (w 0x275453789031cba 0x2afc39d865f1416 0x2f2450f888b0cf6 0x29b44ec8a07047a) (w 0x2141aa8ae9104e 0x2664ae81cd05f2 0x29d42ec84611421 0x2384050870f0e92))) (q (q (w 0x1cc45118d8d0e62 0x3c644ff80a31416 0xa241bf89031cba 0x27944de867b050e) (w 0x2764503823d022e 0xbe41aa8ae914da 0x2640f8820b039a 0x2164ae8085104e)) (q (w 0x2a0204cc0e51989 0x27da230c0f10b4e 0x167437e870f0a32 0xd640b584090a06) (w 0x7fc35389d90c3e 0x153450587dd146e 0x306450f888b0e76 0xd5a413c1cd0752))))) (q (q (q (q (w 0x28545f689f71b9e 0x19e45fe8247008a 0x15344138a07001e 0xbe40e686570e76) (w 0x287c44587d7148a 0x31d2508c3a91832 0x29562a68a1517da 0x158c2368525011d)) (q (w 0x27dc52a84450846 0x409445638a9a 0x158c5c2855100be 0x1e843c888410f5a) (w 0x45c0cf81490f0a 0xd5c17982f10096 0x91c4a287cb04ea 0x7344f288d90cc2))) (q (q (w 0x1f5c52281ff05f2 0x287c44587dd0f16 0x282a02fc3a91832 0x17c2a8855b1a22) (w 0x282a2b1c3c51422 0x295c11a89a51156 0x147c2ce80d5006a 0x1ab461284f111ee)) (q (w 0x194415f8caf0d3a 0x7fc133831b0846 0xf14508805f012e 0x158c4fb871b0a9a) (w 0x3c1201ac95d010a 0x282c1b085491ce2 0x27dc38d8035142a 0x284402f80970ac6)))) (q (q (q (w 0xd64ae8085078a 0x152437e874b1955 0x2754505816b0ac7 0x17c04b80350fb6) (w 0x306450f888b039a 0x2141e28a110752 0x2be4413403592ba 0xf141338035140e)) (q (w 0x5aa01ac95d010a 0x282c2ce85030fde 0x73439d861f0f12 0x287c44587dd146e) (w 0xd842a487ba80bf 0x281c4ec86431416 0x25044ae8085078a 0x1d2c6204503806a))) (q (q (w 0x1e161b0816b0a92 0x25042818a0b0cf6 0x1e4604283c5006a 0x147a3e5c7851415) (w 0x23c57684ef01f2 0x308c5d982190456 0x1fbe211871b00de 0x238426887491849)) (q (w 0x16446a085b71cea 0x2141e28a0b0e62 0xd44a085030cf6 0x1fbc4e18d89104f) (w 0x1e4401a89410cf6 0x143a420c5030a9a 0x146453f84010432 0x13bc59b871b0cf6)))))) (q (q (q (q (q (w 0x72c6a080a08a1f 0x282c5f68591037a 0x260c50a850f1306 0x19ec04283c51082) (w 0x153401a89410a06 0x12ac25284709083 0x19de39886769423 0x2ed2536c3c51416)) (q (w 0x282c55fc6c30e92 0x2afe1e28abe95db 0x10845368aed1849 0x3b045f84421878a) (w 0x86411586fb002e 0x1ab43198b39157e 0x19ec23884d1184a 0x31542108a6d00de))) (q (q (w 0x21044fb8a99182a 0x250428180850a9a 0x321c3e74219806a 0x2d4449181c31206) (w 0x7343a5867713fe 0x8ae17c8a0b0752 0x10862708121150d 0x309433bc6b31755)) (q (w 0x275421089ff15da 0x20e4445873b170a 0x1f3c3eb8a1f148a 0x3502210c2f9039a) (w 0x72c0508abb1c4a 0x8ac2108903037a 0x8ae33d83a91416 0x1cc428f858f0851)))) (q (q (q (w 0x2fcc1908a0b01aa 0x143c44a81f11516 0x11432f873b1b72 0x13bc2b487ef13aa) (w 0x1c6c33d82f9039a 0x18ec17086be8843 0x2f3c31784770be6 0x1e4c4018e910812)) (q (w 0x233c3ba877110ea 0x82c0fc83211d46 0x291c545881703e2 0x22544498db91072) (w 0x2d3c32f84351112 0x27fc0478bb313aa 0x26f446c81430842 0x183c17c83a9039a))) (q (q (w 0x8ac4fb871b0cf6 0x160a210c3c51282 0x1fbe491850f8b62 0x3540728bf3030a) (w 0x27545e4832103e2 0x222444a8f711516 0x240c38d82f90752 0x2fcc3f782429083)) (q (w 0xc840f880d501ca 0x1c6c17c83a91792 0x1340a742439206 0x212c3bc87a101d2) (w 0x13a40d185c71092 0x18dc299853509ce 0x1ed41ab82dd0492 0x1f5c3ef8a451072))))) (q (q (q (q (w 0x282c420873b0486 0x7344f289bd11b2 0x8ac4fb867b05f2 0x240c09083c51282) (w 0x140c3c882190842 0x1364ae8085006a 0x248c3b485d50b05 0x3540728bf314ea)) (q (w 0xea45e4832103e2 0x1cc4481871b05f2 0x36242b388268487 0x222c39d865f13aa) (w 0x1344ff8243143e 0x8ac4fb84211416 0x140c33d87910432 0x2141e280351282))) (q (q (w 0xf0a01ac1cd12ba 0xd945c881ad1e42 0x377c00b83150ffe 0xfd434c865f13aa) (w 0xdcc1ed87850e66 0x73418d873b1416 0x13633d8035131e 0xc540728b911245)) (q (w 0x377c0f88017064e 0xfac33d86991816 0x32c587408586e6 0x3dac1e18935002e) (w 0x37ec0508b4716ba 0x1a641f5808515c2 0xc6c1b983db07ea 0xd44c7895d0752)))) (q (q (q (w 0x2254545867b1206 0x299a026ca0b009a 0x9641b98bf516b6 0x3cac4ea8659010b) (w 0x281c353820d108e 0x263c4ae83a9009a 0x352a026c903006a 0xc9c4d280e51c8e)) (q (w 0x8660ff83a9167a 0x275404b8563116d 0x1cec3ed8af90cc2 0xf6c10c8a1f1116) (w 0x1344a08a0b0e66 0xd44c781cd12ba 0xd7c144404d9206 0x44c09d802b1816))) (q (q (w 0x30942c68eb90a8a 0x18cc38686b3080e 0x26940f8895115ea 0xc84529832705ee) (w 0x362438d851f01aa 0x13bc39c831b0846 0x310c491413b8cfe 0x3d7c19389a501ca)) (q (w 0xea409d8a07041a 0x21209dc7391206 0x8ae353820d165e 0x2fa41f185911ce9) (w 0x1d7452b873d134a 0x90e2ce8a0b0e72 0x3094050806d1421 0x3ae47978f350bb2))))))))) (q (q (q (q (q (q (q (q (w 0x1c540f18ae3018a 0xafc3198de71ac2 0x147c6c4867f0e72 0x13bc38d89830846) (w 0x153460a89f71386 0x16441ea89a483c7 0x1acc3ae8c250e86 0x282c0f1869d0d5a)) (q (w 0x8ac5038d890b3a 0x1f7451b87390752 0x27dc09d8a2b1142 0x15344e18983182a) (w 0x86462d88ba8277 0x7fc50386a71416 0x358471641e39282 0x90c34e82bf0c66))) (q (q (w 0x3541938a2b1142 0x108c6c4871b0a3e 0x25040ff81e30cf2 0x27dc39c84ef0276) (w 0x153460a89c31306 0x25741d4831b009a 0x1364818035131e 0x1be209dc23d0df1)) (q (w 0x1e6c4a041e38622 0x269409d863e8433 0x2d9458482f70dea 0x22545458889148e) (w 0x86209dc1cd0e76 0x10d409d821983fe 0x197c1d489ff142a 0x8645b2413b93aa)))) (q (q (q (w 0x27dc4d2855b05f6 0x4ec0998dad161e 0x275432f80450752 0xd44c7804d12ba) (w 0x13401a898f06ea 0x1da445985988277 0x1ccc188874d0df2 0x179459a8ab28433)) (q (w 0x1a9c50386790846 0x2cd411a422b8d3a 0x281c33c83a103c2 0x153454c822b164e) (w 0x8644d282fb16ca 0x1e6c4a081ff0cc2 0xea418d837507b6 0x263c399804d12ba))) (q (q (w 0x866047813b006a 0x1c5438186e50d0d 0x3cbc1ed8e1f15da 0x8ae399856f0266) (w 0x2c3c5458f5f1349 0x17d430c837510c2 0x281c353820d0cb2 0x4ec10c81330456)) (q (w 0x13401a898f12ba 0x86609988d68277 0x13401a88d7131d 0x1bc21f422b8276) (w 0x8641bb8a0d0086 0x13640ac84708087 0x16e4213825f0142 0x1a0400b80650bf2))))) (q (q (q (q (w 0x196096813106c2 0x16742a68e651531 0x2be435383591e56 0x1a0400b8065140e) (w 0xd840ff82190752 0x19609680431282 0x1b3450386a71e55 0x275450a843f0cd6)) (q (w 0x10c4a081ff00ca 0xea409d82190456 0x13401a898f12ba 0x10e15b8388806b) (w 0x282a01ac0351415 0x25dc1b883091632 0xce465e404d806a 0x22dc505406586e2))) (q (q (w 0x31244a08d6f0277 0x103c4ea8065067a 0x228406a88310a0e 0x1384353875d1782) (w 0x27dc54c8a070b4e 0xdc437e871f0e3a 0x13409989ff0262 0x248c1d6803512ee)) (q (w 0x132032c95d0386 0x1c3c53e415982aa 0x97c55d8dcd0466 0xd8c0f08beb002e) (w 0xc241b88a0b07b6 0x8643998a0a8433 0xdc403281590686 0x4cc098812d0612)))) (q (q (q (w 0x19601a8977009a 0xec437c82ab1931 0x1d0c4d28a0b079e 0x4c40e180650e7a) (w 0xc241b8804d025a 0x27da026c03512ee 0x1962ce85a718e2 0x248a098c4ab0b7d)) (q (w 0x25741d681598386 0x30943a589568433 0x8ae04b864b195e 0x309411ace71087d) (w 0x1b04356822b0d66 0x8ae04b83610cda 0x2fc42cd83d5035d 0x1d2c2ea84f50ed2))) (q (q (w 0x1cc44838677184a 0x1cec4ea854d1532 0x2ff41158661170a 0x282c39389f70b7a) (w 0x1c74026898f1282 0x28520d7c03512ee 0x3a4c2118d6311a6 0x2dbc28f8b370b26)) (q (w 0x13c438e854d0a3a 0x19842ba87f28487 0xaae3ed873b13aa 0x13cc53f81310a3d) (w 0x90c098cb6f1d26 0x1c9c0d782ab0a9a 0xdec026898f1282 0xd44bb871d0386)))))) (q (q (q (q (q (w 0x4c638e81308487 0x396c35e8d150a5d 0x10d471c86410de6 0x10fc33586cd048e) (w 0x15d42b489d513fe 0x4c639381310a9a 0x3a4a155cabb17d5 0x1c4416ec34301a6)) (q (w 0xec45f5817f1b9a 0x176429c853d07ea 0x1cc438e837b0556 0x29a418089a486bf) (w 0xd7c1bbc3c507aa 0x8ae007822a86bf 0x19dc2048b3b1849 0x15dc27086790a0e))) (q (q (w 0x222c518835f13fe 0x27dc2d3871d0456 0x291441c8a470262 0x25041bd82431112) (w 0x25dc026898f1416 0xd7e0e18923006a 0x18a44ea85f31c71 0x2cec61286b30cee)) (q (w 0xe8601a89770e3a 0x27542a785c50555 0x141c20483a10cf2 0x263c1238a0b09c2) (w 0xe8649185a7009a 0xd0c17b871718d5 0x1c743938f691d26 0x19dc4838c2487d7)))) (q (q (q (w 0xfac02284078cf2 0xd7c1d089ff0e62 0x8ac123888b1462 0x291c09889f70e3a) (w 0x90c4448a451072 0x263c505894106f6 0x70c01a8977009a 0xd7c2038c5486bf)) (q (w 0x1344c7813113ee 0x70c1bd89411416 0x20e4522803512ee 0x4c61218889148e) (w 0xb721afc5d50555 0xd5c6e681170e16 0x11c4d2830117d6 0xd7c15581b10b2a))) (q (q (w 0x8ac12381310e96 0x1c741218889148a 0x263c4a08a0b0e4e 0xd44bb837b009a) (w 0x57c1808c3e8263 0x9d41d8804b134a 0x21842a687cd07ea 0x91c7538c6506ee)) (q (w 0x1344c78a0b0e4e 0xd44bb8af906f6 0x4c450382030d4e 0xb02121c95d1282) (w 0x15342ed873b00ca 0x57e1bd815f037a 0x194155c5f9087d 0x7745b88a1d091e))))) (q (q (q (q (w 0xb413a82370f92 0xd5c08b815f0096 0x1a9c57c82190e4e 0x25040988a070406) (w 0xd843b5864b12ba 0x1c441a1874b0e1a 0x1bf40e1892306f6 0x5ac3a689a50602)) (q (w 0x282c01a89770486 0x27da032c04d131e 0x275429d8b411d66 0x8f450e848f0bf2) (w 0x1bf4387834300ca 0x5ac3b5870d0e22 0x2504026898f0e4e 0x4c450386a706f6))) (q (q (w 0x90c1b0864b12ba 0x19601a89771416 0x1940afc1cb1445 0x153428d40659416) (w 0x169c39d840913ee 0x2dc4444861f0b3a 0x1943f28a4515ba 0x281c57c86a70406)) (q (w 0x25040e189230262 0x1344c7872712ba 0x7c45ac40658432 0x1bb43a1861d134a) (w 0x1474204859d0eba 0x2b7438f8bf70a3e 0xec44d24131913a 0x2692121c75d0e86)))) (q (q (q (w 0x1d74121874318ae 0xec462b42c186fa 0x57e0af83f485bb 0x185c2f985f50051) (w 0x10fc4ea84090cca 0x2fdc2b485750a42 0x248c2d389f70e3e 0x16741be815f077e)) (q (w 0x190c1f787848053 0x238c3fa435f82be 0x288c35d86910d1e 0xd843c286c1094e) (w 0x2c5c59143a18c86 0x38e40318d0287d7 0x15a41a189ff1ac6 0x27545cb89f70e3e))) (q (q (w 0x2cbc0f883eb0cfe 0xdf450583a10bea 0x183c01a897700ca 0x228442d889b148e) (w 0x95c0de80a087d7 0x2754037828d11c6 0xa3632b86590cca 0x1da203c3011c4d)) (q (w 0x1e9c4fb85010b4e 0xc043a182d317aa 0x269405089230812 0x70c30b81f103f6) (w 0x17d459782dd037a 0x216c1f581cb06be 0x236445288a10f7e 0x1c9c4ae89e5137a))))))) (q (q (q (q (q (q (w 0xa3410c804d131e 0x25dc505806506fa 0x222c5a74077806a 0xe842ba8add13aa) (w 0x161428e89ff0052 0x169c4fb871f17ee 0x1c9c0af83bf1246 0xdf4307804d131e)) (q (w 0x1dc160859d1416 0xd44bb821900ca 0x358c0318f3e8053 0xdf438e82290686) (w 0x19601a897700ca 0x19450386a70051 0x2c84160402992ba 0x2d0420789410a1a))) (q (q (w 0x263c39389d518aa 0x169c06a8219009a 0x4244fb81011246 0x1a9c01a89770052) (w 0x1bc586406592ba 0x1cf43b3406f86fa 0x292c1bb8af70d7a 0x27fc3f287311176)) (q (w 0x2be41018ba316e2 0x1344c7806f1282 0x5c06a82191416 0x248c2d3810501ee) (w 0xa408489f70202 0x1a9c307803512ee 0x1d92032c06512ba 0x2eb439b8e9509f6)))) (q (q (q (w 0x3c2dc83610d66 0x424505864b0da6 0x1814749871d1ac6 0x3dc00b8065140e) (w 0xd44bb8029020a 0x228416081ae80df 0x29e46d188311116 0x1a7460b89ff1532)) (q (w 0x207c5f980150812 0x282c33c8caf0c5e 0x169c6b180d50432 0x4244fb81011246) (w 0x281c3028e930e3a 0x41407b801700ca 0x1de01a89770052 0x142412180c11e15))) (q (q (w 0x9c180835709c6 0x26945228a31113a 0x2d64444888b158e 0x25041238bfd06f6) (w 0x27545d68c550cf6 0x27944de88d900ee 0x1344c7872712ba 0x248c2d380d50432)) (q (w 0x75408489f70202 0x281c3028e930e3a 0x41407b801700ca 0x1bc01a89770052) (w 0xcfc38f8114804f 0xc34004801117be 0x1674447402986f2 0x3a5c1a1404d9306))))) (q (q (q (q (w 0xefc26340658e3e 0x14fc3b5406f86f2 0xc241b68b1907b6 0x1b344ff898f06c2) (w 0x1c8c39287271416 0xd5a03bc03512ee 0x27fc3ae81210de2 0x300c29085670b3a)) (q (w 0x10c427989d50846 0x240c0f88e93065e 0x2224522871f004e 0x222c44e88950f9a) (w 0xd44bb8661048e 0x275433c81848183 0x90c4d2859d1622 0x27944de83450762))) (q (q (w 0x1c7c013890312ba 0x1fb4522803512ee 0x227444a87cd1112 0x108c58f40f79116) (w 0x13cc54d89d50486 0x7c474980c10862 0x1f3438f80271206 0x1984445889d112a)) (q (w 0x18ba060c03512ee 0x1d9c21586310daa 0x1c5438587111ac6 0x8ac1bb80c101ee) (w 0x25dc38f80771282 0x263c4448a45006a 0x1c545a48d628183 0x8a433d837900ca)))) (q (q (q (w 0x2e9207bc03512ee 0x1674279813918e6 0x1941218e930466 0xc241b68cb91632) (w 0x9c445889d0182 0xd44bb8e970e3e 0x1984115410181ee 0x3dc4a081010e76)) (q (w 0xd44bb871f00ee 0x229c29e89fe8203 0xd8445b87250ed6 0x2be463280390e76) (w 0x3a5c4ae8941046e 0x1941ed8b19140e 0xd44bb830906da 0x2d426086e2820b))) (q (q (w 0x3a8413e81350d2a 0xd8c0828d2517ee 0xdb439983db00ca 0x25dc74b871f0612) (w 0x238c5114105806a 0x195c32c89d50f0a 0x263c393873b18be 0x282c0138903020a)) (q (w 0x361c2904105940e 0xe842ce86590bea 0x2fdc6a781310486 0x281c74b871f06f2) (w 0x414445889d15ba 0xd44bb8a0b0202 0x106400c80168263 0x1484402844509e6)))))) (q (q (q (q (q (w 0x168c204882117c2 0x187c350859d0b52 0x250457c820316e2 0x4144458add0262) (w 0x27944de8101140e 0xeb438f84fd004e 0x25dc5058e9712ba 0x2743644105806a)) (q (w 0x31646b1858f182e 0x2a8c28f8423084a 0x156444784ef0e62 0x15344e189830ac2) (w 0x240c74b8a0b020a 0xd44bb871f004e 0xfb41a2409d8306 0x316464985910686))) (q (q (w 0x147428f8aa3083e 0x4f2082c30d0e3e 0x2442ea8f2f14ba 0x373438c88e10c16) (w 0x4428b841f1d2a 0x4f2098c73109de 0x164479783db07be 0x1d8c2a241858e62)) (q (w 0xf6c1ef813d0dbe 0x2bdc4a041af8e62 0x269437187430cfe 0xd44bb8aa7008e) (w 0x22fc4ae83ad0306 0x2bfc4328d448433 0x1af439e875d113a 0x6bc10c876b0ed2)))) (q (q (q (w 0x22fc39186590bea 0x6142df84d10962 0x41409885190b3a 0x270c4c184ef0e62) (w 0x60c38f80270a9a 0xc34008895d075a 0x41601a8977013a 0xc3410b83790685)) (q (w 0x13bc27881b6830b 0x12b436f41af8e1e 0x336210cc4a3036f 0x1cea11bc64b04ba) (w 0x8dc4c78727033a 0xd840d788ab134a 0x250457c8c650c96 0x9c48189e5137a))) (q (q (w 0x25dc04e895d0e3e 0x6765038105006a 0x8de3048253147d 0x9f61428e671809) (w 0xb0601a897706f2 0x48410785a31d85 0xd5c597875d0232 0x29143c08add113a)) (q (w 0xc0439d88891116 0xb0411e8251131e 0x8dc39186590bea 0x6145ac89a50e86) (w 0x4140ce821706f2 0x9c48189bd11b2 0xd44bb871f09fa 0x2740ea895d075a))))) (q (q (q (q (w 0x190c6024105940e 0x282a0cec21704a6 0x1b345054105820a 0x224c40b84550866) (w 0x102402d866b0fb6 0x18bc4ea89831282 0x240c0078651033a 0x25dc10f871f004e)) (q (w 0x8de03b8605006a 0x2c52160c67915e9 0x3045b580d50402 0x282c4f289bd131e) (w 0x25741d68237152e 0x1f6c44a87cd00b6 0xb044c1890313aa 0x9c04e821f0c0a))) (q (q (w 0x25dc08280771282 0x32841a140c1806a 0x1e3c060836d1632 0x282c02d87db112a) (w 0xc3438f89031282 0xb044c189d500ee 0x41404e821f0c0a 0x306013803512ee)) (q (w 0x20fc5058c1713fd 0x1a6411e8429131e 0x37bc1bc8bf30c5e 0x2754060865f0cf6) (w 0x87c30282370582 0x240c04e830d020a 0xd44bb871f004e 0x19ec40f80f6813b)))) (q (q (q (w 0x281c34e803512ee 0x37e2060c95d0d4e 0x22543e682750572 0x27544c1805b0fb6) (w 0x9c481866112ba 0x313c53940f7848e 0x22240908a45148e 0x15342b3873b13fe)) (q (w 0x345c40f8e970a3e 0x91c07b84230cf2 0x1a7438f80271206 0x25743538a0700ee) (w 0x27406089410cc2 0xd8a082c03512ee 0x37341ed823784c6 0xafc383870d1416))) (q (q (w 0xdb418480c10d3a 0x281c10f8105131e 0x25dc4ae809d0d4e 0x2ec428f42b9806a) (w 0xda44ff8579086a 0x1f3440b8275047a 0x16c3ed88951126 0x13cc15c89d51306)) (q (w 0x7c410f8e931d2e 0x1a9c50380770e3e 0x1984013890312ba 0xdb404e80c11282) (w 0xd44bb8105131e 0x10d47bf89fe8573 0x205c0a78455022e 0x1f6c44a88930f1e)))))))) (q (q (q (q (w 0x10244ea898300b6 0x181467080d50582 0xae40328cc70686 0x4144c7830906da) (w 0x1dc34e871f0cc2 0x25044ae86a7140e 0x9c481809d0182 0x1162082c03512ee)) (q (w 0x1f6c44988171bc6 0x260c204866b00b6 0x3c15f88c913aa 0x3044a08105012e) (w 0x1a743538a0700ee 0x9c481895d013a 0x1de01a89770e3e 0x1934324857918b9))) (q (q (w 0x132421986dd12c2 0x1024313845908aa 0x2f8204ec00f012e 0x205c04e8b3b0a1e) (w 0x19ac02d87db1126 0x9c48189d51306 0x3c4a0810f0e3e 0xd44bb8e9309e6)) (q (w 0x2cec2878520813b 0x3a4c279809d0846 0x25dc087871f004e 0x358a04ec00f006a) (w 0x2744cf862f0856 0x25dc38f8097001e 0x404505409d806a 0xb041d1898301ee)))) (q (q (q (w 0xee438a830d134a 0x9c04e895d133e 0x25040f68e2f0e4e 0x248c1df810f1aae) (w 0x30601a897700ee 0xafc3e6843113a9 0x1cec3568603112a 0x147c2d8854d0b06)) (q (w 0x1c9c087871f0a42 0x25dc33080271206 0x2bec21840f7806a 0x108c4ea89830fb6) (w 0x7c474984f301ee 0x250404e86610182 0x38bc393810f1aae 0x1dc49181ed077e))) (q (q (w 0x9c481803512ee 0x358c0378f48813b 0x217c27787311caa 0x1cec4ea854d1386) (w 0x2b74505888b18be 0x1c9c38f81f1165e 0x1dc49181ed1c5e 0x257435380271206)) (w 0x25dc04e8a070cb2 0x6f806a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2251510887994791519974630409420804),(2,103366643753113),(5,128657491853445),(6,140203706212539),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,123156175143044),(14,10920940892388331929605),(19,15033794713),(20,56826192004440761987989656),(23,1026937276964839561),(25,116561655931021),(26,15033794613),(33,6368978705861652605433871272812570),(34,13423403111),(35,140200283381914),(36,1144045712696524903),(38,604182446876206635497275760729),(44,812120101089506725772176728081),(46,9740061028098951421956),(47,51345975067393453328040801359943344164),(48,455616947002040542949102723205),(50,67707705040156483237740706),(52,761199607497826449),(53,318055459880317253554160710742225534495393556929478680),(55,1008923426063425639),(56,756688309946753156),(57,900803498022609028),(59,123159597907997),(60,1053962173800874068),(64,4949452701290529863283051884347533),(66,110513200898150),(70,14942214005766452543494),(71,14362927207),(74,89464348029142592689324040),(75,15369789542),(76,26599578035236885074518041),(78,125909115510956),(79,4353918045686252249124),(80,11678236816),(83,231996578817230496323125107838576020989261883807678468),(84,99135754527523827993837585),(93,73752740128746430969053273),(94,124826092412243082874101779),(97,124824616366432827151122451),(112,1387155418501259283),(119,1053962173263609884),(122,1703885825068828578298268649308164),(126,1008923425392271509),(133,1144013822027341973),(134,124824837894019089818902553),(147,1338772741642229448518014897012740),(148,6288235307460345269194200354848786),(149,1144045712696664167),(152,347128560094761525655135563690183887093909),(154,9076626847213527654544),(157,137453987356774),(158,819742003801809042),(159,963857191877664914),(160,963870386419859607),(171,7896062248093142466662),(172,15033638940),(173,13422993545),(175,140200350515353),(178,124824727087445609443172371),(181,140204511314022),(182,842268799239692432),(183,77078245363381793302241437),(185,77078097654304170831085724),(188,986391133604241540),(192,959382731590189211),(194,1098977826223448212),(200,1053967672365326439),(201,121506639339669),(206,99517145047142),(211,117657945956498),(214,117658147291287),(215,9408947493957122302163),(216,123160269340827),(217,959370087005331604),(219,130855844028613),(221,1031448024021803206),(223,15100919961),(227,1825580282690812405835944039596036),(230,974901),(235,12482740282),(236,604171263205656136243928703131),(237,130869835760325128897200163),(240,9076653869361651818659),(241,1148520721666203814),(245,11437512780695071825939),(246,117110270763165),(268,15973589189),(277,1148552060767830118),(282,1148548761561661639),(283,4989943235330579381135807675121767),(284,68915413302595855974596757),(285,135805726679142),(289,114856217856014636100059196),(294,10846928735012546469922),(297,92919941062758),(299,96218610196582),(300,100616656707686),(302,100616522457190),(303,100617059360870),(304,819750800968704162),(305,783718705347706983),(306,819750800901554279),(310,1148521271623327914),(316,10920801280799883427865),(318,6789217063577543016597),(319,8707709974639684116620),(321,65289669010057028515078313),(326,77077285970532882203877477),(332,9002857885867424587923),(337,1058449278136254627),(340,123157047640216),(341,128107467563110),(346,9408897945562712072370),(351,1062975421309165769),(352,1031448573777617060),(364,10920972448372451778596),(369,100067035119783),(372,9408884421569287618662),(387,94905178111039494720577559),(402,3984893083421272997917),(414,846777897163456660),(419,1044961020786090148),(424,1396149973036613654),(428,257522056942775521245957267492),(429,135805726957670),(430,9408884421569489068134),(431,9408848385074814722150),(432,17114718310),(435,10967368335828140919577987365352816644),(443,93701159868522679715160105),(453,69218936178212807294337126),(454,855787295844155546),(457,1148545461617410150),(458,8043699253277296402579),(461,2693490376279687766041),(462,1387141124380196893),(467,11363649242107526488084),(471,402911604142804331267225231345749936250896),(475,9002853380617992962196),(476,959369537115160733),(484,94905178115550792137392154),(489,12819325072),(496,9076640358562769789097),(505,140200484757606),(507,89070240825411),(510,59485062437015105915108400262820184068),(512,108312768168068),(513,109412279795844),(514,116009349562500),(515,15237542083521692524599),(518,2150185509078721673959301611405318),(520,140203572076734),(521,107598235323386771469148165),(524,11953868503918762827780),(525,11953940561512800755716),(526,11953940565911115702276),(532,1053968221517553861),(534,954875284611965060),(535,1026932878649892996),(536,732891939128613175295111102489),(539,179226167279687),(540,179227241021511),(541,9076870068534930620518),(542,118210990497894),(543,14362935495),(544,9076843043636752203878),(545,9076870068534930358374),(547,99517413531796),(551,881445952805698035491350847497),(552,71032730632416633300484259),(559,74357535088955371765809255),(560,26599504347342530817703965),(565,1071984267951915110),(576,14942340130748496445506),(577,11437445230550092947478),(578,15033950391),(581,604185167217784900915444359316),(582,8376927351593282970459234346778646),(583,9076870065234516426854),(584,1058471818124632210),(586,100067035111527),(595,15973810381),(599,266421884509147857416894484222657335166379216836018180),(601,105015642783788),(602,56825896861039181792673924),(609,11363433064927097757716),(610,9261373532570748764310),(614,184723389906960),(622,1008921229187940496),(630,15052948535398095282194),(645,7221379650771543236786418746949652),(648,69218862436267560658968708),(653,990910679573102740),(657,1693418337990385752),(667,1148555357423255654),(669,122610110759111),(673,999917878962077846),(676,140203504681062),(703,103367511427536988922372166),(709,1022641234502095135462077472788),(711,9076793500193768792262),(712,1148553159742546110),(720,1071982619355881673),(725,262471399174598936929398964252),(727,140201692831846),(731,8560284665580145475785),(732,140203101831270),(733,65893984296366659362726035),(734,123160135106716),(736,8744815140217403359376),(737,15973720269),(739,192420910940190),(747,119989614136321549866778630),(749,1008928926708973726),(750,1144037465621479582),(751,1062952878703222941),(757,9224227824150619988131),(758,69218973125754596474896553),(763,250093812170447533423001124868),(764,15638012006),(767,14905446649199623692322),(768,128108474212454),(771,16577388646),(772,15235047526),(773,604183353829078000268958310563),(774,1049464070926041191),(777,12617973823),(785,128108473950310),(790,11437841605045889982514),(793,1062977070777794724),(794,32644391726868050754297876),(801,15637749862),(802,131407277514854),(803,131406874861670),(804,16577650790),(805,17114783846),(806,16040943718),(807,16040452198),(808,1031441426146426982),(809,127541468000756883946673940998523747399039405879688529726637391876),(810,9003074083387744739430),(820,31133566426172603503026196),(823,109962437927015),(824,8781505959233624285286),(825,134701919838310),(826,1148547663123529830),(836,8781681604567632257169),(837,1039906509295987820911399493677),(842,77078097897524390775996594),(848,13134563722822712401961),(853,18112881625598445728196437345271070724),(860,732896170405942860942269513745),(863,201218077835310),(864,140203572133990),(867,9003074083390160969830),(868,1008915724783763528),(870,140203102093414),(872,1148541614467752105),(875,10330573028283207852052),(919,1108014716520022118),(922,129207046316134),(931,3837314614587719729177),(935,1130529414847176891),(936,9002857884217620324500),(943,1148555909528281296),(944,77078282238853341443973270),(949,140203706269886),(950,125906229502054),(951,1148548761561784510),(952,14351864145614343290884),(953,14352044320389790793794),(954,14499438098204019703812),(955,2150187987981889525463080228667396),(956,14647012050793696116740),(957,108312969625746),(958,116561655046169),(959,14610172612439680614406),(960,15237560108916392214578),(961,15089787958356128956422),(962,1148545463362240614),(963,31435797948646748888268820),(964,93393504530379917767442468),(965,3481897),(966,3514653),(967,3547417),(970,125357748953229),(971,9924825742699498405954),(972,3219725),(973,140200014848153),(974,14462598659850004201478),(975,15053020601789300105250),(976,14794640053176776130566),(977,15385134061506068627506),(978,32702415028987189600061777988242621852080230498310),(983,4353854988144777306119),(985,9002857885867424719011),(986,3514649),(987,130855642439825),(988,140202833797321),(989,77077802704581567089836134),(990,14499618272979467206722),(991,3547421),(992,3088713),(993,3481959),(997,127558382764134),(998,3547433),(999,11363577188362316300313),(1000,1144024817613283431),(1002,1819481190579929104),(1004,140200350515383),(1005,1693418336983523369),(1008,113944653095951862753304596),(1009,2393542227302386202213211216969736),(1011,99516809453721),(1013,3547447),(1014,3383611),(1017,69218973125754596474650726),(1019,3187007),(1022,23576378033472625478598662),(1023,9076766462650938220691),(1024,3252551),(1026,3252549),(1029,3318087),(1030,3285319),(1031,89070240825423),(1035,3514697),(1036,3514711),(1038,25234210844),(1040,14610298737421724516418),(1041,89464347790447414392070149),(1042,1053962173263970376),(1045,774708206148550700),(1047,12555521575594924242351978753931434093644376045786803763085415),(1048,3449173),(1049,140201222258746),(1050,13208400242012188368963),(1052,3383639),(1054,140204511191142),(1055,31435871731112846156939289),(1057,139648849559684),(1058,1031441426414936227),(1062,9076829517442761146470),(1064,140203102175334),(1065,15384980920973775839252),(1066,963859390498111574),(1068,14362787959),(1069,3449189),(1070,1607906571194302524),(1073,8154447273364238590130),(1075,3449191),(1076,1053962173263806516),(1079,8449428540408032542774),(1080,11363464594523139973161),(1083,8191322758109136601190),(1086,129205167038566),(1087,881506399244266231986502672420),(1088,9408911461859823255654),(1089,12617996332616766644249),(1090,1126003273486450847),(1091,71333892221200011579588752),(1094,3449209),(1095,604181237950562666751395528793),(1099,217899512024282899731844374548),(1100,1053962173263740972),(1102,3416445),(1103,8412471988114417819676),(1105,1112510068736827588),(1107,1130522268021588116),(1111,8707894651364685938852),(1113,94019519832167),(1115,140204511256678),(1117,1148536115969720422),(1119,1148547661311844454),(1121,1148555360376570046),(1122,1148521271623303322),(1123,1148521271623303338),(1124,9003074085041038983270),(1126,9003078578194030895252),(1130,529870376669163829950157144080),(1133,17046626407),(1135,1099004214770999398),(1136,1148555358362779792),(1137,140201222611046),(1139,1531273906991308820),(1147,8449599696438547857609),(1150,11437512784544772055078),(1155,140203505025253),(1163,120409074065540),(1166,954846687443263509),(1171,107602810669865305176186953),(1181,762603709034301523601597472788),(1186,31133086752279891898900521),(1192,74357608907455764484284594),(1205,8191327264458147430550),(1208,57430765657770610398552216),(1213,1315885538801218609492570217677359276078866438),(1215,102266795630643),(1217,123158725328985),(1220,959370086871089305),(1225,1071985919501574352),(1227,1031426580591124525),(1228,5071211524843159262822410688315495),(1231,7859159751647963676829),(1236,7010591510958326489190),(1239,117661167190105),(1241,139651399745625),(1243,900819991233503286),(1245,8191345281055680061594),(1247,31133566376635756515336233),(1249,123159664853081),(1250,75566866754954021261688934),(1251,7895936130260004798553),(1253,102815948365981),(1255,3456776132010745013923110694575492904293367812),(1260,463926290647785517),(1263,140200014946454),(1265,8449455562006669402260),(1267,846786653983331405525146026057),(1269,69218936232257103206842521),(1270,73752850809212523366490214),(1271,3813588059175486948345042339932361803157258244),(1273,68626567589030498257702515055616516121),(1277,8781681621609257156710),(1281,529893348694783285178199670809),(1284,67707742005702769416413209),(1286,1148526768912932966),(1289,103907338846236),(1290,123159665246297),(1291,846844682090604492249562013718),(1292,886458763938104537795170590761),(1293,7859159753297432445061),(1294,1148545463496261734),(1295,3416373),(1296,3088693),(1297,17114325136),(1298,13909241378582860865556),(1299,15089733908562725355524),(1300,130857454805137),(1301,3449141),(1302,228706338275416),(1303,2150158270771006118228631549427716),(1304,3416405),(1305,1387141674270367764),(1306,1098981675319369875),(1307,3481957),(1308,2924853),(1309,1582191373794258791636246970105860),(1310,77078097897524390775898214),(1312,1026915284316102803),(1313,8707894628271988703377),(1314,3383607),(1315,3383655),(1316,32644797613785567904186404),(1317,33249445000048514215288873),(1318,104466222588073),(1319,3088695),(1320,8707894628272794050705),(1321,169328750534676),(1322,8265100721703738990681),(1324,36876222409330266118463508),(1325,11363649245956488470569),(1327,69218973125754597682880614),(1328,8449514112650317242516),(1329,169882466189400),(1330,923341289315139741),(1332,11437445230550093021225),(1333,1148542163082330214),(1335,1044945625811304601),(1336,1049448671051579432),(1337,886458763938104537794700689430),(1339,1261083218116026390),(1340,1531271707766267924),(1341,9408938485107660308582),(1342,334878395129018942157775482684239905013863),(1344,227807566732857313112256561172),(1345,26598581888537805231144980),(1346,631419546071901722800456769638),(1348,9076798002144061595846),(1349,3547445),(1350,67701543152012896275398660),(1351,8560320677881603981457),(1352,886400735498763035597200613417),(1353,100065961246871),(1354,197370256883800),(1357,959370087072440467),(1358,9076770979996407218326),(1359,9002984002601855647813),(1360,74356833941526190025367704),(1361,129207650459804),(1362,2150158270771006118235229424582662),(1363,122606016749714),(1364,9003056068991047205027),(1365,11274616856),(1366,15302074468),(1367,1144045712696500327),(1368,7859114700806403817619),(1369,69219378967641615043338372),(1370,940937192536467351874382037012),(1371,9003033546046450606276),(1372,1603338098971279396),(1373,17114579119),(1374,35667148997762394196836372),(1376,1387138925356883988),(1377,815246651652620424),(1378,187474652233816),(1380,1148520721598955670),(1381,14020074994553131016221),(1382,33551602424751258544971782),(1383,129757943177417),(1384,125909182521517),(1385,1531271707766587412),(1386,9003002020299303198868),(1387,1387138925356883993),(1388,1130524467246309524),(1389,9002857885867424686243),(1390,3416421),(1391,905332389907341457),(1392,8560190070743765426328),(1394,100617059377302),(1395,35667148997748098599198745),(1396,1396149973036736550),(1397,2109620692288900978903601092263956),(1398,129207650410686),(1399,140204511707319),(1400,1387138925356941332),(1401,1697886199932551188),(1403,36876037982439517922369577),(1404,125359359328361),(1406,11437445230550093045801),(1407,74357129229059453252870342),(1408,2556281890282050794026828615519502420486738325509320638470),(1409,9224218816401005297808),(1410,1031425481348817032),(1411,1107988325019869334),(1412,169328750534692),(1413,3726625148993857298457),(1414,905324691513958536),(1416,28685426651036179843379832690944343732760781070361),(1417,8412670144302153113621),(1420,1148519072331612310),(1421,7261909810680061145029287881261091),(1422,140202968072382),(1426,140203303501999),(1427,32644797613770723155132457),(1428,9408965512753342431376),(1429,846815067318801235305653002262),(1430,139653010940059),(1431,1603340847884836900),(1432,10469212184),(1433,1693418338057363481),(1435,8449581680390569140357),(1437,1099007517265797316),(1438,1387141124380270633),(1439,9003002020299303198916),(1440,35667296630261778424897577),(1441,812120101274010199155186147398),(1442,8634085144975337824411),(1443,1425565),(1444,8560320698775009304709),(1445,77078245480459437071360146),(1446,3837337146331765121049),(1447,1693418337990271049),(1448,3210116307782694486045),(1449,619044377030187124733630783666),(1450,9003002020299101339717),(1451,73752924596188818204934349),(1452,1098981125765111972),(1453,12819292304),(1454,131403183644834),(1455,1387137825644060708),(1456,1126003273486491802),(1457,11363577188362316185625),(1458,3837319117087701352484),(1459,9408848394420596031574),(1460,10470236188),(1461,89464311009554755215458312),(1462,89464311135655545251635236),(1463,69218973125745250625945748),(1464,126034501659974905484509220),(1465,16577724631),(1466,128655344099495),(1467,9261256435132012273865),(1468,11437512782895236112425),(1469,8707786544080223502493),(1470,108206203411816663474823266),(1471,42374132442590650273090883088098410644),(1472,129755862343825),(1473,1693418337990279241),(1474,206715098931273),(1475,9003002018649834406021),(1476,108314177724548),(1477,10330573038179483590676),(1478,10330559527380601479188),(1479,139649519951925),(1481,103366375317661),(1482,8707858611021116973220),(1484,1148555360443154576),(1485,94906986175694842307764274),(1486,17047142519),(1487,7932928714643804110992),(1488,1031427680909017257),(1489,468424944620576788),(1490,66498890031626628634001540),(1491,226507315019864),(1492,31133566426172603503026198),(1494,604184865318429938479321612420),(1495,73752592536779443454746829),(1499,13208400242012121243718),(1500,33249445000048515221987369),(1501,15839395951),(1502,13208332683068834390054),(1503,11437373172956055093273),(1504,302090013977359655127617077268),(1505,841892317396766186440424194068),(1506,11363649243207575085076),(1507,1582191373794443236556237485244420),(1508,1387138925357015076),(1509,140200350515357),(1510,255045572327589054522597621764),(1512,9261121310098747441318),(1513,828761848245624980),(1515,65289853454974268908798100),(1516,1261089815185793032),(1517,11437512780696078565398),(1518,26598581879528956708945928),(1519,846776247090708628),(1520,604182447134690762501706154132),(1521,129758144364715),(1522,1053965473074094284),(1523,9408970007007054176453),(1524,1148555358362853520),(1525,1425561),(1527,84628054391824420939399176),(1528,9076798002144061104275),(1529,1099007517265797284),(1531,7859263336088862007444),(1532,1144045712361414830),(1533,89464347821972611783745544),(1534,1693481568365707349),(1535,9003074083391570256068),(1536,8191327264457341984921),(1537,604183958144391328747717304468),(1538,1044934630695026852),(1539,117657945448533),(1540,103367511405016791560798230),(1541,7416419880579332604062),(1542,3088727),(1543,73752592536779443454517410),(1544,7416419875631530279070),(1545,3837386693624382169126),(1546,123155503587413),(1547,9408938480160462266546),(1548,11363464595622852927529),(1549,4353872999242873085972),(1550,1026913077574344741),(1552,15301640216),(1554,128657894621388),(1555,15495814520449895202845),(1556,8449410519962276364451),(1557,74355948497810652570968233),(1558,2080792),(1559,73753035317191151377784965),(1560,15570960495),(1561,1531271707766267929),(1562,107598235323379625314517013),(1563,257507548283359593711190442004),(1564,140203505000656),(1565,140203504828589),(1566,75566645439072129009426595),(1567,11437661434118532382758),(1570,3726638652645578285097),(1571,56826376494404445089841292),(1573,70730204146705234585125013),(1574,130857655992493),(1576,1044961020786090153),(1577,1148541612387131561),(1578,123158724812885),(1579,103366643875993),(1580,1053962173867958469),(1582,604185469781294710348062105748),(1583,1693418337855938585),(1584,837768497206894651),(1585,35667296643782474791059492),(1586,3984960646214125461545),(1587,140203571937455),(1588,108207678930658481849253926),(1590,102815948316826),(1591,995408230208610474),(1595,1112518865702125732),(1596,93696104843578564000661529),(1597,123157853134980),(1598,1148555360443547792),(1599,31435797948630255207292957),(1600,13208364209366676987945),(1601,102762089264516543759458309),(1602,1582191373794258791633498526580740),(1604,12544200349672429264915),(1605,15237393441090730926099),(1606,89464347758918368374235141),(1607,381130874041596086948024770287626294034436),(1608,25691703047370651400871958),(1609,631423777976407215946939539619),(1610,140200283398255),(1611,13208332683067693391913),(1612,1126003273486491818),(1613,628941247846624910751009652919),(1614,1053962173263822902),(1615,46527969874944918816594938571400577032),(1617,107598382910851810972770345),(1618,2190757759251544668352068463411268),(1619,13134568225872584024105),(1620,2941237),(1622,28226410149916504599283411418203781341084523888646),(1623,1099004218328064201),(1624,1053962173263708200),(1625,67706635115471264239034427),(1626,1860053724232704050),(1627,102762716471831098466869268),(1628,1098981675453816980),(1629,153937533673479),(1630,103366442541209),(1631,15237830327094399754299),(1632,89464347903035205851840537),(1633,1008905833407086636),(1634,26599578035236885074485268),(1635,1098981675453816996),(1636,13134568226422339739683),(1637,487335862188254038473221401601543793688617),(1638,11363577188362718978073),(1639,1540282755446382614),(1640,108207679151342560238952546),(1641,10330573020586223763473),(1642,89464347776934416151093256),(1643,9408947464267556602022),(1645,140200014946470),(1646,11437512782895235981337),(1647,71334740861516989100040349),(1648,9003074083389556687011),(1649,89464347821974261319671843),(1650,540417582215828345356596821566431277760518),(1651,10330573038178409807889),(1652,139650460254269),(1653,564532698138107373520033136656),(1654,1531274456747122755),(1655,99517815881782),(1656,1008905833206161436),(1657,103915995889692),(1658,67703757013528611200942096),(1659,76770700660638330011238416),(1660,1531273906991308868),(1661,140203571093605),(1662,1053962173935091798),(1663,886436402426066556549801459782),(1664,386269332112014665571836854288),(1666,140204243247326),(1667,8265100714558457356437),(1668,129758144364719),(1669,1387141124380139545),(1670,881506399096678750456002289700),(1671,1950107018840948756),(1673,619037727569118248263973355652),(1676,9408839395470833500358),(1677,119686534117683002794442758),(1678,85837127663796649277497364),(1679,60452969431751204641767452),(1680,69217681669002059599462444),(1681,8449455563656137965612),(1682,9408668240540568248489),(1683,123157986246684),(1684,212947450041573385342862540804),(1685,2474721398129787400523740674031676),(1686,7221379650771432515789579843346473),(1687,1053967671761666148),(1688,1044961020786155693),(1689,1391677162822115353),(1690,35667038249729661931331609),(1691,13134550210374361522217),(1692,604180029024783586168805687442),(1693,1148553160681832623),(1694,1022435876964696212),(1695,9408947486809692741830),(1696,77078097843475148470468783),(1697,14499438109751106387972),(1699,10330573020586492239877),(1700,4949472510447811757483962417119432),(1702,100065759912082),(1703,67707705058172531216031906),(1704,1148555360443162791),(1705,3456776133339972999802994985281808532812906500),(1706,1008905834347176101),(1707,1031427680908943508),(1708,9003002018649834152084),(1709,1148555360443547750),(1710,304564685535939171768556896278),(1711,292182262275129503885929160724),(1712,8707908163812835106949),(1713,123157450481796),(1714,604182446876323746681988685973),(1715,886400735498763035597200875593),(1716,113945612425733335698653254),(1717,107900983327660189825146950),(1718,1042378157802076468892043608100),(1720,1022571721747150195846537592854),(1721,99136972084698533870510150),(1722,9003002018649968648388),(1723,9002984003701568995421),(1724,2941257),(1725,19608344260406572436250161416688418884),(1726,103367511432038939215175750),(1727,609131789255712101706524459157),(1728,923341289315188876),(1730,1098978926540464292),(1732,1031445275377049801),(1733,110627633467188045274226724),(1735,9113790569483148492948),(1736,7971754532725210308949869229817860),(1739,4203851097823481878875399682963338270123171846),(1743,421996660355358394052522362193109764456468),(1744,102258474131485),(1745,126034501605924562660786236),(1747,207996898847158477818741964804),(1748,140204511682743),(1749,35667148997742050480013348),(1750,968391031162069145),(1751,3984965149813752881188),(1752,11363649242107258019859),(1753,9002826357370961297556),(1754,534854479687616651637969551493),(1755,3837337146331765317661),(1756,3837319117087835594788),(1757,8449622213886928822429),(1758,9224371956933029175443),(1760,8560194574892745916561),(1761,8560194574892745916569),(1765,1144013823168233604),(1766,140204511772847),(1768,71335183677956398759051412),(1769,103366643876023),(1770,1107988325019869350),(1773,1144013822497169554),(1774,127557309145285),(1776,98967589724219),(1778,1053962173263577112),(1780,604183655912936430039030988932),(1782,7895891067320796766232),(1783,125906229469350),(1784,1107989974220185766),(1785,302090013829781198936836644889),(1786,10330573032681254363144),(1787,8449581680390569533588),(1788,89464311009550906924777497),(1789,130857454797000),(1790,5152341173534631584959373908279443),(1791,9003056068993060470853),(1792,1878068122071302204),(1796,1112518865903722660),(1797,13134568225872584187940),(1798,139653681987788),(1799,3800421132487614603289),(1800,73752334156244027620753555),(1802,269896318663066720822047588356),(1803,941344691298836612),(1805,137488533294413990221023984883129714417670),(1806,140203572134063),(1807,9076653868811560362134),(1809,119988322805682997972582406),(1812,6936818041063988297868),(1813,3726656666494197669908),(1815,12214255644),(1816,2474721398129787400523740674072636),(1817,2474711493702446693361194245783597),(1819,1058449279075893423),(1820,13208332681419566948390),(1821,10330573020586223779857),(1823,881516070650823149021578207252),(1827,140204242854063),(1828,140204242788527),(1829,6936763996768344236172),(1831,102762089264516544363667481),(1833,9002857887516893552788),(1835,954865381221572661),(1837,1396170314471628838),(1839,881470133868051781712339574882),(1840,1148541615004516551),(1841,963872580610531381),(1844,1950141657685106696),(1846,93696104699460626340290579),(1847,1148519072331636909),(1848,140203706245335),(1852,3122439206189172847555971344294500068038483976),(1857,604185469449262325870014120137),(1860,125357748199465),(1861,15973843025),(1864,54503702640835042062978554688285376516),(1865,1031447472118210706),(1866,140204578537635),(1867,1008923426667380885),(1868,7379400247656378327068),(1869,113945612353666944493731862),(1871,2721009455905194350496805312209032957884858520),(1872,1008905833676054674),(1874,8449581680390435315910),(1875,1603338098971090985),(1877,972888033719558289),(1878,113945095817803035383988232),(1881,604183655912936430039031128212),(1883,8412616112100734443564),(1884,999917878961954963),(1885,9261296970277437530260),(1886,11363577188362450542621),(1887,9113754549483296104617),(1890,71335072925416768129892485),(1892,129661131472797063147208712),(1894,10330573044776553357317),(1895,1044928033423917065),(1896,886400735498763035597200678959),(1898,9224227824150620053674),(1899,25994783057009696403808272),(1900,125908041441449),(1901,1067476271620522157),(1902,64382236699012566656319528),(1903,13134568225872583958569),(1904,1603411766384828452),(1907,487340844014201450079562496967700096794644),(1908,14362771575),(1909,9002853380617992831109),(1910,13135149190224514818089),(1911,11363577188362450542617),(1912,7971754532725210340484412470247428),(1914,1387141674135920659),(1915,13134550210374361784388),(1916,125357748199527),(1917,8154420250116200046739),(1921,604185469892033728732838142157),(1923,24483625881570601938845702),(1924,15053034105989635784749),(1926,1616825255131906068),(1927,26598581879521260396027912),(1929,11437373172956323569689),(1931,574473397201542202150809305240),(1932,421969743184182849975524084990973204103172),(1933,484579372508107798630940965591815636959236),(1934,2211005499581592104553054684184582),(1937,103371053314990781107970127),(1938,12618536781614682906703),(1940,4353900024136890236948),(1941,32644834507274264206811172),(1943,9408947483511224983702),(1944,8117414155484147122321),(1945,292185284589678529463749853209),(1947,77077655108106030602166469),(1948,1053965472939810973),(1950,127558718456013),(1951,1031425481080340616),(1952,1031425481885687944),(1954,463926292862312489),(1960,35667149024785641564061718),(1962,30528070440149266311970841),(1963,7859155248048000762003),(1964,130307430506668),(1966,8707921652069984215180),(1968,11364032118995359801380),(1969,12215050389),(1970,1008927826593251472),(1972,9076770979995400216723),(1974,17614096554156082120578501895277133830),(1976,1022615545271150183461595570201),(1977,332154474597802044738379554708617598042264),(1978,130307497607301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c632804d15ed 0xc344d289410e86 0x1bc4cf83b917be 0x248c1df810f0e3e) (w 0x9c01a897700ee 0x257404e8a070d4e 0x282c6e68b46809b 0xefc4cf870b0e22)) (q (w 0xd44bb80771246 0x15345b88a2c80df 0x32cc290851f0b3a 0x358c19489a50ef6) (w 0x1c7c38b830b061a 0x86464940c183e2 0x3ce429080390802 0x192c1b081af147a))) (q (q (w 0x2904060804d0e3e 0x2574353806f15f2 0x38bc393809d140e 0x1dc491810f03da) (w 0xe6505803512ee 0xe41bc81851a9d 0x1dc491810f077e 0xe601a89770e3e)) (q (w 0xefc5e982991d41 0x35541a0404d86f2 0xe4a037c37917be 0x275456f8a0b1446) (w 0x102420786430d92 0x228442d8d6d165e 0x281c35382431be6 0x240c2af81f10452)))) (q (q (q (w 0x169c4ae83ad004e 0x26943a1803913ee 0x1de01a89770762 0x282c6e680611731) (w 0x1c2c3888d630612 0x248c03780770686 0x25dc1bc8185009a 0x38cc4ea404d806a)) (q (w 0x195c00785f9140e 0x9c481855f12ba 0x38cc6f986c880c3 0x157c4ae86a70cce) (w 0x1be2d380271206 0x1de184836d0685 0x8ac440806f140d 0x1d0c1cc836100c2))) (q (q (w 0xec44d28a0b0b4e 0x27dc1df89231282 0x1be01a89770072 0x334c4738f1d1569) (w 0x28c444e8cdd16f2 0x22544458a450f1e 0x1bc330873b1112 0x26f446c898f0e4e)) (q (w 0x25042af895d13ca 0x39c1d889a50732 0x248c2d380271206 0x27dc01a8977077e) (w 0x14fc2ed406f8072 0x2763b5874b036a 0xd8403088b70726 0x7841b182a904c6))))) (q (q (q (q (w 0x1ccc1ed8b1900ee 0x282c037830906da 0x269449187430b4e 0x27dc1cc83b1077e) (w 0x25dc013804d0072 0x365c5b3406f806a 0x36bc5a0873b13aa 0x281c57c86a70406)) (q (w 0x25744de88d90456 0x250401c89f70abe 0x263c39380271206 0x36bc5a08d968183) (w 0x30450540f78e4e 0x1bc65c804d0203 0x282a082c03512ee 0x269453986bd001a))) (q (q (w 0x29141238cdd023a 0x198439d8889148e 0x240c01c89f70abe 0x5ca0dac727004e) (w 0x1dfa0b9ce47168e 0x786672827700aa 0x2a340f98b110ca5 0x4640f082f31d9a)) (q (w 0xe8c1808b7906ae 0xddc3988173134a 0x25744f289bd11b2 0x22243f68a45048e) (w 0x1cec44a87cd0f1e 0xe44fb855f0cc2 0x6d439380271206 0x4140f6ca0b036b)))) (q (q (q (w 0x32e44c7804d1282 0x86601a897700de 0x1af4115c76b1415 0x17142418a73078a) (w 0x8644ff88830242 0x22245228839148e 0x41433082470e76 0x1bc65c898f0e4e)) (q (w 0x27dc2af804d1282 0x240c01a89770072 0x169c121404d804e 0x2f4c1cc806f9246) (w 0x227459781f1067a 0x2504445837915ba 0x157c32c8c650e76 0x281c353803913ee))) (q (q (w 0x1c9c4ae804d0e3a 0x9c481803512ee 0xe641df806e820b 0x282c1d1883280df) (w 0x10542fb859f16e2 0x186405b89d5082e 0x7c4750809f0c3e 0x2b7444e806f17be)) (q (w 0x279446c873b1116 0x1a9c01c89f70abe 0x2574026871d140e 0x240c01a89770e4e) (w 0x282a10cc105004e 0x86433289d50a6e 0x1c7450386fd0ce6 0x41401a8977009a)))))) (q (q (q (q (q (w 0x27fc45d8a0a8433 0x2d0439d80f713aa 0x8644a08af90406 0x26f446c8727020a) (w 0x240c01c89f70abe 0x1c7450386a7004e 0x257401a8977009a 0x13437e813a820b)) (q (w 0x282a09dc105131e 0x216c450806f0fb2 0x2574353803913ee 0x281c082898f06da) (w 0xd44bb804d0e3a 0x19c09a80168433 0xa3c6e0809b04a2 0x7c433f8c0b180a))) (q (q (w 0x8644938b2f13aa 0x1a9c37d803913ee 0x2574026871d140e 0x25dc082898f06da) (w 0x2502033c13b006a 0x1a9c09d806718ca 0x2574026871d140e 0x25dc01c89f70abe)) (q (w 0x1360138903006a 0xeb4033c5a71569 0x37fa082c89d1462 0x27fc5048ad30cf2) (w 0x87c66386051462 0x13406a810519e2 0x281c38e889d00de 0x1cec4458add1d4e)))) (q (q (q (w 0xe44fb855f0cc2 0x257439180271206 0x263c0f6803512ee 0x414678821f198e) (w 0x227402680d500de 0x2b747538a070e3a 0x157c330873b1116 0x9c481803913ee)) (q (w 0xd44bb895d0e46 0x102410f8ce0826b 0x240c6198ad319e2 0x35401c89f7004e) (w 0xd44bb871d009a 0xf6c3ff8e928277 0x1cc44c7836d198e 0x27fc38e8a0b036a))) (q (q (w 0x281c09a869d0276 0x28c44ae8add1d4e 0x2504330873b1116 0x240c01c89f70abe) (w 0xd44bb8723004e 0x91416c863c8277 0x347467a8f6d0de6 0x169c6698c890a12)) (q (w 0xec41df89a51246 0x1a8c354813b0732 0x1f3451888e7026a 0x222c523878f0f7e) (w 0x198439d8889112a 0x27944de88d91282 0xe44fb855f12ba 0x13406a80271206))))) (q (q (q (q (w 0x4d601a89770e46 0x290c50586cb1731 0x18ac704870d0db6 0x1a743538a070cf6) (w 0xcec19b837912ba 0x4ee01a8977009a 0x36f40dac5d51415 0x1c343598115184a)) (q (w 0x18bc5f986330056 0xcdc1bc867b1e82 0x37cc4ff85bd0676 0xe641d889a50e86) (w 0x2284418850d0812 0x35409a813b00de 0x9c481855f009a 0x25dc1df89230b4e))) (q (q (w 0x7b601c89f7006a 0x19fc10cc23d1809 0x105c4ea81fb07fa 0x281c49386590c32) (w 0x20c442d850d03da 0x2f0445088650de6 0x169c09d806f020a 0xefc4d289230e86)) (q (w 0x23641cc83370762 0xe44fb855f12ba 0x9c481803512ee 0x1be09a804d01aa) (w 0xff414a81fb03b5 0x18d44328417114a 0x34ac7198bc10eba 0xe8c3a185a7020a)))) (q (q (q (w 0x2d1a09dc5f50d4e 0x4ec4918cf1049e 0x27dc2af88d9047a 0x35401389030072) (w 0x19644ae8135009a 0x13209dc03512ee 0x25dc09a837904fa 0x216c61341db806a)) (q (w 0x7c410b8b2f19e2 0x281c353813b03b6 0xe44fb803512ee 0xe8c3a18135009a) (w 0xac6b1413b92ba 0xde40268f411742 0x1bc01a8977026a 0xe459989f680df))) (q (q (w 0x196439180271206 0x5b20edc06f140e 0x370460281e5049e 0x33c44ea81f10cfe) (w 0x41471f86191246 0x76c4458a3115ba 0x1a9c32c85f5134a 0xde40378a070276)) (q (w 0x27dc2af895d026a 0x240c01a89770072 0x1be02680d5004e 0x1c9c1a983c50f95) (w 0x190c11e8259131e 0x11c505413580de 0x4d46028ea1018e 0x1a9c31a81050fca))))))) (q (q (q (q (q (q (w 0x33c450383ad0b4e 0x25740ce86431742 0x240c01c89f70abe 0x1bc02680d5004e) (w 0xd44bb83b10616 0x2be42dc8a0a8277 0x27dc2af87270e76 0x9c481806f0072)) (q (w 0x76e3038dd482db 0x796037864b1415 0x275436485f90881 0x1a9c1018b4101ee) (w 0x1bfc38e8a0715f2 0x157c4ae89bd11b2 0x9c481803913ee 0x25dc393894100de))) (q (q (w 0x794080816d006a 0x4ec03781db131e 0x5b64638a0a81ef 0x4ec1d8830b05c6) (w 0x3de07b803512ee 0xf3c30381731415 0xd44bb83b101ee 0x27444040f780de)) (q (w 0xd8445b8b1907b6 0x33c42d380611416 0x27dc184825d04b2 0x13401a89770072) (w 0x26941d1874300de 0x2752030c95d01ee 0x281c29b86a71682 0x30437e871d107a)))) (q (q (q (w 0xe44fb895d1282 0x25dc4c7872700de 0x1f9409a409d806a 0x33c4360869d020a) (w 0x282c04e819d0c86 0x2574030898f0602 0x25dc01c89f70abe 0x3540138903006a)) (q (w 0x3dc4d2806f009a 0x190c39787ba804f 0xd8432585b9013a 0xe6013806f1416) (w 0xc24303848506c5 0xd44bb80270072 0xde4080402780de 0xdb4026833500de))) (q (q (w 0x9e013803512ee 0xd6184836f0685 0x2f8201cc097057d 0x19fc6e1404d9e72) (w 0x8f460989fe80c3 0x3bec7988b0280df 0x272c63d801702e2 0x392a04ec0270776)) (q (w 0x3061e08b47032a 0x3de03e8a231415 0x30467841018592 0x9c11084470306) (w 0x4ee1728b46826b 0x4ec01383c10201 0x3de07b80268203 0x2cbc61281b510ed))))) (q (q (q (q (w 0xb3c34e86b70d5e 0xe7c7aa89d501ee 0x1f7451b8225140e 0x13dc0e68355022e) (w 0x1f5c5228bbf13fe 0x4d44bb81f11612 0x263c18083c50276 0x70c48183c11726)) (q (w 0x4041118215002e 0xb9c36d40f7804e 0x89435a867b0596 0x8f414882ee8203) (w 0x29141808353070a 0x175461241358fda 0xb2c29686af13fe 0x1e0431f835714ca))) (q (q (w 0x19642fa823d04f6 0xc043a1867105de 0x2e4c4c783f50e4e 0x281c50586cb1576) (w 0xf0407b8b470202 0x4ee5238a45004e 0x30946a0828114c9 0x5c601387310baa)) (q (w 0x36441e8249038d 0x15f43a5835701d2 0x270c2ed8121198a 0xa7c1e4817113fe) (w 0x1fb466e813b0522 0x60c4de88d9148a 0xc043a181c31206 0x2e4c4c787270372)))) (q (q (q (w 0xfd41bc8977073e 0xf0407b8b471576 0x148a06cca0b004e 0x1abc0b887851386) (w 0x317c4ea867f0db6 0x1b2c50380d91112 0x70c4818abb0202 0x3dc1fa8727168e)) (q (w 0x9c1e08b93131e 0x1abc5a240d99416 0xf042ef8c6d0d6e 0x4064d280f7804e) (w 0xb0c14440d981b2 0x275472f8b810cfe 0x281c32c8c5f0bea 0x2c405a80ad1db2))) (q (q (w 0x1c2c3b4413b804e 0x4ec0e981ab110a 0x1d341ea816b04ca 0x287c51b888b1416) (w 0xaa40728a330fba 0x73401383b31206 0x263c06c89230756 0x4ee01383b3000a)) (q (w 0x9c1d983731ba5 0xf541fa413b8276 0x4ec4bb83791416 0x5b209dc0270766) (w 0xecc09d82a1062e 0x1d2c594413b804e 0xb345ba828882db 0x5b4059c0af0166)))))) (q (q (q (q (q (w 0x382425186c3184a 0xd1c76c8e1d0db6 0x9c11286b50cf6 0x342a0b8ca0b0276) (w 0xef444a89771516 0x12a44ea82d118be 0x6f4612890309a2 0x1b0c05980a102da)) (q (w 0x387436d86e30e46 0x36449180270d82 0x281c505813b134a 0x3da453e40b382e2) (w 0x5c38886fd0e1e 0x57414d8abb1b9a 0x6f414280a100c6 0x25dc69a890306fe))) (q (q (w 0xb4416683bd16ea 0x269406c8923004e 0x1c8c0b88a070276 0x190c33f804513aa) (w 0x1372031ca0b0166 0xef4526415d8952 0x1b7c0ae8062836b 0x6f405086cb1a76)) (q (w 0x6d44bb8d351206 0x36449180271446 0x281c505813b134a 0x2754321872302e2) (w 0x240a031c0b30cfe 0x3644918d350396 0x190c391813b134a 0x19fc4ea8171140e)))) (q (q (q (w 0xb42059c0630166 0x2cc4bb83bd015a 0x240a031c02700c6 0x22244f9823d00d2) (w 0x28545a784351826 0x281c67d8b8113aa 0x263c325872102e2 0x18c39889ff0e66)) (q (w 0x121c26e40699416 0x2aec36585db0dbe 0x2ce03081bd17d6 0x2cc48189c30131) (w 0x248c09d89a5074a 0x27fc399898f01b2 0x6d44bb80630e62 0x9c50580691446))) (q (q (w 0x240c4e18ae68133 0x6d44bb809906fe 0x1c8439880691446 0x248c0138cfb00c6) (w 0x282c09d89a501b2 0x2382031c171140e 0x15344e188a31b9a 0x1cec204859d13ee)) (q (w 0x222c30b875d1596 0x28ac50f8a371142 0x1d0c4818d0b0fba 0x1964391869d074a) (w 0x1d2c511816b0bea 0x9c35786b7184a 0x175403782ee80d3 0x27540508abb0d96))))) (q (q (q (q (w 0x57c03081bd058a 0x19644bb806906fe 0x248c511816b036a 0x281c09d89a501b2) (w 0x1adc612874b02e2 0x282c01380630d5e 0x18e0e68d3480c3 0xa4037c0ad188d)) (q (w 0x240c0318977077a 0x9c60889d50396 0x4ec4d280d91246 0x2440498171140e) (w 0x17d4668409180c2 0x238c37082890cb2 0x291c33f806d09b2 0x342c03187d713aa))) (q (q (w 0xdfc4bb8903039a 0x248c030809106f2 0x282c09d89a501b2 0x238a030c171140e) (w 0x3cba048cb811dc2 0x270c09b8c250e62 0x28436184d10a9a 0x387436d86e30e76)) (q (w 0x19fc048806919f6 0x248c481806313aa 0x5c45038a0b01b2 0x73410a8223002e) (w 0x287c44587dd146e 0x9c11089771612 0x4ec4d2806103e2 0x1b0470e826480d3)))) (q (q (q (w 0x2463cd867f14de 0x1cc47b4804506bd 0x1cec2a68091142a 0xdfc0af828d058e) (w 0x2c2450f888b00d2 0x88c4bb8017039a 0x1840f882150442 0x26940138171140e)) (q (w 0x2fa2030ca0b0276 0x156c03583750ec2 0x1cec505854d18aa 0x287c0998a471116) (w 0xc9c4ff87d70fba 0x281c57c82071b6e 0x7342d380611282 0x1a61d580f10286))) (q (q (w 0x1b6c50586cb17d5 0x1ae01380690d6a 0x2ff433c8c550fc1 0x3c42d3806900d6) (w 0x3cbc61240698756 0x29cc2b784d1022e 0x198412386bd13aa 0x241c36d86e3170a)) (q (w 0x250435a8bfd0d82 0x1ae013873100c2 0x31542ad8cad1175 0x281c57c8c45040e) (w 0x25044f288d900d6 0x291c522814300c2 0x282c50f888b0fae 0x3af417c8b5113fe)))))))) (q (q (q (q (q (q (q (w 0x1a61d58069131e 0x2be433086b50d81 0x1f8439d8a0b0cae 0x73403089410abe) (w 0x3c40348903004e 0x1a64fb85a70756 0x2c0436d824118d1 0x2ad4250869d0d3e)) (q (w 0x291c518889d0a1a 0x17d439d88891116 0x129c76d406b8e46 0x1ac1b086c11ce2) (w 0x281c57c8ba313fe 0x25044f289bd11b2 0x1ae505802700c2 0x1ad46988a8f110d))) (q (q (w 0x9c1de806b045e 0x1efc0c6406b8abe 0xb4444a80750123 0xef411786b517fa) (w 0x169c073806b004e 0x24444a40998306 0x572048c7230e76 0xd8436f80af815e)) (q (w 0x282c03a80910bf2 0x1e5c03d40b38cae 0x2dc466988e70d3e 0x2254445878f1462) (w 0x22ec39180910e76 0x105420b840f13aa 0xacc4f289bd0f0e 0x282c0308941004e)))) (q (q (q (w 0x195c5d189ff0abe 0x169c073818300d6 0x2ad206cc099140e 0xb44518889d0d3a) (w 0x24439d80751116 0x9c1de855f0e46 0x169c073806b0cae 0x24606c81f10306)) (q (w 0x34ac34e80b305a1 0x3420789a50e86 0x2442fc836113aa 0x26450380d903e2) (w 0x1ac32b8ba313fe 0x39c2af83bd1416 0x1ae2d38183004e 0xef4048c37b02bd))) (q (q (w 0x240c04cca0b004e 0x1a44bb806b0167 0x1af4773406b93ee 0x91c0068a471462) (w 0x263c4ff88891116 0x19841b68ba31666 0x5ac1fa80e70e46 0x1d341ea8903182a)) (q (w 0xe944d28a0b0122 0x1a44bb806b0732 0x27dc03089410b4e 0x8bc35a863080d3) (w 0x281c4bb84090e3a 0x1bcc2fa8e4f0a0e 0x337a035c0270be6 0x119423186b70b86))))) (q (q (q (q (w 0x34ec6a08c250af6 0x45c398876f0a8e 0x1e041ab89ff09be 0x17143a183011106) (w 0x10cc35e8abb134a 0x18fc31e8b4701ee 0x1a44918377048e 0x291c41c8a45004e)) (q (w 0x19843918b331112 0x27dc48180611282 0x3b4529810081b3 0x2f3209dc36d12ee) (w 0x16942cf8ecd0232 0x36437a806b06ae 0x2f2c09d898f048e 0x349c49189e511b2))) (q (q (w 0x305401382b300d2 0x1e3c5458889148a 0x2ccc4458a31112a 0x1844a086610e46) (w 0x1ae50589f71206 0x36c5188add095d 0x11643c3881501d6 0x281c264805b081e)) (q (w 0x3c36f81f113aa 0x1adc5bd86570bf2 0x1d2c6128d41092e 0x192c1ee883d1a76) (w 0x25044f289bd11b2 0x282c327802700c2 0x349c4918c15168e 0xacc03489f71206)))) (q (q (q (w 0x562035c06b004e 0xfd2034c06b00d2 0x1ae1d98b4707a2 0x8c41d98e29168d) (w 0xecc0408ebb013a 0x9c4e580fd0e36 0x1244165408180d2 0x3ce477d82a50d62)) (q (w 0x20603480270102 0x27638f81111dd5 0x248c6938bcb1415 0x332a06cc0270566) (w 0x147c4538a0b0df6 0x1f5c2048a45148e 0xeac0728a5b15d6 0x27fc277856701b2))) (q (q (w 0x81c17c8e1b0702 0x13f44de88d90636 0x1844a0865d00d2 0x240c4c784450bea) (w 0xd041168d6281b3 0x1a438f8027067a 0x16fc0c88c168277 0x2e9428f84ab1546)) (q (w 0x5c279871f0ace 0x5660348027045a 0x1af429885c50455 0xd5c53983c50dee) (w 0x291441c8a470906 0x270c090873b1112 0x91c391865d13fe 0x57648180611282)))))) (q (q (q (q (q (w 0x3ce452283770d29 0x86c30d815910ae 0x282c3988db303e2 0x147420484251ac6) (w 0x1974013871f0a3e 0x13bc2fa80611282 0x281c4c7815d0ace 0x3644bb415980d2)) (q (w 0x363a06cca0702b2 0x37345f541598df6 0x56603488a702b2 0x2bc404a801b014d) (w 0x21845228a8b0f9a 0x564204861b10ae 0x279446c82071416 0x91c22285f50cba))) (q (q (w 0x15d40a180611282 0x2644bb409580d2 0x281c4c780d9012a 0x1d2c62c88a6812b) (w 0xf6c5f58dcd1a76 0x1a450587330aea 0x61c0b088c48133 0x28dc65387551416)) (q (w 0xc9c3ef87dd0f1a 0x25dc491820701ca 0xecc1fa836d01ee 0x1844a083cf0622) (w 0x39468e40a7804e 0x28c79c87a51246 0x2bbc5f48aed0d7a 0x282c28d88a707b6)))) (q (q (q (w 0x28dc30d84090eaa 0x15644e18a470f1a 0x1f5c3ef87dd0a9a 0xbec5848b65164e) (w 0x1a44f288d9040e 0x17d403089410cba 0x29c4d28723088a 0xd0204cc0991206)) (q (w 0x1c7c1b68309077a 0xe7c080892281b3 0x3644bb80990756 0x281c0348027012a) (w 0x248c68389a4812b 0x1a401383ab073e 0x3040ca827e8133 0xacc4918d2701fa))) (q (q (w 0x44a060c02700d2 0x151a080c0110012 0x314064836b16fa 0xb4c1e641598e72) (w 0xa4415887f7070a 0xc420c82cd1006 0x4040ac81130032 0x3040c18d1d0472)) (q (w 0x1d5450583db15da 0x15344e1869d0d4a 0x2d945938aeb09be 0x306c3f68a470f1a) (w 0x1f5c3ef874305f6 0x2640538327134a 0x1a427e8977040e 0x17d403089410cba))))) (q (q (q (q (w 0x3545038723088a 0x240c1a48027012a 0xdb41de8d648063 0x29e03480270e3e) (w 0xf6c18981551c3d 0x41c50580170e66 0x1a4053803101f2 0x67c5664031812a)) (q (w 0x1e2c1ab8c8104ea 0x1a7c16b8a45148e 0x30dc4df87d70fba 0xbe404c8bc5164e) (w 0x1c8c32e88d9040e 0x1844a0824701aa 0x309435b8b94814f 0x1cc40988f2f1aea))) (q (q (w 0xa8c6a685671416 0x3fc0ae8d630436 0xef408481111d2e 0x263c05389770e3e) (w 0x281c03480270062 0x4cc4814031812a 0x317c39d8a5513fe 0x250432e8069169e)) (q (w 0x222c04ac9d500c2 0x19a4193898f143e 0x25040e682070132 0xc44ea8a0700c2) (w 0x1e3c0a940a781aa 0x1c8c02d8c5f112a 0x25dc08489031306 0x250403480d5014e)))) (q (q (q (w 0xc44ea8a0700c2 0x320435e8dfa814f 0x22245238a07131e 0x36401880611282) (w 0x18430680a7004e 0x2ca053c0690062 0x275450380a718be 0x2ea2053c7230062)) (q (w 0x1cec52a898f022e 0x250432e8069012a 0x25639189d500c2 0x2ce5b58449192d) (w 0x112431d8c951415 0x2a2c58489a50e46 0x2b7430d80b3131e 0x1f3432e85f51116))) (q (q (w 0x2544448a47112a 0x27540538977040e 0x1844a08a070062 0x2fa426a8c248183) (w 0x15f4505874d0d86 0x36b44818db1145e 0x1af431d843513fe 0x9d412086db0dc6)) (q (w 0x1a7c059898f0182 0x186c4d2869d0d4a 0x2b745848ca70826 0x222c5238a8b0f9a) (w 0x81c04a8889112a 0x1c8c30680a712ee 0x1a44f289bd11b2 0x17d403089410cba))))))) (q (q (q (q (q (q (w 0xc402289d5140e 0x108c2ba8ab28063 0xf4c6898c24812b 0xecc37184d909a2) (w 0x22545458b09134a 0x8c404a89c30e76 0x1c34302897703e2 0xafc69883471676)) (q (w 0x9c35a86790846 0x35c2053c0690e36 0x1b7c78386bd023e 0x9e413a82d50156) (w 0x132402d84350cc2 0x22bc5ec8d3c8167 0x126420480b303e2 0x15e402d845708aa))) (q (q (w 0x1ad44f288d91206 0x10d450a8069004e 0x22543e6878f1112 0x27545a78893102e) (w 0x1844a08661014e 0x2ce39480310a4a 0x102445785f319fd 0x1a422b84550992)) (q (w 0x10d450a80270d6a 0x224c40b8889148e 0x198405389d5169e 0xc429280611282) (w 0x3a2c22940c18e52 0x17cc35e88af0812 0x1ad40348e390c82 0x291c21a8a15004e)))) (q (q (q (w 0x2d3c44988171112 0x250433080a713aa 0x1ca4018852500c2 0x250413480c08203) (w 0x171a060c10100c2 0x3c1c3c18475109e 0x35c437989e70342 0x291c41c84350c76)) (q (w 0x2eec3948b4f1112 0x1ad44f288d90992 0x29c4ea8a15004e 0xc429287290cc2) (w 0x47e0308941048a 0x1714098c7651415 0x222441c8a1513ce 0x198405389d5169e))) (q (q (w 0x250439480310a4a 0xdc4032415580c2 0x55437b8b6512ee 0x1b7c05782d10732) (w 0x1c3438a863b0d7a 0x22bc6708c770be6 0x1a438d80270d6a 0x22245238435142a)) (q (w 0x198405389d5169e 0x2cc39480310a4a 0x25040808247131e 0x47a032c0c100c2) (w 0x19420484530152 0x205c21a8a150202 0x29c4ea8b4f1126 0x149403089410cc2))))) (q (q (q (q (w 0x282a032c7290062 0x91c4c7812d1592 0x3060308941047a 0x2d9419183ab01e9) (w 0x9d437a85fd00a6 0x2dc4d280c11c72 0x8744bb80171612 0x1940f88cc30462)) (q (w 0x2a2c3e680b30286 0x2d3c4448895148e 0x198405389d5142a 0x26f446c85250e52) (w 0x1844a080270566 0xc4307806909fa 0x2ac4596896a80a7 0x4bc07c870b0e62))) (q (q (w 0x1962b484ef1ed2 0x39c474a8c3d0851 0x211410e871b19c2 0x2a243618f36814f) (w 0x1c6c6708731014e 0x282c302821d0d6a 0x15a459b8065002e 0x27fc2778031004e)) (q (w 0x196022806900a6 0x190422b86bd1d15 0x22244498a47102e 0xc435a89830e76) (w 0x194481805b004e 0x29e0308941088a 0x35404c8f0d0c7d 0x37442f9897703e2)))) (q (q (q (w 0xafc2b38d31068e 0x29c4ea86790846 0x27fc01386b500d2 0x29e01880530e46) (w 0x3c5c6e8802b0129 0x19e421182bf08da 0x1c6c63b8e78812b 0x2dcc54e40b389de)) (q (w 0x2f9c64d40c180d2 0x2e2428e858f0e32 0x53c4c780d50e72 0x1bd4060811706ae) (w 0x1b8c35e86210c7a 0x10ac22c84c90dbe 0x9d40f880b30812 0x291c3c787cd102e))) (q (q (w 0x222444a8893148a 0x240c4c1805b0e76 0x1ad404a89d500ca 0x27fc277871b004e) (w 0x29c219872300d2 0x250401880530cc2 0xbac614406580c2 0x1b7c34b8aaf0092)) (q (w 0x13245bf8719002e 0x263c22c8b890272 0xd5c204842b0a26 0x1ad42f986f5115e) (w 0x2914277871b004e 0x7c444988171112 0x53c06a87cd04ea 0x1cec44a878f022e)))))) (q (q (q (q (q (w 0xc433087230a9a 0x25042b4890300b6 0x1942b389d500c2 0x2ce02989ff00d2) (w 0x1024457870d0261 0x1af436f84c908b2 0x1ad429e80b30c7a 0x205c4448a47004e)) (q (w 0x1f3413a81f11126 0x1c8c2a6873b112a 0x240c02d80310cc2 0x1942b389d50ad2) (w 0x250402989ff00d2 0x170c5f240b380c2 0x10244578be10c06 0x1ad436f84c908b2))) (q (q (w 0x16c034871b004e 0x275403089411206 0x3d65bf8a0a8183 0x22bc21585131712) (w 0x18f453985f3131e 0x53c06a80c10d7a 0x291438d80270d6a 0x205c3c78889148e)) (q (w 0x1f3413a81f11126 0x1c8c2a6873b112a 0x27542b4890300b6 0x2cc2a580650ace) (w 0xc433080a70866 0x27fc27780611282 0x1d7207cc06900a6 0x133418e849d0936)))) (q (q (q (w 0x1dc43e288290426 0x36ca080c0b90042 0x248a08fc0271ac6 0xe641d589a50102) (w 0x47c4bb832114a6 0x145422c80ab0202 0x17f445784090856 0x23642f986f50dda)) (q (w 0x1ad430782b3137a 0x2274545871b004e 0x37e444988171116 0x22543e6827503e2) (w 0x1984391854d0e76 0x15a4481805b0062 0x1a4032856713aa 0x1844a0805313fe))) (q (q (w 0x1af45ec80c08103 0x152c07c80810c7a 0x29c21984ef0166 0x205c3c78889148e) (w 0x1f3413a81f11126 0x1c8c2a6873b112a 0x240c02d80310cc2 0x1942b389d50ad2)) (q (w 0x250402989ff00d2 0x14c4ff8b7300c2 0x206072815280cb 0x1ad4371862101e9) (w 0x1ce4277871b004e 0x1a42158b8913fe 0x144c28a84c9131e 0x224c40b840908b2))))) (q (q (q (q (w 0x1a42b389d50e76 0x180c79c40a793fe 0x7c406a88af17c2 0x9c35a8b0914a6) (w 0x132059c0690e36 0x272c18880fd12a2 0x248c05380b3134a 0x159c2b489030102)) (q (w 0x1a4277871b004e 0x2a2c4ff898f0e72 0x13639d88950f1e 0x45c099814f1205) (w 0x294c4d28a0b1592 0x1a4277851f01aa 0x18142288c5c814f 0x5c49180d5043a))) (q (q (w 0x45c09c8081029e 0x1146d68a9d1206 0x9c21584231712 0x8f403484ef0e36) (w 0x1e3c4ff898f0e72 0x91c026873b112a 0x1844a0866100ca 0x29c01880530e46)) (q (w 0x1a44ff871b009a 0x194123898f047a 0x1cec44a878f1516 0xc402986610e46) (w 0x3612026c0611282 0x9c0268977045e 0x91c4c780690e36 0x1844a0803100ca)))) (q (q (q (w 0x275402d8902809b 0x1844a085670ad2 0x264193408180d2 0x374469880d512ee) (w 0x1ad403486790846 0x36b448140a7804e 0x29c4ea804500b6 0x2a2c02682690102)) (q (w 0x27fc034873b112a 0xc402986610e46 0x25040328247131e 0x36b44c1404d80c2) (w 0xf6c2ee4081808a 0x3ae41b5858d07b2 0x1c543028017018a 0x108c15f8dd11ac2))) (q (q (w 0x153404086791b12 0x91c4c78739009a 0x14c4ff8065047a 0x250401380310d6a) (w 0x282a018c06900c2 0xc435a800f0d82 0x1adc612404d804e 0x35d2029c0270d5e)) (q (w 0x134034842f0b7e 0x1942e18bae80cb 0x19602986df00d2 0xe1461282910ce9) (w 0x5ac47083c50f6e 0x14c03286fd107a 0x260c7388103020e 0x1f5c3f68743142a))))))))) (q (q (q (q (q (q (q (w 0x9c0e6873b0a9a 0x1a404c8361035e 0x13457c8a0b0c96 0x294c50f888b00c2) (w 0x19601882fb01aa 0x1b04511869d00bd 0x282c03285f911c6 0x81c04c8a5315f2)) (q (w 0x281c01880611282 0x22fa02fc0d5009a 0xef4168406589a2 0x1adc03286df015e) (w 0x192c0d787191d2a 0x4446b1871f06c2 0x3a5c10d80310c12 0x1a402f8977004e))) (q (q (w 0xf540b5405f9416 0x26940188a0b0e9a 0x3d94626405f80be 0x19603480271e72) (w 0xb4436f84a30915 0x14c7388a0a8103 0x60428e85790102 0x1945f08795032e)) (q (w 0x3dc0dc864f1bf6 0x1a40e18b47038a 0xf04026805f0062 0x39c42df4065804e) (w 0x2d941b08a150b86 0x250410382fb1416 0x13457c8a070062 0x20649183a500c2)))) (q (q (q (w 0x3c3a04cc3d51415 0x37f2053c2070756 0x19141ad88951cd2 0x1b8c62f857906c2) (w 0x37a42e184a5015f 0x13cc2dd80530e4e 0x1d4400b8863131e 0x25dc04e830b01b2)) (q (w 0x240c4c1805b014e 0xc403480611282 0x275402f804d140e 0x248c04c80270766) (w 0x164c2df40b380ca 0x193c14e85c3071a 0xecc04c80b317d6 0x26603280270062))) (q (q (w 0x31bc32585910b7d 0xfc415482b11416 0xef409d875106f6 0x2644d2808112ee) (w 0x9c02f80311546 0x2ac13c408180ca 0x311c09081f1075e 0x2be401382a902a2)) (q (w 0x1e3c030894100b6 0x291466e88950f9a 0x1345038c5f1112 0x116439389a51206) (w 0x317c449881708aa 0x3643a8898f0e4e 0x26940318977077a 0x2be402f8a0700d2))))) (q (q (q (q (w 0x16c4918027009a 0x18e03089411206 0x1c9c28e80af0dbd 0x263c27986b70946) (w 0x3643a88017085e 0x29c4bb809d0616 0x10243ca80630766 0x25044818be100b6)) (q (w 0x134503803100c2 0x194491802713aa 0x1a402f80810176 0x263c1d58c44802f) (w 0x25041bd837512ee 0x18e0268a0700c2 0x282a04cc3b318ad 0xbec5b240a782be))) (q (q (w 0x29c1de8977040e 0x18c04c89a5074a 0x248c04080bb002e 0x1a44a0802700ca) (w 0x13457c805f140e 0x20cc505401780c2 0xc444a8a8b1612 0x25040268a07040e)) (q (w 0x116c28f406380c2 0x6bc2d7888100cb 0x282c2a683610c96 0x1a40e680630e76) (w 0x1840268af900be 0x18e01880170bf2 0x192040c35d05d1 0x6bc04085af08ba)))) (q (q (q (w 0x4ec50583610c96 0x17e40318977077a 0x1a40308027002e 0x19d200bc05f0062) (w 0x1f5c61287ed1736 0x1d0c1cf8b090f6e 0x25fc1e28a2300a6 0x5ac45b8e71134a)) (q (w 0x9c5058361001a 0x25dc10386fd0062 0x281c03480170e3e 0x9e0308941009a) (w 0x25fc50a839f16c9 0x22dc1ea8537134a 0xc4505816b107a 0x25dc10386fd15f2))) (q (q (w 0x281c03480170e3e 0x9c0308941009a 0x12ec25f863a802f 0xc62aa89e6804f) (w 0x3dca026c1cf002d 0x36246dd84ef1676 0x278438d86790846 0x156400b89dd139a)) (q (w 0x13447d8b330ac2 0x291c444873b0a9a 0x73418d8661004e 0x36246dd8e9e80a7) (w 0x15c459d808f09de 0x17e38d84230376 0x314a030c5611705 0x27c44c3806386e6)))))) (q (q (q (q (q (w 0x2b444aa83a91466 0x23a032c9dd01da 0x6ec2b885b31aea 0x1a638d805f0846) (w 0x50c33d831b00ca 0x5c0e68061139a 0x3c943dc89f080cb 0x1acc02f89dd0abe)) (q (w 0x50c33d831b159e 0x20e40e68061139a 0x17e03280170fae 0x27c426b8b25037d) (w 0x1b444f840658cf6 0x2e145a789dd13c2 0x23ec0e68065139a 0x3c9202fc01700be))) (q (q (w 0x1a44ee855f0f72 0x27c400b806511f6 0x20e433d81cd0636 0x197c4e6805f1112) (w 0x17c4448a47004e 0x14e0298939039a 0x5c4e687b913c1 0x23ea02fcb850aa2)) (q (w 0xeac51980e5039e 0x2ee434e841080d3 0x261c1ed80631272 0x12ec0e4891b00d2) (w 0x2a2c4f88017097e 0x19640e6802710da 0x246a029c05313d2 0x2d3a031c1c90756)))) (q (q (q (w 0x172034c031181a 0x843ba82690f26 0xc843e780e108ae 0x291c54588170c82) (w 0x222444a889316ca 0x34fc4ee8b850ab6 0x197c03489e10e62 0x12e40e68045139a)) (q (w 0x232c25e84bf0976 0x1bcc37a89b1010e 0x14c4f880630bfa 0x1ee441c8f2280bb) (w 0x7343e7855f0fae 0x222c02f4081897a 0x21c40ff8a1f16ca 0x23ec03289390cc2))) (q (q (w 0x255403186f50102 0x27a44f8805d15a2 0x23a031c0530bea 0x18c4ee81bb0f72) (w 0x14c2fa89e900ba 0x9a029c01713e2 0x20e4523852f0de6 0x196c2078d7a80bb)) (q (w 0x12fc25d84b90bea 0x296c6548c8080c7 0x115c3e0873a80cb 0x206335856100b6) (w 0x20404cc04d11f5 0x29e25d84b9039a 0x1acc21f8e710025 0xe4c730876a815f))))) (q (q (q (q (w 0xd845148a2306c2 0x1114029864313e2 0x29e00b80a71272 0x54009800b101d) (w 0x1b2c00681b08167 0x1c2c1da81c51606 0x2d1c55d874d1b9a 0x15c400b40bb8392)) (q (w 0x3660e480168183 0x5a070c573002d 0x133c00b40f58b6a 0x3e62d9801681ef) (w 0x5a07ec4d3002d 0x172c00b41018b9e 0x41e2e680168207 0x5a08fc5d3002d))) (q (q (w 0x178400b412d8ba2 0x4ce2f180168263 0x5a09dc4d7002d 0x136c00b41558bd2) (w 0x5762f7801682b3 0x5a0afc56b002d 0x159400b41618ada 0x6062f3801682e3)) (q (w 0x5a0c8c5ad002d 0x70400b41958b92 0x6860e88016832f 0x314200bc5f1002d) (w 0xe0c63041af8cf6 0x6e626885a08363 0x2d3a0ddc65b1825 0x1ca44f341bf8e52)))) (q (q (q (w 0x7261ba8cbc8383 0x3c0a0b9c3d502e5 0xeac5a841cf890e 0x74e331843083a3) (w 0x1a20f2c3ab08c1 0x155c7b840698e52 0x8560ff835883db 0x3c6210bc00f0d81)) (q (w 0x1cb44f7421d8e56 0x28432786e08447 0x5c0d581a10457 0x8e608088d48463) (w 0x172120c13b0dc5 0x17639484bd0976 0x90e39881011a09 0x29ea05ac0b5002d))) (q (q (w 0x64440780b3061a 0x146408880ff01f2 0x42470b425d8a3e 0x11b423382290466) (w 0x297c21186510fe6 0x97213dc6010182 0x1b344f8425d8812 0x9fe44481be84fb)) (q (w 0x9f432f828180ba 0x1744448c5e84fb 0x317a146c6650e4a 0x283449c428f8e4a) (w 0x4844f8805b130e 0x20e440b853508ae 0xa3414788891126 0x1c9413e89e90cca))))))) (q (q (q (q (q (q (w 0x278447d89cd087e 0x15340b880e10182 0xa3625e84bb0972 0x114c26f825d13e1) (w 0x224c41c88170a5e 0x12f425d84b91112 0x1554053896f0e3e 0xa460ac8a2284bb)) (q (w 0x199412e828f0131 0x3e400b4099851a 0x34144f8425d81fa 0xa3412e81910166) (w 0xa562778d48851f 0x26446a8649051e 0x11cc0458089010e 0x1c7c12e847b08f2))) (q (q (w 0x27a414680a712de 0x39c40594099939a 0x27c446a8d0506c2 0x21c04c87210e4a) (w 0x11e4239808b0112 0x266146825d08f6 0x4ec00b81910b6d 0x26614680990bf2)) (q (w 0x255433f8ea71271 0x2cc3618c3b0dc2 0x97409d80170322 0x27c44328add051a) (w 0x27a432c85f5004e 0x9fa147c0990e46 0x17d43918027148e 0x13bc68c427f8cb2)))) (q (q (q (w 0x273413f804511aa 0x22404389f1051e 0x11ec23c84730116 0x2664f48099051a) (w 0x1984335827b1399 0x2cec0c880b284ff 0x4ec2118679002e 0x26438d828d04ba)) (q (w 0x28415388c6851f 0x43c19881a502f6 0x2d42cd8011061a 0x13c40c88c0f0a3a) (w 0x17444440b58e96 0x27842aa8280834b 0x341432587310cbe 0x9744f880b50166))) (q (q (w 0x273414680990e36 0x22243ed4281851e 0x155433d805d1272 0x1cc432f89e10db6) (w 0x341436187210c96 0x87c407405d8d5a 0x2cdc4f5812f0537 0x235447d84ef12d6)) (q (w 0x22404385550ac2 0x11ec23c84730116 0x4be4e680a712de 0xa3c4e6805d13e1) (w 0x94c145405d8132 0x195c13f865f1272 0x9fe053896f043e 0x1e3c5c58f411271))))) (q (q (q (q (w 0x23ec13f84531036 0x102406a810902b6 0x64460785190a3a 0x4bc02e80b309e2) (w 0x2734053896f0502 0x97404c871b051e 0x17625d84b9051a 0x19042048d7908a5)) (q (w 0x158431787230cbe 0x203c11e81e904a6 0x42407f828711f6 0x12ec25c8b6f0222) (w 0x25bc114871b097e 0xde44b74099814e 0x9f44f04109814e 0x11142a681710a76))) (q (q (w 0x19ec0848098825f 0x27c204cc05d025e 0x22404387250472 0x11ec23c84730116) (w 0x12ec25c80808213 0x1b340d2873a8103 0x4044f0843f0aaa 0x19ac222810913e2)) (q (w 0x26602e80991272 0x4be2c685950a31 0x2cc07c8ab7195d 0x108c33c8b3b025e) (w 0x2732097c71b0182 0x26602e812f0132 0x4844f889df130d 0x12ec41c8535022e)))) (q (q (q (w 0x15645d38559097a 0x174084804d11f6 0x9e2fa80268213 0x27c2084c10913c1) (w 0x174084812f8202 0x1cd462c84668213 0x4ec0608195087a 0x28408380b2834b)) (q (w 0x107c370864f0c9a 0x30402e8eab08ce 0x6ac05041078276 0x2c320d5c05d00da) (w 0x2b5438c8c0f0656 0x31642cb858d0b2a 0x193c32381ab08e2 0x30438f805d0476))) (q (q (w 0x4ec37081070276 0x17432686e080bb 0x196449c89cd0276 0x42432b86670cca) (w 0x27c202ec09913d2 0x273409d80530b5e 0x17602e896f014e 0x16ba013c659004d)) (q (w 0x41e4f880998276 0xd8436682351ee9 0x8a45d6862b13e2 0x1c7402e80970c46) (w 0x41c4e680a712de 0x6ae119829a8213 0x6ac0f4c00f0c5d 0x584080840917e2)))))) (q (q (q (q (q (w 0x20e440b8f2508a6 0x23ec44488930c96 0x1c9c04087db13e2 0x156c04b84bb0972) (w 0x25bc38e805d13ba 0x42449c866b014e 0x1da084c107139a 0x1743178bad006e)) (q (w 0x2734053896f0e3a 0x8d61b089f0806f 0x189c21684a30db2 0x3c01b823300ba) (w 0x25bc04b8109130e 0x8e608389cd014e 0x13e438c874b13e1 0x2cec31486b30166))) (q (q (w 0x3c01b81ab0472 0x4244c386070612 0x2734053896f0e3a 0x119a01bc097020e) (w 0x10f40af80a78276 0x10f40af8466820f 0xf7c08f876a8213 0x154408388d48473)) (q (w 0x11cc0458089010e 0x1744ee847b08f2 0x8d437041078bf2 0x8ee0808016846b) (w 0x1a74129c3610dbd 0x1f6c3738ca513e2 0x103c22988171126 0x17e432189cd1272)))) (q (q (q (w 0x277425d84b90cae 0x8d401b89e900ba 0x2ca13ec13b046b 0x2ce0808e711a0a) (w 0x12f44f087251e45 0x2ca13fc05d13ba 0x192411a80fd06c2 0x114c409883904fe)) (q (w 0x1744ee840f0976 0x27a413e89cd0cca 0x2ce4f884b9006e 0x41c2378ddd005d) (w 0x273421e85f90276 0x15342a8855b11aa 0x22c04480870166 0x277423d847908e6))) (q (q (w 0x203a017c03700ba 0x3a9c4aa821b045a 0x27a4013886515ba 0x14c4b787230356) (w 0xdb47374037805e 0x2b74753895513e2 0x25bc391802710ca 0x18aa059c02f00a6)) (q (w 0x1a741ed8679163a 0x169c1cc875d13e2 0x11cc23c83bf1a02 0x11ec043808b0112) (w 0x331c1d8899d0e86 0x25bc02e89dd0e3a 0x27c2083c02f00a6 0x291c320823d19ae))))) (q (q (w 0x12ec1b681071136 0x25bc1848723097e 0x2cc675802f00a6 0x2240438661006e) (w 0x11ec23c84730116 0x57c75c8739005e 0x2d6c12a8df0806f 0x24e41b781a1173e)) (w 0x25bc1848739006e 0x151201bc02f00a6 0x27c43b4870f1a9a 0x1bc03702be))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2251510887994791519974630409420804),(2,103366643753113),(5,128657491853445),(6,140203706212539),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,122060556402896),(14,10920940892388331929605),(19,1612353544697716815),(20,56826192004440761987989656),(23,835663),(24,103367511472574634396368969),(25,116561655931021),(26,9002835366219215044756),(27,609133602644400986853580357711),(28,1062975420436652134),(33,6368978705861652605433871272812570),(34,13423403111),(35,140200283381914),(36,1144045712696524903),(38,153),(41,6912860213),(44,812120101089506725772176728081),(46,1744975),(47,13873100017965384507471),(48,1693418337990156313),(49,35667112162822691402408009),(50,33249260523578037876727849),(51,940937192536449335824927137812),(52,463922444504809545),(53,102816686645405),(55,56826376494404445089841297),(56,756688309946753156),(57,900803498022609028),(59,1098978926540390548),(60,1053962173800874068),(64,531468191638298649),(66,110513200898150),(70,14942214005766452543494),(71,14362927207),(72,140200350490777),(74,71335072938943511273193640),(75,15369789542),(76,17114407014),(78,959369537115234437),(79,4353918045686252249124),(80,11678236816),(83,1044953874296258756),(84,99135754527523827993837585),(87,631421359866621669793085317267),(90,631423172701881208385196990645),(93,17114292381),(94,124826092412243082874101779),(96,14564368585),(97,124824616366432827151122451),(108,157),(112,14564368537),(119,1053962173263609884),(122,14832803997),(123,14027432137),(124,14832804045),(126,1712333),(128,17114587351),(129,17114587355),(130,126034501587908512199188500),(132,8560257638483816382566),(133,1144013822027341973),(134,124824837894019089818902553),(143,17114587295),(147,1338772741642229448518014897012740),(148,6288235307460345269194200354848786),(149,1144045712696664167),(150,14967038111),(151,14967038031),(152,14967087313),(153,1827037),(154,68626222966352060970809596250887249975),(157,1712329),(158,819742003801809042),(159,963857191877664914),(160,963870386419859607),(170,1827025),(171,7896062248093142466662),(172,1712273),(173,13422993545),(174,1777873),(175,14564384969),(176,14564384921),(178,124824727087445609443172371),(181,140204511314022),(182,1148553159607959696),(183,77078245363381793302241437),(184,14564384981),(185,1148553157527691436),(188,986391133604241540),(192,1827033),(194,1098977826223448212),(200,14832853205),(201,121506639339669),(202,14967070935),(203,159),(206,99517145047142),(208,145),(210,8560293671129931391078),(211,117657945956498),(214,117658147291287),(215,125907236135081),(216,98966515982395),(217,959370087005331604),(218,104465752760489),(219,130855844028613),(220,130857253314761),(221,463926292795432998),(223,206715098947657),(224,103366958029716727928602697),(227,1825580282690812405835944039596036),(228,12617965721),(230,974901),(231,73753109117679898526916813),(232,391859900382593053),(233,89464311009554755215458329),(235,12482740282),(236,604171263205656136243928703131),(237,842274297670320230),(240,221502996771234556355550738579835572488011938655256582),(241,1148520721666203814),(242,3247009808024741494813),(244,9003042556542897651814),(245,11437512780695071825939),(246,124830999178606649434103833),(266,31435797966647402495844393),(267,140203572109414),(268,1044934630695010343),(270,51509674117993261889263145027350167556),(273,465523227511552005697698957750849952071684),(277,1044949473363624038),(280,1044956074326229094),(283,4989943235330579381135807675121767),(284,17114710175),(285,1148538865755807952),(288,15839592649),(289,17114685655),(294,10846928735012546469922),(297,140203571937382),(299,96218610196582),(300,100616656707686),(302,122060287942861),(303,100617059360870),(304,819750800968704162),(305,783718705347706983),(306,819750800901554279),(310,1148521271623327914),(316,10920801280799883427865),(317,1031441426146566246),(321,65289669010057028515078313),(328,17114472639),(330,604183656060523896177241456840),(332,9002857885867424587923),(337,1058449278136254627),(341,128107467563110),(346,9408897945562712072370),(351,1062975421309165769),(352,1031448573777617060),(364,10920972448372451778596),(387,94905178111039494720577559),(402,3984893083421272997917),(414,846777897163456660),(419,1044961020786090148),(424,1396149973036613654),(432,17114718310),(435,10967368335828140919577987365352816644),(453,69218936178212807294337126),(454,855787295844155546),(457,1148545461617410150),(458,8043699253277296402579),(461,2693490376279687766041),(462,1387141124380196893),(467,11363649242107526488084),(475,9002853380617992962196),(484,94905178115550792137392154),(489,12819325072),(496,9076640358562769789097),(505,140200484757606),(507,89070240825411),(513,109412279795844),(514,116009349562500),(515,15237542083521692524599),(518,2150185509078721673959301611405318),(524,11953868503918762827780),(525,11953940561512800755716),(526,11953940565911115702276),(532,1053968221517553861),(535,1026932878649892996),(539,179226167279687),(540,179227241021511),(541,9076870068534930620518),(542,118210990497894),(543,14362935495),(545,9076870068534930358374),(551,881445952805698035491350847497),(559,74357535088955371765809255),(565,1071984267951915110),(576,14942340130748496445506),(577,11437445230550092947478),(582,8376927351593282970459234346778646),(583,9076870065234516426854),(586,100067035111527),(595,15973810381),(599,266421884509147857416894484222657335166379216836018180),(601,105015642783788),(602,56825896861039181792673924),(609,11363433064927097757716),(610,9261373532570748764310),(630,15052948535398095282194),(645,7221379650771543236786418746949652),(648,69218862436267560658968708),(653,990910679573102740),(667,1148555357423255654),(669,122610110759111),(673,999917878962077846),(676,140203504681062),(703,103367511427536988922372166),(709,1022641234502095135462077472788),(725,262471399174598936929398964252),(727,140201692831846),(731,8560284665580145475785),(732,140203101831270),(736,8744815140217403359376),(739,192420910940190),(747,119989614136321549866778630),(757,9224227824150619988131),(758,69218973125754596474896553),(763,250093812170447533423001124868),(764,15638012006),(767,14905446649199623692322),(771,16577388646),(773,604183353829078000268958310563),(774,1049464070926041191),(777,12617973823),(785,128108473950310),(790,11437841605045889982514),(794,32644391726868050754297876),(801,15637749862),(804,16577650790),(805,17114783846),(806,16040943718),(807,16040452198),(810,9003074083387744739430),(823,109962437927015),(836,8781681604567632257169),(837,1039906509295987820911399493677),(848,13134563722822712401961),(853,18112881625598445728196437345271070724),(860,732896170405942860942269513745),(863,201218077835310),(864,140203572133990),(867,9003074083390160969830),(870,140203102093414),(875,10330573028283207852052),(931,3837314614587719729177),(935,1130529414847176891),(936,9002857884217620324500),(943,1148555909528281296),(949,140203706269886),(950,125906229502054),(952,14351864145614343290884),(953,14352044320389790793794),(954,14499438098204019703812),(955,2150187987981889525463080228667396),(956,14647012050793696116740),(957,108312969625746),(958,116561655046169),(959,14610172612439680614406),(960,15237560108916392214578),(961,15089787958356128956422),(964,93393504530379917767442468),(965,3481897),(966,3514653),(967,3547417),(970,125357748953229),(972,3219725),(974,14462598659850004201478),(975,15053020601789300105250),(976,14794640053176776130566),(977,15385134061506068627506),(983,4353854988144777306119),(985,9002857885867424719011),(986,3514649),(990,14499618272979467206722),(991,3547421),(993,3481959),(998,3547433),(999,11363577188362316300313),(1000,1144024817613283431),(1002,1819481190579929104),(1004,140200350515383),(1005,1693418336983523369),(1008,113944653095951862753304596),(1009,2393542227302386202213211216969736),(1011,99516809453721),(1013,3547447),(1014,3383611),(1022,23576378033472625478598662),(1023,9076766462650938220691),(1024,3252551),(1026,3252549),(1029,3318087),(1030,3285319),(1035,3514697),(1036,3514711),(1038,25234210844),(1040,14610298737421724516418),(1041,89464347790447414392070149),(1042,1053962173263970376),(1045,774708206148550700),(1047,12555521575594924242351978753931434093644376045786803763085415),(1050,13208400242012188368963),(1052,3383639),(1054,140204511191142),(1055,31435871731112846156939289),(1057,139648849559684),(1062,9076829517442761146470),(1064,140203102175334),(1065,15384980920973775839252),(1066,963859390498111574),(1068,14362787959),(1070,1607906571194302524),(1075,3449191),(1076,1053962173263806516),(1079,8449428540408032542774),(1080,11363464594523139973161),(1086,129205167038566),(1087,881506399244266231986502672420),(1089,12617996332616766644249),(1094,3449209),(1095,604181237950562666751395528793),(1099,217899512024282899731844374548),(1100,1053962173263740972),(1102,3416445),(1103,8412471988114417819676),(1105,1112510068736827588),(1111,8707894651364685938852),(1113,94019519832167),(1121,1148555360376570046),(1122,1148521271623303322),(1123,1148521271623303338),(1124,9003074085041038983270),(1126,9003078578194030895252),(1133,17046626407),(1135,1099004214770999398),(1137,140201222611046),(1147,8449599696438547857609),(1150,11437512784544772055078),(1163,120409074065540),(1166,954846687443263509),(1181,762603709034301523601597472788),(1186,31133086752279891898900521),(1205,8191327264458147430550),(1208,57430765657770610398552216),(1213,1315885538801218609492570217677359276078866438),(1215,102266795630643),(1220,959370086871089305),(1225,1071985919501574352),(1227,1031426580591124525),(1228,5071211524843159262822410688315495),(1231,7859159751647963676829),(1236,7010591510958326489190),(1239,117661167190105),(1241,139651399745625),(1243,900819991233503286),(1245,8191345281055680061594),(1250,75566866754954021261688934),(1251,7895936130260004798553),(1253,102815948365981),(1255,3456776132010745013923110694575492904293367812),(1260,463926290647785517),(1265,8449455562006669402260),(1270,73752850809212523366490214),(1277,8781681621609257156710),(1281,529893348694783285178199670809),(1289,103907338846236),(1291,846844682090604492249562013718),(1292,886458763938104537795170590761),(1293,7859159753297432445061),(1294,1148545463496261734),(1295,3416373),(1296,3088693),(1297,17114325136),(1298,13909241378582860865556),(1299,15089733908562725355524),(1301,3449141),(1303,2150158270771006118228631549427716),(1304,3416405),(1305,1387141674270367764),(1306,1098981675319369875),(1307,3481957),(1308,2924853),(1309,1582191373794258791636246970105860),(1312,1026915284316102803),(1314,3383607),(1315,3383655),(1316,32644797613785567904186404),(1317,33249445000048514215288873),(1318,104466222588073),(1319,3088695),(1320,8707894628272794050705),(1321,169328750534676),(1324,36876222409330266118463508),(1328,8449514112650317242516),(1329,169882466189400),(1332,11437445230550093021225),(1333,1148542163082330214),(1336,1049448671051579432),(1337,886458763938104537794700689430),(1339,1261083218116026390),(1340,1531271707766267924),(1344,227807566732857313112256561172),(1345,26598581888537805231144980),(1346,631419546071901722800456769638),(1348,9076798002144061595846),(1349,3547445),(1352,886400735498763035597200613417),(1353,100065961246871),(1354,197370256883800),(1357,959370087072440467),(1358,9076770979996407218326),(1359,9002984002601855647813),(1360,74356833941526190025367704),(1362,2150158270771006118235229424582662),(1363,122606016749714),(1364,9003056068991047205027),(1365,11274616856),(1366,15302074468),(1370,940937192536467351874382037012),(1372,1603338098971279396),(1373,17114579119),(1374,35667148997762394196836372),(1376,1387138925356883988),(1377,815246651652620424),(1378,187474652233816),(1381,14020074994553131016221),(1386,9003002020299303198868),(1387,1387138925356883993),(1388,1130524467246309524),(1389,9002857885867424686243),(1390,3416421),(1391,905332389907341457),(1392,8560190070743765426328),(1394,100617059377302),(1396,1396149973036736550),(1401,1697886199932551188),(1403,36876037982439517922369577),(1406,11437445230550093045801),(1407,74357129229059453252870342),(1409,9224218816401005297808),(1410,1031425481348817032),(1411,1107988325019869334),(1412,169328750534692),(1413,3726625148993857298457),(1417,8412670144302153113621),(1420,1148519072331612310),(1421,7261909810680061145029287881261091),(1426,140203303501999),(1427,32644797613770723155132457),(1429,846815067318801235305653002262),(1431,1603340847884836900),(1432,10469212184),(1433,1693418338057363481),(1437,1099007517265797316),(1438,1387141124380270633),(1439,9003002020299303198916),(1441,812120101274010199155186147398),(1443,1425565),(1444,8560320698775009304709),(1445,77078245480459437071360146),(1446,3837337146331765121049),(1449,619044377030187124733630783666),(1450,9003002020299101339717),(1451,73752924596188818204934349),(1452,1098981125765111972),(1453,12819292304),(1454,131403183644834),(1455,1387137825644060708),(1456,1126003273486491802),(1457,11363577188362316185625),(1458,3837319117087701352484),(1460,10470236188),(1461,89464311009554755215458312),(1462,89464311135655545251635236),(1464,126034501659974905484509220),(1466,128655344099495),(1467,9261256435132012273865),(1468,11437512782895236112425),(1471,42374132442590650273090883088098410644),(1474,206715098931273),(1475,9003002018649834406021),(1477,10330573038179483590676),(1478,10330559527380601479188),(1479,139649519951925),(1481,103366375317661),(1486,17047142519),(1487,7932928714643804110992),(1489,468424944620576788),(1490,66498890031626628634001540),(1499,13208400242012121243718),(1501,15839395951),(1502,13208332683068834390054),(1503,11437373172956055093273),(1505,841892317396766186440424194068),(1507,1582191373794443236556237485244420),(1508,1387138925357015076),(1509,140200350515357),(1510,255045572327589054522597621764),(1512,9261121310098747441318),(1513,828761848245624980),(1515,65289853454974268908798100),(1516,1261089815185793032),(1517,11437512780696078565398),(1518,26598581879528956708945928),(1519,846776247090708628),(1521,129758144364715),(1527,84628054391824420939399176),(1529,1099007517265797284),(1531,7859263336088862007444),(1532,1144045712361414830),(1533,89464347821972611783745544),(1535,9003074083391570256068),(1536,8191327264457341984921),(1537,604183958144391328747717304468),(1538,1044934630695026852),(1539,117657945448533),(1540,103367511405016791560798230),(1541,7416419880579332604062),(1543,73752592536779443454517410),(1544,7416419875631530279070),(1548,11363464595622852927529),(1550,1026913077574344741),(1552,15301640216),(1557,74355948497810652570968233),(1558,2080792),(1559,73753035317191151377784965),(1560,15570960495),(1561,1531271707766267929),(1562,107598235323379625314517013),(1564,140203505000656),(1565,140203504828589),(1567,11437661434118532382758),(1570,3726638652645578285097),(1573,70730204146705234585125013),(1580,1053962173867958469),(1583,1693418337855938585),(1585,35667296643782474791059492),(1586,3984960646214125461545),(1587,140203571937455),(1590,102815948316826),(1595,1112518865702125732),(1596,93696104843578564000661529),(1598,1148555360443547792),(1599,31435797948630255207292957),(1600,13208364209366676987945),(1601,102762089264516543759458309),(1602,1582191373794258791633498526580740),(1605,15237393441090730926099),(1606,89464347758918368374235141),(1607,381130874041596086948024770287626294034436),(1608,25691703047370651400871958),(1611,13208332683067693391913),(1612,1126003273486491818),(1614,1053962173263822902),(1615,46527969874944918816594938571400577032),(1617,107598382910851810972770345),(1619,13134568225872584024105),(1623,1099004218328064201),(1624,1053962173263708200),(1626,1860053724232704050),(1627,102762716471831098466869268),(1628,1098981675453816980),(1629,153937533673479),(1631,15237830327094399754299),(1632,89464347903035205851840537),(1634,26599578035236885074485268),(1635,1098981675453816996),(1636,13134568226422339739683),(1638,11363577188362718978073),(1639,1540282755446382614),(1641,10330573020586223763473),(1642,89464347776934416151093256),(1645,140200014946470),(1646,11437512782895235981337),(1648,9003074083389556687011),(1649,89464347821974261319671843),(1650,540417582215828345356596821566431277760518),(1651,10330573038178409807889),(1652,139650460254269),(1653,564532698138107373520033136656),(1654,1531274456747122755),(1655,99517815881782),(1657,103915995889692),(1659,76770700660638330011238416),(1660,1531273906991308868),(1662,1053962173935091798),(1666,140204243247326),(1668,129758144364719),(1669,1387141124380139545),(1670,881506399096678750456002289700),(1671,1950107018840948756),(1677,119686534117683002794442758),(1679,60452969431751204641767452),(1680,69217681669002059599462444),(1681,8449455563656137965612),(1682,9408668240540568248489),(1684,212947450041573385342862540804),(1686,7221379650771432515789579843346473),(1687,1053967671761666148),(1689,1391677162822115353),(1691,13134550210374361522217),(1692,604180029024783586168805687442),(1693,1148553160681832623),(1697,14499438109751106387972),(1699,10330573020586492239877),(1704,1148555360443162791),(1705,3456776133339972999802994985281808532812906500),(1707,1031427680908943508),(1708,9003002018649834152084),(1709,1148555360443547750),(1710,304564685535939171768556896278),(1711,292182262275129503885929160724),(1715,886400735498763035597200875593),(1716,113945612425733335698653254),(1717,107900983327660189825146950),(1720,1022571721747150195846537592854),(1721,99136972084698533870510150),(1722,9003002018649968648388),(1723,9002984003701568995421),(1726,103367511432038939215175750),(1727,609131789255712101706524459157),(1728,923341289315188876),(1730,1098978926540464292),(1732,1031445275377049801),(1733,110627633467188045274226724),(1736,7971754532725210308949869229817860),(1743,421996660355358394052522362193109764456468),(1744,102258474131485),(1745,126034501605924562660786236),(1747,207996898847158477818741964804),(1748,140204511682743),(1749,35667148997742050480013348),(1751,3984965149813752881188),(1753,9002826357370961297556),(1754,534854479687616651637969551493),(1755,3837337146331765317661),(1756,3837319117087835594788),(1758,9224371956933029175443),(1760,8560194574892745916561),(1765,1144013823168233604),(1766,140204511772847),(1769,103366643876023),(1773,1144013822497169554),(1774,127557309145285),(1776,98967589724219),(1778,1053962173263577112),(1780,604183655912936430039030988932),(1782,7895891067320796766232),(1783,125906229469350),(1784,1107989974220185766),(1785,302090013829781198936836644889),(1786,10330573032681254363144),(1787,8449581680390569533588),(1788,89464311009550906924777497),(1792,1878068122071302204),(1796,1112518865903722660),(1797,13134568225872584187940),(1798,139653681987788),(1799,3800421132487614603289),(1800,73752334156244027620753555),(1802,269896318663066720822047588356),(1809,119988322805682997972582406),(1813,3726656666494197669908),(1815,12214255644),(1816,2474721398129787400523740674072636),(1819,1058449279075893423),(1820,13208332681419566948390),(1821,10330573020586223779857),(1827,140204242854063),(1828,140204242788527),(1831,102762089264516544363667481),(1833,9002857887516893552788),(1835,954865381221572661),(1837,1396170314471628838),(1841,963872580610531381),(1846,93696104699460626340290579),(1848,140203706245335),(1857,604185469449262325870014120137),(1860,125357748199465),(1864,54503702640835042062978554688285376516),(1868,7379400247656378327068),(1869,113945612353666944493731862),(1874,8449581680390435315910),(1875,1603338098971090985),(1878,113945095817803035383988232),(1881,604183655912936430039031128212),(1883,8412616112100734443564),(1887,9113754549483296104617),(1890,71335072925416768129892485),(1892,129661131472797063147208712),(1895,1044928033423917065),(1896,886400735498763035597200678959),(1898,9224227824150620053674),(1899,25994783057009696403808272),(1900,125908041441449),(1902,64382236699012566656319528),(1903,13134568225872583958569),(1908,14362771575),(1910,13135149190224514818089),(1911,11363577188362450542617),(1912,7971754532725210340484412470247428),(1914,1387141674135920659),(1915,13134550210374361784388),(1916,125357748199527),(1924,15053034105989635784749),(1929,11437373172956323569689),(1931,574473397201542202150809305240),(1933,484579372508107798630940965591815636959236),(1940,4353900024136890236948),(1941,32644834507274264206811172),(1943,9408947483511224983702),(1945,292185284589678529463749853209),(1950,127558718456013),(1951,1031425481080340616),(1952,1031425481885687944),(1954,463926292862312489),(1960,35667149024785641564061718),(1963,7859155248048000762003),(1964,130307430506668),(1966,8707921652069984215180),(1968,11364032118995359801380),(1969,12215050389),(1974,17614096554156082120578501895277133830),(1978,130307497607301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc059c6cb0141 0x1dac01b870f0a8a 0x1344f887310ed2 0x1cea01bc15f0342) (w 0x27c4523888900be 0x12ec33082470c82 0x1c8c02e89dd097e 0x288c4f8405f805e)) (q (w 0x21aa01bc1a1006e 0x3d04320804b1d92 0x12e41bc8def047a 0x14c4b784bf0976) (w 0x156c0318ceb0cbe 0x1744ee802f0e46 0x22c23984790112 0x3002031c47b010e))) (q (q (w 0x17c47d898702c2 0x11403189390102 0xbc3918037139a 0x65c0504037825e) (w 0x370409d8b250103 0x8a403189cd0cfa 0x9c67589f106f2 0x15446be883b0f86)) (q (w 0x1744ee803713c2 0x22439184bb097a 0x21c045847308f2 0xbc029896f08f6) (w 0x261c11e8cda804f 0x24e4330805f0c82 0x20ec3e189f1004e 0xdc4f085511afa)))) (q (q (q (w 0x277425e84bf0976 0x14c4b7872300ba 0x18e41ab4027805e 0x138409087810a66) (w 0x20e452287270abe 0xde1d28066805f 0x14e37a834d0c7d 0x17648f87cf11d1)) (q (w 0x17e01e8199024d 0x247440e8a2100b9 0x19e0d08b5a80c7 0x2cca043c1dd04c5) (w 0x2f1a044c0ed15e6 0x9c5e6408b804e 0x49e0138c8e820f 0x2082097c0270efd))) (q (q (w 0x9c6424137804e 0x236013808c82c3 0x1e820ccc0270f39 0x9c3c141ab804e) (w 0x9f601387bc846b 0x120213fc0270ee5 0x9c2d54281804e 0xa360138aa48517)) (q (w 0x1ff2147c0271a35 0x9c51d429b804e 0xae6013840c8553 0x3b5a161c0270bed) (w 0x9c10e42c5804e 0xb1e0138f1a843b 0x3c22167c027145d 0x9c25742d5804e))))) (q (q (q (q (w 0xb8e0138f6c85bb 0x782174c027139d 0x1de40974027804e 0x3e40c88c9c83c3) (w 0xd8435680ae8627 0x2be04b8217150a 0x264a191c64b1ab5 0x181c38c43298c9a)) (q (w 0xefc14c432b8612 0x198446d873a8533 0x2bfc2fc81a4865f 0x6962778649087a) (w 0x50c198c9b3140a 0xec42e043358ab2 0x1d0c4be89ab0616 0x258c1d68af7042a))) (q (q (w 0x28436286df0d5e 0x6440cb89291c1a 0x5c12e859d01ea 0x2ae210ac13b0342) (w 0x202c43c433b953e 0x320464b86bf086e 0x215c39c8a47132a 0x1a7434886170e32)) (q (w 0x1a0c16986c50dbe 0x6842048c590142 0x303c6ba830d0c16 0x13bc09d871f0266) (w 0x85409681950bea 0x312a19fca050cc2 0x146c3628075096e 0x1d5420486df031a)))) (q (q (q (w 0x28dc30c861b0d3a 0xc9c3ef87dd0f1a 0x28449480e50756 0x25f40a181a101b2) (w 0x12c08b814a80eb 0x10cc39c84690a8e 0x1af4640863b132a 0x1a7430d86df0812)) (q (w 0x1e2452387b5146e 0xc9c3eb87df0fba 0x3d449480e50756 0x25f410380750b3a) (w 0x8540ca812d067e 0x283c09d84ef0bea 0x198446d89b3140a 0x15340a189fd066a))) (q (q (w 0x1d62ac85610abe 0x52e07c81911c19 0x8562118d891676 0x50c4d98a050cf2) (w 0x1d603a871b0ab2 0xcd6278819111ed 0x1d62af807513f9 0x8ae0d081970455)) (q (w 0x97c6f8433f8276 0x4ec2fc822a869b 0x2e745ad834c86b3 0xcfc4ed434d8e42) (w 0xcbc39d87db0cae 0x7341a6897c86b7 0x6840cb80a106b6 0x30b403ac075065e)))))) (q (q (q (q (q (w 0x1e042948356865f 0xc7c3a987d7148a 0xbe410383ab164e 0x1dea1a6c5f5048e) (w 0x15644fa41df83be 0xb3c2ff80bc86b7 0x6841e940bd8502 0xecc1afc3f506bb)) (q (w 0xdae1d58cc486d3 0xdc635686b300f1 0xdde39881010ed1 0xa12120c67f0481) (w 0x224c11e88171ae6 0x155421a81bf0376 0xb9617280a08377 0x30ec36f86b700f1))) (q (q (w 0x1b2c55d810302aa 0x1e21bec1970142 0x296203cc6b70d5e 0x2ec48f43a18e86) (w 0x54a1d7ce570756 0x22541e0878f00c6 0x1842b0805b07ea 0xebc02688ff0702)) (q (w 0xd24133872313fa 0x2bf41e282f90636 0xebe0ff8bc880c7 0x190443d85fb0d7d) (w 0xbcc22582350c7e 0x9cc5b5873b05ae 0x1f7450f878b1116 0x18c4ac81ff075e)))) (q (q (q (w 0x1c8c4688afd033e 0x291c52282470cc2 0x150c08089fc80c7 0x1984391873b0a9a) (w 0xbcc0454273808a 0x37e45fd820105e2 0xee6123805b03a6 0xb444fe80ad06f9)) (q (w 0x7c44ac83bd0d6a 0x13447f81d30772 0x26d413988950f9a 0x25cc08b89d10cc2) (w 0x27f2031c9d100c6 0xc0435e89a1001a 0x1c8c031835714e6 0x291c52282470cc2))) (q (q (w 0x18e02688fe801b 0x22244e8872300c2 0x1df4031400d801a 0x39c44fe42738e76) (w 0x1af44ac86db00f2 0x291c56e8c811a6e 0x183433088891116 0x344fc85f504ce)) (q (w 0x36330872304e6 0x2f2203cca2313f9 0x6840504273841a 0x291c53943bb832e) (w 0x48439d8889148a 0x6841be43cd8ab2 0xf5c037437d93fa 0x7240da802916b6))))) (q (q (q (q (w 0xcaa014c221077a 0x1be30c8b2f0be6 0xb920e4c0fd0dbd 0x153411d41a98352) (w 0xb2c05681a88477 0x56412941a985a2 0x94e1e28a2314d2 0x1502172c1a11445)) (q (w 0xf54526432b8202 0x7b403143d18762 0x27f44c581bf1112 0x7ec34582b880c7) (w 0x1a9c4d08a490c2e 0x1da43b5874d0d7a 0x14cc2e284e709d2 0x219c56e88191656))) (q (q (w 0x38e46ae886510d6 0xf6c08b8df1047a 0x27f4399836d1632 0x155421a80630612) (w 0x1c8c1be895911a2 0x11144fc86590bea 0x68455d8b9e80c7 0x27d44fe83090202)) (q (w 0x87215cc36d00c6 0x29dc142421d8146 0x152c08b8357047a 0xc043a1878109be) (w 0x2d6439881011342 0x1a9c70581f113fa 0x1142fa837d12b2 0x27d4006893d06f2)))) (q (q (q (w 0x29142b0844500c6 0x2b7444a878f1112 0x1c8c4fc8c5f1116 0xf5e47f82b91316) (w 0x35fc7b181810a95 0xf1410e43d9867a 0x27f418083771446 0x26d41ec83b11342)) (q (w 0x3449e8379008a 0x2914222806313ea 0x1c0437e86fb1112 0x1a9c705820f03e2) (w 0x317c4458add07ae 0xae44c588ff0e46 0x1341be895913f2 0x18e33f85b6801b))) (q (q (w 0x86210ec67f1649 0x2b7431e8b2f03e2 0x1c8c444888b148e 0x16da10cc6590bea) (w 0x1cc411d81a102da 0x1cec2a6855913ea 0x87434e86bd0432 0x196439186e30dc2)) (q (w 0x19fc02688ff13f2 0x27f400689d1127a 0x3600689d10276 0x27e41be8f4512b1) (w 0x2aec040400d801a 0x5b608080818342 0x342ac89f513fa 0x5ca006c04d11fe))))))) (q (q (q (q (q (q (w 0x40421f423b8762 0x56451185488573 0xd8425386e10d76 0x8f42f9848e87af) (w 0x1f3456e82751a6e 0x2254445820300b6 0x1cec49e89d1087e 0x192c32b86430bf2)) (q (w 0x27d42ac872506c2 0xf5e1eb86c087b3 0x4043b581a100f1 0x27e44ac83d707b2) (w 0x341be836111fe 0x14da006c9fd009a 0x40c1914079907a 0x1b6c1758bf886fb))) (q (q (w 0xec46e943d98c56 0xdc436f43eb86da 0x1b2c55d810302aa 0x340d081970142) (w 0x5b44fa400d93fa 0x18a425186d886e3 0xff61ad88fe87db 0x197c0df84351ad1)) (q (w 0x9401183268803 0x10362d3850c804b 0x2b6c6ed810b17a5 0x42e1df83790532) (w 0x24a214cc0e70819 0x242414c840d81b2 0x276a14cca31009a 0x317c32c841186b2)))) (q (q (q (w 0x1344848b9d0e76 0x1b8214cc2991116 0x86435e84138276 0x86434e82408433) (w 0xa6420789db0cfe 0x276c1ac86591666 0x242414c840f173a 0x12c0a94219809a)) (q (w 0x42c49480e71e82 0x13448483790e3a 0x1a7401b42998f62 0x227433d8def07b2) (w 0x2d644d582991462 0x24a4073822906f2 0x2424507871d0216 0x24242af8219009a))) (q (q (w 0x13bc5024037809a 0x8662a685590a3a 0x2b6c6ed8a1b1085 0x304214cc71f1536) (w 0x19fc6028197049e 0xa6419b804d1366 0x3fc088884306f2 0x1d742048d76882f)) (q (w 0x222c56e889d0c2e 0x1a9c32c85f50e76 0x1cc02486888843 0x3d042f6824f17e6) (w 0xde438f8def0cf6 0x484687424f833a 0x108439d8a05112a 0x1c7c1278a0f0cb2))))) (q (q (q (q (w 0x1d0c1de89630732 0xcdc06a83b11356 0x105c1bc8299065a 0x2e744ca804d1212) (w 0x3fc0888843033a 0x53a127c03713fa 0x2b740dd8121089e 0x222c4ed8a050f1e)) (q (w 0x1cec0608171112a 0x6ee35386590bea 0x6ec507867b1551 0x1c7c0ce824f0a2a) (w 0xcdc06a83bd12c6 0x44442183790532 0x134484841701fe 0xdc4fe8b9d132a))) (q (q (w 0x4ec0c88062833b 0x24242a689b30432 0x35c16186168377 0x283c0a6866501c6) (w 0x4841ab823d1bde 0x5c40608a0513b6 0x16a4290851d0812 0x22743ae859d0b46)) (q (w 0x222c522878f15ba 0x24a44728889112a 0x1d0c18083990216 0x1c7c0ce81bb17ee) (w 0xde414c83b11356 0x134484803713fa 0xd0a085cb9d132a 0x283c114842b1b96)))) (q (q (q (w 0x147406089db18be 0x1c7c02689090a42 0x8a45f9421997ee 0x30409d85b6849f) (w 0x93c507866513b6 0x86407c81911c1a 0x2e74085873b0cae 0x6740dd818506f2)) (q (w 0x13401b89fd0e3e 0x37bc33d83d88217 0x1a9c50781858452 0x258c38f810b0d3a) (w 0x27f41bc8299077a 0xcdc6054037806e 0x1c7c14c81970376 0x24242af89b313fa))) (q (q (w 0x42e01b836f009a 0x28144668df313f9 0xce438487390d76 0x302c1b18def066e) (w 0x1241fa809b04aa 0x1b8434e868d0256 0x19fc042813b0482 0xc241b7804d1212)) (q (w 0x1c740c24085806e 0x4ae34e86a7141e 0x564156869317c5 0xa140f780730126) (w 0x210c55082510e0e 0x13401a811101fe 0x1c7c01b830906de 0x10d46b58e0a806b)))))) (q (q (q (q (q (w 0x1b8c36f86430d7a 0x148442e806e830b 0x2334706842f0d22 0x19940ae81851eb2) (w 0xcdc50784f31bd2 0x7c411482271bb6 0x27f438f8299006a 0x242429287251be6)) (q (w 0x276c01b836f009a 0x4ac3a1810b010a 0x2e7a01ac9ab12c6 0x68439c8b5b1856) (w 0xdbc0148035140a 0x24a467480370612 0x32c6ed882e8053 0x1bec3808b07035a))) (q (q (w 0x32644b8825503b2 0xec414c804d16c2 0xdbc18483cf1352 0x3146ed4035806e) (w 0x1c145ac8cb9160e 0xa41d880350dfa 0x2e4a014c03706de 0xa601b8029077e)) (q (w 0x303c29080c1085d 0x1c7c003801101fe 0xd63578f5c800f 0x169c2af87e11665) (w 0xde07283ab039a 0x3232037c1cd17b5 0x360470640858412 0x2d1c0c78175053a)))) (q (q (q (w 0xd2062c3b318da 0x124c1ca884300fe 0xecc4e580c50912 0x2c0c0bb80a0806b) (w 0x8fc3ba407f8632 0x350c77883530232 0x22c4008b1a818b 0x32e090811d025e)) (q (w 0x95c23589fb087d 0x65c09d80a10c9e 0x42e31181a10456 0x2e3c4d580351251) (w 0x76a095c39f0756 0xfd20bac37304b2 0x6161b9817780ce 0xecc4878c191219))) (q (q (w 0x14c20c7c3990762 0x14c20cec6f70696 0x1b62091c4e90246 0xe7c47741bb8276) (w 0x76e279840483b3 0x5c427787310655 0x826047825883df 0xd842fc843f091d)) (q (w 0x1a9c6f94219943a 0x1a3462c42278aa6 0x90437084671eb2 0xf0a115c67f0276) (w 0x2a72127c3f501b2 0x69c1b2425182e2 0x1c5c38484f309de 0x96624f875c84af))))) (q (q (q (q (w 0x258a115c0c10455 0x44441542858fb2 0x91c03742999536 0x13cc0ef838e855b) (w 0x77e28e8ad90a36 0x3a92195c04d11d9 0x4ec060827b011e 0x3d406081de865b)) (q (w 0xce610f8d2083bf 0x26621a5c13b002d 0x9470a436f87c6 0x343443f82fd05fe) (w 0xb7c1264025863e 0x18ec31f87c7049b 0x93431f42ff8eea 0x5c46ba424d8c76))) (q (q (w 0x1d2c0818768863f 0xeea1cac73307b6 0x1ccc37e83d99b9a 0x105e3a48da8880b) (w 0x294c4768d3312a5 0x146406a80e10182 0x12b44af81cd0a42 0x1d343af894d0d66)) (q (w 0x3e407e80810e1e 0x105c44c83d90843 0x1ccc4ac8395080a 0xdcc1f083ba872b) (w 0xe544b143d98e66 0xf8669283ba872b 0x25241b6830912c6 0x336c4b14405872a)))) (q (q (q (w 0x222c2ce8e00885b 0x1a7439d8c0f0e86 0x1c8c3308257129a 0xbac12f83eb0dbe) (w 0xeec060813b04b6 0xe544a4871f06da 0x24ac0a184b312b2 0x77414c4257880a)) (q (w 0x1c7c1b681b3198e 0x10be4ac83951292 0xcac217839904ad 0x10c612f83ba84af) (w 0x1e2c448873b0e46 0x134476805b04ea 0x254c335823d03e2 0x95e202892b04ae))) (q (q (w 0x3fc415825b0775 0x95c202c0770222 0xe544a489590e3e 0x256438f840484af) (w 0x34e2202c3951292 0x10f627787390ffe 0x10f44ad85590655 0x153420281dd066e)) (q (w 0x1c7c1b6842f04ae 0x12cc4ac83951292 0x7761ca8949085a 0x3ca212bc30907c1) (w 0x258c12b892b0cc2 0xc6c509872301ce 0x10c41b1433783ba 0xc2408b83370c0e)))))))) (q (q (q (q (q (q (q (w 0xcdc58c8962866f 0xa16142832b0612 0x258c3998e470775 0xa162598285049e) (w 0x77419bc55f0655 0x3302142c285072b 0x4ec42843e18cd6 0x199c330895312be)) (q (w 0xe540ee8b330fb6 0xdd447683731256 0xa141b68949039a 0xed42d3890c880b) (w 0x1f845458ccd129a 0x23b40768395112a 0xa141b6894906ea 0x258c202839903ba))) (q (q (w 0x25346f08ccc872b 0x25241ba88ed02e6 0xe540ee828506da 0x101444a8a8b0e66) (w 0x169465b417392c6 0xa160b6896283bb 0x24321cac00f1191 0x198454844058fce)) (q (w 0x198454a842d8e4e 0x2cc36d442f8e4e 0x2532059c1cb037a 0xd8420941bd8176) (w 0x195c335866112a6 0x23b42e28d5e8397 0x13841dd804d1576 0x252c393816d12b6)))) (q (q (q (w 0x243221ec96302e6 0x253451183a5038a 0x11061cc83d1149a 0x111e4868cf31795) (w 0x258c22380e70655 0xd9a223c379087a 0x253c45a83010606 0x24321b3c1731296)) (q (w 0x113e2d3844b81b2 0x152c228c10112c5 0x9d40f883450e16 0x354073814519e6) (w 0x19840b9894b048e 0x1a146d14453822e 0x1eac691827d0732 0x114c476812906f6))) (q (q (w 0x18fc1ab895b0866 0x137c37b84e1085e 0x22d467c8507020e 0x91c21e80d5129e) (w 0x1f344448a47148a 0x1cec4458a31112a 0x1c9c223892b0cc2 0x1c7422781731296)) (q (w 0x17ec2fe86aa88af 0xc043a187810eba 0x22d41cc83b1129a 0x5cc4a58727129e) (w 0x18bc228845e88b7 0xd1438a870b0e2e 0x5144ad827503e2 0x91c06a81170242))))) (q (q (q (q (w 0x1c7433081731296 0x253405d8962828b 0x24340a283570602 0x348c1bd88ed01ce) (w 0x115c204850108b6 0x2914123843d01aa 0x227444a87cd1112 0x24ac330873b1116)) (q (w 0x5cc4a58727088e 0x362a22bc95f089e 0x1dc443987c50426 0x1bd41818d43085e) (w 0x1f3418d894f116a 0x24ac330873b112a 0x5cc4a58727088e 0x23b222dc45708ee))) (q (q (w 0x354691814506f6 0x1d743a1894c828b 0x51422ec3990762 0x1620a2c4090942) (w 0x20340d584370996 0x10cc22981290f5a 0x10bc31f895b05c2 0x141c26f86f309c2)) (q (w 0x29a41ab819f028a 0x10f445a845708b6 0x22245238a45048e 0x227451888950f9a) (w 0x1cec44988171116 0x1c9c223892b0cc2 0x1c7422781731296 0xc14736405992be)))) (q (q (q (w 0x6c0108274828b 0x1d3446183448037 0x1d744a6839907aa 0x252c17b86f10602) (w 0x1d0c1e5430582e6 0xd5c3c0819f05c2 0x18544b1830514d2 0x222c44e80d50a02)) (q (w 0x320435e85f5089e 0x1de43fd81f1148e 0x6c45a805903ee 0x5144a788950f9a) (w 0x198439d8889148a 0x10f4223892b048e 0xc160b9894b0e4e 0x1e02227cef705b9))) (q (q (w 0x1f4c13e8d430e82 0x1ae416c869f05ea 0x10541828b6d165e 0x17d4640844f0a02) (w 0x2b740a2801b00b2 0x291452387cd1462 0x1cec44488951116 0x253c45a82470cc2)) (q (w 0x111c495843d0e4e 0xf5a02cc1731296 0x3adc4b183058bf2 0xb1a229c60f00b2) (w 0x70c47680eb01b6 0x141c2d285a7121a 0x22d461a845319f2 0x222c56e8a31087a)))))) (q (q (q (q (q (w 0x111c49586670e76 0x3ae0b9894b0e4e 0xb1e37984e5089d 0x243406d87e711d9) (w 0x141c2d285a705ba 0x28c44a788b5058e 0x199c39d888b15ba 0x252c39384471256)) (q (w 0x3ac01081f102e6 0x101447642c7887a 0x4da06dc0db01be 0x1d7206fc73f0e82) (w 0x39c06f878106ce 0x117419e837b11da 0x184430a80db0ef2 0xb1c2828501082a))) (q (q (w 0x3ac0f8802103ee 0x1cec444888b113a 0x1c9c4a788b50cce 0x24ac18d843d01aa) (w 0x36e0b9894b088e 0x2ba06fc09703d1 0x3ae0b98963001e 0x106c22280df0672)) (q (w 0x253c45a8a27100e 0x257c38e8059088e 0x10f4011840901b6 0x257c38e839483d3) (w 0x256c0e5897a858f 0x28d4222838b11da 0x253c45a845d01d6 0xc0c0ea871d00b2)))) (q (q (q (w 0x1c9c06d895f0672 0x252c223892b12c6 0x72c39d40eb82e6 0x3ac450888d0397) (w 0x1c9c163869d12c6 0x141420480db00b2 0x252c223892b087a 0x4942e340eb82e6)) (q (w 0x4963938c090446 0x49441c88890395 0x254c4b1838b12b6 0x204423a840b0872) (w 0x1de451381e91092 0x8c393894f116a 0x10f406f80eb043e 0x36c4af871d0812))) (q (q (w 0x252c223892b00b2 0x37c19c80b702e6 0x36c4af871d00b2 0x26405740b78812) (w 0x1640b98447001e 0x258c06d895f0672 0x115421986cc815f 0x1f6c02d8893102e)) (q (w 0x37c21389530cd6 0x252c223892b0e4e 0x258c02c80b702e6 0x20ac691837b11da) (w 0x3541a2830d061e 0x36c4af871d087a 0x354413040b7815e 0xd0c2dc8711061a))))) (q (q (q (q (w 0x284c07388ed06f6 0x2bc4b1864b016e 0x16406d895f0e3a 0x3540b9831b088e) (w 0x70c4764059887a 0x10f4078890d01da 0x1a6a02cc0591292 0x37840de40af8d3a)) (q (w 0x1d2c2108898816f 0x36e0b585490dfa 0x23b206fc73104a1 0x5c4070895b03da) (w 0x256a070c1731296 0xae41c940eb83da 0x4961b086430ed6 0xc6c1d580b71219))) (q (q (w 0x6f62ad8058816f 0xd8412e8e711131 0x70e39881011a0a 0x3e40e5c1911131) (w 0x2a2402281c283d3 0x153422281010e62 0x6f44ac855512b6 0x114400b41c392c6)) (q (w 0x1a62e280688447 0x21e205bc0b712c5 0x1c0c6ac42518502 0x2efc1e2876884c3) (w 0x24aa140c1731296 0x22243ed8061109a 0xbdc0f38281148a 0x70c393860516fe)))) (q (q (q (w 0x5cc4a5804d11da 0x222403041e78e36 0xc041408097148a 0x5e4067894d16fe) (w 0x10fc39381e71056 0x13c4081859b088a 0x2b540b8895b0e96 0x252c02688ed0e36)) (q (w 0x1c9c03040cf82e6 0x22220f3c1731296 0x33c32581e701c2 0x1c6c02688ed15aa) (w 0x1440f040cf8856 0x14cc0a780a909d2 0x289441c878f102e 0x79c44488951126))) (q (q (w 0x10d441f82490496 0x1cc432f895b0242 0x1c9c4a788b50c96 0x182054c1731296) (w 0x171409084351d36 0x20ac6bf8dbd12b6 0x1c9c04b8605008a 0x13447681c3088a)) (q (w 0x38627881731296 0x256c0908de11505 0x44c0b7813d1e5e 0x20ac4a6830d1292) (w 0x38438c80c9122e 0x33c06a85150152 0x13447681c30e96 0x102438d81731296))))))) (q (q (q (q (q (q (w 0x2a64b184f10856 0x6544b58a931375 0x10a2064c4f102e2 0x7b444440a98152) (w 0x10fc3668061019f 0x1114393831f12b6 0x5cc4a5804d11da 0x2a64b180a90e36)) (q (w 0x542070cf131299 0x54a089c8950f1e 0x7e20c8023003e 0x1472011c0c10669) (w 0x5aa09ec4ef02e2 0x5a075c37701d6 0x404121825d0396 0x72e2b3813b02df))) (q (q (w 0x1964332833f12a5 0x30405341e18cae 0x197c04789530846 0x39419540a78cae) (w 0x2a2c51980d9121a 0x197c393873b112a 0x5cc4a589530386 0x190c622892a83cf)) (q (w 0x56442886e112be 0x5cc4a580db1446 0x79c1b089530386 0x23c01c40db92c6) (w 0x4ec44c8ea50d66 0x8c33c8b3b0396 0xe638d84230182 0x79e393834d1889)))) (q (q (q (w 0x23c0f3822b1255 0xe44af81731296 0x24344b181cb12b6 0xe418280db01b2) (w 0x28ca01cc96301b6 0x102406a86171472 0x36e38488a30a3a 0x252c1e283d501c1)) (q (w 0x351c09340e182e6 0xd5c35c80ca824f 0x1dd46a182e103ee 0x7ac21b8809018a) (w 0x1c9c1238c81192e 0x5bc4b140c58cce 0xd5a0b7c0c10276 0x291441c81cb833a))) (q (q (w 0x91c44481e78e8e 0x16bc0f0892b0e76 0x156409d8727043a 0x258c0b9894b0242) (w 0x4ec00b83bb0b8a 0x8ae196895f12b6 0x91c24185c50395 0x3840b5876b0397)) (q (w 0x1d243618a451072 0x24ac39d89631112 0x64403181e11132 0x4844af822b01f2) (w 0x5bc4ad832d0ab2 0x25240b9894b0e4e 0xcac09d80c10072 0x226461c89628073))))) (q (q (q (q (w 0x3422031c0f90322 0x18c05483bb0d5a 0x24aa031c03912a6 0x484092815100b6) (w 0x258c4ad8a2303da 0x70c0d081330446 0x317c44a878f1112 0x23b4393895f12a6)) (q (w 0x18c0b9894b009a 0x1c3410c40638072 0x8f44b1864b02d6 0xf140ce843506ae) (w 0x291441c8a170a6a 0x70c0b9894b0e4e 0x257a070c95b0b8a 0x252c39380a918be))) (q (q (w 0x1b344af40a982e6 0x1c9c0df8c5f12c6 0x22240b7c1731296 0x14ec4ad812101c2) (w 0x23b44a9806302e2 0x5cc4a58039009a 0x18c040896280c7 0x5ac067816e80c7)) (q (w 0x1d24511895b087e 0x254c0b9894b0486 0xe402688ed12c6 0x3aa070c06302b2) (w 0x258c4448a230e96 0x226402688ed0152 0x3f40ac80e103d2 0x254c0b9894b00c6)))) (q (q (q (w 0xcdc02c40398072 0xe601c895900b3 0x2522031c2e506ed 0x2a601c871f0756) (w 0x38601c83a50895 0x20e42a481cb1255 0xf5422082b5148a 0x48439d89631112)) (q (w 0xc2c4c488ed0ab2 0x3d448683ab1292 0x5cc4a5872703d2 0xa144ad80390732) (w 0x3844a6805912b2 0x5be05b803881d7 0xc2c4c4822b11d9 0xe41cc816f1292))) (q (q (w 0x304070894d050a 0x386075805912b2 0x29c13d80b71291 0xe407081e112be) (w 0x16602c8959050a 0x99c1bc8edd17bd 0x7c40b083e0814f 0x354071834502a2)) (q (w 0x25aa05bc05b0732 0x256c277817108a2 0x2dc0a781170242 0x22543e6878f00b6) (w 0x262447687270fb6 0x25241d2894d0616 0x254c0e180a90756 0x252c01c839900b2)))))) (q (q (q (q (q (w 0x2d4a05bc94f02e6 0x3acc0ca86490e9e 0x5c44b581d30a3e 0xd144ad81f109de) (w 0x38ec06a81170242 0x1e3c3e680b719a6 0x252c39387db112a 0x1644a981c302e6)) (q (w 0xc2c4c488ed0152 0x25241cc83a5129a 0x29a05bc0390756 0x24ac1bc8adb0532) (w 0xe641d58949016e 0xe648680a90072 0x254c01c81bd12b1 0x71a01cc0d900b2))) (q (q (w 0x1d141e483850336 0x16617d847f052e 0x1b8a053cc651259 0x2632054c13b0cf2) (w 0x3b4205bc7330e62 0x5c454440e185c2 0x1e3c02b815081c7 0x342c6d040eb912a)) (q (w 0x4ec2fc8108829f 0x5860d08c7c8213 0x1d9a0b7c3b30071 0xe20b9c74d07aa) (w 0x3e45bb419b868e 0x18c3a4874b10d2 0x25cc2ac897512fa 0x18e2b0896d0abe)))) (q (q (q (w 0x5820cec2250071 0x100a0b0c74b0206 0x6f600a800b0026 0x195c50e866b13b5) (w 0x70e1238097047a 0x70c1238657067d 0x287438680788387 0x3a2432b8247047a)) (q (w 0x199c0e18a0f0386 0x70e33d8ebe80f3 0x14820e3c723176d 0x24fa063c0d1018e) (w 0x28044ba898d188a 0x72e35a803881a3 0xe20f0c71f1389 0x40419141e9845e))) (q (q (w 0x89635983ec8447 0x57c047422b801e 0xb94526422f88e2 0xa0636583ba84f7) (w 0x379420481911145 0x1b7c34e86b70c2e 0x26bc09d8c3b0502 0x2cfa140c54d0e62)) (q (w 0x185c6f284090322 0xa1634e86b70d5e 0x373455d81550ebd 0xa0414282978776) (w 0x301a140c54d0e3e 0x242414088ff02da 0x219456e8ea70072 0x19842fa8c81085e))))) (q (q (q (q (w 0x26bc19688fe8503 0x5b44844285980e 0xa161408905050a 0x1d741d68a610071) (w 0x1ea420d80f30942 0x5145138771100e 0x142428380d50036 0x241418d88a911ea)) (q (w 0x222452286f30dda 0x227451888950f9a 0x1114393873b1116 0xa6606c88e881e7) (w 0xa32079c0f30b4e 0x9dc10982d705e6 0x2e455e844916d6 0x1eac3e281290002))) (q (q (w 0x167c2d2827d04fe 0xd5c0cf88950f9a 0x22245228a69048e 0x10d439386610e76) (w 0x6c0a28d528003 0x91c21a80010a12 0x22543e68889148a 0x198439d888b1462)) (q (w 0x1a745ff40018e4e 0x169c283875d0812 0x3cc1cc83bf11d2 0x22a447a800111f2) (w 0x17cc482871d0636 0x17ec2fe86f30dda 0x91c445889d1462 0x1c9c330873b0dea)))) (q (q (q (w 0x3ce33c8f168003 0x7bc48441298182 0x4a447c84351202 0x1904219800111fe) (w 0x1cec2178889148e 0x1c9c1408905050a 0x6123866104ce 0x23cc01c806b11d1)) (q (w 0xe040ec83a90756 0x1ae477834904ce 0x4a60b6852b1201 0xb0406f8ded11f1) (w 0x2d940f281f111fe 0x17cc37984330252 0xd5c2168641022e 0x19843938a45148e))) (q (q (w 0x1ac47782f9048e 0x4a648482990002 0x1ad40478095135d 0x247401c854d02da) (w 0x222451988710e76 0x1c9c48481290fae 0x23bc17c866104ce 0x25614c800100d6)) (q (w 0x254482806b00c9 0x29a2000c00111de 0x269a035ca450c26 0x329c03a881d0176) (w 0x1d5c03588571112 0xbe41cc839f0756 0x15640b68a0080d7 0x37c06840958e76))))))))) (q (q (q (q (q (q (q (q (w 0x48421989f9028e 0x19047778a33022e 0x29145238a8b06ae 0x283c04a8889112a) (w 0x198413387270692 0x19417c831b048e 0xd2418d838100d6 0x34a2032c00104ce)) (q (w 0x131200ecdf9003a 0x28041bb87310202 0xf1408b81210866 0x291c72d83570c82) (w 0x283c04a8889148a 0x198439386f50bea 0x52413a406b848e 0x1dd41ab81f70177))) (q (q (w 0x10421b88091a86 0x13b2020c08503d6 0x1e8c40e818d0b46 0x22c3a180d9014a) (w 0x47453482d70796 0x7ac3ba87f9144e 0x29601e8727048e 0x65c2f5817902f9)) (q (w 0x3fc1ea874d008e 0x267c1a281d70222 0x7dc05282f70602 0x52413b827503e2) (w 0x3438f8559028e 0x91c04280750abe 0x3a9c01c83bd0cc2 0xa74136408595ba)))) (q (q (q (w 0xd5c18081d70776 0x1d41238727010a 0x2b747538039077a 0x2140b689b8810b) (w 0x1f344448075012a 0x219452387eb0f7e 0x10b42ac806310da 0x1984393806b085e)) (q (w 0x268c150826c810b 0x20741d2816d138e 0x2f5c088810f01fe 0x185c597840903e2) (w 0x1d401c8757001a 0x18c56e88891d4e 0x291c2a685590abe 0x17d4640842f10ca))) (q (q (w 0x2961cc80010cc2 0x256330809500e9 0x2224523806b0859 0x2140528727012a) (w 0x1f52032c00100ca 0x128412c406b811a 0x84c076831d083a 0x289c3b888070f8a)) (q (w 0x2ac5c584590036 0x74c1dc806b00b6 0x1f343c782470cc2 0x1ae16b811d007a) (w 0x1dd4027801b02a5 0x1e3c03584371012 0x91c3e6803d003a 0x19e4237401b8cc2))))) (q (q (q (q (w 0x1ae2a6877d0276 0x3cc4d780df1365 0x64051807100d6 0x20244088775046a) (w 0x6c2a68561086e 0x17f4219801d05ae 0xf408b811d0dda 0x20d421686411432)) (q (w 0x227440b81eb14e6 0x224c5228a470f9a 0x1c9c44488951116 0x183c123866104ce) (w 0x26ba00cc00100ca 0x6e2a681ef01e6 0x6e00d816d011d 0x1d4599873b06e2))) (q (q (w 0x198413387270032 0xf3200cc0650002 0x6412386610e4e 0x344b940018002) (w 0x7602680008033 0x19647481211241 0x1ae3b5810101b2 0x1c61fd83ff0c7d)) (q (w 0xe2031c06311dd 0xb8457440858592 0xa7401c408d85be 0x28e06781be812b) (w 0x296619802f1059 0xbc43bc8df5025d 0x2fec100848305e6 0x16c0e983b91bf2)))) (q (q (q (w 0x68c1e540ab848e 0xc0431f84371106 0xb843fc88090dea 0x22c1798026819f) (w 0xb840678357023a 0x91c0f582010eea 0x48421b408b83e6 0x22c72d83510c7e)) (q (w 0x8040f987751012 0x33a045c24703d6 0x32c24183571a86 0x9d435c82d9009e) (w 0x742af80ab0116 0x1f343c78a471072 0x222452281eb112a 0x1c9c12386611666))) (q (q (w 0x15602a8cd48117 0xe2055c3bd0071 0x88401c40cf8782 0x37e116803881a3) (w 0xe2079c21b0071 0x1abc01c411d8d6e 0x51615983c28253 0xe20a3c2d10071)) (q (w 0xacc15741498596 0x67e1668038831b 0xe20ecc2a10071 0xa7c01c41e5854a) (w 0x1f603e803883df 0xe20fbc4b50071 0x2c1401c42139586 0x8861db80388437)))))) (q (q (q (q (q (w 0x2d72116cc3b0071 0x361401c42598566 0x9f6151803884ef 0xe213fc9e30071) (w 0x6bc01c428191be 0xa163a88038835f 0xe214ccf570071 0xacc520429d9db2)) (q (w 0xa861598f58853f 0xe2151c76d0071 0x1ecc01c42a590fa 0xae62888038855f) (w 0xe20dac1b50071 0x36cc01c409d813a 0x6a60d480388583 0x8ea163c2b307ad))) (q (q (w 0xda401c423b8566 0xd601a80388593 0xe2127c2b3049d 0x12c428c40398386) (w 0x37c42141c3895a 0xabc1a0833d061e 0xace06f81da855f 0x37c07981db1d65)) (q (w 0x40c05a42cb8666 0x246450188e8816b 0xa141598344859b 0x44406f8db48567) (w 0xae615c88f681bf 0x3cca168c69d1991 0x19ec5f942d78e4e 0x4418a823685bb)))) (q (q (q (w 0xb7e072836a846f 0xc441c881ad06dd 0xc0e3318d6685c3 0x1b8a182c11d1961) (w 0x1a746f9430d82ba 0xc7611a82d48623 0x852195c2f91c5d 0x39420642158e36)) (q (w 0xb241b989468667 0x53c1d38995040e 0x53e5078a33064e 0x10242198283050d) (w 0x2cbc30b81c703e2 0x1a7405086bd05d6 0x19fc12087d10dc2 0x28dc445832f128e))) (q (q (w 0x1f5c3ee8a1f148e 0x65c06c8929029e 0x17d432c813b0a9a 0x156450281a5141e) (w 0x50c4d9855f13fa 0x19e410a42838666 0x26cc50289fd0506 0xa0e0a185590abe)) (q (w 0x383404786b30d8d 0x3a9401182151676 0x4ec38d86790846 0x19641ac42158182) (w 0x85450782878e76 0x11bc1048288865f 0x7c4103804b128e 0x33144ca832702a6))))) (q (q (q (q (w 0x1e3c5458a050506 0x73419788950666 0x283c060813b0506 0x2b740124209842a) (w 0x225444582071516 0x195c33f873b128e 0xcbe22281cd11ca 0x202421b8c310c75)) (q (w 0x940fe82110eea 0x291c5458add1dea 0x1cec44488951116 0x14940d286590bea) (w 0x854507832f0412 0x272447284450276 0x9627e8283039a 0x26ac49483b50309))) (q (q (w 0x28cc529814f132a 0x1034072814e83fb 0x183c62f88951516 0x53e01289db039a) (w 0x2e2c0308281128d 0x1f7c50f87b51116 0x2540a44209839a 0x26ac0f883bb02de)) (q (w 0x3941048a53064e 0x276c14180d91252 0x283c0e5871b004a 0xdcc79f4209829e) (w 0x2e2c0a989470096 0x224c03081748423 0x8440ff87b5128e 0x28cc193899503e2)))) (q (q (q (w 0x28120bac283039a 0x50c4ca80c9198a 0x19ec57083ba8193 0x84444b89468423) (w 0x52c70683330192 0xa0c0a186b30d5a 0x53c507802513b6 0x245c1cb40c98412)) (q (w 0x9643a7842902f2 0x1954464864d1692 0x222c1e98061012e 0x5d43718a1f02b2) (w 0x225c4a3867b0db6 0x944ed8283039a 0x8240a78a0f0e36 0x3cf2064c3330192))) (q (q (w 0x184085417981fa 0xccc1908a1f1116 0x26ac1cd82fb128e 0x53c50782090192) (w 0x960e6802513b6 0x276c064cb850215 0x27f46668a1f1116 0x2b2c206410b804a)) (q (w 0x42c120869d0e86 0x27f46668a2b1142 0x3b3c5ee410b804a 0x169c192863503e2) (w 0x12406c82eb1252 0x1b8434e86ad0822 0xa0c4ed813b0482 0x19ec01289fd01da))))))) (q (q (q (q (q (q (w 0x287c44580c88093 0x326024802513fa 0x5d44ca816f0309 0x26ac02480c91dde) (w 0x944fe80ed0216 0x32607681fc8093 0x32450f888b050d 0x1245078b0b13b6)) (q (w 0x944fe8283039a 0x7fc01a89aa8093 0x214c5b18ccd1252 0x1d444a888b1516) (w 0x27f40768049128e 0x960958283004a 0xb145978757030d 0x18fc64b824504d2))) (q (q (w 0x198433c8433141e 0x4ec084847108d2 0x1ba4379840902be 0x143450289db0096) (w 0x334c0a9814d0a12 0x39c2d38a79171a 0x1e3c4448a470abe 0x2b7451888950f7e)) (q (w 0xa44a380751116 0x27f4206802512fa 0x156419d8330806b 0x692024c1430a9a) (w 0x5c46f48445018a 0x29144e488e5140a 0x22543e68889148e 0x2ae415240c5941e)))) (q (q (q (w 0x303c28f814b0812 0x54402d89db0182 0x1246a380c50242 0xa6413f81f1141e) (w 0x1c7c0ed884301fe 0x22543c780d91252 0x251c03a888b15ba 0x27418580ab0052)) (q (w 0x126012897d006a 0x76407981a103ed 0x36401a809d0092 0x126012897d0156) (w 0x91c5078041192d 0xcc415c80418cc2 0x15342ac85611366 0x35413e814b024e))) (q (q (w 0x240ea828501e6 0xd438f89c90286 0x1e3c52380d91252 0x2de405588950f9a) (w 0x222452280491356 0x25f4014894700ea 0x10204ec727004a 0x15844d98331042a)) (q (w 0x29144e481430ab2 0x22543e68889148e 0x2ae42fc40418e4e 0x147c2db81f10812) (w 0xc3c07f81910582 0x37c0ed8843181e 0x31638f813b0182 0x52c3ca8129028d))))) (q (q (q (q (w 0x13bc09e82cb0a3e 0x4841578a0502e2 0x16c5c5815101aa 0x1c7c50780c513b6) (w 0x222c56e88950f1e 0x1d4020809d0156 0x25f40148947006a 0x4c44b5409d804a)) (q (w 0x45c0b884ef027a 0xd5c50280d50dbe 0x91c7078b8b0d7a 0x72c15189db0002) (w 0xc04020809d042a 0x50c39380491356 0x222452280350e3e 0x251c03a88950f1e))) (q (q (w 0x126012897d0052 0x44407f80f31085 0x1244ca81b304ee 0x25f401a871f0156) (w 0x35c5c54049804a 0x15646a3801f0586 0x1024402831f140a 0x1a84651861f026e)) (q (w 0x272447286670406 0x1dc4ca401f89fa 0x148450286270242 0x13c40a880d5027a) (w 0x26cc706805b1716 0x85435986ad13b6 0x16a42d1801f141e 0x50c34e875d0b3a)))) (q (q (q (w 0x24a41d680350e3e 0x227456e878f01b2 0x12403a88951116 0x944be8029128e) (w 0x1484312830c813b 0x3b1410f81db174a 0x4844ca836d00ee 0x31638f813d140a)) (q (w 0x9e418382f119ed 0x239417182cf00aa 0x9e2064c66b1392 0x59c0c482bb057a) (w 0x1d7434186a90192 0x35c062859d0296 0x2e2c6a3815101aa 0x8544ed89b300b6))) (q (q (w 0x24a41d680350286 0x1e3c44487ed01b2 0x222c44e87cd0f7e 0x251c0248075112a) (w 0x274012897d0052 0x168c00f40c98e86 0x1a9c3ae859d0b52 0x1c7c3a180c9141e)) (q (w 0x36449483ad006a 0x2b7444a878f0092 0x251c03a888b113a 0x326012897d0052) (w 0x2e2c0a880d50189 0x283c10a89db00b6 0x1d742ce85a9003e 0x36449483ad0e3e)))))) (q (q (q (q (q (w 0x222c44e8add0f1e 0x26ac1f589950082 0x1d402488950192 0x25f40148947006a) (w 0xb3a00fc09d004a 0x16c5c58bfb01ae 0x283c10a89db0cd6 0x1a9c35486a3018b)) (q (w 0x1f344e488e5003e 0xfac4ca80411a8e 0xd402480c91356 0x24a403a88950f1e) (w 0x25f4014894701b2 0x1d3c0f0401f804a 0x281400780971192 0x16c0a881210772))) (q (q (w 0x283c10a89db0cd6 0x7c2d1875d0d4e 0xeb438f89c9013a 0x1f343c780d91252) (w 0x104185888b113a 0x3244d583eb132a 0xd403a8049112a 0x944be8029128e)) (q (w 0x1a9c35480c4803f 0x351c3e689c911ca 0x26ac1f589950082 0x1e3c01a80490192) (w 0x3644948075112a 0x944be8029128e 0x27600f873f0e82 0xee4502809703c1)))) (q (q (q (w 0x19ac02d81510242 0x1e3c4e4821513b6 0x2654020830b0f9a 0x225406489ab07d6) (w 0x251c01a80750092 0x1cf4012897d0052 0x199c6514035803e 0x1bb404e8035141e)) (q (w 0x1d44458add003e 0x25f401489470092 0x35c0a6401f804a 0xeb45b840258236) (w 0x1f4a014c2030d4e 0x13c17a80cb1b22 0x9d435c8dab0076 0x91c393807105b2))) (q (q (w 0x1ccc1c040358cc2 0xf3c57e89108077 0x20744448a45078a 0xbec026805c8083) (w 0x2a2c18d84fd0362 0x78a024c81d112a 0x1d3464c83751166 0xb8409c8b4a809f)) (q (w 0x2d84399804f1332 0x134035404f8e9a 0x244400e82ad0d7a 0x22245228929009e) (w 0x242c020816f103a 0x532020c0491226 0x24442af80ed00ca 0x23a43a683d506ee))))) (q (q (q (q (w 0x1040028929030a 0x207444a878f02de 0x242a002c0491226 0x2d8c19581ff07b2) (w 0x225454588e900ba 0x24a402684fd103a 0x12448980050752 0x1e0427f875c800b)) (q (w 0x19642fa86a70c2e 0x227456e88890e46 0xdb412b40419116 0x13e08180ee8093) (w 0xeec14b8abb0d66 0x242c753892500bb 0x243c20b87330092 0x20744458add000a))) (q (q (w 0x1cc4121805c8093 0xbc0208921124a 0x244c1cc87430602 0x22c48583d104f6) (w 0x207444480491222 0x2454456804d11d2 0x2482017c005121e 0x1714080806b199e)) (q (w 0xeec4888abb0d96 0x20e417283f506da 0x284c048881d1112 0x24a4002890f005e) (w 0x7d417e8b64800b 0x1063258928805f 0x2d8c49d875b1785 0x227c598855f01da)))) (q (q (q (w 0x22545458267124a 0x12640e888b1462 0x157c5b187591c9d 0x28c437b8b6911d2) (w 0x207444a8a8b1116 0x1740448b3080bb 0x85c4944071839a 0x7fc03ac1cb000a)) (q (w 0x2d7a024c04900e2 0x225454581ff00ba 0x199c4928075103a 0x4740e440498092) (w 0x5ac2a4874b01de 0x84161405d86c2 0x27c30b80b90b4a 0x1a7467c850b1a5a))) (q (q (w 0x1b7c1aa855b081e 0x56439383011232 0xf6c511891111c6 0x222452288ad078a) (w 0x20744458add1462 0xd840b989130cce 0x129a010c0050c96 0x27c07789190bf2)) (q (w 0x80c353874b0dce 0x1740b585491a6e 0x199c49483610042 0x20744458add000a) (w 0x15243a580ee8043 0x1c9c47e405d82d6 0x1741e283db1222 0x8ec11e822b1226)))))))) (q (q (q (q (w 0x24a432585b906c2 0x25c40e8889148a 0x249400282a30e3a 0x86024890f0042) (w 0x129c370829100b9 0x242c321892906c2 0xc8a002c0050042 0x126c5a14021809e)) (q (w 0x369a024c57f0516 0x186430b820f03f6 0x1b340518b30809f 0x180c15f8919087e) (w 0x24843568005123e 0x24a420b89110486 0x1c6399829680bb 0x1acc07781030101))) (q (q (w 0x244202ec05d1252 0x23a449082110146 0x85c059891902da 0x174494867b0482) (w 0x13405482cc80eb 0x174494821702da 0x24a403880751216 0x97c10c405d80ba)) (q (w 0x1d7c34e811d1dbe 0x2b741dd8dcd0e1a 0x174492881d1116 0x3bc07e81010e66) (w 0x1c620b80810206 0xdcc1dd8e491a49 0x1c448540758e66 0x18b410c407180ea)))) (q (q (q (w 0x17cc020816b0446 0x22245228d371d4e 0x1c9c40e888b15ba 0x249433380711222) (w 0x4a4010404180ba 0xf141298a69023a 0x244440e8889148a 0xd5a010c04100e2)) (q (w 0x91c35e804d00d6 0xc04010816b003a 0x1c9c40e8889148a 0x9b2010c0711222) (w 0x1341dd8381012a 0x63c1f983f51d4e 0x2b7444a8a8b07aa 0x174492881d1116))) (q (q (w 0x10613380711222 0x1d7c02ec1810385 0x1d2407780fd0102 0x8437e870f0e96) (w 0x1448f80411226 0x4ec10e83ba800b 0x8474c81248043 0x248403285590a6a)) (w 0x23a404085c50202 0x20744448839009a 0x242c03889110e4e 0x1649482e5000a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,684607623412506665),(1,2251510887994791519974630409420804),(2,1277980),(3,68916889244808478203486355),(5,128657491853445),(6,14228562004),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,122060556402896),(12,14227767348),(13,77077470568577458670198873),(14,60480052191273),(15,2080793),(16,17114407081),(17,125908779966665),(18,10330573045875259678739),(19,27038940019215711862439869974381233780620670418950),(20,126034354072506565969387549),(23,3837319117087701278755),(24,103367511472574634396368969),(25,116561655931021),(26,3992255389855650952579727905573918734169702425),(27,468421094047719449),(28,1112518865701904428),(29,9408951968416738377880),(33,6368978705861652605433871272812570),(34,13423403111),(35,140200283381914),(36,31243254980791500466026962273795002182594097332252),(38,153),(39,484580037182980160625620989160150578380806),(41,886400735277397584968231051287),(42,89464347776934416151158801),(44,3501362647989698050778189707964489325845987332),(46,9003078583691790401741),(47,163424406938735201178414628868),(48,1693418337990156313),(49,98966247776308),(51,1564855),(52,1004359347591594057),(55,1396146124611698710),(57,900803498022609028),(59,1098978926540390548),(60,57728051781671),(62,86321394720812),(63,9224218816400736805008),(66,846770199441014828),(67,783718705347731559),(69,255041340201673087950111580166),(70,1396176911071617071),(71,14362927207),(74,102816082649132),(75,15369789542),(76,17114407014),(80,11678236816),(82,302088502635604168810348912665),(83,445709193012121359603147898925),(84,15839568073),(85,12685058092),(87,9224444022773874245741),(90,77078023997947660094349493),(91,140204309135414),(93,732891938611960216696983330839),(94,309054435489316318992996336413041296484672730868793348),(96,14564368585),(97,124824616366432827151122451),(99,9003002016999425663123),(103,12684861484),(104,99517145063468),(108,157),(109,2754474184166798205874678296034469684542103605),(112,108203214755541699262930991),(113,1108007568553976006),(117,13909241388478062837777),(122,14832803997),(123,14027432137),(124,14832804045),(126,1712333),(128,17114587351),(129,17114587355),(130,126034501587908512199188500),(131,31133492715769044853112836),(134,124824837894019089818902553),(137,1697905439708200968),(142,15906480172),(143,17114587295),(145,103367511432038939214929939),(147,46524764867941886511605572965406810132),(148,15906725932),(150,14967038111),(151,1783450743219552262),(152,14967087313),(153,1827037),(154,68626222966352060970809596250887249975),(155,1783483732595408962),(157,1712329),(158,1098999269787607188),(159,963857191877664914),(160,963870386419859607),(162,851282596235280429),(163,1062952877159448620),(164,1062952877562298412),(170,1827025),(171,7896062248093142466662),(172,1712273),(173,13422993545),(174,1777873),(175,14564384969),(176,17114775771),(178,124824727087445609443172371),(182,2089175),(183,12685107244),(184,14564384981),(185,140204243271867),(187,12617973943),(188,15571132621),(192,1827033),(198,1053944578863022125),(200,14832853205),(201,121506639339669),(202,14967070935),(203,159),(204,1765436344710070278),(205,1044961020786016300),(206,125905424130092),(207,1062942981554798636),(208,145),(211,117657945956498),(212,1062954528037699628),(213,1805968741356404742),(214,117658147291287),(215,125907236102188),(218,104465752727596),(219,130855844028613),(220,130857253314761),(221,130857723297993),(222,128657491853511),(223,206715098947657),(224,103366958029716727928602697),(225,9003078579843499704525),(227,1612349146651205702),(229,15906676780),(230,974901),(231,73753109117679898526916813),(232,391859900382593053),(233,89464311009554755215458329),(235,12482740282),(237,117112149655684),(238,12544276910866094989332),(239,40545774522394838635339024211039723668),(242,129205167022124),(243,68623788864249454010907906606830395414),(244,125906229436460),(245,11437512780695071825939),(246,124830999178606649434103833),(247,129204361715756),(265,815244452427792428),(269,1031425481080111148),(272,9002853380617388851244),(274,9003083092240293970125),(275,302087898172694364244205084697),(278,140203504828460),(279,70125372288516094969315431),(280,1044956074326229094),(282,1841997538375368710),(283,609123930094064863661878567015),(284,17114710175),(288,15839338665),(294,59488916131983744046680402108340305954),(295,855786196131282989),(296,1652879343401664578),(300,131403116462125),(302,122060287942861),(303,100617059360870),(304,990910679572963476),(305,783718705347706983),(306,819750800901554279),(310,1148521271623327914),(313,1387164214258737197),(326,262470491963644309505084358662),(327,14610105065593773359110),(330,604183656060523896177241456840),(333,2324550987356571828230),(334,125908041408556),(335,1026913085091373101),(336,130307430506541),(340,163424709428498568361369796612),(341,128107467563110),(342,11437445226701668032534),(345,604179122256532828507451064364),(346,9408897945562712072370),(355,1148545463629955117),(356,12550864940),(359,262470491963644302907209203716),(360,13135149190774270533667),(362,1837528577391214637),(363,31435318328784587556536345),(366,1099007517063979172),(367,3247018800380589088793),(370,2089151),(372,421969742433686649593598532539770254524420),(383,32702415020820246538978403044664498974983547043844),(385,886400735498758529248056123433),(386,8744810653109174239272),(392,586820454105787313365746688025),(393,1053963823135244342),(398,269898131830331637137984847878),(404,1058473471150522470),(405,100059115315228),(406,1031441976707850421),(415,15570903142),(421,122060556402889),(428,1646694),(429,963886874463207449),(430,1564859),(431,12617998520),(432,17114718310),(443,140204511518910),(446,140204511551590),(454,855787295844155546),(462,1387141124380196893),(464,3984911084076289925140),(467,11363649242107526488084),(471,1387138925357015081),(476,49183545469678380495379195807093956631),(477,174),(488,140200283381929),(496,10920801276951391404057),(501,12550856885),(507,89070240825411),(510,963886878691106900),(512,4353927053985891147849),(515,15237542083521692524599),(521,15973810377),(532,1053968221517553861),(536,12282290278),(541,9076870068534930620518),(543,14362935495),(545,9076870068534930358374),(582,8376927351593282970459234346778646),(583,9076870065234516426854),(586,100067035111527),(595,15973810381),(609,11363433064927097757716),(676,140203504681062),(709,1022641234502095135462077472788),(739,192420910940190),(747,119989614136321549866778630),(764,15638012006),(774,1049464070926041191),(794,32644391726868050754297876),(801,15637749862),(805,17114783846),(806,16040943718),(807,16040452198),(823,109962437927015),(863,201218077835310),(870,140203102093414),(875,10330573028283207852052),(949,140203706269886),(954,14499438098204019703812),(955,2150187987981889525463080228667396),(956,14647012050793696116740),(958,116561655046169),(960,15237560108916392214578),(965,3481897),(966,3514653),(967,3547417),(972,3219725),(975,15053020601789300105250),(983,4353854988144777306119),(986,3514649),(998,3547433),(1005,1693418336983523369),(1008,113944653095951862753304596),(1009,2393542227302386202213211216969736),(1014,3383611),(1035,3514697),(1041,89464347790447414392070149),(1042,1053962173263970376),(1052,3383639),(1055,31435871731112846156939289),(1065,15384980920973775839252),(1066,963859390498111574),(1068,14362787959),(1076,1053962173263806516),(1079,8449428540408032542774),(1080,11363464594523139973161),(1089,12617996332616766644249),(1094,3449209),(1095,604181237950562666751395528793),(1102,3416445),(1105,1112510068736827588),(1111,8707894651364685938852),(1122,1148521271623303322),(1123,1148521271623303338),(1147,8449599696438547857609),(1166,954846687443263509),(1186,31133086752279891898900521),(1205,8191327264458147430550),(1215,102266795630643),(1227,1031426580591124525),(1228,5071211524843159262822410688315495),(1239,117661167190105),(1243,900819991233503286),(1260,463926290647785517),(1270,73752850809212523366490214),(1295,3416373),(1296,3088693),(1299,15089733908562725355524),(1304,3416405),(1305,1387141674270367764),(1307,3481957),(1314,3383607),(1315,3383655),(1317,33249445000048514215288873),(1318,104466222588073),(1319,3088695),(1320,8707894628272794050705),(1321,169328750534676),(1329,169882466189400),(1332,11437445230550093021225),(1333,1148542163082330214),(1336,1049448671051579432),(1340,1531271707766267924),(1344,227807566732857313112256561172),(1349,3547445),(1363,122606016749714),(1365,11274616856),(1366,15302074468),(1370,940937192536467351874382037012),(1373,17114579119),(1376,1387138925356883988),(1378,187474652233816),(1386,9003002020299303198868),(1387,1387138925356883993),(1389,9002857885867424686243),(1390,3416421),(1391,905332389907341457),(1394,100617059377302),(1403,36876037982439517922369577),(1412,169328750534692),(1417,8412670144302153113621),(1420,1148519072331612310),(1427,32644797613770723155132457),(1431,1603340847884836900),(1433,1693418338057363481),(1437,1099007517265797316),(1438,1387141124380270633),(1446,3837337146331765121049),(1450,9003002020299101339717),(1451,73752924596188818204934349),(1456,1126003273486491802),(1458,3837319117087701352484),(1466,128655344099495),(1468,11437512782895236112425),(1474,206715098931273),(1475,9003002018649834406021),(1477,10330573038179483590676),(1478,10330559527380601479188),(1489,468424944620576788),(1490,66498890031626628634001540),(1501,15839395951),(1502,13208332683068834390054),(1503,11437373172956055093273),(1512,9261121310098747441318),(1516,1261089815185793032),(1527,84628054391824420939399176),(1537,604183958144391328747717304468),(1539,117657945448533),(1543,73752592536779443454517410),(1550,1026913077574344741),(1552,15301640216),(1558,2080792),(1559,73753035317191151377784965),(1560,15570960495),(1561,1531271707766267929),(1567,11437661434118532382758),(1580,1053962173867958469),(1585,35667296643782474791059492),(1586,3984960646214125461545),(1587,140203571937455),(1595,1112518865702125732),(1596,93696104843578564000661529),(1599,31435797948630255207292957),(1601,102762089264516543759458309),(1605,15237393441090730926099),(1608,25691703047370651400871958),(1611,13208332683067693391913),(1614,1053962173263822902),(1615,46527969874944918816594938571400577032),(1623,1099004218328064201),(1626,1860053724232704050),(1629,153937533673479),(1631,15237830327094399754299),(1638,11363577188362718978073),(1639,1540282755446382614),(1641,10330573020586223763473),(1645,140200014946470),(1646,11437512782895235981337),(1648,9003074083389556687011),(1649,89464347821974261319671843),(1650,540417582215828345356596821566431277760518),(1651,10330573038178409807889),(1654,1531274456747122755),(1655,99517815881782),(1662,1053962173935091798),(1669,1387141124380139545),(1671,1950107018840948756),(1679,60452969431751204641767452),(1687,1053967671761666148),(1693,1148553160681832623),(1699,10330573020586492239877),(1707,1031427680908943508),(1720,1022571721747150195846537592854),(1743,421996660355358394052522362193109764456468),(1744,102258474131485),(1751,3984965149813752881188),(1755,3837337146331765317661),(1756,3837319117087835594788),(1766,140204511772847),(1774,127557309145285),(1778,1053962173263577112),(1783,125906229469350),(1784,1107989974220185766),(1785,302090013829781198936836644889),(1787,8449581680390569533588),(1788,89464311009550906924777497),(1796,1112518865903722660),(1799,3800421132487614603289),(1800,73752334156244027620753555),(1809,119988322805682997972582406),(1813,3726656666494197669908),(1815,12214255644),(1816,2474721398129787400523740674072636),(1819,1058449279075893423),(1820,13208332681419566948390),(1821,10330573020586223779857),(1833,9002857887516893552788),(1841,963872580610531381),(1857,604185469449262325870014120137),(1860,125357748199465),(1864,54503702640835042062978554688285376516),(1874,8449581680390435315910),(1875,1603338098971090985),(1878,113945095817803035383988232),(1890,71335072925416768129892485),(1898,9224227824150620053674),(1908,14362771575),(1910,13135149190224514818089),(1914,1387141674135920659),(1916,125357748199527),(1941,32644834507274264206811172),(1952,1031425481885687944),(1960,35667149024785641564061718),(1968,11364032118995359801380),(1978,130307497607301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2446910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12020c01f1859 0x3d4002406581b2 0x1c6067800480d7 0x250a03ac37d0081) (w 0x24dc332866f0d9a 0x59c0b1831c8103 0xe141c3875d0526 0x2263a187f11142)) (q (w 0xeea040c43f0101 0x92461f409185d6 0x10204ec2cf0a96 0x28e49f809f82da) (w 0x7c05480811665 0x28c434e89431116 0x1c9453c8df3044e 0x157c07380a30a4a))) (q (q (w 0x1449887431556 0xe6405583bf0762 0x28e1df8004803f 0x2ce020843119b5) (w 0x1041dd81811575 0x8f463c8aaa8173 0x1d742ce89ed14d6 0xe6436689430d4e)) (q (w 0x2ac00f893d0e3e 0x291402080b90e86 0x10fc445889d1112 0xec449883010a4a) (w 0x2e40f68aaa8173 0x2e644484450082 0x45c21884350919 0xc2466d8b19047a)))) (q (q (q (w 0x20405c892f06da 0x111402085250aaa 0x2042aa873b1112 0x5b449f8725088a) (w 0x196416340818082 0x17d402740b98cae 0x1d742d48359004a 0x222c3c78add113a)) (q (w 0x1a9c392873b112a 0x2e4555804f8ab2 0x20449b832d1286 0x22c4020816d127e) (w 0x28c00f893d0732 0xec449887430156 0x1c540168c2e803f 0x40c020402d8e06))) (q (q (w 0x138431a8a808103 0x318a05cc0ed0aa6 0x162a062c6590e46 0x28845c240c981ce) (w 0x250a065c0f11466 0x29a067c6590cc2 0x25ca053c97900c6 0xd6a06fc0e701ca)) (q (w 0x63417740ef8abe 0x3ce0ab864f04be 0x23c2084c1ef0d35 0x42e4c5898d1866) (w 0x46e39983e91a75 0xeea092c1931bed 0xec4136812b854e 0x3fc08888548273))))) (q (q (q (q (w 0x79414f8aa68297 0x77c07c8cfd056a 0xd14601888f016a 0x9b409c814b1ca6) (w 0x11c1e883b10e3e 0x26bc1ea854d0616 0x5cc17383ba808f 0x4e604a83ba816b)) (q (w 0x280411c812511ed 0x2dc09c89d904b2 0x231c05a87090c96 0x23c2a440b5918a) (w 0x4c40158cfd08d2 0x10945c3851f01f2 0xc643b4816110aa 0x1c0c3858717062e))) (q (q (w 0xae3a683d506ee 0x1f7451b8b2f0131 0x2661d3820d0d4e 0x6e4d780210035) (w 0x5cc04c8a0106c2 0xddc4d7804700c6 0x280204cc74d07aa 0x192c05b89d90036)) (q (w 0xed400280e50132 0x3bc023806302de 0x15643a683d506ee 0x4ac05a40998286) (w 0x18c0158099118e 0xddc07789af008e 0x15340a183d50e9a 0x319c1dd402b8ab2)))) (q (q (q (w 0x3941d0869d0276 0x268c2ce80f5000a 0x3bc2ac802b1cc6 0x3732023c143135e) (w 0xeec01083f50076 0x1c3c3a48e828077 0x1534023803b0dfa 0x50c4d780ef0636)) (q (w 0x2bdc094403b85ca 0x4ec50083bb18ce 0x33f41d285490036 0x64407a80f9000a) (w 0xac4d187430b3a 0x3bc1728a4d127e 0x11e2ac8143135e 0x1afc2d185a904a1))) (q (q (w 0x8b41d2800115ee 0x845008005127e 0x263400d80d90276 0x3bc34185490236) (w 0x26bc1dd82d31372 0xac4d187430286 0x1c3c6e640018ab2 0x3bc38f88a30a32)) (q (w 0x316204cc54d0776 0x50c4d780ef0002 0x43c0bd40018132 0x13c456a859b000e) (w 0x107c000874b0206 0xeec04d80990846 0x50c4d7802b0a9a 0x24fa000c0ef0e3e)))))) (q (q (q (q (q (w 0x6c0108a0115ee 0xe6405585490e86 0x64407c804719fa 0x26bc07780010b3a) (w 0x156401589a30286 0x4ec116400185ca 0x3e401d8cfd028a 0x26bc077819101ea)) (q (w 0x403185590056 0x2bc06d40078286 0x276432c85f503de 0x1bec38488f71402) (w 0x1b3c2a4898d0e0e 0x6e3a4811b1a76 0x3640a2811d18cd 0x6c01d8cfd01ee))) (q (q (w 0xf7401589a3073e 0x403180070776 0x15640778143135e 0x40c1a540018a9a) (w 0x50c4d7854d0002 0x2d5a000c16d000e 0x4020400781f2 0x1e38d80068003)) (q (w 0x6e1098b750109 0x5da010c3b106bd 0x154c188402b86da 0x324413887e28077) (w 0x1e407681210aa6 0x984159404785f2 0x292a03cc71f0a3a 0x21204cc60d1862)))) (q (q (q (w 0x11c59940858156 0x1340b689051402 0x2ab45894047839a 0x11c44a8a8b1466) (w 0x11e1cf804109fa 0xddc50081d100c9 0xbe4020874d07aa 0x102023c047134e)) (q (w 0x39426140af82e6 0x2de3888bd0816b 0x1a06cc1010081 0x2cec0de81cf0e26) (w 0x108c09d86791d4a 0x1e38d80230182 0x7c41378bd90689 0xfc03788bc8047))) (q (q (w 0x3f46ee403d807a 0x1be1b683f4807f 0x79a001c2db0005 0xe206dc5590242) (w 0x76c5d240398396 0x3be38f8c0e81db 0x3b1207ac55d1905 0x3c19440f78222)) (q (w 0x4061d88a4c81f3 0x212081c72d0245 0x3c4429408581a2 0x186391806081e3) (w 0xc202fc0bf00bd 0x15845c540318e4a 0x14e3758052817f 0x1002087c7290605))))) (q (q (q (q (w 0x1ca4246411b8e52 0x4961ff87768247 0x36a095c55905ad 0x198c1dc40db8e5a) (w 0x16623e80588263 0x102044c3a30111 0x1ccc02041458e9a 0x53e39880408297)) (q (w 0x1020a9c7490081 0x192c02041578e96 0x58e1f1804082c3 0x1020b5c7630081) (w 0x1b0c020416d86c2 0x5d6365804082e7 0x1020bbc3e90081 0xf7c020417b87ba))) (q (q (w 0x61e1f38040830b 0x1020c4c3e50081 0x1dac020411f823e 0x63e3b38040831b) (w 0x1020c9c7690081 0x3ec00240418eca 0x6961da800481f7 0x120d8c1c50009)) (q (w 0x60c0bf400580fa 0x5f60c1817c80fb 0x452041c1830105 0x32d405e41158306) (w 0x5fe0ba818e817b 0x1b7a0c1cac50a0d 0xfc56f41b38252 0xfc11741c58cfe)))) (q (q (q (w 0x4ec05081c500da 0x2408a403f8cfe 0x45635e818c80db 0x63a0e2c55717dd) (w 0x155c22a416382c6 0x17e420941c9886a 0x7462d38db6839f 0x6ee0b685f90375)) (q (w 0x23ac4778b3d11e5 0x32fc5bc802683b3 0x10ea013ca4503d6 0x55c0a981df837a) (w 0x64a0f0c1610e1a 0x2820f1c14b00ce 0x54c69741e582f6 0x5d40c641e782ae))) (q (q (w 0x7b61dd813303d7 0x5840ef41ef80ce 0x104a03ac1e100ea 0x6140f241df8cfe) (w 0x79600e816c830b 0xaa0fac1750775 0x26bc39d41f78156 0x1df42ad88f883f7)) (q (w 0x6840c2818c83fb 0x4aa0ffc1f50266 0x6840c242098602 0x7ae0f583ba841f) (w 0x38a0b1c14b02c5 0x82071c0d9029e 0x53c020402186f2 0x13840c1404181b2))))))) (q (q (q (q (q (q (w 0x54c41241838e4a 0x5dc0c7421182ae 0x2541c741778296 0x84e0b6818e812b) (w 0x85621d8041087d 0x84a10bc0d90325 0x5840b6818503c2 0x19c0a5818e8433)) (q (w 0x4ae32b812a843b 0x259447781211ea1 0x58421a804d0447 0x3ba42e2818f043a) (w 0x63406c89750aaa 0x3f402e86de844f 0x1bf4387815310d2 0x1760c68081044e))) (q (q (w 0x29c094811d10d1 0x4ec2fc86df0d3a 0x25b4003804d0cfe 0x1760c6808100ba) (w 0x21a44b68153044d 0x17437084a70276 0x25202ec18d0102 0xcfa04ac1450312)) (q (w 0x99c32b8e89019e 0x79e12e81e6814f 0x83c1fa42278326 0x37c4048818c8457) (w 0x27e2048c14b00ce 0x604099822d81de 0x4fc6678011019a 0x171406c811f1402)))) (q (q (q (w 0x1cec44488390122 0x50c05380b30e46 0xc240338365022e 0x9541dd40918296) (w 0x52c6f880911286 0x246000899100ce 0x34bc0ba8197007d 0x77c120868d0542)) (q (w 0x53c06c809c807f 0x142450086a309be 0x594064875d03ba 0x169c07380a501ea) (w 0x1c9c3a189c111ba 0x11400089a70602 0x22745188889148a 0x2764eb80611116))) (q (q (w 0x35c4052c5c50229 0x10d4059c3c50a6a 0x38c5008121177e 0x291441c809d13f2) (w 0x3be402280611112 0xc0439389d70002 0xe6401f809d934e 0x8ac05183b10156)) (q (w 0x56410c403f8122 0x3360b686e1094e 0x250c01f81158c86 0x1cec5278356807f) (w 0x77639385590242 0x280406c81e70081 0x1af44fc80c103ba 0x33c00e82470116))))) (q (q (q (q (w 0xc044e088dd06b2 0x97414a40cf84ce 0x44a0f3c17101b2 0x1c7c0f38a010242) (w 0x1d742ce85a713f2 0x16c3ed888b113a 0x1d0c06789d70002 0x44a067c9a70e4e)) (q (w 0x275c74481fb00b6 0x4842ac87270286 0x91c0dd41e79402 0x4844d3830106ae) (w 0x29c39d41bb9402 0x79c0dd8a451112 0x6ee3938a010ab2 0x4ec1ac8bbb0039))) (q (q (w 0x3641f7818c83cf 0x6ec0f3809d02da 0x24401f80cf0d3a 0xe6405583b10146) (w 0xc2c04a403f8456 0x604045822c8123 0x63c0c6870902c2 0xeec0f68175054e)) (q (w 0x5141c789c111ba 0x79204ac3b10616 0x55436f409d8d7a 0xde404a89428377) (w 0x25601f836d1322 0x46412380bd1b3d 0x33940f98201004e 0xa3409b805505e6)))) (q (q (q (w 0x29145bc8cdd0602 0x123c09e82aa817b 0x58438f806b0886 0x17cc06a80d7013a) (w 0x322c20380c313f2 0x1c9c0b484eb0232 0x250c123823d0602 0xfc1b6899106f2)) (q (w 0x1624021875c80d7 0x49402a87810b02 0x9c123806b0552 0x270446e882319c6) (w 0x250c1d183010e86 0x22543e687ed06f2 0x291466e888b113a 0xdb44c887271112))) (q (q (w 0x16241c34027807e 0x1e7c0898781069e 0xc0411f824704d6 0x2de466e82350fda) (w 0x632021c889148a 0x274500805581b2 0x10a035c30103ba 0x237405e802705e6)) (q (w 0x250c1d187431382 0x1f343c7888906f2 0x2644393873b112a 0x192013c03f06da) (w 0x2544d383a3019e 0xdb44c883791286 0x9c0354043807e 0xde44a18095134e)))))) (q (q (q (q (q (w 0x1aa401f836d1322 0x9e00080430d46 0x47400b81951a5d 0x57c0f381ff0252) (w 0x250c1b689910276 0x4cc4b5404386f2 0x27e40b884ef00f2 0x54406a80e7022e)) (q (w 0x10c4eb805b017e 0x2ac01f83791286 0x72021c00100ca 0x8841ac81f1006a) (w 0x35438f89a713ae 0x5344fc82e900b6 0x30cc0128e3b02a2 0x351c0218a010242))) (q (q (w 0x291c3c787cd1462 0x222444a888b148a 0x270403280010e76 0x264439383791286) (w 0xfc4013803f06da 0x29c4a14025807e 0x308401f8379004a 0x9e04081e2804b)) (q (w 0x64a01ac35d0325 0x364500403f830a 0x1ae0408d2e8087 0x3c204ac0e31401) (w 0x222c3ed40bd8ab6 0x73456b8001143e 0x25e403289d71842 0x30e4c88943004a)))) (q (q (q (w 0x4a408e806b002d 0x8c2035c6df03fe 0x33e09d85f903fe 0x198412380bb0559) (w 0x13448280cf128a 0x1f5c3ee8a450f16 0x4ec0358c1d075e 0x27e406180c1013a)) (q (w 0x1941d58991008e 0x11e4a1802512f2 0x1f6c44a878f017d 0x3940e689d70002) (w 0x2ee032802512f2 0x30409d81f500d5 0x241401b89f90176 0x1944a180a7009a))) (q (q (w 0x89a035c02512f2 0x1cec2a685590086 0xdc50f89f91116 0x1ac0268905016a) (w 0x11c0a58067014e 0x944bc81cd1286 0x7fc00b403780ca 0x25e40728c20802f)) (q (w 0x27e2021c065004a 0x11406581bf012a 0x28cc50f888b13ae 0x25e403283ab0086) (w 0x9601b8115004a 0x94021c1f503bd 0x4fa012c991006e 0x2dc18a81e301b2))))) (q (q (q (q (w 0xeec12a8ae506c6 0xdcc026814b032e 0xdc012804780ce 0x5140c4817e804b) (w 0xbb40c380a0806f 0x2560a2816280d7 0x29e0a981730081 0x64a05bc0810325)) (q (w 0x53c0a2804100d6 0x4ec00b406b81b2 0xd60a28034802f 0x24605580910775) (w 0x2ee1d881451da9 0x634061c0d91201 0x23fc477817503a2 0x172065c04d0776))) (q (q (w 0x4746f240cf813a 0x6340dd80810252 0x23ac04e83bb02f6 0x19340c740d7809a) (w 0x301a089c16102a6 0x222c39d809d00aa 0x199c39385a70052 0x31fc0e789ae8053)) (q (w 0x1c3c0e1411793b2 0x58408982131bca 0x31641d88e368227 0xd5c23481d705ee) (w 0x149c295804b080e 0x291c3e68c9704ea 0x26442b8861148a 0x3a9c12380c5011e)))) (q (q (q (w 0x55436f81130bea 0x23bc38f83bb0302 0x3640408901022e 0xa447f809d031a) (w 0x1941d6820f009a 0x1a9c39386670406 0xa6555802501ae 0x55428c81b71bc9)) (q (w 0x1c3c0ab81530302 0x5d410e818d0dfa 0x1941dd80cb03fe 0x134478806703ee) (w 0x2aac01480250cce 0xbec59380f2811f 0x634479815301b2 0xeec0ba803702ee))) (q (q (w 0x52c35383a9032e 0x23fa04cc8eb00ce 0x2bdc0c085a701de 0x97c12d818d0e1e) (w 0xeec0ff817502ee 0x28c1cc88f30e86 0x23bc01583eb1be2 0x23c40a580670132)) (q (w 0xa4012804d11d6 0x45b24029811e 0x199c10383ab05f2 0x169c5a6408f80ca) (w 0x3644ba80cf0032 0xb44093409980ca 0x39c04e81bb19da 0x32e33380190b4e)))))))) (q (q (q (q (q (q (q (w 0x4bc0ea89b90ef1 0x1b5c07681210232 0x3540888cd3029a 0x32ec6a380cb00f2) (w 0x222c3c78a3115ba 0x2ac000873b112a 0x2164333808f0132 0x604099806501b2)) (q (w 0x327203cc3bb05a6 0x5d436f81b3023a 0x2041dd815500f2 0x1e6012820f03d6) (w 0x23e00c806700b9 0x5d41ac8eed0dbd 0x287c51b888b03f6 0xeac07283270fba))) (q (q (w 0x3ba43338143040e 0xeec03281f701b2 0x94014807902aa 0x1d0c1d2803a8133) (w 0x5d44b3808f0dbe 0x55404c8975006e 0x199c06c80650776 0x1e40fb814b004a)) (q (w 0x19c0f5403b8052 0xa401d8079011f 0x1b7c0d983048077 0x2041dd815502ea) (w 0x26610781ea80f3 0x319201dc03b00f2 0x7744e940798002 0x1c34247823d07c2)))) (q (q (q (w 0x22540c7843f0f9a 0x36bc39d8161039e 0x1a9c04e800118ca 0x32e10782030cce) (w 0x1c34247823d07c1 0x63c21f89850f9a 0x5840b681cf112a 0x26342ac8c650e76)) (q (w 0x1a9c06c88590196 0x9410782030cce 0x63403c816c8197 0x83c35380cb00f3) (w 0x401440cb804a 0x10fc218848e819f 0x5b410985f90e1a 0x3640678c65019a))) (q (q (w 0x52c012820f0d4e 0x1e4014803b0196 0xec3538029041e 0xc040954079804a) (w 0x5ac49881590dc2 0x24fc1e2835d030a 0x38440be40cb81b2 0x1c7c18581f10722)) (q (w 0x24b430c801f00ca 0x14c4139893d0de6 0x20e45458add1106 0x1cec44488951116) (w 0x20408f87270d4e 0x24fc06581210ab2 0x32e0a285c501b2 0x33632b86590199))))) (q (q (q (q (w 0x1c7c20481810a31 0x1bcc496859d0c2e 0x9cc3ae893d09be 0xe8c3a188830a62) (w 0x20e45458add113a 0x222444a888b1262 0x484066873b0196 0x171406c893f0ab2)) (q (w 0x9404c87270d4e 0x32e00f802a8133 0x24fc06685591e55 0x8341d481eb01b2) (w 0x24bc03380cb125a 0xec35380790132 0x5f2014c029004a 0x4e41c7838d0632))) (q (q (w 0x186a01dc14502de 0x1124379828f0bae 0x14c429a8057089a 0x4842ab81c50206) (w 0x5d40ef40798e5a 0x274c2d38e308133 0x1ec0c540cf93ea 0x11d42d181671c56)) (q (w 0x6ac3cc884b0b8e 0x1e402b80510332 0x20e407283ab038a 0x28dc3ef878d0f6a) (w 0x29140e68cdd0fba 0x1461e38ad70fae 0xea02bcda112cd 0xe3c0cb870b016e)))) (q (q (q (w 0xee0a2816f0272 0x10d4377804f12d9 0x48466782230a62 0xeb42e280d912ea) (w 0x1c8c39d88891072 0x83447789651172 0x5a027c6a7018a 0x30cc4b680190182)) (q (w 0x53c0e38975086a 0x13c0c681930d7a 0x8345238a3111de 0x1cec06288891116) (w 0x51408a8723019a 0x4041bf803b0d4e 0x2644db401780ca 0x5c03189d90776))) (q (q (w 0x40408a837f0076 0x26bc027401780ca 0x264035818d0033 0xeec026809302ea) (w 0x40403280170592 0x14d200bc0cd022a 0x4d421a8bbd069e 0x20e448088f111f2)) (q (w 0xb7c64e403b948e 0x26bc67e88691bca 0x3640408129023a 0x5d404c818d0376) (w 0xdfc1bc80650776 0x63406c8018809f 0x1941dd81750132 0x83c1bc837f009e)))))) (q (q (q (q (q (w 0x9401480cd022a 0x1ebc02882088033 0x3274009882507ee 0x33f44348de5002a) (w 0x6cc08e80570016 0x45439180cd036a 0x26bc04085c5002e 0x2e36f818d01b2)) (q (w 0x5647987430075 0x137c067871f0a31 0x26344d184070e86 0x2b7430b84091112) (w 0x1c3c0c7403b9116 0x3438f88a30a32 0x102400a803b1866 0x222c5188add0c2e))) (q (q (w 0x17d439181fb1112 0x26bc0c685c5004a 0x1b7c34e800b049e 0x63406c818102aa) (w 0x5d404c806503fe 0xfd41dd804d0732 0x45406680170032 0x11c1078029004a)) (q (w 0x53c10b400b8052 0x5f40088258802b 0xfd40d881848023 0x28c0158e2e802f) (w 0x214349801a8033 0x6140d480ad0162 0x34405581b506ba 0x960ba86da8037)))) (q (q (q (w 0x64a00bc071002d 0xa60a78157032a 0x36a015c60f0015 0x54c434403b8b8a) (w 0x55c013404f82ae 0x14638d800a804f 0x2a02bc71d0015 0x19ec005406b8452)) (q (w 0x1ee0e5800a80f3 0x2a042c6030015 0x18ac00540998c62 0x2c6215800a815b) (w 0x2a05bc6250015 0x1acc00540c18c4e 0x33633c800a818b 0x2a067c21f0015))) (q (q (w 0x1ab400540d18466 0xae0158a7081af 0x2a06dc21b0015 0x31dc00540ed915e) (w 0x3ce0cd800a81df 0x2a080ccaf0015 0x265c00541039aae 0x44e704800a8223)) (q (w 0x2a08acdef0015 0x21bc00541178852 0x4760d7800a8233 0x2a092ca510015) (w 0x6e4005412799c2 0x4ae14e800a8253 0x2a097cf410015 0x3dd400540f781ee))))) (q (q (q (q (w 0x3e007800a8267 0x2a04bc0970015 0x3e400541359676 0x4de112800a81f3) (w 0x2a054c0a90015 0x7a400540398072 0x4f60ce800a8273 0x2a0a1c1790015)) (q (w 0xb4005414d85ba 0x1e003800a805b 0x1f6c335805b1d59 0xfe41fd89ad0002) (w 0x3cc01981468017 0x25c0b6821481e7 0x4dc0f0415782c2 0x55c37e809702da))) (q (q (w 0x4ec03d86e2826f 0x3ce03d80f282af 0x4ec09480f900e9 0x25c0b6800f026e) (w 0xc3c07d8340801f 0x2d840d6899880eb 0x25e0a2800f034a 0x3e638686fd0201)) (q (w 0x55a012c0250141 0x4b400840fb819a 0x2bc05d83910052 0xec41ae8145006a) (w 0xff2008c14f0616 0x3e40de40bb980e 0x5438781530a82 0x53c0d081850052)))) (q (q (q (w 0x2d2014c15f01b2 0x10c49e866114c6 0x19447f897301f6 0x3c01480bb0e46) (w 0x1984021892c81f3 0x23bc4ba80df1746 0x2a2080c00f00ca 0x23ac05c80a98d3a)) (q (w 0x1cec3308043127e 0x1c8c080891d0fc2 0x3e42d380290176 0x3c03280fb075a) (w 0x343c41b40b9800e 0x24fc4978c330242 0xa402180bb0196 0x32e032800d01ce))) (q (q (w 0x2ccc44580a90209 0x3407380cb0cc2 0x2ec07d872300ca 0x1b82054c00f0052) (w 0xbac09440cb813a 0x1dc6f88de5010e 0x23c4033814b004e 0x35420481350196)) (q (w 0x23ac3308ba30306 0x169c02b80a91202 0x33409d8065001a 0x3c01480430176) (w 0x1e02680070172 0xa64808d0b1345 0x1424a80730511 0x4f40a380b10292))))))) (q (q (q (q (q (q (w 0x1c038807b023a 0x1e40794005801e 0x1bcc0874043827a 0x3c41c8a470382) (w 0x1400380428153 0x1c400b838100f2 0x21d404686be800b 0x10e0078e23003a)) (q (w 0x9940cf80090105 0xa241b9849505d6 0x56422c804b01b6 0x1b6c0a184090992) (w 0x1e408e812b027a 0x23fa004c00f00f6 0x266a038c00103fa 0x23d2041c8f91a16))) (q (q (w 0x2e00787230016 0x23647880b50655 0x172004c0090009 0xc04044405d8d7a) (w 0xf142d38ce712ce 0x544b980df006a 0x11407180d9029e 0x1c4b688b912d2)) (q (w 0xf1405240b1801e 0x48408682231ae2 0x1940588975086a 0x22343c788170012) (w 0x18444488951126 0x50c027804712ca 0x18c477865f00f2 0x1c8c003896d125a)))) (q (q (q (w 0x1bf40564009801e 0x9408f81930e1a 0xe409e8159030a 0x9603d80790256) (w 0x24bc0308a2115ad 0x1c49b8009000a 0x16007802511d6 0x24c401bc0370775)) (q (w 0x22540328a8b1a16 0x23ac00280610296 0x240038025126e 0x83c00a4005801e) (w 0x403282df13a6 0x1c47c89850422 0x38c03840018286 0x960078045135e))) (q (q (w 0x3794748819116a9 0x10d43ba814d0f26 0x240406a80dd00a2 0x82c0fc88f511fe) (w 0x36e456b8a3303e2 0x205c44a8a8b0752 0x1cec44580bd1126 0xe600787230cbe)) (q (w 0x1bd417e820b05fd 0x39421a8321064e 0x23c44c0898d1dea 0x2a2c52383a90072) (w 0x2224522803d112a 0x3c391865f0e76 0x2474560898a8073 0x19405e803901c6))))) (q (q (q (q (w 0x1cec44a888b1516 0x1c8c02280010cbe 0x140048007004a 0x11c00780790286) (w 0x24bc56b80648003 0x19bc39d88951516 0x23ac00380250e46 0xe600780090002)) (q (w 0x24f401a8ccd1261 0x1c02280e301b2 0x19c04b4035801e 0x161c1c440478296) (w 0x1bcc16a82b70062 0x1f1c024824d0eba 0x7e4513877500b2 0x294c5848ccd01d2))) (q (q (w 0x11c49882fb0e86 0x20e43f689331162 0x222c44e8889148e 0xd2477a8893102e) (w 0x52c01a893f086a 0x19bc39d88951516 0xea447580250e46 0xc60078007126e)) (q (w 0x1bd404a86bd0235 0x39468583211262 0x52c01a893f0062 0x1cec44a8a8b0072) (w 0x4337893711d6 0x1c8c00480050752 0x60078007004a 0x3f4002c0c50dbd)))) (q (q (q (w 0x2744ba8041009e 0x25b447789651c1e 0x38e40144009801e 0x10c07182470bf6) (w 0x37448e88f911e2 0x25fc7b0832101ca 0x11400b83ab0592 0x22545458a470016)) (q (w 0x1cec4448a45007a 0x1c01287230cc2 0x2344384017801e 0x2400b83a9075e) (w 0x1cec44a8a8b0702 0x1c8c00082670cc2 0x260078007004a 0x5406f870f193d))) (q (q (w 0x2a200bc0e301b2 0x19c04785c500ba 0x30cc4b9800712da 0x16c032801712ea) (w 0x2224022896d11de 0x222c51888950f1e 0x1c8c00086610e76 0x52c0338007004a)) (q (w 0xda00bc00f0012 0x342c0eb40318296 0x198439d88951516 0xd600783ab0e46) (w 0x5cc386811701d9 0xde033818d03c6 0x14d4001805f0711 0x10d401b85c50152)))))) (q (q (q (q (q (w 0xa40f8820501ba 0xbec3a1839d14a6 0x22a447f88f301c6 0x1ec0188083006a) (w 0x20e43f6800b008a 0xd2444a8a8b1112 0x1cec44580f1004e 0x941d5802f0e46)) (q (w 0xe0078661000e 0x38c35e811b1201 0x76447f86f5012a 0x11405a887111f2) (w 0x1cec44a8a8b04ce 0x3c01287230cc2 0x1941d580f10006 0x1cec4458009002e))) (q (q (w 0x9439180010cc2 0x632000c00f000e 0x38e41e286f300d2 0x2914523805306a6) (w 0x10d42aa88890246 0x3c32f8723037e 0x209404281088007 0x54c08440098422)) (q (w 0x240018cfd010a 0x1b7c0ac80fd0142 0x20406c811f00f6 0x91c00e86bd031a) (w 0x1340004009801e 0x2b6c03a8d1e8003 0x15c00383790206 0x1c49b80010146)))) (q (q (q (w 0x24dc010899a802f 0xfa014c001000e 0xde40358113024a 0x544e9402f8002) (w 0xd4c1ab83c50242 0x274c09081508063 0x1d742d3800d01c6 0x1f943f4889d0f6a)) (q (w 0x204017869d0062 0x8f40258211104a 0x4440a183010e86 0x53408a812f0036) (w 0xa4035802106f2 0x24dc47c80170056 0x1c8c0008057008a 0x5e0078007004a))) (q (q (w 0x56c039802d0685 0x1e409783bb0126 0x15c003806b06f2 0x68c14d401b8002) (w 0x43429a80eb0496 0x24fc21a8121107e 0x24c404880650022 0x222441c88b10002)) (q (w 0x5ec00a4021801e 0x49c04c82b10e1a 0x11407180a70066 0x3c0008057000e) (w 0x82409080b2802b 0x20e432f8723086a 0x540a34029801e 0x8d200ac07b0292))))) (q (q (q (q (w 0x1aa4083808901c2 0x2ad407a8ce705aa 0x169c07381650192 0x291466e8301148e) (w 0xae032800f0746 0x38c0068383002a 0x3c0008007008a 0xb40158138805b)) (q (w 0xa449f80e3001a 0x1e3c518889d0042 0x222444a888b111a 0x22c449988eb00c2) (w 0x5c32f801b003e 0x40038045004a 0x2ba00bc00f0e46 0x7e4798901029e))) (q (q (w 0x440c6803b13a5 0x1c048806506ba 0x1544e940218002 0xc0453481dd078a) (w 0x91c47c80211336 0x2224522801d0d7a 0x198400380250e76 0x8a010c00f0e46)) (q (w 0x402b830b0762 0x22c05580148047 0x23044d180e3001a 0x74c6fc81f10046) (w 0x91c0008007008a 0x7435e801f001e 0x360078007004a 0x240c681310185)))) (q (q (q (w 0xc045348357078a 0x1f340108003001a 0x222444a8a450f1e 0x1af400580250e76) (w 0x5c00e8661048e 0xe0078723000e 0x26001801b125d 0x15c1a280d5017d)) (q (w 0xec41858007130a 0x38dc189400b8002 0x2c08c807f018e 0x263408581c90812) (w 0x51400883910342 0xc2c1d8809106ba 0x28c402d865f00ae 0x6444988171116))) (q (q (w 0x1f6c44a878f0002 0x1c4c28723136e 0x3c00188f10012 0x360738b8c8017) (w 0x3bc06280d71939 0x460c6818f0102 0x54c64e80c50131 0x63400880810e1a)) (q (w 0x33bc07f80d28023 0x46403e814103b6 0x20408f80cf01a2 0x7d4107818d0022) (w 0x38c4c681c90812 0x64005800d1316 0x197c0008057008a 0x22543c788f100b6))))))))) (q (q (q (w 0x26dc3ed8893102e 0x1c00189850e46 0xe026800f0012 0x57405b80c10dc5) (w 0x15c03b851d0a42 0x76c0f780030002 0xc02b8077019e 0x4cc07b40098002)) (q (w 0x2e000800306da 0x2c00480ff034d 0x9c003804501c6 0xc241b6806706ca) (w 0x3c001814b0002 0x5540028012800f 0x4fc10e818d02a6 0xd94013809b02ea))) (q (w 0x4184836d00ce 0x1604f80030296 0x98c11b806d00ed 0x6c0038005010e) (w 0xdb4184836300ae 0x52c033806f0146 0x13400780010006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h80 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,Z4141,Z876,Z876⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,Z1011,(R u37 (R Z1888 u5 5) 37),(R Z2697 u124 124)⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,(R u57 Z1248 57),Z2126,(R u121 Z2933 121)⟩,⟨⟨(R Z651 u69 69),Z4036,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1444 u124 124),(R u37 Z2281 37),Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1750,Z2570⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1054,(R u37 Z1911 37),Z2760⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,(R (R Z1311 u28 28) u58 58),Z2168,Z2999⟩,⟨⟨(R u7 Z723 7),Z4056,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1508,Z2336,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3725,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,Z1814,Z2619⟩,⟨⟨(R u1 Z402 1),Z3907,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1102,(R u101 (R u71 Z1988 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z544,(R Z3992 u48 48),Z544,Z544⟩,Z1337,Z2217,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4091,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,(R u96 Z1540 96),(R Z2380 u126 126),Z3479⟩⟩,⟨⟨⟨Z179,Z3783,Z179,Z179⟩,Z964,Z1853,(R u60 Z2656 60)⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,(R u7 Z1149 7),(R u57 Z2067 57),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨Z599,Z4012,Z599,Z599⟩,Z1388,(R u60 Z2243 60),Z3253⟩,⟨⟨(R u65 Z845 65),Z4116,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1590,Z2463,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,(R Z4148 u48 48),Z880,Z880⟩,Z1712,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1019 u88 88),(R u101 Z1892 101),(R u37 Z2719 37)⟩,⟨⟨Z482,(R Z3959 u63 63),Z482,Z482⟩,(R u121 Z1265 121),(R Z2140 u58 58),(R u121 Z2937 121)⟩,⟨⟨(R Z676 u16 16),Z4040,(R Z676 u16 16),(R Z676 u16 16)⟩,Z1472,(R u37 Z2294 37),Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1755,Z2588⟩,⟨⟨(R u7 Z341 7),Z3895,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1064,(R u101 Z1935 101),(R u62 Z2773 62)⟩,⟨⟨Z515,(R Z3979 u63 63),Z515,Z515⟩,Z1316,Z2174,(R u57 Z3013 57)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4060,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u62 Z1518 62),(R u62 Z2349 62),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,Z1822,Z2637⟩,⟨⟨(R u65 Z421 65),Z3916,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1123 u88 88),Z2011,(R u120 Z2839 120)⟩,⟨⟨Z555,Z3999,Z555,Z555⟩,Z1341,Z2221,(R u121 Z3142 121)⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4101 u63 63),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,Z1565,Z2409,Z3509⟩⟩,⟨⟨⟨Z184,Z3789,Z184,Z184⟩,Z973,Z1866,Z2663⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1392,Z2253,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z853 65),Z4120,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1597,(R u80 Z2470 80),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R Z4161 u63 63),Z884,Z884⟩,Z1727,Z2551⟩,⟨⟨(R u71 Z320 71),Z3862,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u101 Z1899 101),(R u101 Z2734 101)⟩,⟨⟨Z486,Z3963,Z486,Z486⟩,(R u121 Z1274 121),Z2152,(R u121 Z2941 121)⟩,⟨⟨(R u80 Z682 80),Z4044,(R u80 Z682 80),(R u80 Z682 80)⟩,Z1496,(R u101 Z2310 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,Z1763,Z2592⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3899,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R Z1075 u69 69),(R u101 Z1939 101),Z2786⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,Z1326,Z2193,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z746 71),Z4081,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1527 96),Z2362,Z3433⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,Z945,Z1834,Z2644⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1128 u88 88),(R u120 Z2049 120),Z2850⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4004,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,(R Z1362 u28 28),(R u60 Z2226 60),(R u121 Z3150 121)⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4105,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,(R u96 Z1581 96),Z2415,Z3534⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,Z986,Z1870,Z2677⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,Z1183,(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z631,Z4024,Z631,Z631⟩,Z1423,Z2260,Z3317⟩,⟨⟨Z864,(R Z4130 u63 63),Z864,Z864⟩,(R u96 (R u80 Z1638 80) 96),(R Z2482 u128 128),Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,Z894,Z1734,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3868,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨⟨Z496,Z3968,Z496,Z496⟩,(R u121 Z1280 121),Z2164,(R u121 Z2945 121)⟩,⟨⟨(R u7 Z716 7),Z4052,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1500,(R u101 Z2317 101),Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,Z914,Z1788,Z2610⟩,⟨⟨(R u1 Z389 1),Z3903,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1089,(R u37 (R u7 Z1962 7) 37),Z2798⟩,⟨⟨Z535,Z3988,Z535,Z535⟩,Z1332,Z2197,(R u121 Z3041 121)⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4087,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,Z1532,Z2373,Z3445⟩⟩,⟨⟨⟨Z160,Z3776,Z160,Z160⟩,Z952,Z1844,(R u60 Z2649 60)⟩,⟨⟨Z443,(R Z3925 u48 48),Z443,Z443⟩,(R u7 Z1139 7),(R u120 Z2056 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u80 Z579 80),Z4008,(R u80 Z579 80),(R u80 Z579 80)⟩,(R Z1366 u28 28),(R u60 Z2233 60),(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R u1 Z830 1),Z4109,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u96 Z1585 96),Z2427,Z3564⟩⟩,⟨⟨⟨Z264,Z3824,Z264,Z264⟩,(R Z996 u28 28),(R u37 Z1879 37),(R u120 Z2685 120)⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z644,Z4028,Z644,Z644⟩,(R u96 Z1431 96),(R Z2274 u124 124),Z3322⟩,⟨⟨Z869,Z4134,Z869,Z869⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z877,Z4142,Z877,Z877⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121)⟩,⟨⟨(R Z295 u69 69),Z3837,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1016,(R u101 Z1889 101),Z2700⟩,⟨⟨Z479,(R Z3953 u48 48),Z479,Z479⟩,(R u57 Z1250 57),Z2128,(R u121 Z2934 121)⟩,⟨⟨Z652,Z4037,Z652,Z652⟩,Z1447,(R u37 Z2285 37),Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1752,Z2580⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,Z1056,(R u101 Z1932 101),(R u62 Z2762 62)⟩,⟨⟨Z509,(R Z3973 u48 48),Z509,Z509⟩,(R (R Z1312 u28 28) u58 58),Z2169,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z725 7),Z4057,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u62 Z1509 62),(R u62 Z2339 62),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,Z1817,Z2625⟩,⟨⟨Z410,Z3908,Z410,Z410⟩,Z1109,(R u101 (R u71 Z1997 71) 101),(R u120 Z2834 120)⟩,⟨⟨Z546,Z3993,Z546,Z546⟩,Z1338,Z2218,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4092,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,(R Z1551 u126 126),(R Z2381 u126 126),Z3486⟩⟩,⟨⟨⟨Z181,Z3784,Z181,Z181⟩,Z966,Z1858,Z2657⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨Z602,(R Z4016 u63 63),Z602,Z602⟩,Z1389,(R Z2245 u48 48),Z3257⟩,⟨⟨(R u65 Z847 65),Z4117,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1592,(R u80 Z2465 80),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,(R (R Z4152 u48 48) u63 63),Z881,Z881⟩,Z1723,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z316 7),Z3859,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,(R u101 Z1895 101),Z2722⟩,⟨⟨Z483,Z3960,Z483,Z483⟩,(R u121 Z1268 121),(R Z2141 u58 58),(R u121 Z2938 121)⟩,⟨⟨Z677,Z4041,Z677,Z677⟩,Z1473,Z2299,Z3335⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1758,Z2589⟩,⟨⟨(R u7 Z344 7),Z3896,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1072 u69 69),(R u101 Z1936 101),(R Z2776 u56 56)⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,Z1317,Z2179,(R u57 Z3014 57)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4064 u63 63),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u62 Z1519 62),(R Z2351 u48 48),Z3424⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,Z935,Z1827,Z2641⟩,⟨⟨(R u65 Z424 65),Z3917,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1124 u88 88),Z2024,(R u120 Z2841 120)⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4000,(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,Z1353,Z2222,(R u121 Z3143 121)⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z4102 u63 63),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,(R (R Z1577 u32 32) u63 63),Z2411,Z3512⟩⟩,⟨⟨⟨Z185,Z3791,Z185,Z185⟩,Z976,Z1867,(R u60 Z2667 60)⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,(R u71 Z1174 71),(R u57 Z2083 57),(R u57 Z2922 57)⟩,⟨⟨(R Z621 u5 5),Z4021,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1393,Z2254,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z854 65),Z4121,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1598,Z2472,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,Z889,Z1728,Z2553⟩,⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,(R u121 Z1276 121),Z2154,(R u121 Z2942 121)⟩,⟨⟨Z685,Z4045,Z685,Z685⟩,Z1497,(R u101 Z2311 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,Z1765,Z2593⟩,⟨⟨(R u71 Z367 71),Z3900,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,(R u101 Z1940 101),(R u120 Z2791 120)⟩,⟨⟨Z529,Z3985,Z529,Z529⟩,Z1328,Z2194,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z748 71),Z4083,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1528 96),Z2366,Z3436⟩⟩,⟨⟨⟨Z157,Z3773,Z157,Z157⟩,Z947,Z1839,Z2645⟩,⟨⟨Z436,Z3922,Z436,Z436⟩,Z1129,(R u120 Z2051 120),Z2858⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4005,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,(R Z1363 u28 28),Z2227,(R u64 (R u62 Z3160 62) 64)⟩,⟨⟨(R u80 Z806 80),Z4106,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u96 Z1582 96),Z2418,Z3546⟩⟩,⟨⟨⟨Z189,Z3820,Z189,Z189⟩,(R Z992 u28 28),(R u37 Z1873 37),(R u120 Z2679 120)⟩,⟨⟨Z461,Z3944,Z461,Z461⟩,Z1194,(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨Z632,Z4025,Z632,Z632⟩,(R u96 Z1425 96),Z2262,Z3318⟩,⟨⟨Z865,(R Z4131 u63 63),Z865,Z865⟩,(R u96 (R u80 Z1644 80) 96),Z2488,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3660,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,Z1735,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,(R u37 Z1907 37),Z2748⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,Z1288,Z2165,(R u121 Z2980 121)⟩,⟨⟨(R u7 Z719 7),Z4053,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1505,Z2325,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3721,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z915,Z1791,Z2615⟩,⟨⟨(R u1 Z392 1),Z3904,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1092,(R u37 (R u7 Z1971 7) 37),(R Z2804 u126 126)⟩,⟨⟨Z538,Z3989,Z538,Z538⟩,Z1333,Z2201,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨(R u80 Z788 80),Z4088,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1534,(R Z2376 u126 126),Z3446⟩⟩,⟨⟨⟨Z161,Z3778,Z161,Z161⟩,Z954,Z1845,Z2650⟩,⟨⟨Z444,(R Z3926 u48 48),Z444,Z444⟩,(R u7 Z1145 7),(R u120 Z2057 120),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨⟨(R u80 Z583 80),Z4009,(R u80 Z583 80),(R u80 Z583 80)⟩,Z1368,(R u60 Z2237 60),(R u62 Z3178 62)⟩,⟨⟨Z833,(R Z4113 u63 63),Z833,Z833⟩,(R u96 Z1586 96),Z2430,Z3566⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3825,(R Z270 u5 5),(R Z270 u5 5)⟩,Z998,(R u37 Z1880 37),(R u120 Z2686 120)⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,(R u57 Z1242 57),Z2112,(R u121 Z2930 121)⟩,⟨⟨(R Z646 u69 69),Z4029,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u96 Z1432 96),(R Z2275 u124 124),Z3323⟩,⟨⟨Z871,Z4135,Z871,Z871⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z878,(R Z4146 u63 63),Z878,Z878⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121)⟩,⟨⟨(R Z296 u69 69),Z3841,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1017 u88 88),(R u101 Z1890 101),(R u37 Z2703 37)⟩,⟨⟨Z480,Z3954,Z480,Z480⟩,(R u57 Z1251 57),Z2135,(R u121 Z2935 121)⟩,⟨⟨Z659,Z4038,Z659,Z659⟩,Z1469,(R u37 Z2287 37),Z3330⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1753,Z2583⟩,⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1058,(R u101 Z1933 101),(R u62 Z2770 62)⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R Z1313 u58 58),Z2170,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4058 u48 48),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u62 Z1510 62),(R u62 Z2346 62),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,Z1818,Z2626⟩,⟨⟨(R u65 Z415 65),Z3913,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1111,(R u101 (R u71 Z1999 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z548,Z3994,Z548,Z548⟩,Z1339,Z2219,(R u57 Z3123 57)⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4093,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,Z1553,Z2382,Z3488⟩⟩,⟨⟨⟨Z182,Z3786,Z182,Z182⟩,Z969,Z1861,(R u60 Z2661 60)⟩,⟨⟨Z452,(R Z3937 u63 63),Z452,Z452⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨Z605,Z4017,Z605,Z605⟩,Z1390,Z2250,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z849 65),(R Z4118 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1594,Z2466,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4153,Z882,Z882⟩,Z1724,Z2537⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3860,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1021 u88 88),(R u101 Z1896 101),(R u101 Z2729 101)⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,(R u121 Z1270 121),(R Z2143 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R Z678 u16 16),Z4042,(R Z678 u16 16),(R Z678 u16 16)⟩,Z1494,(R u101 Z2304 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,Z1760,Z2590⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3897,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R Z1073 u69 69),(R u101 Z1937 101),(R u120 Z2780 120)⟩,⟨⟨Z522,Z3981,Z522,Z522⟩,Z1320,Z2185,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z742 71),Z4079,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u62 Z1520 62),Z2356,Z3427⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,Z938,Z1828,Z2642⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1125 u88 88),(R (R Z2035 u48 48) u56 56),Z2843⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4001,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,Z1355,Z2223,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z802 80),Z4103,(R u80 Z802 80),(R u80 Z802 80)⟩,(R (R Z1578 u32 32) u63 63),Z2412,Z3515⟩⟩,⟨⟨⟨Z186,Z3792,Z186,Z186⟩,Z980,Z1868,(R u120 Z2674 120)⟩,⟨⟨Z456,Z3941,Z456,Z456⟩,(R u71 Z1175 71),Z2086,(R u57 Z2923 57)⟩,⟨⟨Z628,Z4022,Z628,Z628⟩,(R u96 Z1421 96),Z2256,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z856 65),Z4122,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u96 Z1633 96),(R u80 Z2476 80),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1729,Z2560⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u101 Z2738 101)⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,(R u121 Z1277 121),Z2158,(R u121 Z2943 121)⟩,⟨⟨(R u80 Z689 80),(R Z4049 u63 63),(R u80 Z689 80),(R u80 Z689 80)⟩,Z1498,(R u101 Z2313 101),Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,Z911,Z1773,Z2594⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3901,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1080,(R u101 Z1941 101),(R u120 Z2792 120)⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,Z1330,Z2195,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z749 71),Z4085,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1529 96),Z2368,Z3437⟩⟩,⟨⟨⟨Z158,Z3774,Z158,Z158⟩,Z948,Z1842,Z2646⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,(R u7 Z1135 7),(R u120 Z2053 120),(R u120 Z2886 120)⟩,⟨⟨(R u80 Z573 80),Z4006,(R u80 Z573 80),(R u80 Z573 80)⟩,(R Z1364 u28 28),(R u60 Z2231 60),(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨Z811,(R Z4107 u48 48),Z811,Z811⟩,(R u96 Z1583 96),Z2420,Z3550⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,(R Z994 u28 28),(R u37 Z1875 37),(R u120 Z2680 120)⟩,⟨⟨Z462,Z3946,Z462,Z462⟩,(R (R Z1206 u32 32) u56 56),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z635,Z4026,Z635,Z635⟩,(R u96 Z1426 96),Z2264,Z3319⟩,⟨⟨Z866,Z4132,Z866,Z866⟩,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u57 Z2490 57),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,Z1737,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1051,(R u37 Z1908 37),Z2753⟩,⟨⟨Z499,Z3970,Z499,Z499⟩,Z1305,Z2166,(R u121 Z2981 121)⟩,⟨⟨(R u7 Z720 7),Z4054,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1506,Z2329,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1799,Z2616⟩,⟨⟨(R u1 Z396 1),Z3905,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1095,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨Z540,Z3990,Z540,Z540⟩,Z1335,Z2203,Z3105⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4089 u48 48),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,(R u96 Z1537 96),(R Z2378 u126 126),Z3456⟩⟩,⟨⟨⟨Z162,Z3780,Z162,Z162⟩,Z958,Z1849,Z2651⟩,⟨⟨Z446,Z3927,Z446,Z446⟩,(R u7 Z1146 7),Z2059,(R u120 (R Z2908 u88 88) 120)⟩,⟨⟨(R u80 Z590 80),(R Z4010 u48 48),(R u80 Z590 80),(R u80 Z590 80)⟩,Z1372,Z2238,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R u65 Z840 65),Z4114,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u96 Z1588 96),Z2432,Z3568⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,Z1000,(R u37 Z1883 37),Z2689⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,(R u57 Z1244 57),Z2117,(R u121 Z2931 121)⟩,⟨⟨(R Z647 u69 69),(R Z4033 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1434,Z2276,Z3324⟩,⟨⟨Z873,(R Z4139 u63 63),Z873,Z873⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R Z4147 u48 48),Z879,Z879⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z306 7),Z3854,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1018 u88 88),(R u101 Z1891 101),(R u37 Z2716 37)⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,(R u57 Z1253 57),(R Z2138 u58 58),(R u121 Z2936 121)⟩,⟨⟨(R Z675 u16 16),Z4039,(R Z675 u16 16),(R Z675 u16 16)⟩,Z1470,(R u37 Z2291 37),Z3331⟩⟩,⟨⟨⟨Z61,Z3670,Z61,Z61⟩,Z904,Z1754,Z2586⟩,⟨⟨(R u7 Z340 7),Z3881,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,(R u101 Z1934 101),(R u62 Z2771 62)⟩,⟨⟨Z514,Z3975,Z514,Z514⟩,(R (R Z1314 u28 28) u58 58),Z2172,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4059,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1517,(R u62 Z2348 62),Z3401⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,Z1820,Z2632⟩,⟨⟨(R u65 Z418 65),Z3914,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1120,(R u101 (R u71 Z2000 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z550,(R Z3998 u63 63),Z550,Z550⟩,Z1340,Z2220,(R u57 Z3124 57)⟩,⟨⟨(R u80 Z799 80),Z4094,(R u80 Z799 80),(R u80 Z799 80)⟩,Z1564,(R (R Z2406 u48 48) u63 63),Z3500⟩⟩,⟨⟨⟨Z183,Z3787,Z183,Z183⟩,Z970,Z1865,(R u60 Z2662 60)⟩,⟨⟨Z453,(R Z3938 u63 63),Z453,Z453⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,Z1391,Z2251,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z851 65),(R Z4119 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1595,(R u80 Z2468 80),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z4157 u63 63),Z883,Z883⟩,Z1726,Z2541⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1022 u88 88),(R u101 Z1898 101),(R u101 Z2732 101)⟩,⟨⟨Z485,Z3962,Z485,Z485⟩,(R u121 Z1271 121),Z2145,(R u121 Z2940 121)⟩,⟨⟨(R u80 Z680 80),(R Z4043 u48 48),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1495,(R u101 Z2307 101),Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1761,Z2591⟩,⟨⟨(R u71 Z364 71),Z3898,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1074 u69 69),(R u101 Z1938 101),(R u120 Z2783 120)⟩,⟨⟨Z523,Z3982,Z523,Z523⟩,Z1325,Z2191,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z745 71),Z4080,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1521 u32 32),Z2359,Z3432⟩⟩,⟨⟨⟨Z155,Z3757,Z155,Z155⟩,Z944,Z1831,Z2643⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1126 u88 88),Z2048,Z2847⟩,⟨⟨(R Z570 u28 28),Z4003,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1358,Z2225,(R u121 Z3149 121)⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4104,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,(R u96 Z1580 96),Z2414,Z3524⟩⟩,⟨⟨⟨Z187,Z3805,Z187,Z187⟩,Z982,Z1869,Z2676⟩,⟨⟨Z458,Z3942,Z458,Z458⟩,(R Z1177 u88 88),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z629,Z4023,Z629,Z629⟩,Z1422,Z2258,Z3263⟩,⟨⟨Z859,Z4123,Z859,Z859⟩,(R u96 (R u80 Z1635 80) 96),(R u80 Z2479 80),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z892,Z1732,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3866,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,Z1905,(R u101 Z2740 101)⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u121 Z1279 121),Z2161,(R u121 Z2944 121)⟩,⟨⟨Z703,Z4051,Z703,Z703⟩,Z1499,(R u101 Z2316 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,Z913,Z1787,Z2604⟩,⟨⟨Z387,Z3902,Z387,Z387⟩,Z1083,Z1957,(R u120 Z2795 120)⟩,⟨⟨Z532,Z3987,Z532,Z532⟩,Z1331,Z2196,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z751 71),Z4086,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1531,Z2370,Z3439⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,Z950,Z1843,Z2647⟩,⟨⟨Z441,Z3924,Z441,Z441⟩,(R u7 Z1137 7),(R u120 Z2054 120),(R u120 Z2888 120)⟩,⟨⟨(R u80 Z578 80),Z4007,(R u80 Z578 80),(R u80 Z578 80)⟩,(R Z1365 u28 28),Z2232,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨(R u1 Z814 1),Z4108,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u96 Z1584 96),Z2424,Z3563⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,(R Z995 u28 28),(R u37 Z1876 37),Z2683⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1235,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z637,(R Z4027 u48 48),Z637,Z637⟩,Z1428,(R Z2270 u124 124),Z3321⟩,⟨⟨Z868,(R Z4133 u48 48),Z868,Z868⟩,Z1659,(R u57 Z2493 57),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1749,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1053,(R u37 Z1910 37),(R u62 Z2758 62)⟩,⟨⟨Z500,Z3971,Z500,Z500⟩,(R (R Z1310 u28 28) u58 58),Z2167,(R u121 Z2982 121)⟩,⟨⟨(R u7 Z722 7),Z4055,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u62 Z1507 62),(R u62 Z2335 62),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,Z1813,Z2618⟩,⟨⟨(R u1 Z398 1),Z3906,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1098,(R u37 (R u7 Z1974 7) 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z541,Z3991,Z541,Z541⟩,Z1336,Z2214,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u80 Z791 80),(R Z4090 u48 48),(R u80 Z791 80),(R u80 Z791 80)⟩,(R u96 Z1538 96),(R Z2379 u126 126),Z3458⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,Z961,Z1852,(R u60 Z2655 60)⟩,⟨⟨Z447,Z3928,Z447,Z447⟩,(R u7 Z1148 7),Z2064,(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨⟨Z596,Z4011,Z596,Z596⟩,Z1375,(R u60 Z2239 60),Z3251⟩,⟨⟨(R u65 Z843 65),Z4115,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u96 Z1589 96),Z2434,Z3569⟩⟩,⟨⟨⟨Z290,Z3833,Z290,Z290⟩,Z1005,(R u37 Z1885 37),(R u120 Z2692 120)⟩,⟨⟨Z476,Z3951,Z476,Z476⟩,(R u57 Z1245 57),Z2122,(R u121 Z2932 121)⟩,⟨⟨(R Z649 u69 69),Z4034,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 Z1437 96),(R u37 Z2278 37),Z3325⟩,⟨⟨Z875,(R Z4140 u48 48),Z875,Z875⟩,(R u37 (R u1 Z1678 1) 37),Z2511,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
