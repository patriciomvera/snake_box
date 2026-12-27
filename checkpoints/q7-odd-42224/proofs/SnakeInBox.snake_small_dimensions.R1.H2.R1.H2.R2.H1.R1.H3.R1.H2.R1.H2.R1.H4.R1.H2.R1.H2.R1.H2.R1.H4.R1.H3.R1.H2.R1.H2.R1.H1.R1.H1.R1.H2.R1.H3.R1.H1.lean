import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767303) (lf 155653) (lf 155653)) (lf 127005338427555) (lf 1728595) (lf 1007715)) (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 3288670225) (lf 16846151899) (lf 8255299679)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 1024059) (lf 1859683) (lf 3408169)) (node (lf 2214797329) (lf 1646665) (lf 128108608659657) (lf 3457383))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (lf 128104447385737) (lf 5704818709) (lf 1728691)) (node (node (lf 1695919) (lf 12214255668) (lf 1695919) (lf 1695919)) (lf 12282388627) (lf 123709890977949) (lf 3252619)) (node (node (lf 828750302635278472) (lf 125357748158536) (lf 828750302635278472) (lf 828750302635278472)) (lf 4228341807) (lf 59930162274341) (lf 3506487)) (node (lf 2886000675) (lf 745551) (lf 16040943843) (lf 3359091))) (node (node (node (lf 1368199) (lf 92369446043676) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 1108007568553951382) (lf 16577650871)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015777091735) (lf 9298167940976811278492) (lf 3244303)) (node (node (lf 121506840682651) (lf 16912449615) (lf 121506840682651) (lf 121506840682651)) (lf 1614019) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 55528894275589) (lf 7315529805) (lf 139104127590605) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 6510256153) (lf 16980599019)) (node (node (lf 83418980732527781374738436) (lf 116560715481146) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136351858475176) (lf 6510338129) (lf 3522841)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 125908377247941) (lf 8121032807) (lf 3424597)) (node (lf 30239321546787) (lf 1712335) (lf 131407344877774) (lf 11275395112)))) (node (node (node (node (lf 1106053) (lf 15033171975) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 14430150867) (lf 811059)) (node (node (lf 385055) (lf 11543273516) (lf 385055) (lf 385055)) (lf 97318457376912) (lf 1810525) (lf 1720442135784439870)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 368669) (lf 7181492323) (lf 3522857)) (node (lf 87046200935750735069642768) (lf 110514274869385) (lf 128108608430249) (lf 3457387))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123400) (lf 14765695186) (lf 8121147495)) (node (node (lf 3288473609) (lf 13422362676) (lf 3288473609) (lf 3288473609)) (lf 3557187621) (lf 123709890928845) (lf 3350935)) (node (node (lf 87421711769747) (lf 14227767375) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309487) (lf 13134568224772871192612) (lf 3350935)) (node (lf 15235113123) (lf 1695949) (lf 9224444023324234498218) (lf 3539315))) (node (node (node (lf 22541666164741) (lf 102265050841116) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125901) (lf 6510272597) (lf 141303956299961)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 135801968320663) (lf 6510338079) (lf 3457297)) (node (node (lf 990879889489084556) (lf 125358553464916) (lf 990879889489084556) (lf 990879889489084556)) (lf 1613893) (lf 131407143526567) (lf 3195211)) (node (lf 95119098552483) (lf 15906513101) (lf 1135037413930598604) (lf 3359103))) (node (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 8120967241) (lf 16846119099)) (node (node (lf 47832447000599) (lf 126456320278586) (lf 47832447000599) (lf 47832447000599)) (lf 105015911211163) (lf 6510223393) (lf 3211553)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 8412670172896167502018) (lf 66527500754985) (lf 3318163)) (node (lf 56628540153895) (lf 1712209) (lf 7449944113) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 14430134419) (lf 2023651)) (node (node (lf 1187975) (lf 13892943916) (lf 1187975) (lf 1187975)) (lf 3557187619) (lf 68725987057749) (lf 17249042680)) (node (node (lf 10330320810210796666888) (lf 16644595832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8388976669) (lf 15772475619) (lf 3391797)) (node (lf 88521223381137) (lf 1044949476249747652) (lf 136904835670185) (lf 3285391))) (node (node (node (lf 882795696314450053) (lf 13892780056) (lf 882795696314450053) (lf 882795696314450053)) (lf 102816082665643) (lf 1761367) (lf 974903)) (node (node (lf 9731940489) (lf 14362001460) (lf 9731940489) (lf 9731940489)) (lf 1499191) (lf 123709890863261) (lf 3547567)) (node (node (lf 102815008776339) (lf 15033172047) (lf 102815008776339) (lf 102815008776339)) (lf 516145) (lf 1062977070778040516) (lf 3473729)) (node (lf 55528088969251) (lf 1794255) (lf 8389501029) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 10469629980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693907620) (lf 6510272585) (lf 140754200477880)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 9076626847213796245654) (lf 105784551419033653416149022) (lf 3211543)) (node (node (lf 120957017759884) (lf 123159664394326) (lf 120957017759884) (lf 120957017759884)) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3440973)) (node (lf 125905692598437) (lf 15906611405) (lf 1957999) (lf 3473791))) (node (node (node (lf 9887652997286160605188) (lf 11274936360) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8781505959783715651750) (lf 1794139) (lf 141304224768237)) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (lf 1126004372998078634) (lf 141302345490641) (lf 3195173)) (node (lf 14966579351) (lf 8412670172895966150788) (lf 66527500738633) (lf 3375461)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 1657385143260479536) (lf 1597447)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 92919941079177) (lf 5704933397) (lf 2056403)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 51132995575837) (lf 3162371)) (node (node (lf 828750302635278472) (lf 13893173320) (lf 828750302635278472) (lf 828750302635278472)) (lf 516151) (lf 1876069) (lf 3359031)) (node (lf 1008894837821505680) (lf 1044949476249747592) (lf 109412288176133265261609002) (lf 3457393))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 6376054807) (lf 16712130775)) (node (node (lf 14026940553) (lf 16643981364) (lf 14026940553) (lf 14026940553)) (lf 11437512780695877238806) (lf 139103053717661) (lf 3227913)) (node (node (lf 1286173) (lf 15435874383) (lf 1286173) (lf 1286173)) (lf 565315) (lf 1062977070777794724) (lf 3178821)) (node (lf 29139809902597) (lf 1925339) (lf 110016824868412175078228012) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 123155772080156) (lf 110510650499205) (lf 110510650499205)) (lf 1062946280693858444) (lf 5839069209) (lf 1024123)) (node (node (lf 46730922074117) (lf 13087752250) (lf 46730922074117) (lf 46730922074117)) (lf 136901614297257) (lf 1008928926708908190) (lf 3375385)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 112713432342661) (lf 7047274597) (lf 3260753)) (node (lf 1026915284316102818) (lf 663631) (lf 909359) (lf 10201653272))) (node (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 3288703017) (lf 14832853203) (lf 140754468946156)) (node (node (lf 118208171548823) (lf 1695939) (lf 118208171548823) (lf 118208171548823)) (lf 9224227823600260169882) (lf 1153045214564942032) (lf 3227943)) (node (lf 2214846489) (lf 127008023060679) (lf 8121032745) (lf 3539301)) (node (lf 100617059377319) (lf 123709085524113) (lf 1007735) (lf 647175))))) (node (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (lf 127005875298467) (lf 5839167571) (lf 1007699)) (node (node (lf 385041) (lf 11543150636) (lf 385041) (lf 385041)) (lf 401425) (lf 14967070875) (lf 7449862207)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 434221) (lf 6913040483) (lf 3424553)) (node (lf 53328528744465) (lf 44535120437257) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 2483134469) (lf 10200973336) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 12544200348022960848916) (lf 1126035161941164210)) (node (node (lf 927837191354318982) (lf 12482723892) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824099) (lf 139103053766869) (lf 3260675)) (node (node (lf 101165808427144) (lf 126457259802696) (lf 101165808427144) (lf 101165808427144)) (lf 4228341791) (lf 13134568226422340206660) (lf 3522871)) (node (lf 11208532131) (lf 876623) (lf 16846282987) (lf 3391859))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 97318390292645) (lf 1108003719927611542) (lf 2039929)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 101717107859607) (lf 1826911) (lf 3260687)) (node (node (lf 121506572230797) (lf 16913129596) (lf 121506572230797) (lf 121506572230797)) (lf 1630403) (lf 108203214782563847118569510) (lf 3293511)) (node (lf 88253503491431971867082756) (lf 100344827939109294114897932) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 94569274638376) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 8120868937) (lf 16980599003)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 136351858360472) (lf 6510338081) (lf 3195163)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 117111747289221) (lf 7047274569) (lf 3359067)) (node (lf 56627600613411) (lf 1695943) (lf 131407344681134) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 14698586323) (lf 679987)) (node (node (lf 647199) (lf 13087637548) (lf 647199) (lf 647199)) (lf 1466419) (lf 53332555817045) (lf 1720442135247568958)) (node (node (lf 18143619768329) (lf 15435874371) (lf 18143619768329) (lf 18143619768329)) (lf 1024045) (lf 15504023779) (lf 3195179)) (node (lf 88521357631641) (lf 128107132035271) (lf 136904835899593) (lf 3178861))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 14295908548) (lf 8121147447)) (node (node (lf 5435957257) (lf 647220) (lf 5435957257) (lf 5435957257)) (lf 3557187605) (lf 139103322218709) (lf 3416479)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3375425)) (node (lf 8338730055520019054755) (lf 1679555) (lf 1941613) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577765) (lf 5839167561) (lf 141303956185273)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 7010591510958326464662) (lf 6376087639) (lf 3490065)) (node (node (lf 120957017759898) (lf 126458065109076) (lf 120957017759898) (lf 120957017759898)) (lf 55531042054213) (lf 9076870068535266394310) (lf 3244363)) (node (lf 125905424130211) (lf 14832738501) (lf 1135037413930598572) (lf 3383707))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 6510157849) (lf 2072701)) (node (node (lf 47832446984211) (lf 136351925076026) (lf 47832446984211) (lf 47832446984211)) (lf 138001528610971) (lf 12986944728738600452128) (lf 3244321)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 7822338331541218279556) (lf 8121032805) (lf 3342687)) (node (lf 56628540137507) (lf 6510223437) (lf 7449747505) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 14698569875) (lf 2023635)) (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 68725987057741) (lf 141304157634784)) (node (node (lf 101715631349911) (lf 16912449603) (lf 101715631349911) (lf 101715631349911)) (lf 11658900732827557789724) (lf 15504007331) (lf 3424565)) (node (lf 123705863938201) (lf 936859236700815496) (lf 1049465172316979368) (lf 3375473))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 6376054867) (lf 7986798647)) (node (node (lf 10805715085) (lf 15033172020) (lf 10805715085) (lf 10805715085)) (lf 11437260579116744491030) (lf 139103322218653) (lf 3383707)) (node (node (lf 120409073901723) (lf 15034081376) (lf 120409073901723) (lf 120409073901723)) (lf 516129) (lf 1062977070778040484) (lf 3506497)) (node (lf 55528894275619) (lf 1925327) (lf 7315693645) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 13892812828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707655931444491223180) (lf 8120967255) (lf 136905708339384)) (node (node (lf 46731190509587) (lf 136351656640566) (lf 46731190509587) (lf 46731190509587)) (lf 9076653869361651826838) (lf 123710025195735) (lf 3227927)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3178833)) (node (lf 125905424130181) (lf 14832738445) (lf 7449960551) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 13892911144) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 6376104027) (lf 141304224768221)) (node (node (lf 100615582834835) (lf 647235) (lf 100615582834835) (lf 100615582834835)) (lf 1126004372998078618) (lf 141302345490593) (lf 3227941)) (node (lf 14966841503) (lf 1630279) (lf 66527500738601) (lf 3391845)) (node (lf 88859811120685952352403462) (lf 101553310987325458780586000) (lf 1657385143260282928) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 46734814781461) (lf 2056371)) (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 105181121531399715726917660) (lf 3187075)) (node (node (lf 87971199107208) (lf 116561655005256) (lf 87971199107208) (lf 87971199107208)) (lf 516143) (lf 59930162520133) (lf 3408183)) (node (lf 1008894837821472912) (lf 1044949476249731208) (lf 16040960235) (lf 3482023))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 52232641372183) (lf 16712130743)) (node (node (lf 11879587985) (lf 16912449588) (lf 11879587985) (lf 11879587985)) (lf 11437512784544503480342) (lf 139103053652125) (lf 3178765)) (node (node (lf 6241361947) (lf 15436734566) (lf 6241361947) (lf 6241361947)) (lf 581699) (lf 1892455) (lf 3227973)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 139104127639781) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 8120885273) (lf 1007723)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 136901614297241) (lf 1004422578034032798) (lf 3408153)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 125908377215173) (lf 66527500755045) (lf 3342673)) (node (lf 1026915284316102788) (lf 647239) (lf 7449960551) (lf 10469212167))) (node (node (node (lf 95118293049477) (lf 125355600674856) (lf 95118293049477) (lf 95118293049477)) (lf 401453) (lf 16846135515) (lf 140754468946140)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 483381) (lf 1013431976714698912) (lf 3309863)) (node (lf 6509830175) (lf 7896134315035445444742) (lf 7047028777) (lf 3359079)) (node (lf 127005338443943) (lf 941365585509941392) (lf 974947) (lf 1695751))))) (node (node (node (node (node (lf 548883) (lf 14362001415) (lf 548883) (lf 548883)) (lf 127005875364007) (lf 6107603027) (lf 1007667)) (node (node (lf 647185) (lf 100067101294636) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 14698569883) (lf 1720442135784570974)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 434205) (lf 7181475939) (lf 3457321)) (node (lf 6509830169) (lf 5436416009) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 121510330785989) (lf 2023543)) (node (node (lf 1187857) (lf 548916) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 121510733455517) (lf 3293443)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 4228309039) (lf 13134568226422340206628) (lf 3277117)) (node (lf 15235063971) (lf 745539) (lf 16040943787) (lf 3424627))) (node (node (node (lf 1122313) (lf 10469408796) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 1108007568553853078) (lf 206716307161192)) (node (node (lf 1543675923) (lf 12214460470) (lf 1543675923) (lf 1543675923)) (lf 135802102669463) (lf 6510338139) (lf 3293455)) (node (node (lf 121506840682637) (lf 117661971955796) (lf 121506840682637) (lf 121506840682637)) (lf 1728707) (lf 131407277777095) (lf 3342663)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 130307497500845) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 11274715176) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 5704851481) (lf 16980598971)) (node (node (lf 30238247673875) (lf 123157785346106) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 53332689952801) (lf 3359007)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 125907840311429) (lf 7047274537) (lf 3178845)) (node (lf 30239724216359) (lf 1827023) (lf 131407076245678) (lf 425991)))) (node (node (node (node (lf 1335429) (lf 15301640199) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 14295916691) (lf 13651140118577370775602)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (lf 3691421747) (lf 68725987057755) (lf 1720439936224313406)) (node (node (lf 2214797335) (lf 15436636262) (lf 2214797335) (lf 2214797335)) (lf 1024029) (lf 15772459235) (lf 3309867)) (node (lf 123705863954589) (lf 128106595147913) (lf 136904835899561) (lf 3195245))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 10994520702001000833058) (lf 120960574963908) (lf 974951)) (node (node (lf 5436088337) (lf 1695796) (lf 5436088337) (lf 5436088337)) (lf 3557072917) (lf 123709890928797) (lf 3449251)) (node (node (lf 102814874558611) (lf 14362001487) (lf 102814874558611) (lf 102814874558611)) (lf 105015844126878) (lf 128108474425541) (lf 3408193)) (node (lf 1351717) (lf 1794253) (lf 7315742821) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 13087506460) (lf 40134926016521) (lf 40134926016521)) (lf 130303739076749) (lf 8120885333) (lf 140754200477928)) (node (node (lf 945853788618670227) (lf 123157516910646) (lf 945853788618670227) (lf 945853788618670227)) (lf 9076653869361651925158) (lf 6376087583) (lf 3522835)) (node (node (lf 990879889489084556) (lf 136353669906516) (lf 990879889489084556) (lf 990879889489084556)) (lf 55531042086981) (lf 9076870068535266394278) (lf 3293515)) (node (lf 125905692565667) (lf 15906480325) (lf 1067481769849749676) (lf 3408255))) (node (node (node (lf 15944059559941) (lf 13087604776) (lf 15944059559941) (lf 15944059559941)) (lf 16040452263) (lf 8120967193) (lf 8389501021)) (node (node (lf 47832447049751) (lf 138550948364346) (lf 47832447049751) (lf 47832447049751)) (lf 102816351084699) (lf 123710025212113) (lf 3277089)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 8412634141899923931268) (lf 7047258185) (lf 3490145)) (node (lf 56628540203047) (lf 6510223433) (lf 7315529777) (lf 12482723847)))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 53332555702301) (lf 17249042656)) (node (node (lf 101715094462601) (lf 16913031292) (lf 101715094462601) (lf 101715094462601)) (lf 1564735) (lf 15772442787) (lf 3473717)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 1117020815994978472) (lf 3408241))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 5839151175) (lf 7986667575)) (node (node (lf 10805715081) (lf 15301640244) (lf 10805715081) (lf 10805715081)) (lf 11437512784544503578662) (lf 139103053717709) (lf 3178761)) (node (node (lf 981871590655615122) (lf 15301640271) (lf 981871590655615122) (lf 981871590655615122)) (lf 401441) (lf 1044961022799544484) (lf 3522881)) (node (lf 29140078370853) (lf 1794243) (lf 7315693613) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907596) (lf 6510272537) (lf 140754200363192)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 9076653868811560468630) (lf 123710025162911) (lf 3277079)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 117111747322053) (lf 9076870067985174806694) (lf 3211601)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 909419) (lf 3539327))) (node (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (lf 401455) (lf 104576584825608357357961242) (lf 141304224653533)) (node (node (lf 118207768879251) (lf 1695811) (lf 118207768879251) (lf 118207768879251)) (lf 1126004372998013082) (lf 141302345474257) (lf 3309861)) (node (lf 1318945) (lf 56630687899719) (lf 57731139051561) (lf 3424613)) (node (lf 100616656707747) (lf 123709085556937) (lf 1657385142991847472) (lf 13422362631)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 101716168335497) (lf 6241820741) (lf 1859795)) (node (node (lf 1433759) (lf 136350985551916) (lf 1433759) (lf 1433759)) (lf 12550856883) (lf 123709890978005) (lf 3195139)) (node (node (lf 101165808427158) (lf 117661166649416) (lf 101165808427158) (lf 101165808427158)) (lf 516127) (lf 59930162520101) (lf 3424567)) (node (lf 1335331) (lf 647245) (lf 15906726115) (lf 3506545))) (node (node (node (lf 1122439) (lf 136349643374616) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 1108007568553951430) (lf 16577781975)) (node (node (lf 14027071633) (lf 102266795671606) (lf 14027071633) (lf 14027071633)) (lf 101717107957927) (lf 9298167940976811344076) (lf 3162383)) (node (node (lf 2214830101) (lf 16643981391) (lf 2214830101) (lf 2214830101)) (lf 680003) (lf 108203214782563847118798918) (lf 3162439)) (node (lf 55528088969221) (lf 1679437) (lf 130307900350637) (lf 3375485))) (node (node (node (lf 110511187370117) (lf 126454307012636) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 6510256201) (lf 1007707)) (node (node (lf 46731190509573) (lf 12482895930) (lf 46731190509573) (lf 46731190509573)) (lf 136901614182553) (lf 1843297) (lf 3473689)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 117111478853765) (lf 57731273498697) (lf 3375445)) (node (lf 1368103) (lf 778319) (lf 7449927727) (lf 10470088732))) (node (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 3288670225) (lf 14832853147) (lf 139105000063196)) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (lf 483373) (lf 9445746397716005126304) (lf 3326247)) (node (lf 2214830097) (lf 8486430125394151096454) (lf 66527500509225) (lf 3408231)) (node (lf 127005875314855) (lf 1008921229322190992) (lf 974931) (lf 1105999))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 5704933395) (lf 811091)) (node (node (lf 253959) (lf 102266124582956) (lf 253959) (lf 253959)) (lf 97318390276241) (lf 9224371956933029675162) (lf 1720442135784570942)) (node (node (lf 7896026205551422750854) (lf 15301640259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1024053) (lf 6778806307) (lf 3506473)) (node (lf 6509830161) (lf 128106595147973) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (lf 8560118005452542083208) (lf 120960574963908) (lf 991351)) (node (node (lf 2214731785) (lf 1597492) (lf 2214731785) (lf 2214731785)) (lf 837769598262853778) (lf 139103053766813) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 138551887888456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228309023) (lf 13134550210374361710628) (lf 3326269)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 15772442795) (lf 3473779))) (node (node (node (lf 22541129293829) (lf 100066027552796) (lf 22541129293829) (lf 22541129293829)) (lf 130303739125925) (lf 9076798001593970114710) (lf 141303956300009)) (node (node (lf 82814444134824463330082835) (lf 13893025846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 6510338135) (lf 3326223)) (node (node (lf 87971467575436) (lf 123159530176596) (lf 87971467575436) (lf 87971467575436)) (lf 1859779) (lf 128108608413863) (lf 3162443)) (node (lf 88255274414894044026257412) (lf 14832771277) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 100066832859176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226795) (lf 8120868889) (lf 16846250171)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 105015911276715) (lf 6510321697) (lf 3178785)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 125908377182341) (lf 66527500755017) (lf 3211615)) (node (lf 56628003282983) (lf 1958095) (lf 7449976881) (lf 1105972)))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 14698602707) (lf 2056439)) (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 2214797321) (lf 16643981379) (lf 2214797321) (lf 2214797321)) (lf 8389042205) (lf 15369789603) (lf 3375413)) (node (lf 123705863954585) (lf 128107132035269) (lf 128108474212521) (lf 3309933))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 96218878664867) (lf 14765695172) (lf 974935)) (node (node (lf 82209907429036952849055752) (lf 14227767348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387137825643986964) (lf 139103322218701) (lf 3482023)) (node (node (lf 120409073885339) (lf 14362992726) (lf 120409073885339) (lf 120409073885339)) (lf 105015575691422) (lf 130307766132933) (lf 3440961)) (node (lf 29139809902627) (lf 1925325) (lf 8389501035) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 792728653582860428) (lf 5839167513) (lf 1153058410315186360)) (node (node (lf 29138736029715) (lf 125356540198966) (lf 29138736029715) (lf 29138736029715)) (lf 9076653869361651925142) (lf 6376054815) (lf 3178773)) (node (node (lf 120956816408716) (lf 138552693194836) (lf 120956816408716) (lf 120956816408716)) (lf 55531042021381) (lf 8781695141208057757862) (lf 3342667)) (node (lf 95119098552453) (lf 13758931085) (lf 1135037413527748780) (lf 3441023))) (node (node (node (lf 42333143965709) (lf 109962437656616) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 8120770585) (lf 1711436586065690716)) (node (node (lf 84023517438318590189256710) (lf 13422362691) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855786745484361882) (lf 141302345490653) (lf 3326241)) (node (lf 12819095703) (lf 8412670170696942895236) (lf 7047258153) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 5436416017) (lf 1657385143260479568) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 1744981) (lf 2056419)) (node (node (lf 1695889) (lf 123156845821996) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 68725718556749) (lf 17249009888)) (node (node (lf 101715631349897) (lf 13422420040) (lf 101715631349897) (lf 101715631349897)) (lf 516155) (lf 8634112179769926238370) (lf 3522869)) (node (lf 123705863905425) (lf 1044945627757707400) (lf 1925227) (lf 3441009))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 6376054855) (lf 16712130791)) (node (node (lf 11879456905) (lf 15435874356) (lf 11879456905) (lf 11879456905)) (lf 11437512784544503578646) (lf 121510330736797) (lf 3211529)) (node (node (lf 981886983952621714) (lf 15302516836) (lf 981886983952621714) (lf 981886983952621714)) (lf 175926021586976) (lf 1062975421309026468) (lf 3547567)) (node (lf 55528357437477) (lf 1925315) (lf 8389501005) (lf 3539321))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 1062944631225090188) (lf 8120885321) (lf 2056315)) (node (node (lf 29138736029701) (lf 12482797626) (lf 29138736029701) (lf 29138736029701)) (lf 101717107875993) (lf 122610245099679) (lf 3326231)) (node (node (lf 4228128799) (lf 136353804124246) (lf 4228128799) (lf 4228128799)) (lf 125907840344261) (lf 1908841) (lf 3244369)) (node (lf 774711505958748292) (lf 1695823) (lf 909415) (lf 10200743943))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 3288703017) (lf 14967087323) (lf 1153060609606910172)) (node (node (lf 100615985504407) (lf 1597519) (lf 100615985504407) (lf 100615985504407)) (lf 1126002723126591642) (lf 141302345375905) (lf 3211559)) (node (lf 2214846493) (lf 98530627489893313900199942) (lf 8121032777) (lf 3457381)) (node (lf 127004935774371) (lf 123709085556881) (lf 1657384043480219696) (lf 13422878792)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 128104447402121) (lf 6241820693) (lf 1859763)) (node (node (lf 1695903) (lf 138550008840236) (lf 1695903) (lf 1695903)) (lf 12282388643) (lf 139103322218715) (lf 3227907)) (node (node (lf 101165338640520) (lf 123158724870216) (lf 101165338640520) (lf 101165338640520)) (lf 4228341815) (lf 55531981545509) (lf 3473719)) (node (lf 2617548835) (lf 745549) (lf 15906726059) (lf 3539313))) (node (node (node (lf 1237127) (lf 138548666662936) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 999917328870719638) (lf 16577781943)) (node (node (lf 14027202705) (lf 12214362166) (lf 14027202705) (lf 14027202705)) (lf 105015777091751) (lf 8265136760400524181660) (lf 3211535)) (node (node (lf 6241394717) (lf 16644694136) (lf 6241394717) (lf 6241394717)) (lf 811075) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 55528894341157) (lf 5436448837) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 136349911810076) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 8120967253) (lf 1007675)) (node (node (lf 46732801122309) (lf 13893058618) (lf 46732801122309) (lf 46732801122309)) (lf 101717040758936) (lf 6510338141) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907571875973) (lf 57731273498665) (lf 3391829)) (node (lf 25841275035683) (lf 909391) (lf 131407411994799) (lf 11274616839))) (node (node (node (lf 112711552966797) (lf 136350717116456) (lf 112711552966797) (lf 112711552966797)) (lf 401449) (lf 14967070931) (lf 140754468831452)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 483357) (lf 1153045214430625952) (lf 3375401)) (node (lf 6509830173) (lf 8486466157489704943750) (lf 136904835916005) (lf 3424615)) (node (lf 100617059360931) (lf 1008921229322158224) (lf 974899) (lf 1695879))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c2994ae7839208cc1274ae5846606aa571c6590d112b8603b819102a11cee3d5873a95bf17d43d8c7b10f661e5a35cc7ab0d712b762218445081e136256dc9930dfd1d3e3a783a695b31a543284ad7837615bc10a4ad58a06157c5468ab50a492b4e2d5867c95a3184c2134acf897210a2566c4ad085d282e16882cf04d6282a565c591159301941cb4ac781ce03943504ac58376285a504c34b15651c165048704943f0774109463581d218d415b47778b1a14d2370c66f143e1dda358c6b10dc11afe35f808e95870dd44c1c5030a791ace359863501d2260a560c5850c992afe03f82568d5f1abc3824abd811e1d4c3dc86bc9577171c54f4ab983fa0b32381c7b30e05263610a8337131a1c0a55bc0ff05a11d2e3a583a6956b1dcc3804ab38a06148a558c0fb08852abe1a5856d0a552ab60228214826f032409b4aab81f60b3a554c31505992a9e2c5864c954b03ec16b82ce954701fc0a84aa183ea0b3254fc07f04b104de0b481368dbf1dbc36f4a9d846a095a4d2c18f13492a6e07d82d09533142c31e83790b02154254bc6370b0a29ea54ac63303d20ad2549c03700720ae2548c63f0c82252c2268954951b157c0f48210951715fc2a646cf8c460be420581690269076e2518a8c83b3076400681da8d3311f409a42278b1a074c11340e1800e038434c87b90d9d2a26285835b0b0214d2276c74709da15dc4274a2583a60d9c29a44ed8e8e2a2442c8a8b144a13b442b4a8f89a6103c21e44ed8c7a0de42ab8853109a1f742b5857910b62104285855103ee07ec276885508ce20740328399072e0fe41af80a300361354208843c89db10244d5835b084e13b41c84a259516155c42687dd089a21542b5857910b62104285835b144a074c29a4a8d8816109a545c56110b9168e2d1862295131d1c2bb884f0ac2217422f846d08a6215440e88570812155c42687dd06f218f451380f5150e006c289855103ee068c4208a050ae6216a543c05d06ba0e5a3a3c6270c891a6e34d8747074d2a1607d837908852a0e2eb84c70d152a0614183f10bed29fe1bf858906f529f62cd85e304de09a41784a7b86f2289c30e855094f318c418c85d70aca25ea346c0a9014e0cda0b6c16d09061362345c68d0bf21a2a53bc5ff0c0a1a2253ac8b9037625923b0c7b30ec129ce318831f056d29c653380a314df04ac19582f294cf08c45334a6d860e2202535c35b0a6129a62eb85ee888f0de422349ed825a27b23a4c749074d299e19482f094cb18642204a638d2e19ea530c23305ed297e25c8a5d881210a252dc19302351aa6354874e94b3131c3444a3b85e60bdc0b28a3a94af0a140514a5583f20ca41654a5385ba164432a4a519152293e182884e949b18742144a4b87ea13fa512c58f1449292618182fb110d278e11481a304551dee4f1877a93ef27dc19b4a47860e20fa522c63b0ca5290e1818307113d290615282a3003528fe45c8a3d860e25b251dc267014528e60e58226946f0c0c44e4a238086288a4c0c62b130128d62858530930319144c08a169467170c2994a31879a0f2c33b4a2f83fa089a516ca07072e0e641ab83fc94571ddc32286af0f6928a618c8734944f0de431e8442944b0d6c50281cb003610342154a238ca6288631b863906fd286e50d89fe943f1e6c3e24a1d83ea0a7c1684a1b87320e5c1aa83fc943319941794a17851a0aba50ac5030ab6149a509c01b14230d041a18396941f18541694a0d84c2282e0b280a294131abc38a4a0787c20f8c1cc4a0586b6267429a4a038f2a1dce3e087729403102c21449ff87320e5c1e28370933b187421547358ad60cdc39a899d0c8927f61bc85508dc71eec37146ab8ee61aac396833693f719944fcc5c30cf127de388872c8e171eec38549f58ab6191247ec8fd003527ce347865493e3158432249ef900624ac05149ed881a03323bac7b30ee9236646c87ef003527ae31d865093d318dc2bf864c93cf263c37f49e58c7219424f1c7cb0f251c6618f86888db31c643e586d893c3023c1d386bf13bf1eec3a444c1877213024eec2cd05a205bc08249db895a10a24ecc4b90cf5275e25584288edb1dbc3b649d58812110a4e9c7bf0f2927462f88685139f27243c949af866e1f264d787c8939b271429f477f8f661dfa391c6b10e45272e3b889c98f961f224e3c27f066d27163bf87b30f9d270e332862293831ecc3d849bf8a16160c2a649bd82d2032408149bb8bae17c24dcc4c30d0926de2048440936b12e433e49b38f9e1c763d9871c9363061419b49af8f961caa4d6c45b12391c5e35887169357102421e49a9881a10a24d3c1ad045526960cb80a28f431e8430649a3811e014c35e87b90d6926863a286c7811e1aa4363499f80ee028a4cec6b10f6d1efe3e087be93370b6c3284999931e1eb24cbc4130c4526563b889938f961dea4c8c72b131f1f2c38c498d8f661cba350c007011e1a743dd86be8d3f001c350869e93171e6c3bb49898d621cd23afc7c10ebd261e1a68713800e0e9c34f87ab0e951ab63568712930b1efc3e087ae93071c6415b49818f5e1c463e0871092ff0ba412a497d832a063405143b7876e006a4bdc1e90a7e182415a497992f2114c234891c92f3254422b891e92ef114c236883492eb2514229894692e71584468497186b6109a4b7c56b119d) (ReplayFast.packedGroup 6 0x5c3d24b7588c223925b9c37907252dc633d867f0cc2198c2e38b6f8032005c46c4b6d8032005c3c44b6b85fe21525b4c67b0cfe198433185c70fb300643ec4a9d83ca2a725b3c019002e1e8a54ec1e115392d962fb87030f2d2d8e2c2885c96c316ac2924b5996b2210c17e884896bf18dc31c895496bb15fc2858b5b8a6a14cc1e6836a96b30bfc184888696af038c0ee8a9696ab18c415a4b5392b615cc43c4b5182d203240834b4f80ee093a5a6c61908512b1e14e8233039207d40d5861105a20b3407b832901460184143822294ab03cc436811914aa018405145c986ce00bc2e4825894e708cc59d8018945b0a945918016944724cc2368830921324244994a21923211a44994a1b87f20302508c7a508b61e424d6c01b08da1e9248ac97712a2116c41b49118e221c6a486c669090d2426229892e920b24144d6882c920b115c23788349203240441b846f123d24062368469105923f621f84410c7a0df247cc50d0c4523de15282a3076923c612482470061230614882930d3d229e1e883cd0859222e095832b05dd21b6152840d01e204c4066484d85460bda415c6190855200e310842c8ffb21040dd885a8fe70a3415b47f1851a0ad23f1c2a505ed153e2a786110aa51f764958233046a003c3ecc0170f711f2e1a0842c8ed308c4119876901451f065168a108f770f8c511401b9016006a3d3c81b0f4d1e963ec87a48f47205c3d1479b8fd61e6a3ccc7e70f311ee640188fc8f23201c3c8478d90261e323c4c7dd0f111e1e40787868f0b1f843c247818fc61e023b7c7f70edd1ece1f18a7287771ffc1dd47638ffa1d8a394c0330e510d0e02183428f5709bc50d47a987c628821bfc3e306fd0dee1f1837a86fb0f8c1be47698ffe1da21bbc3db06760dda1ddc7f30775006600c83ba801f003c1dd4017802e0eea00dc90500351e9e48a801a8f4b20ac00d47a39222006a3cdc8c100351e66453801a8f23240400d478d921a006a3c4c84d00351e1e484801a8f0b21b400d47819116006a3b7c8f100351da647c801a8ec723dc00d47298fe2006a1dac3b500350d0e1a1801a868b0d1400d43ab8756006a1a0c34100350d1e1a3801a8d4f1ca435347278e521c9a37ec7290df91b5e39486d6874f1da41d3408f8ed2023a003c769000d1d0e3b487428d471e4435147598f221d6237cc7ab0df11bce3d586f28da71eac36947418f561d023a4c7bb0e911a763dd869c8e7b1eec3c646bd8f721af239bc7b90e79031e39b80c68e131cdc38446cd8f661b32365c7c10d951b163e086c48d831dbc36046c98f361b22057c79b015d1d463cd87988e9b1e6c3c045998f96166223ac7cb08e9057e3e5815e8c1b1e9c30646e58f521832366c7a50c191b2e3d1860c8b331e142cc46c98f121662362c7870b3111d63b1847487871d441e143a78e9a0e9a0afc6e502bd031e36680c6815f1b2405746c18d9602ba047c6c5011d1af635e808e8d4b1b0404740078d4a001a351c6a3000d1a9e35380069437166c2f14a119422286a23dc3b508f52a7601b8ac694e30a745384a7d87ce29f24ffca1113fd268e01a89a294f718f453d4a238686288a4fac62913e929fe2df8a9c94e70d0c53f4a67853a299a52ac29d14a9290614a8a7283e700e40f941ef807207ba0f8c03903e10d4e19c835289a30f74268435186720d42029c03500a5014601a805086ef00ec1bb43f387b20fca077c03701dd0bd61f082f494430d0c510436b86820daa034c03d00d1019e01e806687f70f841fd43ff87c20ffa1fec3e107f9041601f8104820f00fc0834103807e040a104c0410411081e0208206841701041054975948225d226cc3e509b110561a2841486d30d041b4436d86820db21b7c34106dd17861f385e08bc70f9c2f145e587ce179228bc3470a2d136e1f284da86ff0d0c1bf437b86860dea1bec34306f905b61f2816c937b00fc4de4b4787ca0f845a34b4b8bae2d26281853e959318f41bc854a93bf0de456446c38d86023a3b3c3a713be1d9a34ec69d000d015e02b8222968f13ec4994b458c7e188a354c3a70d521bf2506c0bb14192d0e17182cc9683149430482ae967f0a1c05147a18f961e8259ec23305e12cee33382f0967327243d64b3785d2093a59ac4c308792cce226846710692cc63208101059d0f4e1e883d304a92cbe01f803d02312cb60e78222965703ec21f4b29855a2ab40914aed91be2bb2593c5790e8d2c9614e8b238cce08d417849858cb21d1c4c2866e9643207c0dd8838963f133c26589e08ddf0e9c35486ee963b17442f746e78dce023a58dc46308be247a373c6bd0f721b9a222c0f909aa10fe21f861308891bc63dd86f0963318f41bc84448e731a6c39c4b1781c6011408d4b1583ba07a454c889a8d871e443614b138876150217ac3c707f90bbe17a861b05dd2c4622f8467106d2c3e0dd8898961b0a3454a4a4188be11344a8447b88fa11ec0a3807b148111ee23d847d05e52c2e47284c711c52c2603b814686e30d041b84b07807e00f43ee8a5b0fb12c16157870504212c0e03d81cf04ad106e303841b0a4d2c0607a844095ff03ec2204afd8ac215dc4914afb88ee10f257cc1fd153220e257bc621088126e62e889b895eb06fc0da887a95e715e43224af18a16152a577c0e308812bb63f780a295d7038c261844095d3)) (q (ReplayFast.packedGroup 6 0x2d62658c709175932be34788df0cf219fc3318661095e2dba656c66116dd32ae3478c688573237c25182b899532a544c88336991f159413f85d7191d321e2eb8c86994f12ac347867a994b09fc5d64ca3839a07541db4ca18d2a27a264fc50b0aa12a4e07184c311f90cf63108428857312d45b7415b931e0cf454982b9056a1a8c0ad86d501dd327618088a298df0c046374c9b8ea21cc264cc2fb1175325e31c89aa8e7f1a7439f8376847b099411e41c183820aba64acc930f4e2cf61518b3c99270a9409682f2847b069c11e4c91851a0c6415b4c8f8c5a07a418c8c8e991b323419b4c8f866e14fc646c74d0e612aa60ee8aa899170ddc3a0874a934314fc29e81e71341322618288ba8e2716cc2d68712934326841bb4c8783d22a542a1874d0e3d321641583cb1699320e30286869903190407d89d498ff08ec0d54c7d853e0a841a04c7b852e0a6434e4c798cb2175c3168c778d0a31d64e785ee98e707a41094c718ea217da637c307114531b631784c70d0931ae31b85510a9609b6136820698d318e43264c67939e17d2632c63917b1318e07f8411144d31864548585116d317e14a831f152a26cc5ed4c5d923e0de44a84c5b91ce2a6446d4c5980ee054214dc29b080e1b2a62bc74b0a0e1a7a62ac7db10962782267c74b0e822784267837698a718fc28982030a9930ae24b85b70cdd0d4e615835298a31d4c1f94c4f87b20f7c2f741b18a0e06c2626c50b0b0214ca622c935120e20344f04c23984621a25bac40f0c45111e31e84468ba7174c29e4a9d856a2a7415b432796ea0c9c622894e989706043524c498a1e0d1a623c50f0a6d3116233883e988701240de8214988301ec0184c3f842a067c1094c3d809630ee0f98212984b30446128c398b661d22618c1f3042109762f885f704ba2af655e83f296d717c43b2c5d10b51126e3b2849a96d3250c00c800f002e1e9a193cb75064e23845b58b6896f7130c3444b6992562da45bd4b6b8af22daa5c2c6630fb12dae4708b8511c22dec33e86610cc623845b58aa30fb12e162d58b848fb324ac3ec4b858c4e19143d689c90f6a1d4432f8643062e09fc34b86890bee2dde26183e909f50c9e1938c31104e20c45bb8b84986f19843318ba8986b171c2df8ba8864f2dd461a8c36864b0c9c19286be836306c42924c3788ce209a61acb75186230d25dec5f7177a0fc435f4c35862e197c31386430af209fc34b86450f5a1ed44e48751183a1a2441d84c308c62ccc27d882d06f218f41f4843d0bee18645694c338422007c1094c3188ce2dd2617c3d907be17d2616c345068e188a615c049004a0852614c63d0b022f2a245c5c30cf90a0626e86968307060c1404475880a122c26284748647197c0ae832282af055c0ac8688984f0f7c1ee8684867b0cf419f87a08503012c14083f10d812ef62fb85f107d62ef2190c65f064217643434c25982214ac1a68748983f21cc60f4c2385f62192366c6cd0f9d308618b8688983f003c00c80170f09307618b8bda96eb2dd460dcba11175306637c81f296eb2dd460bcc1311d530562eb862d0d09304e17d88b8982316b42828524981f17d4272868a981b17542d685f086470c8c3444c0b86ae160429849d18aca175c4e84c098a4a084428081dd0a99301e04e8093051130164e785f0980719842dd867c96eb2dd4600cb8d11c11f6600787d8971b0bec45747398e720d425bacbc916ea2e325ffc1dd01c60b525fec55512752db60078b6c961f06d45874b9f809e2b5a5bacb7505f62e7a5f2cbe508852dd634782fb16e92fee39589c90d1523063a088c106ee0abc29e874d0e292fe618d831d0d492fde46f85c30cfa185c33086630a622dbc1ab8bf588d6236a5f9c5030abe14925c6cb8d17072e0c4514bf18b8216ec5d44bef8b6617da5f6c65f062e29625d4c8ad17512e9e0db852497072e0c456867b0cc6198433f8b890b8e2e9a5f5c8c70032003c00b879a97d318e45604be7940617c25f2c10117c7136421e4b8d971a2f225f0c26b04112f7e285857f0a652f762bf865297b7197c5dc4bd98b16194a5ebc6170c3215445eac2c308852f4e2bf850b17760de454c854b00820b0c1028203144e178c20883b70b360d7c2984bd188c223325e7c54b0aa209b42f14bcd842208540ee80450aa20e5c28083490a4d2f2e1bc850b1532152c13685e3040e166c0d185329793209c17d8822978f035406f8712978b0d2c2934bc387d213f25e0c7730f2a26ea5dfc5f714062aba5dec5d50e9129663178a58977716143294bb98c5a175c3434bb78c6607a42af85030a812ed6015815096df003c5b74bb387d217da5d8c5850a992d9e0078b66975f131426489e0975b013c2bd821496d32e245b44781801e1e025d5c0170f0d2ea600c8017001e1e625d3c019002e1e625d2c63103ca176415a8ba393661a1a5d0c2fb11d92e7e5248b7191be2dc25cec5b5155d2e6e23289269733118441f4b7197122dc25bbcb8916ed2e5e03d8150972b11844594b93889e13425c8c465123d2e362308b8c971f0fac4f04b8d8d1e22ca5c5c4c306e610fa5c4c67b0cfe198433185c7001d2e1e31b8ac0970b0bf44104781802e00643c04b8385fa220a5c0c3790a962dfe30e843c96fb220c17e88a296f70bf44494b7993ce08425bbc67b0cfe198433185c70032) (ReplayFast.packedGroup 6 0x23943238319117a0b6c4138b79149232cc3e7879706360c7421887ed11ae23742eb862d0bea17c41f883eb0f521af435287830f161c5c3848bcd17ee084410a81e300921a7c06788c097ef16ac182884914922dc4169864b195e239433588df035a06ec47385b917ee14e42cb83cb19712de65b888db134e33943238319117a1dd43818b7911d218b42eb877f0d5a32bc47282d305b6209c18e827f0862192c3f688dd14920c144248bcd1342012c56b846111ce238425c8bf6979b2dc4169864b0a02182428188e70b8614cc29881ad06b60abc06d88e08f5318b42eb83f107d626843008509175e1a12323cb7111b6269c672827f08620b4c324864b195e23943f688dd0c8e0b6c41389b10e561cb4397873113921dcc381875116f223a42eb862d17721a2c2fa860109921ea25bccb7104fe0b4c324864b06f2338c5e98bcd11cd191e13f820d11b61fb446e88bd0c620a34673817b030e321c66f87970f9e191c4748bcb11ce06ec60785d10a9e07745bc82b48c8f18c421885d70c8e2ee430089a0990f18c41b98379190e23a2673c28d0c6209fc654833711d21cbc1bc8cde99cb0b4c65788e510d20b744138cc116e20b4c16c88bd063218c46578649081232f41b9837911d2175c67287d10e9a14f418285031092239c25c897099cb0de447485d70c6233943c187230d162bac3f94cbd8812110c64b8171197933961b9837911d2175c66ecbb90c0214f24d3c2d3195e239447189a704fe21a416e8cda934f1fbc46d8cdd06fe238c6578b0b134d338e16988a305b221a465dc1bb1975269e5b8862f05a619243258caf11ca112422a88e1104e0b6c45188bd0632338c38e87f103ba0ae42a685d1134e1a2a15cc51105722932671c2d3195e239422a882705b622f418c844911c21cbc3cb87cf066e29640bf84e90cae21242fb8ce189722b4a66ecb7111c618bc6578b0b05a6192432588e519ba0b7416d8869114622f413f831919be1cbc3e7833715061a2c224817f11d2174447088490a9612e45264cdf863209fc381871d0eea1dfc3f88a7903ba23a42a8850b11ce06ec5e64cdd91ca336e22a8826966310fc2218add0c4205cc5984ccf8a160ebc2dd8bdf199e14c266cc5c319b1319e18d85d904ea319c3454bf58cb62fd266cc1d117bd335e18d8275066d33460d8822c991f10242134c8d8bae2ee4345865b175d2fd632e89e08f5309fc1f884e5191a2682339c5b313c1191e2eb86310f061dfc39187cf17721a2c30284c3056e10d6071843e85a732bc5b8864711ca194c21a82d30f5222f4318867311d2175c5fa8c8f11b611ac22e882719a22382647c5d70c62155c2c5859111ce21a4281827f03d2323c29f84e913261e4c2fa4cd1995e10244ea8c9701f232f2339cb71195e194c472857f0b0a236c22e88e1081210a466886730572002c00682a719ab14443114cd391460c144244cd1885610a425a836c998b10ac014811e8f5332bc5b886470ca610d416988e50fde1ea42c28cd111b611ac22e882711c203ec20488fd02e632f626c87c1894610a23d4c55711d2175c3168bf5198a1ea426188db0d1616443ea87d110d226243a8827f0f812fd647485570fde0dcc1be8cd30b1616443c188e710d22624281827f066e13a465e42d391ca0c5418c88bd19a223a42eb88e5062a0c6445e8cd111d218b418d831d0aae1fbc3f688d711ba0b4c3c98bf506e60df4669858b0b221dfc47388690f9e140c13f8cbd181a1384366865d0d092fd631684310aae1fb446b88dd198a130c3d488db0b16164447388690a0609fc2fa8c0d07e21b344d0865d0efe1f3c34247a988d611744138c8111c10b4e4728315063222f466888e90c5a0c6c18e85570fda235c46e89931392334c66284c30d0a180432d865d0a7e1b340ee87a905a609fc07d8869104e16445fa4cd391d2155c3f7837306fa14f42c5850311cd331621f8c9701f633144704cd18b0a236c235845d104e238407d8c810a8e0b4a3d4c6010bf2239465e853f06e6077416682d30c420a8414f80fb17ca10f446c882708ee118423588e111b60d7421344358aae23943f688d711ba238c585862f0892114447088db0b1616142c888e711d221a428185d704fe1ea445e89cd062a0c7418d84350fa231b432d865d0d9a17d43c989930a7e0774166862105420a7c46c8b8f86ba10aa366c3f1171d10d62eb85030c5e1d343a8853f0a7a17d460681dd086a0fc41f582cd13c20a2c32e86cd0d0927362eb8a83134f1f543e889890ea21f0619b84e90be91ea62eb862f063207a44e68a828c8f239446f87ef0c7618dc31c87a90c8e22f447488e306322a0c3ea87cd0fa21c8c3b9874d14f221a422a88270892114447088db15960194543834906b60e643e088e7017e156428189a70a4d2fce0dd8bf28f931f244d84ccf805e0daa5b8cb71114532b62d5867896e30c145248849195a16fc5b84cbd997a17d24c8c33713221fca666c3370f922a0a665c3ed0af617d2664c5b50be1331e33184a30cf53316230882696e3237c5b885c71971330e5b88886998311844704cbf88d6209a4cdc63b133532f63bd853c995b237c33f8679094e12ec6564cbb91ce06b40da8bdf0b86221a65cc4a716dd32de31b864c995f32bc3478b71196b221c659c303114532be65788df095e12cc24f8b6f0b7e))) (q (q (ReplayFast.packedGroup 6 0xf746944c5590a231525f2c64117c92b1e16b8ac697af19045eb4a73854629ca505caa11415291616c8a4499db160c67646478ab2191a6a4c62b0c89015e1438056941315745044cf799ee281a6a3c2d919d5351616c8a0e9563190455849a78c6e269a63fc2a318fd11d632e84749817142c6054c998602326255bc641156d1e06448878096df237c5b74b67927e2d9a67dc04119f5339e3338ce68f67010c3d9437f80860dfa1bec04306f923ae02488ea943701dc50d45d3880a101c35385d29a87069c10445d38e8a1d3c1bb85d29a83159413f82108dcb18d439186e4844f18445ad420b80b6089c115825f041534fe11a82f69a7b0d6c2154d3b893a12a400c4d398c26276a69bc8a908a222c269ac92108a2254a699c72f066d34c64a6840912ad090e2df867e80eb01d4005802f004e090c12382f301820f540a081349a5f05cc23f84d89a5b1844299405f8b1e0d7c02f8d0f0a7134ae15087a298eb31d43454057839e015a694c4c7098a322a64fc583193d349e2dd8678940716d40df8a0314d1277655089dc86f7010c1bd4d25853a07e419482cc9a47199433e4c718b5631c2690c621087906fe0df85b515d1347e23b8a5c9a3b18e43294d1b825a053a0b7c2d102de0b3268cc83f1a2f0c1c4114d15896e12940074d13885610a41e5836c954300fc02082d0844b089401382288ef70a7c55043958ef617c202fc05f06be0e520b4c8b71a0a22d2064c0c902d12b2631685d70b62156466085f1062a1e4c166899303ba340a4e9c5b1092217c44e9866e93730de456489b908793446316831b0bba1a1a687c3c907f9330632c85b1198134361e683709a1709ec44a4d0984f62262683c77315d134162d88ae8864b18c419286bf09921a22574c50315d1278e4f1820a8c9318b43244d038a06156429f4d019a02340c4a384551289340e230844f12a134064198837089220d267bc3a907c20f8c67b839082d305a40824cff853e080c1684cfd89e6047267dc54706f933e6006820899ef00a41b84cf590ea21e4224887699e70a7c1a14cf198ba20dc677c465128d2cfe1308b3e8b47168c2f14ab785422ada676c50b03a6072c1a1855096db214c5b642f9853a18dc285857f0aa22f3c2a582030cce166c2d2862317be14c417c80cb005e0d12675c637141f161c32942cb941e0b2a674c40913ad154e31e858906f2154a243c4010c062dec2434ce78cca19a45b44ce584ce09ac0d542a78032005c00783bb054e30b2067c1bb0526033c1574ce38c0e148a62bc50518ad28be16b8a2e99bf0c6457141638246058c08f4cdb837614aa62dc04911d615e462d81fd10d1332e46f84a71995086610c839499b32a644714c5b809223ac2bb856b18b502a605480ab0bed332e25d8b6e8c5318a42b486449983156463646a183ca07843504bbb8c6e2eea65fc349008a0e5a65dc7d50fa21c8c3a68a78997313bc2144cb5881218e464b89d5195f05c42148c8788ee1362602cc050d0d036610989e70575034606880d90d3931b65dc85d718092fde3a885f0974718c42a8854b03ba17445d187f097bb18e43f74bd58b1a194a5e6c61308552f2e2d8852a96f318dc5ee4b718696236a3d4c56f0f512d2e18d831d13c12c2e2ec85d513c12ba62ac8524958727245dc49a78b0e154a4c1c26f06591fbe2c886528f5306ec10846ad8ab218b42eb89828c9315645a546478c5e175c5614049809231bc47642d3853e18fc10182d4857319f430b85328093228c35688bd063218c465782d30092191c47287a9104e0b74434827f0572038c4c8817f1092297c22e88e0857301245b882d30f52209c16e88690af609fc35688bd051a0c643188caf0c96191c1c0864911ca1fbc22e88e10812275447e837d09860ae41f885d10a9a077415a871f0d5e32ec10847a9995e012423588e48d5b32bc169804911ca0b6c65f464791ca114447143f18d16273c665404985a632bc472864710d20b74413804908aa238a024c2d30c8e21a45b88caf11ca0b74413804911b6192435688e70ab223a41bc83f08d5b2dc4169864710d232bc47282dd104e236c32586ad11d21ea413d88870b86074429c835b19811ea65b885d705a60b6445e83190c6232bc47282dd104e061445186490c961fb446b88dd13220cdc07180e70e561cc44c789c90ea21fc45dc868b03da196c32e84c30d9a11042f9861d082216ac2998ae903962362356c64710d2228c66c8303110d191e02488db16e20b4c324864b041a15942b788e911ce191c3568bd317951ab62858b7104fe0834169864b195e23944718b0b0c5e269c38e86ad0faa26243d48175030a209c16d8cb5114622f42e18319189a14c43f981cd01c631ac1c4811a8f530b4c65788e50f520cda356ccaf11ca2dc416988e31616269c356850b0c961a2c63683190c0a22f416d8ce3196a228c41382af0b86036c298835b11c1269e3e7868b0f530c6445e82db19b5191e5b880490aca23a42b788e70a16236c16986490c9632bc47285d10a960de44718cb50b8614c41ad844911c1012602488a287e332f46604049934e236c5b882d30c92192c672827f0c8e0c6445e8b790f2e0c14424804911d20de45e98bd707e217442a5854f0c3a2f521f8c5f50be20fa42d58399072219f401484b907960dc2024c8db134e339413f82d3195e) (ReplayFast.packedGroup 6 0x35f40a18a0d169e095412785ab035a36440ba831514da13e44be8329071e36e227cca6d1b2205940ba831509f2064405183291b721ace1c58d9e8a1f19944ec44f989f2258441f846d12d913e65368d91071f0e2c4b489630c4e09fc39a438b8cb209fc6364143854608cc009800d1aea362c6ce8dab0a1e050c30e861905e20bdc18a824d02d635f46588ce5035a068c6e082550b56272c1c58175028210bc1a486b30c9a0e3c26d8d9509f236046c78da7199a367a359cd8b0a1e004c1518d9d0466050c30c82f10c3a09346588ce5034636ac17b816b1b8209544e5838b18ea194c0a0842f069200346ba8d7d1b2216ac0d6831507021a540c98d990d6636346c2830718c236f46604c758d2a064c4be832905bd272e2c287ab0a991ace432887710f6220443e8867103e341414686b30ee10e2e009800d1aea0a8c6ce8dab0a1e050c30c823305e20bdc0b5824d1afa362c30e8cb119ca06b46e08255071631e418a84db1b7631d443c887710f6220443e8dad1396341263ac50f002600346ba82a31b3a36ac0a1861904660bc417b816b049a35f46c5861d196233940d68dc104aa0e2c63c84db1b7601142d58c751b2936ee25684fa98f302e46e14c759b220c5463a8c791b4f258445d896712d62a0c4e58bf298f309fc10a87030e5e369c6bf4c759b6e36ea1c5c50f02860a8c119861905e209346df80131b560bdc0b58dc104aa16ac67281a3035a362c30e8cb1001a35d46be83151b3a36cc1f483c90032166c1c583970aaa155c6e18a1b1b2a31e46e28c7512c1371613f85f7060e1e4c45989c91b5936e613f8db898eb25ac26385d718e931e643c8877110221f42638c789b8716ac5388dba87170e2c2a6837e9b83283413080a3016e02fc6df8db387360e4c2c2837e99cb362c28781430c3a0a8c119861905e2093465882f702d636ac009824f19ca06ac50680a3016e02fc6d986530b0a0dfc1c98dbf884a05426d9c2bf16a2046c16f4cb184660a8c3f781c915ce086c0d5450f84660a8c009850f0c3a186417882f7049a05ac65881c915ce0a1c67280a29963004c0068d7504660a8c6d9850f0c320bc41268d7d0c3a12b46d58d9d1b1636fc6584d7d839a35f412b4dbf854608cc17882f702d6004c26d8dbf141a098427d80bf014536fe11982a304aa093c0d18da29963164c3298a6d062a32c46a6cd9f12d532c613f8cb1116a330445d4cb184fe0c1c493895912ce0dd40dd86471a9a1e0c658883e9b7736ec6de830704fe22026dec27f10c936ee6dc8307116a22844328ad5116d36e644088d512ce2b544b54db78d2a266a6dac16b141a098405180b70236048c1608b509b6736ac6ce8d811b66249c22889589b670c1c69b4db184fe21e26d7c82311522eb44324dad8cb229626d5c4090285369e6d383369b5308cc009800d1aea053442684b7003135f62de8d7c9b4f061468c4da38c4629f46d14da586f615526d1c55508120dea126c233002600346ba82a300fe01dc00c8515109a199c0b58a71065e3394137824d0b512d3e1198013001a35d415181c915ce2d3c03f80190a2a2134672816b0145368634a864c9b2b36544ac4d9f860e22da666c27f19993676009800d1aea199425c867d1b37171c2df80189b3308cc1518013002a222c4ee832903462d3c0514d8b8c26050a6bec5c50031267e43c886f08a221da0a1c233002600346ba82a30a1e35f400c8a730a2a2134333831502d6188c31d899f1b26050c6c58255035a16fc573814304aa16ac21583490c6e18ec6c88a6d1b1a19646c2852b0ee227241838d97977222da6c7cd911b1d29b653688649b2b0c1c4584143828610a26c9c261065d36466c8856f0aca258a6c8c87b0ab221f26c7c87910ee21ec43e852b13962a0a6c6c8bb12ce23544b5852b051a353c54a4d8b85463394197499f86b63632287c233002600346ba82a3190a362c0e6850f19ca36341b080190b7a213412b816b133d363628781cd084e14dc25b85bd0031362e0068d129b13213400c4c85802600346ba8b3d190a29ca6c3c56f0af624826c2c3071169360e23589269b0325846bfc307116535f61aa84b7084d35ee33c83d10cf50c7e18f8b549af30024009876e89830ebc2604d778b86198c33e4d75825e19a447b8a609ae71994601867d0b822faa6b8c5790eea270429285fb15e535be03f82549adb04bc0a64d6b80f60962426c667109935a6118824e9acf19a46b2c12f05e52cee2cf8b3a960310445804d638632233a6b0c5fd1291357e0b782cd0356099c1964d5d837206bc34f4d5b82aa0794373c6e7031135662e285369aaf11644ac4d55956a2aba6a9ca7715292b96151851303922b9268ac4291a2a344a6a8c409135605c4689800b0205353e3918778992318c46484d4d8a060b7416d888111aa06ec2af8633051a07a42a087830e461c2454a83311519352e097814e9a5304bc4864adf8ad62b7c322425d80720972267c33b099d17261b185c894ab004452a4c7f867634a2563c013158d2a163208a8497a7145463f45cf87c60f9c2a745cb8b960ebc2e7425d985e09724dcc63d1371133e1ee84ce8bfb18fc5e945c9805a1722243c5fd090d2c2e1ef8b0a8d9b0f6436646a180721a824bdc63312f5274631689d0963f0f7458f4a5585ae29525d7c3dd175d017e0e9805e9a53)) (q (ReplayFast.packedGroup 6 0x6b412a82731afa259c0e488810bae140c2b78bc70e561dc43c985270bea0d246074c198032339c2d44c0f87d20cdc1ea84b109d225825e3c24d0466095c0d6825504e6004c0068d751afa259c45d81c911020a8c1c788d50c5a175c4898819034a264c4e48d0317721a2c0f386570cb6130c1788a710b52283405280bf00320ef45d78961096213ea1c7c319071d2b7e13185e487f70934119825706e2050c4b68013001a35d40858255034a068c15180150c6e0fec2c2854d0aa2098c1bc84150c46168e33385e287f70dc4126823304aa042c4a7892708ca20fc2d180bf07f60ffc1e3819302a12a364c789c919222bac34445a386e209341198257002600346ba8d7d0216253c4938465107e0dbc0a1896d04aa068c15185a307aa0064539884d02d6364c3c7844b12b1168e1b88013001a35d4085894f124e168c53984b108ba2582483c2630bc5168e1b8824d0466095c0e48013001a35d4085894f124e119441f8255028625b40d281a30546005413082890126364c31b878f082a0dec2d1855486e3199433e82330026093412a866504ae072415182f104c20a2405f80b705ee05ac18a8273034a068c085800d1aea35f400a84b309760dc400c85a90ba219e419786970bca18ec311841508621e3c5b9890710722524230895a920f241c437887508ba21e24f3c8a908d622ca483c90713ce20cc22e882c93cf15bc4d8872b0e6227243a8868b09c217d2483c94719e220dc2a884650b0a247a3c7c63b05b62a6a1d3c72f0f2e303c19b438f951a279c5864201842214940ee85010355050e009800d1aea08cc1268d7d033a050c5738255049e16ac6cd81ad1032250445d8967110215ac313874704fe1eb43db87af0f6a27244c487090ee61d4410a821114562ba466d85f70be2180467280ab0bb20c6460c8bf88287004c0068d75046609346be823f054609cc10081a504960e3c2bc814312ce24d448386650c4e1d1c17887ad0f6a0c5450689c90ea22f1c2cb85a90ba21a1c2f885f50cba0f041d3878f0b71050e1c785790216004c0068d75046609341398201049606941518adf129e1d1c33287ad0f6e1ed417889c913121d4418a8a0d066e050c00c85a90ba2303c4a384b302a12b7e13982010392068c32182a315be0c5418c8b3d0c1e199446a82cd05aa0b8c07d8c51889a256256fc38f0af209cc10081ad0e8e1edc3848215006a1ed43a88c2f04221ebc3b989890f5a27244c78627049606940ce87350d1a05d456f85d10bb2175c6288913117632140f989810fe6037c06a81550d41321637b86fb184a023c32e815698a309341198013001a35d433285a9178f050c00c4adf8e8e1ed43a88c2f0f5e1dcc60887ad1392189c2f88adf0d0e303c2d986010cba149c19c834b167f1a6c628438f8216004c0068d75046609346be82730402092c0e481a5035a0a8c0ce887110d621943ef888110f621d4332856b0c4e191417887ad0f6e1ebc3da8315141a272438b87730ea230440a180190b5217442f886870b66181432e8bc7055d0e2e06a86a68403004c0068d75046609346be82a304ae16ac6cd89670ad6189c100888114ae32c4095896b05de0bdc2eb83150cae3012100c6270ad6244c4a088190c8a1eb43db87b5131e1c243a885f70be217642eb896b0a2606ac0ee8203042630cc46a80ab06320ad415d873518f6055435f414389760542085c013001a35d4119824d1afa0a8c0a18d9d0716144c6588b3f190a0c5408581ab035a080412a85ab071e22ec4b3896d0ae6189c3a387ad0f6e1ebc3da89c913121c243b987511456336c3008ce58d1209fc19b87a9042a17dc056815707060efc272825c871f004c0068d75046609346be838b19622cfc151820102863214289810b035606b412a85ab071e15e46ce8307116a333618a86270d2235c44c2827f0e6a1e5c3e784890bee05d457183e909ca130c27e88b2840308cc1c58c851962093459f8143002600346ba8d7d141a08041c7857902a212243b2cd850b622612100c013190a09345068da905d60a8c119838b0a26042c0d5824b04e60c546588b3f1b3a050c0068d751afa259c4b685730c4e1d1c39a87ad0f6a27243a88151095a12dc4b080190eca303a085cc85062a0e2c658824d167e36740a18013001a35d41198d7d03ba068c1008203049e095c1398a0d0b5636a40b580a3021622ec4b3896d11aa18ac3d489e70fe1042e18388b5117222842b9862b0c8a1cd43d687b70f5e263c38487bf056a0aec1098605021619bc411848915c10936009800d1aea01fc1268a72996307dc5724b3f9b3a29b252bc01315ce0a1c52b438b87163212515c255049e16ac0d68524871f0c1c45c438b871636740a1869087170934009850f071e36a40b5838b167e2b9a1c5c24d0a1e004c0068d75046635f41c581ad049e09cc5368315145622d445d8cc1116d28ae0dd8c74871709342878013001a35d41198d7d02860e2c009800d1aea08cc1268d7d145631e645a8c75860e259a515c143002600346ba8233049a35f41c78da905d628ac2d5825502d6098405180bf04ae06946c885b1110225ac31485030f5e1dcc29383490bca16a400c8b4f896e0f52515c9650b6225b21c5c50f062a3644536838b0c4e1acc4b3896b09f328ac574438b92d20e2c4b6438f802600346ba8233049a) (ReplayFast.packedGroup 6 0x295c6be82bb1b22050c2d58a73062a1aca15dc013001a35d45398315022d0ace2b781bd069e2f2a131c2bb0bfe0aca08bc143040216c42b78ce5020a32c4289866b049a08cc009800d1aea0a8c13186e1035a045c45c8ccd14e60f2445085a399ca080408b88b9028615bc009800d1aea08cc1268d7d0eca12242d146e1849e06ac12f82888b47050c100827f19ca19ac0858117115e22e434886310e6a117c0ba84ff1165098e00680131aea08cc126810b028608042d8827f19ca04146588513012a024c1978b3d14e6183c2d183d10792092c12781ad0346045c2a6855511422f1c45c838d0c621cd40ba80c0849702ec0a8420199ca004c0068d75046609346be88b4833b18dc126823304ae068c0ce4117834618dc08b410582860c1c08282330026042c0068d75049a35f41518513040606ac0d6863f1962050c33588b5115e21942d881170ade1a4445c8ccd130a117c53982cd091222cc17181931495041611980130546144c10181ab0c7e32c40068d75049a35f40828ce5116a045c43241058466004c08282a30a26080c0d5824b04e6042c0068d75049a35f40d68cb1028616546298263051202fc18388b510ca15bc32c8200820b0a8c11982030c7e32c40a1810b002600346ba824d1afa09540828a1b06f61b842ca8c5314fa168c13782d3059a03ec1714a1b820a08cc1268013001a35d428982031962042c6be863f028615442ca86e1860e2daa082c2330546144c1018cb1049a095431f888b0dc204141bc855514fa168c30c826f150a2d0a082ca1b166a0a8c11985130c7e222c085824d002600346ba8015082a188c08282eb029d041631f8203002a0b4c166811302092cd61198013001a35d41e981411b11286e119824d04aa18fc1018513028619ac0858013001a35d459a83d3181e0064333859b14e2314c2aa8d05071a286a682c013001a35d4119824d1afa32c40858143166a0f4c00c82550b36314c2ca8ce516d708cc12a82a30a26080c0d581ad0c7e32c445a8b6b10c933961838142990b21d44a4857312992ec631b8bb098331f343434c0f87a612f208bc24d0216050c0d681a50392004c0068d75046635f40ce824b16d6343460785850a9a15442cd837900320f4c1e4865305be36cc08b8150981f042c0a181ad034a07240ce8b6b0b560c1c5e3c56f0fca229445588af1b7a228445486590c620c645578c050ee21de43ba85d90baa27244c487090f862b8c19b82150cde30ac0ac8473014e27825b5c5ab04660a8c44586e1060e15bc4578dbd11522abc3bc87750e121e5c65285f1104617443c78da48dc300542c2854d0aa2166c1bc85e304de194c16982db020906760858013001a35d4119824d1afa07240d281ad02860954139819d0b6215bc18388af0cb21b8418a8261051202fc10085850a9a15442e88379180a2b7e31788b0840322bc2d8800d1152080455780190eea199c3cb8b6a8dc309cc29d81c9035a0a8c59282cd120e0b6c629858518c235546d746ab8466093412a8013001a35d46c98a7286df364c1784201915e16c41b788a907aa2abc24486e0833b08cc009824d04aa072460382730a76042c0068d75034a06b40a18d93167a29cc32c8667120e15342d883bd0aae0c1c3f288a5115e228463083190c622abc60287710ef21dd44e489890e121f0c5718337042a19bc0ac8473014e2c2a0a1c013001a35d41b88d9b0466093410088bb15ce22046be89670b5609fc0a18b9912d5050e1518233033a2b7c1788013001a35d41b88d9b049a080412781a5034606b45738d7d0216050c4b6894f0b5629f431b8175062a220413f89670a9a161449386ab155d2b7e1518233033a0bdc178816b002600346ba83711b3609341008ae7049e06940d181ad028625b4085894f0b5635f459a83d30032166c44088bb04fe259c5cc896b178e18dc2a688d5065e2b7c2c2809501b6249c034883f155e1dc408d898f01c632425e3c63b0a9a15542c2892706f611943c7883e973315bc5e08bf2966b09340a84adf910222ec4b388d51b722b1431b854d0e2a16144c58aaf124d0676119824d0402339c1e98151049a042c009800d1aea0dc46cd814312da08cc100824f19ce0f4c0a782eb025604941e4866715ce22040d181ad1afa34344b3894f0b56067441f8465124e2b7c4be819504e2019c1c98db306f2178256fcb9912c106760ba827f0ade244c4a0819d00262b840c980a312c2096c13885d10bc217c429d87930f3e1e5423a89890e121dcc612833704221bdc18c81f2840300340098d75046609346be83711b3616ac151824b0402220452b812b05de0bdc5068ce707f70f440a6420184e6259c10088ba871f18242fd82b4840315bc11982a303760e3c1fd8211040207743ba81ab0f2e144c4dd896a87f706ec37f8701131e1dcc5f9852512d614042fd81ab03ba080c3f888d4871f06ec11982a3062a2cf430b81ab0632077446a87a904061c04683896a86e3050c0858013001a35d4119824d1afa0a8c00a825704aa06b40d181c904e60dc44a788191282244c4b3896d117622042b783fb12d62b7c2eb838f11aa18ec4458bc7062a2cf416682d50c32195c16d883f020a036c2328431181e1bfc4c989c90d5a30541b98b34981f18b428182151886012c4608bf8978f004c0068d750466093412b81a51832)))) (q (q (q (ReplayFast.packedGroup 6 0x324c5cb8768966b250c09288c7014224fc59a8bcb10612cd6050893f0c4e23c4050893f04fe0f841f28d99125e115c2268919125612ac27d81750e6a24dc484c35b085d23c60508ccd127d0496050893f128615e431581250d2e2cd44998319014224fc478845f125523c649980a1127e18ac13f83b107660ea44788b6d02fe1cd45108909126e2f9e1ad8af1881210aa478c0a1127e18ac4ec850f17fa237c14a82b4824b0c6409287ad131e09fc3db8989066e05d4050893f07c20f9427d84ab125611346aa892e824b028449f862b15e5028610683e30142027c1f283e70c8622b409288c71b1e24cc6d38943065e363449d863717ce161448c82fb11d6199457882f111e2155430e843d08a224ba092c8ad024a36746708d9910620f8c1f28da5992e11844954ce1925e33844188455115a36740924d8f915a363c0924d9d9266363e34783071285338616d863b1b4e250c32981250d1e24cc6d2893704fe363c456864305f623ac3328d9d08922e64670892a9b3b04943478933127616146ce4da9836207ca6d3c307115936962c58d9d88a224626ccc3e307ca2caa6c7c3a907620ecc6c5cb6d060a22b25f9c40d06892efe3e783a6824b0494456464f8c9e10f2578c3e301420f9c30f82a3040e1552478c1a7040d193e1f1809f07ca362a092c27f0c860ec41d983a9024a15942eb88f1060e250c181889105f60c144758b6d19ce29cc32789330ee21dd44e483a691e304942eb856504fe190c1d4831711d60c1c4a18ce711e232b42f848f18c860c5c4758125060e250c1d48ce70f2a1dcc56a864f8cf216ac2e18bf3126d11d664d85f4824b0c1c49d86430752250c3278315062e0c6c18e88eb19ce2efc463829d15e224dc2b7827f11ea1ffc3fd83d70762027c04b83b307520c0c18282f305e219e433d889116da049409687690b5612e4539892b126623c437f870308ea1e5c5de48f195e224dc13f83a915ae1ea402281dd11e2173c2c283688c9f250c49d864307620ecc1d4864f12660bec18288eb16da30266738a7295e315fc578464f92862efc463863b04fe190c1d883b307520f9c17d8303060a23ac4488b6d19ce143c33c892b0b56170c49b856f0376193c381877518122abc2c289188c9f18ec13f872f0f2e26c42fb883107da0b6c48c85850c9d2efe13f8643041a0ec41d983a90562363449d8be70aae15fc2c28937123206ec18382fb060a250c4758b6d0cca143c5398679125624cc2d583ed177d363618c827f0c860ec41d983a90aca317c2eb8307161a0c14475894319ce1c745b68a730f9e0e9c4994d8b887e10440814d8986ea24626bfc891060622b2555c641155535f6259867e9aeb199417d88de9ae3029c0bd80510d721a92666cccd144535ae1f183e5178d35561f183e507ce10fc071826303ba07a449d863d1a6b2dfc2aa4d0d830e1b1a683c24505ed34160f4826299ef073c6b54bfd8c1e185c1f183e703ba07a45fe431f852a0c7a5e5c3e307ca116c2338bca999b0f8c1f28b2b1211314e3b98a08981f19941784be787c602841f386370a96173c2898206979724bc4958bc78c8226aa503c065140d13e62ad84f895e30f8c1f3863715e12d56146831916a92e8e2858ba297830c546d64bb386b60e425b5c43f125d2d0e495846319ee246259ac9990c892b9e25d84a700312b561818890950b11443f7891894e71a3c259867a94af09bc2f2488b8bae222c4598897137709ec0df488b8bae34dc44581bf109b213444a488b84f6342c426c45111191b8669a895a837f16d40df855917cd1aae0df87750f2e177e2ac85a38b6a09ec4dd42018c6e144c15186650c4619941518a7d04010aee0b78d250145093618188ba8403144c15186190cfa11e425d8019047621342d485df05e204ac197411782d232c4672811710c90676232886e822f09340b48ce5020a08040ce88a10632045a126c16919ca32c4009800d1aea08cc1268d7d05760fee45a88650ae622e215dc16919ca04146588013001a35d4119824d1afa050c45088b510ca22e42d883191b7a352408b87b504ae1d445d985a28497175c3a387b10be105a60a1823307f6004c126888b02d200346ba8d7d14ae29cc119824d07f6222c52b82bb02d21aac18a8b3d0c2e0a8c0d682570dc20f441254a739b2209cc18388b5116e16c41e9cbc115d109c64a480db107105a60098233049a0aec3558315167a195c1d785e10286042c0068d751afa093c1e981a304e205444be8233049e06b412a85ab02d235fc2488a4b860e22ba0b4c66f0f860c1c3ba81688d57093411983fb1116295c0a18013001a35d46be86ab0d6716c46c246ab9b2219ac3598a6c87f70aec0a18013046609343558a4b14e6283454281c914ae095c09583fa950b050c355876494e72b9c3b24a4b8d56050c3358233049a0bbc0958a5714d91aae0a18013001a35d4119824d1afa1aac1e4827f1b0a06ec45083191981286e19b84e90bed1aae009800d1aea08cc1268d7d028609fc1838a1a8577004c0068d750466093400c8a730a2a199c15d82550b52098435585e4943722d445b88a10b622b52355c2bb0466004c0068d750032213409581050d550aee009800d1aea00641268233109a04ac52b814305761d963358a6c8793258c0dd88b6857709341198013001a35d400c884d0256) (ReplayFast.packedGroup 6 0x2334313895f0c5e2544316895d0c4a247c62e85850bfa256c0dd856f0b9e2bec5f245cf8bfe189430e84090aa2251c0ee80db160911ee04b862f0c6218b4313862509ba11ac23083070e261ffc4a589451192246c2c2837918c6194c5eb85fd060a0bec181885511d6224c14e81430f720024538809300b22b741cb839905860b041ac80bd05e2173c23d87dc8fff0c1c230846b09ba18bc318862d0ffe0c1442988310812256425c885690a70ee425184469063181c42984b912b225ac418892690a7181c42e8857109e20c61bc8be48fff10a4313862f060e1864205840d0812025c4ac830505f60c0c33e885711d622542e385bf0286003c3c847fb83760abc38a898b0ade149a389c96912ae234c698894d124a0de44d586f597ca11dc214464f92aa29744a5427184e229744a9460791aa232425c884682e7199c1dc816d09b205cc17982ef053a08d4442451f9296147c4a245d38d2e070a2e7ca5d1296246c42a88c90b0a0de42a8839713fe18740168be5087a120c0a7451f9236358446445079126122c4a444f992a6170c44a4475929a217c25c896c888f253c43084b7094a2da21f1c4b9094612d45b643b192b229744a743a9853a0b4210cc61d06f226ac5f284771499070e183830505f625b442f809f8a1e23aa04bc097013e24fc316863112761ffc463409f8c4e025e04f893f038624ac04b84671061025e04f893f038624ac04b84631231025e04f893f038624ac04b8873140e163c49b89bd118e11341d841c3813e24fc04b82191232070c3a342199b4e250c10c809f127e115c674892e8433027c49f8a23013e24fc04b83e3075224bc64088c7088e08644de8936888f027c510893e8753027c49f84531265027e04f89331b4e250c1d488ad060a0bec4298c0911bd0f962c3863705ba194a04fc09f08a224641f2845510610f964398591140d027e6d3894310e60f8c1f2892f192e18e4495809f05ba2f7432889190d1e117449943d78d1e279204fcda7128624bc04f868f07ae24ca1f3c475066d0f5e41883e307ca3694497409f8c7221cc1f183e513ca0b64327409790e60f8c1f387ad131e025c49f809f12761ffc4d381dd118e2d54456409f812e24fc3d6898f10e60f8c1f2809f05b20b7446388ad10620a3464883190c6a038c5b5409f812e24fc43983e307ca0f5c499809f125e325c5ee892b08ba246204fc3d71266027c46387ad13920c6454143d79b4e250c04b893f0d1e2794497809f118e175c3d689c906321a1c30089f3012e24fc2eb87ad132621cc2ab85911b1214f204fcda71286025c49f863b013e366449783d707c31a3c32843d790e62a14499409f812e24fc31d8da7128620c404f868f1266194c439859108d6246204fc09713d624fa04bc8ad1b4e250c04f80970972173a1d9c6970cf1025e1f083b31b4e250c04b867c838715842b5893b038624da04bc5ab088e0f8404f87b50ea21eb44c980970ff60f5c10c89370ad60c6418d88c70a3e24ec27c85d70366340c2f881ef05061be45fc43b39b4e250c33283b2888f0c144298ad51b4e250c1f0809f0c86111c18c8317118e141c46f43e19b4e250c04f87af0ee61eb44c783a906062244182885309720bec46f8ce70cfa122c2d589370ad60f84463828d056e038c2e9892f01d220c430384571231181e6d38943097221cc2178a070692162455945d387c60f9421f43e19b4e250c3db89890606224404f830510a612e41d482fb11be339c24589370ad619f42d5850f0c861ed43a887af0ee61eb44e489930ff60f841f286970a0e0e046dd81750e6a335c141851f12762ee42eb86ad0a06196c32e868b0bde148c1df84ce8a3f21cc2c488f08a0f35ac49783e71b4e250c25c83a919ce122c49b87ad132621cc1f189190c8e24ec0fe863f0aaa18744eb44479aea056e34b89d8813f369c43983a905f6237c6738b35125e056c18a8319118e0a74155809f05e50aae320829d1549056e18188911b4e0ea417d88df19ce190c18288530dea0c144298b3512561ebc3b9875f0f6e1c5c47a87fb07ae15ac0ad82ab088e182c3038405080e0abc0e0852303661c4a223c42308ce117c2448b471062064c49942ab92562cd40ad856b125e1eb44c9898f11ea0f5c1a5834d069e246415582a90a3e06cc22387a10a0e24ec32d865d19161ab2283c87307ce154c0ee81fd0fe2231a223c919125e264c4c7887311ea1fec1eb83e507ce10042e9893b0aa6111c0ee81fd01c6098c46342ab92560d2c48c85190f6e1c5c3d689c910e60abc3028bb9127616245a1415b90e60f8c1f080db01be035415682ab1062056c1a4834b123201941c9415b8ad624bc3d787730f5a21cc1f183e7142a149c49d85010c02141c31e855503ba07f40ad88c6966b11344954ab3956624ea37ac9371b4e250c24589f909661a5a2e7c30510a5086643983e307c2163c5d941c390e6160c2e783e307c20d6c10c8a88800f001c37a81c290e7025c43949bd8ad63522478c09710e607f42e747ff812e21cc0fe85870b9d025e6d380968ed301ec0a743b3862e237a1d8cd99125d04961a6852281430d24295409f90620f8c1f28bcb08b626f45b540979286028449f8125118e2cd45e5831507660ec41d4831716de23c44188665053a0bc41d883b3075235fc6c586650ffe027c04b84b30326)) (q (ReplayFast.packedGroup 6 0x12745064b7f8b120de45bf855097430c1c5d04c09860a2ff617d884897d30044004878c97cb0c1c4a74bd185f623625e5c2fb11c12ece25384bb17d52e2e0718b8a9757129c25d8b66844b187c0fe8551044a2d8a5c8c4b5168d2e2620b83e3088d2dae1a481da96c70a846794a0d895228340078017068626aa5b0c00f002e00643c84b47802e003c00c801a86c30d9c1b083bb002e00641a04b43802e0064007878c923312dc48c4b35919e122c4424b318df607ca587c35d085d2c1614f8d2a95f700fc0218442843b08741cc4af588ca253a573c03f00820b2a56ec59b07752b564a384b310a92b1e33d85bf156b129c3ec4ab386922a9a556c50b03a214d2553c489085d2a9600b83bb001e30b2542c40b183d29c62048d510885295657a8b0f10c528ee24484ea884b18742128536812f025c5734201812e080215dc0970575045e04b811682d3025c0b44a31812e3392082c097020928b604b8d149447025c6cd4a21812e36d2506c0971a750dc604b83708287025c0a1410b812e042a153c097054d282e04b8b30801f025c0074017812e005a503c09714a927f604b8ac68033025c00c49eb812e28324d3c0971415269604b8adc92fb025c4d24943812e28ea49fc09714e1028e04b80a29277025c4be49378a1614ca499c16d088124be32188c692570c1c5cd894e92330d8c21748f5860a23c6183886091bf19ec6bd867914e6127c5b685bf1085174e04b8b25145a003c61641b589720f8c11a8842813f189c04f81b51479120624088ea836b189c4638627013e18bc4ab81b5090319941818305113a217c259867d0b7e171c5b383d789a60f5a0dac09f0c4e257c2308627013e2534317895719d2189c04f894d0c4e027c2e9419d894612d45b3409f813e18bc318862d033a234446588670b0e06d4655864e836b18c40da819d17a22322138c02d029d067604f862d0c4a067443e82d904e20f842fe42718c5a06744ae81b508c2252a114c0b9017e08a20cec6250c5a18c4317809f0902237c13881b51a8e067443a48df813e351c43c81b508c221d2382cad30a45173e2e0867c836b18c438281b50b9e12b4448c305108d173e0da8631013e219c31688d10b0e18943268705082e1a5433583050c0d06d6382862d0c6218bc04f8481081218940da83810b9e21f41be82d9192e279423b84ef17c9173e382809f1a8e173c2568715860a21022e7cd470c4a18b404f86310c5e12040da809f0b9d1c1631686310c5e027c52e84808c9f0c1c46a45fd860e25aa2e7c46b10f106d62fe85a10b9e34743268a45036a21ba2fec87d12460b643f745cf8b423474522821910dd16862c3858510dd120643b89551a8e232a161c4810c45086610c837905851356330866316cd0b0e4ea82c30aa111ee26984a107af103c69442bd8bf616d42b78ba6813f0c1c04f42718b0a31a42c28653036b318c1388585036909c604b8379151e16142a78a970aa2168401f8513068e003c1ac83f5072106d604b837917ae318c0208203057a08141618c2d1632135427880a300b20e6204fc47b0c5e18c431686270bf617fc2e7809f103625b44b0895912d6235413f830510c206d413882af0e0a1c5449386af13160de417d88eb05c616144b3856f15ae32fc29342e386f22de454c82bf05f109c606d83b0836b25b40d681bb036a259c44f8bdf0b7a17145b484d3081e34a4463409f8b9e11ec317862d0c4a0b8c04f895d0d1e09c41eb8963154e248c38281b51136170c33f43d78c5a18bc04f827108f625744aa868f18d2155c31385fb0bfe06ec1578715131614942d588df0ced09c606d864e813f11ec106862f0c6204242ff83d7013e323c1388947119a36c406d85fd12b633c40dd856f08ca0abc48f87150b0a0e5c3578aac8bfb17f4285857f0a6a247c0d6870484e3025c1eb862f013e323c084868f18d22fa44f48557112209c4490830510b61c145878243171229cc33f86631b36171c5d547058bfe0abc3828ca491231a3c2fd85ff0376224448d80db060a0abc4278715131614942d58d7c9123189c232830505f62154539866511d5027e23d862f0c4e18944a8868f0c9a0c142c28857123a11944a282fb013d1fee181889687af0d2423d862f0bf618941eb89510d1e27a432689530aae16140dd8527123a2ad465243d788f6083431881090ff6233416f83d68ff70d2423d85fb0bfe224406d88f1172217f43fd895a91e3105c313868f17d227a41b48a3111bf1994463c2fb11d522461a4847b0bf622443478c6917d227a42ab8ce91236252413f804f03762b5c55a8526915b0bec472489194ba251a171c0970c62189c4698109041a0b8c23d895f0b9e189418282fb0606217c475889d0cca0a745338aa112fa316453848738cca122a3ffc30510ad173e31786310c5a189c2e787ff12da25644b588d504fe0c1443084ad096212844a78b690a2221cc4b38b7913d213bc5cd8a9905862c62439c0db0bfe18940dd856f08ca2c1449381dd0b0a27f23ffc4af093e12cc31686270ffe214e182885e8fff1894347864d0ffe0c145b1884e8fff013c418827f0ffe19841828b6c90630c1442e47ff8c4a19342ab85fb13d21ffc10a8701060a1dcc33c8b6110b51ffe10683050ff9173e23d89610b9e0c1442c84b919dd1c4e18288588b9f083423d8db10c62) (ReplayFast.packedGroup 6 0x371404b812f00f205420d2c66503b20694311840f1bf60544601807980f200626fdc6650766025a669c2ff19a537e660488449bef37544418df5861221126f9c4a7029537c616a82f104ca08226f7c26f0f652b9616b81fd0c7e0c2417f888311462b9414e83a915420aec07980570f3137b616b81fd0c7e0c141818c0910860a741d48ae515420aec07980570f1137ae16b81fd0c7e0ea40798ced0ad622d26f4c0c501c1379e0bb817d0d491d0e3a186fa997f0a7433282f3025e2c9465f8b609bcb23d46f1c8bb061a21126f0cc0911462f0617f884493db27b414e810b15c22f0449f86190cce19a4216834106c6003a5e0c03f0012010440d879117820b526efc07b0f7133fe31f8cfe9bbb290c45d830b11052df65248b7c97a32f443cc407d80fa05421d9c5bb0765306e6378c1a9bb70c1c3d34dcb8656199405180550162372c6164dd98cca19e26ebc30510a9375618283031085374e1838960882b0b6c31f82fb00920a745508303082a225a6e8c30310c50bae095863f053a2a8449f80a305d6081416644158cca0a7431f893f00ee064408b866515c2051c25384bb025a10546168cd5001d373e34b850e9b9b28dc40b8117127e1e8c0c880771b9704b40a349ed853a03cc4f64dc99b8e29bc0514dc78c7e081419482d49b8b025c0a54dc38d2e27e26e0c5bf076524ce150841101fe24cc0664dbf894a12dc5d44cd58cc233522a3c0ff0a8e2ada317c62f128936d6317891c95bf027c56f4dab825a03326d3c4b51ad536962e382589ad7003c00c8d6a9b3b12ec5704d9b8976003a6ccc0551b1f064408d45d38776174a04fc627013d089616b81fd044a327c5b182d09b1b0d9c2154d8b879612f26c4c1d50a6d35fe31789589afb0d645b34a3383a228ca6bac3570a6935ae00b87a49ac30d7c20883449aab06440514d51801e005c00c87869a8b16fc1534d31840e099412f826b192a01ec0ea824e99e304544ff4b0585ae0b4432a8b0499df12e421746a98d5207ca51cc81706060bec44e8d1511d51bbe377818883a707d451c407383a601cc0184a0f812a06622ffc5ff0892117448e45ff928a114448d406380c60bd2240c06301450bd60c88122813f120404f863111a5027e670809f0bfe189417a82dd141d0bd667082f50c620c1c46a82fb00920c143328a73108d3386316863111a10bd617a8631119a33bc2c288c3060e338217ac2f50c4a027c2ff8cef0ca6193431888cd0fd61a54335864b11863386182845d1192181c52e464b86f22a5c2a7855101ea0454288851314260e641cb85e306b217ee04a83fc85eb18c443385fb03ba0bd42ab857f0b0a233c46181bb060e09fc10888d50e021dcc17d864b0a4a0c14024860717d716ac69142f599de189432681dd0c62219c34a827f05ea230c5f588cf03761ea438087730c960c144648a5f108d2fae31881dd05ea33bc312864d0d2a142c17d80490cca2fac31182a50546081c3cd826504d633846678305108e2ecc177812f1ae52fae204840f199e2fac18285c1108e2ecc69142f590ce09fc04f85ff19de189432686950bf60de461488cf037615bc3d487010ee60bec293852500920d242d58d23072e0e4403182f499df18c431788ca8bff18c44124481813e189424085ff107a18b431782d712d2255c0fe80fb0752231a112c05b05ae07f416582d1044a27ac08c465580b6047a2ffc62519de19542ff878f9a8e03ec16c8bdd148a19441be8ab1087e1884279878f043e0482677c2d90c4a17fc32a8ce581f6282c3298ccd8b0e16441be4655813e0b6466685870c4a194a2ffc6251a8a33ba240c5ff0caa28f4317848112ad192e2fd864a89030bec24046558bfe28f42ff865512be027c41e862f12ae03ec3168969102e18940e1830506060bec4a6885f113a23ac332893f012626941bc845d12492a9618182fb113a27ec47546558bfe1a5a325c575178917fe2ff864b0caa2a946784b2981f634c468e4aa591ea0c1c317819312b203ec08e46558c96027c594464b8bfe18941f085ff0d1e192a2ffc5ff154a33946788625125e18b4317829d0bfa195469dc30712b1195607d878f0caa151e2a38a0a99e3027c5234ce5813e2a94594c2db148d2a9631285ff0ca217fc325c09f0c4a0b6c182830305f620744108827022e199414e867b1af619e425385bf154917fe34a864b013e189467885ff199a33bc07d86531416164c1c680430242027c666862d060a0c0c17d885d113601240c88665127d17fe678864b0c4a339469d862f0bfe03ec3298a0b0a8e0ea449745ff8c4a251443b8953060a0c0c17d8857112a0124332829d154224fc0c8856f037609fc2fd85ff0c4a194c2c2891d0696149c3bc87170e122ca41574d3b8c4a194c3178cf301f634c62048c81198a151c5b1878e9a5712e468acae1127d33ce182830305f6215c44a804909722b84332829d154224fa672c64b013e20dc3178305106a20745dd8ce499e3192c04f8b790c4a333467780fb18ca0df45054cef8c5a18bc4aa4ccd8c5a20ea325c09f05b6192c41b862d0c5e20ec41a8305060e333440e883f05820afc53d8ce5905a297c22e883299c310a41b3867514693336182830706060bec40e883f1042209c332829d05e6050c5928c93025e1e940078cbf8b8e322e25d8d228f6715543d9854c941b))) (q (q (ReplayFast.packedGroup 6 0x29bc5338aa1195a028c0c88dcb024501e642683031a6d002e00588b31ba6002c459880b060a216417d88e5053a19945378303112e299c08b893f0d0a2d8a005c00b117228f40058dc700f2217a6e3c305117101e60058c17001622e433280791b9a199414e881714720c0c5d5889d164a08d42df807b05ee28844bf4d8f8c7e03ec5058cff06851ffe183884480d3114c3ff400b801601a4697c13919a501a60058df9183601a4162897480d3002c60d8a5f0016117c600400b80d2002c2298305116e22c431f80fb08be22bc4ea8379197f11a44544079853a01e46ce42d3882e0b4a005c45300152f86052893e801701a4005885d108a215c47a863f053a04144d2c41708120b4e66a8e210851076669782f2820b117c42a400b853a01a400588b7116218fc07d89331b3a01e414e8dc71bba04143cc800905a5002e14e8069134a19ac332800b14de36744aa863f1542311c07981d9053a367449f8e2905e9269669d864101f624cc2fe829d1b8e3774183810510361e9c169c07b1b32028c04bc12b1be1002e03c895503b21994335800b058232fa005ca67020a0a74537800b0f22004458481911b91002e14e800b001237247148d8e80f30a743328a6f0cd6190407d8933012e26946e380430146064408d805506860b4c0a1807880d301a45f088e505f622ca5f0c8b3053a202c29d830510b20c0c44b8169060e25843328685127e299c5378b6383222c24091805500351a1614e880b0cca24fc5338a6f03222b8458484a70976006c5a380551b1e0b0459242098c8203ec5058d9d023e2d8c1be40698412305c1048c1b041201a420b853b02ce1a1428a4aa58cd2188a104c209147e2a94104c20917c20a746ce8de188a636525f0c209053a367403484531b9e37f24f6c957061f11244a641ff853a190407d8a0b17c20ea4167837d03fe0cac240811e80d308244f68e2b00d23784475830112d901a610489ed1c5614ec7168e2700d225b4187885e9c570a746ce8e2b1c5b25d451e49ed841227b471588b91bc314ec2298de100d222c2715c8b9053a36744ba49ed93da231c713c45f179501a632080fb00d2282c6ce811f16c701745b149ed860a082414e86650cd627b442a8dfb14de299c0a189ef0322389c09149ed8a76117c4f64c47853a047c08e8c47016a028a714c93f028601543c84d9d8c8203ec08f811d016a269a609c4b9169a19f2104cc130412253445c8d9d0d26070a6cec209154b22e429d89ed954a21fa104cc130a760824457845302ce22c2104c20913da2e820b3c0fb02cd27b61048c130d0b2f2c1628c0882cf19044ea840906fa1104214842b08ee0e2426c816702350b1625c8b4d14c5082610482c501f61452162c20910ca15a460988af053a0b1445d86290f5a264c4e485150a7619044ea840906e60df422084c315c60c5416a81dd0a82140c69e88b4858b082460988af053a14ec33282c50a2b114c45842c58c8224cc4ea84090c46010c1be8441085210ac23b84b506ba0d0428a8ba88413082438a8c13041221d46e78a6c8413304c104803f01f60b041628e290c521eb44e486851bba2c944f64685853a199417982f1025e19946e78dfb0fba367449f4209841223d410485690c521eb43428e2988a637f2710c3e310a91a1629d86410d0a388a104cc130a7638a42298d3b0a7608246ee49ed82720c1c5f2844713d908260b4829d0c8201a471082d504120692710c6410656388402189a4812f0a743328a6f0c8201a44d2809700863882714c29d0cca29bc6e78dfb02d2299c4f781910236389e58480550f71389624588e68d0b0cac3424c1388be22e460988529c4719940d2c29d0349304e22f844912ae03ec60988eb1172388c7124c1388be304a712c6410a76025c51e420984121864334809d09b21102711c44908be255c07d845d124a22e440b88c71c430cac19480a30902363a342c9a506e61a12610c6410c420a7422088a30986308267cc6ad10f52bde6738942956327ac133832916fa01ec12746858bae19044c989c90a7a150c30081dd17721a1418a84c315ee0b52034c0fb0c820df455889a5087e188404e8093031634bc08d82d519f201a270fc1c904460a1414380a29c3b1634323895a8c1b140c323874d0c19386e3008bb8941f0594507832c9c330bfc17d88449c2f1e44228876e9c2b222c4a94bd185ae2f445be8e138012016c7098285039e01ce0fc822280bf0d7c039805e9c27016c70581190316028a708c4511249383e3d689c91829383617d88b08f970d143e54e0b80c2064408c4e09860a3822478c8f1108935560c58d549c130c3445d4e078f9a140c3654e058bae1a2a340c6010d0214fa610c65f1841306628485db0d9630625f0c29d07522f841674d43860e249a656c29d05e20b341328d42812f199414e8096954b25a417d88eb0cca1a5c13f8aa512ca32b45cc4e03846a16a2700cae1014537c60c581469b37129c6cd40a7814e1b9a04bc0971be106960d28df09bff21741ba884e9bfb1ffc4584cb385f6238a11dc2fd1965025e33282f10476025c5314dfb97a622ba6e2c01100121e12623c329059609941784481807a12020ecc1d911612c26008812d1612028a5e9c303112507661818894834f170c62341a585aa069c17840798cca29bc0098641057e0ca405181a517a6) (ReplayFast.packedGroup 6 0xd7c0ea8c408017002c02f8d4705ae18ec196807912ba0b244a8819900c2019448f8653043e38743bf87cf183a239414e82ba8333002c02f8d4700f20b244a882d70c762f544ad895d065a08244cd86530fde155c48f86951c3a222c3bf87cf183a23944fe822103320b2c00d419982c60662110c6651a55082616b863b128e08243f7891e84130b24225895080f301e400582d700be18ec16487ef1a6d01e600582d700be18ec1968bd500f2016c030806506fa2d8c1048653043e088414780f301ee028c6898d250c3a18846af8344851f287414782d08413017c005807900ca267a03cc07900160b5c02f863b065a2f5432987ef0412155c370868501e603dc18784511246222c0cc82f50edd0c3e16b863b17aa1fbc32986e10aae255470a830f0333175c28181cf0246066405d80b300ae00c40ee83491a061df43b985230b560962187c79105eb07d470f42c985ae18ec672407980be002c104807900ca17fc032806100b60b5c31d832d17aa194c20a8d13043e0884079861d0c420d1415d8d5e851f0a8470b40798016082416b805f0c760cb45ea82cb0592266c3f7816302461b8434a8191159e028c20081f91a4a01e402484510cbe0a3c5f68e0712450b2616b863b0fde17fa03cc9551c2a387c1428b2d0f21017e005805f11660b2403c830f1bda18fc17a430f83fa18fc40582d700b6018441880f301ee006c051830f0ef520c631f8cff05a20a8400d42f590160b5c0b1812303220bec0518d2511c90b2602f88b31ba6017c459871300be257c459880b00160b5c104897512f201940318acf02c6028c3098d251159017e02f8a3f00be002c16b82c90c7e0cb403c883105ea378a418c9750c7e0b5c20a80f708a625e445880630146349465942c980be0b246f0441585ae047c08e8e0b00b6269c3108c7d08550b26104800a80bf0b2420a805e8cab07f431f858319da28ba20ac00b05ea2b94422430f8a2637ba17acded00150b26005805f05ae18fc196807903fa19ac09c82c9160a255c07b8449129a11d45678dcf149a18843d9898305990b260fe863f05ae25d425c8acf149a18843d9816f059a09bc051806105e901e60fe863f05ae03ec5058ab7143a19541a1405f80160b5c02f86130c8201e420a8817117225a44ab830f08a22494032883101e603dc16485d7171e1e8c70f89bb113920c6032868585ae047a20ac453082a20c402f407980be19041bf800b00f225944ab830f08a224942c7c0650b1d01e620a805f0c820dfc0058079139a0194342858f86b6163c1cb49cd8c8225e2418c6411bf901e603c805e83a7258c2c7839703a60d7c3c640798c8225d202fc07900be1a6628a88b880bf002c02f841500f2214c41889f50f5a0b5c6fe83051bf20a744e64079801601e433bc06505ae19da20ac00b04120b144ba89ec80f3002c16b837d141601e400582d706fa282c16285fe80bf002c16b832d00be1054104837f0d0a019416b858f03a60e641cb835f142631f40798121017a269a342c85b060a22d233bc0fb023d105600582d706fa282c03ccdfd12f2384202fc00b05ae0cb403c805f12ca0824229895284130b5c104405f85ae0194165858f03a6284c104837f00bd0cb601f80410132026c57383a906590b2e079811e80f3002c16b837d141601e44a9845312c901e600582d706fa282c34b85ff097233bc2148b4d081619dc2dd8360801701e46db800a80f301e4005863b05b6194c45982cb0b0a1a12165c0791166002c1658a3b05f6239420a86990e2510564598305082a216251dc63b05b61a122a1cadb0a851a16182885905f60c0c4728685112d0b2e005863b05b6194c5b182cb06f9267e1be8b630bfd17b617f885680f3002c4cd80790d2914be30c86671459059e14e893f00aa30b203cc0790a5e21940b38c2300161a6438a416780f214bc4328c23001618ec16d8167133e2ac438a45478b5617b451d8d228a5f002c03c81670c760b6c329852f0a76151c458845118c129862888e028a8f002c497800b00f2059c2978547001527460ee87a88a8f059c16d863b0ca616142a38305141e1a6631d82db053a2a8433286530b0a2de425c8cef14de10a45268d23188e102c1e68da306da0b1c59d800e8a5f14bc45b88b11b7a131c34c80490cbe27442d58c131c3127362eb89931392340c5548a828d330b6c31d88b71a6e2ac44228665053a194c2c588b50bae36f445887e70aae0c246568883062a0ca41958a8309021f443a687511a0617c42fa81dd0b560fa4168867d1b6603cc34c835d14c20d02297c92f0c760b6c329852f0aae151c55882db0c7619941828cad10ba0c5413f89cc95630a74550866514de018c6568329014514be31d82db0ca6164c2a3892f0cca0c142978a0f88a2213a297c4b919de14bc33e45478c760b6c679416785b62ca40b34079801636dc00582db00f218ec32985850bfe0b2e2c2863b05b603ec2a38b631b1e010c67d811d05960ea45078165065a047c0138ab083ff1d34356407983fe01e24d7c451128901e66e48079135e37f42248dd69b93012417d89af915e0e3622488b080f318ec16d829d154219945378cad0652028c342806300f107fe31d82db0ca603ec0ff8b6300920df41c6865f062e04840ba82fb1b7a26bc6cb4b638c760b6c505c0fb14151a1614e8665022e)) (q (ReplayFast.packedGroup 6 0x1f9c4548c6106f233cc67d8bbb022a27fc1cc8397001a0d642fd8206901b044c45b8c2909f3117445441138632175c65d868a806f0c64037800b02120c0c01b811308921174496880511fe22544a9811709c206ec642879089c31994152812d19260bdc11a82311376051c0a5807f094e005a089c00b00de00dc18186650cd6146422485ff09f2225402f83711a461e4425d84a701b30a940968d3f002d00de18c83030412138422e80d9063209fc01b831908ba282c089827f0cca045c1048639021220344d98b49037615bc00e8c670ef21f54344868b1906180432e872d0a4e0cdc19c834d02f6061c585480d8632282c13f811708ba082408489210ede361c49181bb003a05b463381750faa0cdc641872c81b3199452a8899111a348444d8cf301c615bc3f9871b0e3a1f3c6414037806e00d401c880d0ade0362089c117041218e43328939122e044c3b14b4986861e345dd858519e233ca4d9c117041218e4332878712c6044e5dd8cf3022605b603d866502a2051c25d84a702da04ac00785bf046a144412a85a91b261744178868b13662bba58ac71f03ba1abc3d444e186320c0c22e84e1022e271c3b78c290f1a282e69a8b0c938f199424584a7097601ec0ea868394fe003a270c88d18522c5444d8d350fe105ce037800b1192211c0b9800b16ba130c26388cb1142117427184e11186271c18a82c90d0609fc50588cf0ade0c0c2fa88850f26264c5a48ce4938f24bc3f5827f06060cdc442872f0e62271c3818751119e1ea42b781dd0bea33ec2eb88d0883318e456c417380162d7422e88c30892232c4508cb3062a0b24104827f1416233c1818885022e1e6c00e8ce5051610643c18b4902da05cc5d98768883315bc0dd87eb118a22fc3f487170e121ea40ee82af01aa10642108cfb11a2140c5cc81e30a4e16b42d986a70ee21d3c32e87a099f718e45dd85850c95339633287eb05e20bcc11a823102562ecc7004a0b94160b22659c4491196117446288bf0fd2042418182fb110a01244e381170412233c3cd81bb190b007413f856f18ce1de43ea8c110d121a2c64186010cba17643968527066e0d346a94c678ade09fc4c48c7d066e13a46334c838ee61c443448a770c0234341574c7d84fe262438483371ae22b5a5a4ccb306e60de435688d09417271c1818884938f170c3328117041219f43cd8bb303aa265603d8a7e8daf08c4051443586e610d2082c1e9169101be0378d06815f320c15a406f941625342248a0b00de25940828ce50632253440a890f0212255c22e8925015e1cac4c786d7098613245d1899512d11b5e4e4898f05ea1a2453b89690cae197c15b88eb01c633ca057c319138d01be505894d089204140058ce50632282c4a6817f138e1cac4e4898f0e622054487893d0212255c22e8925185225a417a8a951a0a131426484e10c0a0a643438d1101de176c36886d50dae1d3c63d86c300de09f4023c047015d282e0828ce50632002c0bf810908be25d45058c850c8a31f43db4a0b886234ac67d41059416041442f4d53988e1d3a4cac5030abe07a42188a951a0a0a6407180ef087e1b441b98c7b0a8226543be4d4f93fe00bc1cb477d837a1df269ac71d0f9e3812695c4691852246a5d1c9c9131e2e8a67dc22112952bbe145862115de0ada5d1c379163228560718cfa9417282c50a4a31851a0c6464880e301da0474350817504fa0cda505c975141629b45058a3f141633945d1845f14612e8e084843104420c6422f8469115e253c4a5891b0cb218f41bc85811745282e5058d0790ea117c43f4a0b99ca002c6838a0a9a43157c58685030e361c443b98ac51a1b10842934d078862042422f8469123608844a58c29146332145188644844308843144cff946e22e2505c8b90606227417d8a0b11d533ee31e8263056e07743028a770d0e130c2e88d3499e72c6451381d982da18840ec4a3186321eb44c78c410f6e1c5c08488fb115e30044a48c910fe20c0c1048ac503c2224c06280e1146200743dc405f80ba017a672c00b11a6117c4644cb38c2a34825c8c4a3172132b6284853e938f05fc4e34c7d9312271a623c17b1a19310601b803904c52d8e18088ea96bb193c4504b2d8256052a589cc030c32198c582c36108592ac6016836c9553152c2a7850103ba148c6a787f095072f944574a3b8c6e15fc4bc4209854a03d41044a1591720c1c17d830312da23ac44e8a0b8cca298c6e08baa93db19646158b0a939b0a9410449bb82ca0cba4d3c1d506d5261e345868709961814300865b056e149c075834f130d0ece53184bb094e0eca4cfc12f1be509b62a8854b034609b21d9c3b3168d260e05686e6871f264c4c781e90ad20bd4682838f1625087e4c9898f063207a454a82f51a0a25ec14b829902ba177407786d10daa087c34e49798a1631ac2a8800d03462d72445c8cb08a2230a418c12d019a051c30c8d068d430ad415b80eb0d411df61a785268dc301ec0a88147006211f46c5468591320d2c4464415825a324c30c80cc861f0d3c02842f5931e27246a942218ad20c6411042c986320c5c45e428f86962852110c7b70e121eb44e48993131e07a454a8d0512f60e3c2a0829914ee00dc1ef85dd0676132407786d10daa31ec10fc6c304fa30ca104c4111b550666689802f085501e635b805080bf) (ReplayFast.packedGroup 6 0x21c40e2887d0a8e05ec0c38cf508ba139c274886f185217ec43d871b0e3a1dcc3e783030d161a242f485d90c0216cc1a683c30d7a14a435d802300e117a634586890cba2c2a2a3c03700de071443e863710ea002c433831919ea117443785a118520de443d85fb0e42263c38e876d0e561f3c19b868b1846151c2e885eb0bd22aa420e84ea8bf732445ab8b5487ff2d2443d41c5806e21d4005886706321f7c43881090bae1a2c3ea87cd0fa61f444c487170e461dcc3b6874d060632445aa81ed03d60ffc0bd8187188e1a943a286d30de6112422e800181de0ddc00080d50d5a071450b45458806101c07743ff8606218c29d83371846151c08b84e10f0a271c03d887b1b22140c5048ae90a4621bc0d6834900ba00c21e4c7d50e461fca01bc06f006e0f2427283ff098e130c0bf83050a8a0c6445b88b11b7a0cdc3958ba309f1151618c81e887ff0ffc272c305115d0ffe0898305063205fc13f83370e56263c4e48a7708920adc15a80e303ba203445843c9879200da09ac16b02690f260058269860a22820b9c27f0bae2fec19b403780de05cc01b885504d20f24430830707fd0f26272884483d307a41e486051529139626184c710ae18e458083190606210c1c6885d04fe139442d845d109e2eec2c28b19174600fc37f89d10c9513962e18bdf03aa07343c44269806e05cc037800b108a2154134844910ad09a618c88550606210c17d8049060e2184332811310ba18dc13f820110b611744278bbb0b0a33cc071803f0fe62c5432542018afe142c2e1848b185214cc29883cb134d00de01b8a83006e05cc037820104d112461808048840308041ffc4c9098a0f7418c827f0d2a22ec32c849107920a9c3f288a5116a15bc2d889d30cde17643e2875117790f262eb8565177207a44e2897a8403131c1838959060e0e3434a863912d62b041004269806e05cc037831902261a5413488bb116e19642488ae30f9a1efc4f4866f074f16c445a42a793d222da134c269060e11244ac4269822618e42fe8ac1060e080622e8926806f01bc01b8201171a0122100c03700de05cc00582010986131426484c7128a082431c88af125223ec400838d129609a44a483031126045c3dc82a712360de42c283c908790a9e2b781bb04fe0fb4153871b0e3e1dcc357875118221ea410a85f703ca013433942a780f6002418c8c9115de038c6cc84411246103c08d8151004e12ec341420182e600dc03788af125223ec4008319001609fc505894b054e25141008949037615bc1818893022e13843dc801d0bfe01741d3871b0e3e263c38e87730d5e1d4439587cf18221ea410a83370d1213a40f2868d02f6197433985f6874f0c640848c910fe2038c07581e1023603840ba89f71589080631b88af1272142c2bf89b30402152c181889309c22d22100c8af04020c0c3dc84e111250a9e18c88af1416252c31b827f11f62004084820904d225241818893022e1ee400e816d02ea264419b872b0e5a263c38887f1158a07846f442698c6e15fc614897916922f4a01bc06f02e6002c01b83a70bf6131c4588049052a0c6432f8ba504fe132426283dd04d20a9c38f898f0e3a1d4439587cf066e1a1c0c384e50baa1f9445288b513c215bc5f742a798be290407184c3116e2c6427c4269898e012462f8b5f04fe130c18c82a71766012417e8268854f30a445b4269809229040718441081e186421f83ff06fa151466782a7120e178c5f8888300fe09a412a45fb874e00dc263806f02e60c640058665116223bc3fa81e90bf51fd633288b10fea17ea477c4c7116236f42618319176623ba0f4c71d0f9e1c7c3a681e90aca1a045dc48ef8c72199418c8aef0fea22dc285857f1852188c667840f17522fc464547f5863214ec54a8a790c0a1dfc3e78d96874f00dc0b9806f074e24ba1ffc63914820c7c07181dd087e11041be861d15150f2630e8c6a874f0c6418184c7099213141ee800b04fe0f2440288ff112a045c2708791003a271c4a981bb0ade117448e805d074e09fc22e856f03760c640848c910fe2038c0f2811b18fa05d43bc8337184a1cb4368871101de035456243c9871a199418c8303098601bc0058639041226ec1e483ff06f233cc5dd8585022b10f408a861d13fe003463543ff84fe0c6418184c9098a0f746c3845d124222343fa88ef03760e9c10481170ede01ec6bc88ef0fea130c6488a3b01c6009c0148055088229fc1ff840f001e12ec2e383d4924719940ba8943066e05043988c710cf90f26104838d04fe0c6418184c9098a0f746c8889b12c6204448583c9022e1e345f4845d1246017451d83a78e361c7c4c7871d0ee61abc39587cf074e309456b85d90d1a1afa51dc01d04fe199426484c507ba130c18c810919221fc457780e303ca366408d8c7d12861e7c0a08ad3177926ee13f84c3137630a451d8a971767263c39584e3066d2d2608b89c706852a5e2bf850b0c7219943f88aef03ba15341008a7d068614c40178bde9377226c08b89c70f190e3613f8319161a175c2b2871d177d00de0378173006e012418c865f0d121f54391831f03ba29040718295152a0bec1c6880d916e2a5c27c403782e601bc0058037101a0e324d9c57f0a1627a41af805d146a36cc29a86751a1e02f45da493986f628ea406c665101a044c2fdc45d116e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e0f48112821721e446683190606225c2e1802312ba15fc6148bdf146a07541b582fb0796348c472406d8002360400088b300da000408489311206202400588cd10f2257c4a3810b12ba0b840bf895b16a606ec32289810f5a1edc06f898f1312324451880e312a2289c58d417f80020bec18288e510b219941d9406d800201b4459410b863215a431487ad0f6e0e3c384821e80db000400588cd10f20c644af8947008e25741708619120624c4036895b16a606ec32289810f5a1edc17d80df131e26244728c911462038c4a88cf3163501b60008303112e18646e14047808e18a2034c63914ba10ac1ad837d192e110c0b88c86808f266458640018002011c5364001808e01b46f18069008e01b4005800111420c640bf88bb0616042c24841b58c6e2b62085c6591162220c6d687cd0f7e042c3f381b5085210ac24484b7094a36fc3378667046a16ac06c834100f600bc12b41b58216188430c840b081a03ac1a2891900f6003c11a82f7144225fc12785ab005e2a9c337417f80160004034804700da228445d8a5d094a12dc5d484890c720c2c4418659081210ac57d831918de08240858667046a0d045c7807b005e095c2d5859d0cde188c3de828b03d901b6023806d11e903ae08586210c32102c206834505e2246411a800e80db01b4000804700d2002c1838ba11486042c40d895900de10a421584b7094a339c06c8341171e1144493406f9036042c30e86210c261864205840d068a246403d800f046a0bc417b816b144225fc197824f0b5616f413581ad1b72272c6d1406d808e002c03683190c9d01b6000806914ba129425b8639008e002c3278a43125e1024215834915f6082408583411b1a2e3c03d800f005e14bc11a8257049e16ac2ce8c071b0e188c26c8aef0e361dcc1838cdb12cd011e00580470002219438a8c2307fe3742023c2d300d20004005806f008e01245e08049159e102c17e8883186a304a023c8b111421f9445288ab098e0c640da81eb108a1cac398873302fe263c4e4876d14ee296434582b5056e196c32e85d904fe078407580ed0d9a13ac24a8b0b0e961a7c0368046836b22843328acf19de12e41ff861d0c42184c205867d17e229f41e681130b9a22dc59d859f05ee05ac197826b1762368a037c2d300d20004005838d125e11dc1818dd5060a0c6442b84c704fe044c42e863709ce10a4273806f0cca0f8c0da851119aa16fc2d482a50ba21e241f88b8f109d139e33286210816103409a81b5046a19f42e38b6c826b0bc409a82f688ef199418c8acf19de12e420583490cfa16ac1e683ff08ed13063c08c03113111de181847687ff33bc33284b90cfa0f34567840b07fe16fc1dd44778f0209fc6018a55113215bc29587790eea26243cb8a1a871b0b4c000806900160e3418a82c9112219943f58acf19de12e41ff8621081619f46b98b3b079a17321c6c8cb0fd619ac20b8303110a0e344688637060a211c3038acf18260ffc5a6840b0b8e35121ffcacf1826042c270840b068a171c2df800e871b24bc26387eb02e611440bf88c3108e2b3c677810b09c20d741a242d38002297c03486390812002c16988a1108a0c640bf81eb0e561ccc4c789c9071a1db445b83c311520fb452e84090912128c25a84eb1752130c5778cd4871b263c17a8aeb1a0907ae422817f03d50b4e005800100d2031452f8303071a0c146048a5f10862174204863900de297421582d307c60a943c4802d005e29fa037c51300dd031652f889080df0a8c4e1406980d21a64034886500de0004034800b018907b64c789c9056e2a4c57140c59172102408488a1018a07b409c830d12d618f4214842b09820f2c5b48477087a0de403843c3944e0de450a41ed8212031418c8845117622dc0f683fb0c8a1eb44e48ae309862e8c65f41ed917610246c68ddd18de0824085879880df01a443280691172002c000806911420c6403781ed15e5088645b8c29115107b60bf87b7131207ae6de833680df297c422406980de01a451e8115860e114c4ac4069800201a4162885280d301bc03482c50001031618c82210c520e3c3d6406f801600040378a6d0812193c08a83071c120312070c5730c8903164308303082e04244b689131032227c4b38573037619144c087ad1836263c104810b19222d543d380c503c20074070411588560d6c183896d00e311a4493406f8002297c38a83050016000452f8891081210c4170810910be08842768c0910ba1eb4332863d131e298c4d28afb19220f8c15182a501c633141db40378d2e3762011c1e91415000601b8001060a2192000c03714da00dc420800b00de008c43284e310ce21d426184c710ee18e458084c9098a0424038886f000216846148bbb06f2045458c400186321f7c438887d00021c7c4c7874d0e560c0c19b8cd710c6308c14181170d4a1e143a089c706ee33e2000c87d10ee18e46488b5501c607b40f5843f08820dcc20780010fa21d3418186ad10c60ffc611400190fa175c18c87df10d62ee460e865b00921b34000828307ce36445a48dd080030c643ef886b10e21a9464687410da61bcc1de8c1f07861cac39689930e220c0c00043c386060cdc4318273022e08d42df878500f609520e2cb0b17ea1a1a038c45d10e9008e01b886500de00dc420800b10ce0c6443a87df10d6) (ReplayFast.packedGroup 6 0x19940c381170c760a7459282f3025e174a06fc46101bd08a63328187025e35aa06fc1130cd60004182830305f620744108049028619940c380df062a0c6464988250f4a0a745928d65001d037e0898001060a2074181882105f601240f680df04522c8210fcbf513c22c2c28286c4830f12ec07cc5c70cf9037e0008305103a0c0c410811305f601240f688390cca19ac0a187d7105220bc06f817502f6061c19a820b0976129c07c80d9103e1e942b7801d08ba138c2748c670f3e1f5410f85f68417199433581430cfa171c2df8d6b025e053403d82490fc61e9206fc0df00020c1440e83031042044c17d804903da20e43eb8829105e082c40f822981f20592105c27f0ade070c19b85b30b5a1cac39689c90e221dcc64182af098a182414882930e9e1df435340df80020c1440e83031042044c17d804903da20e43eb8829105e037c0b280f9103e15bc105817b030e117421084e318ce1de43ea852b043f16cc2f4420b80020c1440e830310420bec02481ed1072059407c881f0ade09fc06a80df0fae20a4417833708421cac39689c90ee6320c2958527098a16cc62b41ed8cca19ac0a1848b138e12ec25380d90f490596332867d0b8e16fc6b5812f133e053c03b82490336059417741c384fe15bc19b872d0e221dcc5a041158c7e07f44df41138226000441e894d08c2257a089c113128e0004588411380020252085c4bb094e1f643ee85bf04a9041e584815100f61e9207cc66b0286199425d84a701b235ac3d285bf046a2c0a05fc65d098a1a2204ac46d162220ca031c58b0a7214cc1af8c488003018c0008d80801b003404a400180c622cc00080630215002e2eb899313923372000c0631166018c4568063017e1c4c031800b00021fec03284e1022e006c0e7807b14fe00c41ac8b47025e129c0a740bf8016018c000830506060bec42c889711ca138408b801b00b6073c4e3807b00620da41e68c8a812b163416e820a80e3102c3e04063817e018c000800b00e20b741f2841906fe07b40318071000202fc16e841900160f941bf830712b2114404a892680e302fc031869300e21a6408a81c280e3018c05f800100e222e445d830d108a31bc6ee8209022e1e6402d81cf00f600c41ae8cbe80e3018c05f80010d260c1c47a8a431742070c08b82090f4e016c0e7807b00620d7403840bf80c6000400580bf02260b741f280f9020e07b604a8d368227018c05f8113108a334c18486651106298c25184b5006e2ea2089c6970972276433f86190cc619844538ba8817f018c000800b017e0b741f280f9020e025408941e98b7e2d82089c30506060bec426804907fe283c6fe409585ba01942c88acb07320d5404a410781f218e465e40bf80c60c1418182c5108630243328a6307c600de2df803680c702fc45780bf00c62f9205fc0bf00c611740898001020e22a2089c45d00020c1c49381078d2a294a05fc06308be28fa031c107115e0c1400081e905ba33ac0838855017e018a07ccccd0f7502fe0838855000207a416e8ceb129622bc005863917ba194c5ea891b0aae25241f68a03112603e45e5409587fa025405f89e30451041e0f4800105ba002c224845d19d6041c18288b117ba22a2083c45d08920b74083884f17ba215a083c2dd08ba018c5ee81071151018e16e85ff06fe018a083c2dd17ba0c0c44680f9125d018e032859115960e641e2806307f903e631c82dd0ca633340ec80f9007e044c3358143020e0d141da8be2820f073c08341d98cca110c0ec843e83d307a4457830503d222bc42a8bcb03d225344578469123625d4000820917a6019433581430f72073c03d803114fe0d643ec812f094e1da20f4c1e908be22e20f4c45f1b8e28dc22e892510be000400581e883d7037c0e041e9918e0194335814309c21e8c0e7807b14fe2eac3b4812f1afa00c20dfc3df07ba1a2a0bfc7510be905b62eb81be82270b7431c841101ea194c6668442820f0b74089805b00f6058c091811f0062064408380a317ba0a146d2836882272f542c685c303a234b2011c2851ad1000600088b30002374c01180010217002c181889705f60c1447283ff10b1008e0008d810002008c459406d8632044a011c00102162544036866b128e21e400588cd0632202c404890312620a34181889702da256c0dd802312ba36c42b782fb060a239442c814309c2006c00e817f02ea064419b89910e561cb439780ed131e27243b9870316aa1a8456b81dd03c201340558987123e248c2e8861f176105fe03d814702a22d4409784bb02362d1c0138a7e82db000443c800b119a0c641818897021601b42e1802312ba18dc285893917be302c0e681d505f6006c47284e1054a1994691862308f212fa085c06d0002251c005810b12b622cc31c84310cd621e4466831903760c0c44b802312ba36c42b782fb060a239442c86650286082400d807b03d207ac0ba816d028e0544261812f097610f40bf8b4718ba187c57782ed0b7e0d2c38d871d0b521dcc3e785d10a4e180434341eb86320cdc4c8872b0e5a038c5468773144e18045e2891e83d319ac0a18209003601ec33288cd0632202c310840f02fe05d40c58191066e13644a1872b0e5a05045d187730cfa247c2d58aae82ff19940a38151025612ec5a385bf046a0dbc12a410b80da0004005810b1165)) (q (ReplayFast.packedGroup 6 0x3fc58f847111622ea40808abf07ee1b5a0b7c7e708a202941f7893f1152185c0b74451863a0c6c26e86c70eb60f5623283f286cb229441185d70aca09fc1b285f50f261e7c4e48709182a36bc10a804b169603fc23883f517510d9618e831b0fce159413f84dd07d2112410a86ff1392305407f80a507de24fc45486170cd2162c2988357175103fe261831b114a18ec5a58b1f08e222c45d480ff096201fc1ea83650f311126025804f1579083e3808795175a08542fa804b1579078e18a865904fe15941b885d7064a0c2c2f887930f3e1e544c986b10e121efc615866f091e078c107821303ba0b54071841f0221083e025820f195a2d2a0f1c31d0636175c2b2827f1a8208540f1804b16961afc28486c50e1608b2210c565116a16c428185f10f2a10763b987bf0a4610743374371984e273c6174325807600d401c8543042505be2c585328253128425880d981b2199c00b401d94da007407ecd4d00da2d7200eca6d1a9a04a431d81d9082e326402480fd1176036c00e8bd9173500764a08913103209fc64c8049053a175c2b281090c760cb426e896715ea1aac2818b990376227c2d585b311ea0dc420781dd03ce05bc1668315065224ec0518b09014a1e9c4ee801d086223043ab86a507e605e41f340fd8c7603f45ec830702cf119445440fd84fe03f2094c1290c760cb40ec8325107e22ec64c80490606227c18288610326045c08e812301e6059c3d3861719ce07540148d58882712c40a84325825218ec64c8049053a34643298d9d0b160c1c19288b0825329b431d832d03b204a441f88bb12d6259c13f85d705f6012414e8d9d1b2a112c493838d06520b340ee840f9a062b6c3d441299a9a18ec13f8c99009203f614e8ac91b09033607e812901990ff631e8b8087e3338c21143ed879616d46298794879709ec66443c58c761e3a175cae105d6052a1d9c5930ca50e3e24282f6871b25f408e812301ee12021b7c63b17a90da631d83e116f225aa1accac30f590b1e2af82c686770cec19f853c865f076431d83e0864b112c45442c7836e16d41e9428b8c7e2ae2115c3f9014507660ec8417003e22ca111c1810d7d080630c841301b107660008417003e07620ffc12f183d03fe20880ff0881040614e8a6f020229920ecc4611045071625d85ce838706fc54e81530c0a0c920cdc1bf0389054e63d8a9c822719ec3328cc28217197c32d865d06261c9c3a740e98cca012206fc6411265014e332867a803f014c00f8be481af1cac39689c90e2229dc1574053803e374c000801f08c2291a00fc01f1bae007c089805301ae0c5418c83171192092402440d7803e2f2c0008d010002044c00f894700a6199406b80df1192061c41980e904e6042c33e85bf0fb204bc207890d09ae04bc4cf814f00ee066a085c1170cca129c08580d91bbd040e235894681d318e44a38185066e264439580e3131e264c4e4846b123616442fd894b03b2175c1b9868b0d5a130c4a484410c3a28ca06fc8c9051a20cc0c2887505be09fc4d88ca913221cbc4a580e90e0625141008bbb12922e7c48d40d78226014c3328187003e251c31d829d0492299c53789ef00ee035c43a82d9050e042c33e85bf0fb204bc13582f7016a091c1158223199a1644163891b03b226ba06bc053003e199414e8a6f14ce27bc03b80a50562044c0c38947000220cc2358d0108aa035c06f8665047e06b40dd8a7f156a141a06fc27f128e000441989b10e5a1c4439589c9030a23ec4008113055e181453b8bb90d0e1314264851f161616cc0e140d784fe251c4d887310ea21cbc381872d0ee61cac4e482ad01ae329448d863b022e24a447d89330f72271c4a4856f0f5230340ee80c317721a1c4a585d10b0a0de42a740c38c02197429385250b661ce2029cbd3003f037c089801f062a0c6418b88cd00920c1418188590492225a00fc00101be20dc089830506060bec42c8897009219940c3801f0e5a1c6c38087cd1a02119431c891f0206233464880e3021a030c19b840f00a636c2081c665030e045c405893f05a601dc19740538cca045c4058b4701b2040c0e783b6803f044c06f8303112e0c1442c82fb009219940c38001106e036c388875f1a0211942278639123e0a2c4668a17035a014c08184a70916007c4ad81d919e6030c1b9895d03fe1f4200fc1ad0206038c00f8175133d040e332811710162d1c06c8a7f00f60eda061ccf3088225742618e04803f233464886d9003d014e08b880b081e10441a28995168d007e0d688cd123e199441b8809120624c44c88c91022209cc13f827505061c7c00f80530e9a268c35b86b502a61cdc1bb82c5168e129c245895b03661ab434e895d0186040c67942c58b7e08d4128428b88ca247c2278303112e0c1442c82fb009219940c3811701b6202c49f8077058a0a2c3ea89890e120b4c197c8791b620cdc0ba810f04d62b5c5a380d912b6271c1db42d38b222912162c0770cca045c02c80b5003609ac06c428b9016199449f8077053a247c31c8187022e0a2c244867d091616fc5a3826b081e02f4311851718ba16141cc428b9016199449f8077053a247c31c8187022e0a2c15781ad14fe2d1c253812f04d6103c2458487017a188c211851706922dca145c91f0c0a182c5dc842312ba0d2462e8585072d09ae2538d6c8493) (ReplayFast.packedGroup 6 0x106c0f080d50f421a8c62b86d5099603ba101c72b0e5e263c38187f3162e2b5a0a9c1bb0ade09fc19b815303c618042928771131e1fc46ad87f283c70a345d286e702ae05541e4415384fe0cdc2b7868d015a2d9456b41118286064c40d82db05d6048c09484b10f4e339c02a893e81ff206c31b8315062e0c6402488d505b60a7416682cf040a080c07b80f312fa1e9c07f80a281a322ec019c03314d9031e1718041153100ce06383070066042400e853b01a204440a981af85be2de20a9c27f0cb222943f288b50b6215bc0d78c05066e17640bc818102a627b4247866e835f15bc395872d131e1dcc0dc81af18821fa20d7c27f0ade1cc43a885f70e5a1dcc0d8872f0e06196460285d902a619bc2478c2b0baa076426e84650e9e1d243a586fd0eaa06bc61e83f282a715bc13f87c70f8626243848775066e06c40bc8181021e084c01c808f0df607cc0a981b986720cfc29141af8ade1cac396898f0ee60acc0d8869f01ca0a6415b41538f7a1f1c4c789890e120cdc62181790302054c35f4111803a00cc068830100921964186827f021218dc0ec81110afe142c5bc87e71bba21140d7854d0ba21a1c3ea870903c616ac5ef81ad037236ba0f1c6590fce30142bd88a903730b8c0bf41af8fce0a7410282bf127605ce6b38b25024f2ea4258816e82230e9c158830100921964186827f0a76076426e88a50fca377442288b50ade30142e885d50bb20444615866f091e1194452869b0ea61f943f3827f1152049c4f083f302f217dc64d8336824f02940c0804b127e0cdc30b872f17621c0c50f41118ade09fc3e387c313121dd419b81b102f206040478b3102e50346019801d0632228418b8049062a0c340ec829d01a216ac2d888b50afe2f7c51a802f0fce377442282f9022e2c946b38343175204a4096807f024e0bba068c31700920a7418a830d01a222d46ee8845164a359c5d485c51816059a068c31700920a74199830b063a0c6c18c83150cb20c3413f86370a76076426e856f114a1f9c3f28ddd108a0344615866f091e03f4052893f0c2e186420f804b114a15bc13f86590c6e14ec0d781dd05aa038c08886db0dba1dcc3a881b1181a1aa20d7c04b0a76084c23286ff18c222a44e489b902ff113c45840d18ade1f1c3e181730d621dd40ee81b105aa07cc07186f70df60344047804b022105ce2b787c70f861f1438487610eea1d446218213036217dc02584490d7e125c1a680d10d3a101c2114127846224ec0a640338066031e18388aa80671d9400e81d909ba00cc68b830706160c041868049024e21140c98883022e05bc2448129018e1e642b7857b116a017c454416f822e05440a5807b025a1e62093c5ab0b6222d42bf8bdf146a220c422802f022e064c3cc810d825a04a40a540c78cb219bc13f8c050bb21ef43e387c5139226243848751066e17dc0ab80ad0dce00d401c82128067007431b81d9062a0c5c18c8049018e00cc3eb87e905b60a7416782cd01ee03cc10282030e52028c4be80ff80aa048a063c319003a0c1c18588a1062e012418a827f0cb218dc14e882305b60cb416782cd16f203dc0ee8205014602945fc86b9116a16c4452856f018e125c24780fd86360c7435f870b062e09fc5a58b0b181a14143c987950b321dcc66840c78b6219bc3e387c50e121d4461982130bee0e14028401d83b2137400e80fd110220644898941103625ac13f806d0aca175c46a82db193222ec41f80491bba0c1447a80ff02de0ef4673893f014a05fc300810d03ce031c0bc833707ce1cc41e08bf6821b14fc3c189890e120cdc0878212818f09fc2b2817f0c0618141cf80db0bae1afc36386a50dc61dac09381af055e357406d85d7089e13440b9868b0faa043406341af8e1e27245c9868a82ff175c5dc8c6d0fa20f040bf416f8606175c2b2827f03b213740b786570c02196c32e893f0d361d2405287530f1606bc0f386bf02f20f541f341af8aca103c29f85b9072905be18185d70aca09fc0ec84dd177231b43ea87d113121c243a883370bea05e40c0816f037606e40d782a903c61d5435f83f303ce013c10941e38e7a1a742dc8407183103fe07e801d110225ac03688d511762064489894105b620fc64c8049053a23d46ee881b082e0c5418d831d164a24ac0e383bd01fe195c5f08bf4838f339c6b28b6881ff0e0440c894100da235431d827f1932012414e8333063a0c6c18a88f501b6175c2b2881b03b2137407f80a5009624fc30b8ce7038e083c10a87110dfe1c1c15789930dbe182429f8bff0221071e0d681bb12ce162c6ba40ff863a0c6c2eb856504fe076426e8bf90d8e1cec3b5875b07e617d43c9879f0f2a264c4e487090ebe30545c98473080a132c21189a10a060d4a07eca6d1a9a007407e82db04fe19640ec84dd0aca175c64c830b064a0dc46ee83071046229407f8bb9198231b43ea87cd0fa216bc2db866d13121c243af8751066e17d40bc818102de043c61f821303ce1afc4f086f101a210140e38025084505be2b2827f1a8208540f3844881ff0124183830d108a05a445288230cb209fc2b283710bae0c9414e863b03b20c541998b250842078c2d585af0b6e0d940d6816f0bea1e4c3ce89c9182a03fc052804b0d8201ac144c25904ae0406118828881ff130c18a8b2506361f9c452863b1696))) (q (q (ReplayFast.packedGroup 6 0x365ea81d1001a089a022c01d006616340ec8045195622c4227858d01ce27ca022c01d006616340ec804502fe22ec454830d108a0c2c4418c6f03a211ec3f380630b8a16f45d440638a72018c1ab80d882ff076400e8033008a05fc29d837f0b1a039c41188a902f3294c032839909ee048a022c53b003a00cc2c681d9082e0e041be80450c7231a454788bb061a0c2c422888303a231bc0bc861d087a13cc277816e82f314cc5ad85c50b7a003a022c44b116100ce02281d9006603a445a404583b200cc07481d9006601140bc868f040905e600e846501c90116019804503b21a3c00e81790c7232ac2c88ccd151e22a42eb82471106020402482ff108a12cc1218203175105e60ec81791162100c281853b0d1e22842eb85590342197c07f804883430c643478d970dca1f4414a875100920f2c0404179803a0b64197404583b200cc347801d01ce279402240e785ba208a022c1d9003a00cc07388b111520764022868f0aba0dd44508319041e002c32b87710cf216ac50440e78d1e294c41140338066306a072c82307ca22da019cc79003a07641328033117605e4072896b0c6e161c6a388d508ca249c5c38bbb01ce0684227868b12b21f5439185fa8343130c227895906f22e045bf8549042e086c5e7859b0b4a094452140e78ba2113c4ac83791702154c278821c81cb05e406d8913103200742eb80e711aa0a340d0821f089e1a2c3ea87d108ca1c5c391874d055e070415b86ad0366039439f421f8cba196c301828d0a0615642eb80db1282244c0ec84dd0986113c4ac8b9b0702081c387875d0ee21e4c157821f060a16cc290869b0936108a10fc5230be217bc1a68283167d081e4c7800b086a0ada0d0c28d0a062ee43ea87cd0fa21c8c365874d056e18d420086ad01c625641b9820682f3007418c88d501cf0b4c5cd403384ca0b9400e820d03b219642d8829105b20a64183830b1bba22943f288ab116e228418c82230faa1f343e889890e461efc3a88c2b0cde123c0bc828304ea00cc0d080e7056e098c304829703e21bdc3858749045a1b220d0c08f043e1c34116829703420ad212dc7490dee07c2019c5d516161d2407386f700660ada0bcc65918560b6445083190b0e22ac3f288a50b62137419b8179030227b42f885f30ada0fa445483f30eaa1d4c3a486bd0b2e096c22785e31162154c1bc821c84470c1c4508319003a0a6445b85870c6e0c3442288ab0fca22942d886590d0e2b8c2e885d50bb2130c1598c2b0cde1224247874904460aa41418b1f116211945c088a885530c6445b801d03b20cdc395872d0e621dcc3a882e30ada0aa2171c5870c6e1f9c2fb83e909f624ec0fd828504621534280861d0a2228ac694807f1751088e0bc82228567130c3de88a1063222dc23288a1055322a45d1817e853316c432c801d0bae1564281830711420c645dc87cd0fa21dcc3a687511412148c35685ef11520d241b983e90b220e42148c01d052216c432c853b0ab2140c18382991b2e10743e64299860e0c6419888a10c760a745644265803a099416e8d1884cb00740ec8265107e22ec675896b0d56227c47a816982d2064c091805b021a1e9a132c01d03b20994148c30719d622da132c53b060e0c346ee8823108a05a40c9812302de016c0948798848f158c1f6420f9772271432342078c72110a102cc61196e22da100c66501a20802101c4af0b8e19fa07fc0d11bea020200ec1d9003a03fc074c2fb01d21a3c182830311bd078e34781e31141080633c867b1af616ec24f8b6d06121e020f1c06d054d03fe00e81d90d1e03fc4418081114638642598a730cfe171c61b408191060b943328dd9022635ec2df808081ff08fc1848b7d108a034625980528103127c5d440458d1e266c411403384c60a5c0f840299a3601fc06c401d882e007431b80331102020408480d100520c0c44f80450afe142c5bc82df11ea306c14e892b01fe28d429a82470b8a16f46738b69071e188a07fc14306ae0d7c67387a70402188a022c0db0606227c13f881b1282244c40c81d9082e259c57a856f124e0bec02488f5019e2b5c6218045009603fc0f088d5051a2b144888a9c819f06ec2b780db04fe1bfc380870313921c443b980cf055e181430482910d0e1df434f85d91a6605e462541e187f20fd4673893e805303440408033005200720a9cc3f187500a618b80490632235414e83151036076420b8af5124e161452188f502862c940e383f501fe113c4ac8c6306f20eac014839081ff16141cc837901e3113c4ac40818066220413f89411226206400e863703b2105c41f80d101fe0c1452188f51836064c0a1811111aa02044b3857f0a1631ac0a9854d0ba2078c07187f30e3a07843e785ab0d0e2f7c32b81d50f4e3254078826f1611078e0a1811b03c607543d382a51061078e285857f17be14d42e2802907120daa0f0c14303261c7c38e87510f9e17c42f9868b0af60fa4261892709f6017c09487a682a734c41038ce704ca097c2e28d6e81030a3413f81d909ba080c0a985b30b5a020432e874f03c61ea456b81e1008a046c07187f30e361c4456281eb0715078e14686ff0e02263c38887f1158a07ac0f0838a8103076426e81530b6609fc19b81bb0ade0a340f180810d1a2b5c37f8701131e272438887730fe21fcc3448ac503d6) (ReplayFast.packedGroup 6 0x9fc3d487ed11ba0c6c18c8bf90df206c2102c6610cc62a8c5b7407d80a204a418a803303b2199414e81ff0c8a1edc3d787b50e121dcc3a8803500fa0c0c102884110c6359c109420583b20c5414e81ff0c8a1edc38487af0ee61ed43a8803500fa0c0c10f866504220294102821b1ace324c10e8b3d091624fc111c0090f0d0816198866515ae02ae05582048423076418a8303043e19143da8751066230bc5fc86f90421087e25984af093e210c5928b6c84230c0c14e8665062a084410d8d67043a2c9424581871aa1087626081c51131086e42d848b1085084632283310f5e1dcc3db87090cca0c6c18c87a903632b4c5cc8da880fb0cc461783150cca0a74178831d0cd608443f3884510ca12cc0c98d67192629bc10b88b503620294051823704721e6403e800e83630cc418e831b06320c5c5fc86c30df21c940d88312842f2fc433e41b1858e16d40d881b71861084633282f309ba207440f84b31ace19f42d58b3b0bee08a46b58821077a170441c81b7042208545ce80ab04b907fe33285790ad6210443d84b305e6071460181fe84272c940c38c1e841322ac3328983040b2b4c2fb405180a208120f9c7eb03b2191422685570aee25bc4b988cb03e6230a102c31904d10146182805083bf1914226856111c6316c47441338c8a11342b08954806b00d401c87df04fe15e4109405182520c5c02888a3062a208c1558131889a22c2028c317114604a418a803303b2199414e87e71b7a0144052830911062c945338b3d05e6028c09881330f32003c25780f880a30c5441188ab0fca199418d831917f21ae437c844d053a21942bc86450f6e1c2445880fb0c82069416a853b03ba054c619846300a104a6094803283830b5c3328a67071904a6006883d062e23ac18c88d3117219940ec804510be12cc51c4045801a371a019c00d008a25b4233800d008a25b401981d9107e070445d8a4311ea2e840a1812911aa077c4b58c510326081410487ad0f4e263c02d8c9101c6046a094c1430326206c16b829d042e25ac0fe863f05d60aec09480570f4d085e29d8168840b206c32289bd0aae15dc4b3892703e7019454c8379073207ec222822a83bf175c2b086450f5a263c4e4800b0d0e1a2c30284c3056e10ec1038958838f1a2c00586050cba0adc21d84d0838320fc006896d062a0c5c18c88ed11aa0aac6284045860e01120c0c583126d045641d81151071017e41082ab11290116022805e82ff0604141833682e7045c40b8d6705e2324c11882350f4624ec5b3807b0825017e01981731046306c18581d9001a0c3445c817f0aae15ac2bb87e7108a220c45a88a90326045c032805f142604a40b7417f83b2003418688b90cb219143d687af13921efc5dc8687061617444228883116e064c0b78489094212c43378ba90b56199c5304107965a041a0b9c31506320c340ec830b1142306c085c29d10462114441819302e501762268417053a2a4402e82d705560b340fe895480bb118c41d8b3315f220b2019c00d006605fc4b68467110200344b685790c8a1edc182886113120bec47681d90216290c0a1827f066e05d441f844d08c6256449382090f4e0174091811b01f60b820dcc0a70312077c34f86ea8343175c29f868b0bea079c0ac898282170c14233831911aa0a7418a8861107e0c0c0c9889f164a042a0bfc3070065049e12082148217071c2588aa2806700cc45d40fd81fa16cc2da810a81fb18045d385f70a460efc0854033808a00cc43240f1822e054403d878480671964019800d0d22076413f80f101ce2bcc2bc87ad0f6e1ed44e489890ea20c3418581270d0e1a2419b85d109860c040ba80fd0b5622dc4518883108a142c0b784a109622ea43338e0282f3118c46d412786160c3418a83170632208c4518883108a22845928193053a359c09340a7806a029a078c27f0cb200cc006869103b2039c2bc8af306e21eb43db87af0f6a272438487730f7e1d44186830b185622d441188450b6230340c980f116f603f64c285f709122f0a078c31b063209fc32c85b1130a06e40d885f7091e1d3c37e81f3042600d405580fc81cf003445c40e582a201ec3d14033806601160068467117100ce45d800d0d2219640068033008a21fc43380638ac20c641ac8d48808b01b4450403390ca175c32c800d03b2159413f830b117219143d687b513921d4460e8bb9182a0c342fa831509860fa441188a31106211414e8b250326359c27e84b1175100763208a9a801b003401981d9003a03a434782a6803b003400e80330b1a0764022806301ca25ac52188f5174207445568bdf079a16f45b484a107ae03c2072c30700c7003400e80330b1a076445b88bb0c6e142c186884518de377465881d1155a2f7c1e685bd1752128409782710cd21f9c3cc88f7132d01160068033003a018c41f804512d5018e00e800d060e0392022c2dd16f1003602281d901d200340738033003a16340ec80451a860c1c52188f51742074423d881b00c617142de8b6881cf039c022844f1a75039e022801d01ce00340ec801d0066011429d858d1a3a0dfc183883f02f2249a006c465008a007400680e785ba291a006c0e7056200cc00e858d0702011429d8417060e20fc181800d113d039e1c0853b003a00cc2c6841701ce00cc1b7801c81cf2354412830b110a)) (q (ReplayFast.packedGroup 6 0xb5c26e86450f5a1ed44c989c90ea2045402b84b3045604c4533814385d6204c7004131853a0b5c44d863f03fa0b4407d844d112904560df85d7177217d42f8833b0d16196c32e83c1015a056437740578cca0a7416b884303822cbc42e8cb114ce0cac051863f03fa015c16880f30f1102ae0ec800d0066014403e805f01fa087c055832b0652045413d83370fce028c03081310aae158445b8deb145d04c603e80fd00660764006805100be087c0ba8115053a0b5c32287ad0f6a27243a88143116e18fc0fe82d101f604c20a1c845096609ec0a141158cca220c42287e7127e12cc57040fd80a203f408a81a10e561cbc4e489c103be11343a3865f183a118c2ab85790d121a1c43e886f10ee130c2e883fc8343045407e805f00fa076402880330342302452482fb1846064c25987ed03be15e43d687b70f5e272438b87090ee601e447382050915068608a80fd00a236f419b8c2311462df417e85790066076402f8845096603f4451865f114a36f408a82b10cd6137402886450f5a1edc3d787b5132627243848751037e00d40d083210d0e055c2ea825d014e17dc10a8c3f02a61bdc39e81bd116a16e46018229077a2ea20dec1bd0a3a0a6c34e411581fa042e0068c1681fb017c03e8033001a076414e866501fa087c2bc85610ad615dc0ff88410fc221f443d886f06560ca40c984b30c7e142c0518c03038a188c1fc8c1f08fe13ea083c8b1116e22a407d8b1880bf017c697407d9792003441e803303b2017c40e84b3020e155c2b0856b00fa042c08a88390652300c2f141078066017c40e81d90966199402881eb04f620845338107160e24ea0d9c7470f5e1dcc3db87170f5a27244c985d70a062ee400586490d16196c32e81b3055a149414785b304c906ce30282af036610dc23181ef0e860dda03ac3ad00e9041e08b8106843318fc10c42258c7e0892036c62d00d904163198104840f16244ef41cd85b62ca20d3c1cd034d024e316820680eb024c03a428b8c622e8a138c09f081d09a62ac83d284cb00ec267425d87b2260a100c9fb0401002e316800a844b160c11242518c6e272a123c5f90d0104162af81048483004c70f422d854a1052066c2a1019908ae14e8a6e8453129c6bb4227813e1fca111c09f0fe1025626e8094842312ac5c8420b879e2ac20f5c81d001a20f432287b71312208c181882103b206e6259833702ea082a0a1c5d70bea2ddc34540fd80be00cc33280510cd600340ec8211043e19143d687b70f5e1ed44e489890e2e1c243b98751006a03f418181b9019601e442084b30286371468a40cb8cca19ac06584b30286122c68a80110445068670d81a081971994533829d0436216c257849f0b862db411a850d05ee04d42d480cb168a179203cc1bb00f20ce419f852683730764006803300a2017c108821f0c8a1edc4c487ad13921ebc3b987b50ea21c2401a80fd06061c5c332884310c62224259819300f203564cf821c80f309fc19b81bf03b213740dd87a915ae1a3411382af03d603540dc81570c0219742938c25069601e2113c6050c120a4c0ab877d037103f607e8883108a12cc0c9816e81fb137442284b310ca211413d833702ea06fc33280fd041322d44cf821681fb229413d866b01fa0f2c0ab85d90411087e332885f096622e451b8213902e3452108c29d0cca19ac00681d909ba20f440e881f096609fc32287ad0f6e1ebc3da89c913121dcc3a8833702ea0844181882114ce050c0834211903a20bc41487d70cd619f42d585f10bee175c2ec89831076055c31f80fd089a20e441a81c51806142c5ba8d6a80bf003402f83050422208c45c856115ca22da108c8b90af22192090c8b5116e02de2858a3280bb0b5c14e81d9082e113402e8a9106560ca455080a312fa018409080fb116101f641e8579103d017e028800d00fa017c18288b915ca191445b87ad0bae002c4e4868b06e6130c5958130816322d424581d1095e127c1628ba880bf00cc332800d03b20c1445c86450f6a1d441088a671b7a1f9c4be844d116203ec02f84af093e2ea42df8235164a0cac051811b016e02c412a405f8cfa16ac2e385bf0bee017c5d44211861206c6182888280fb0c14411405f87d2134c27d40518066076418a83170632014402f807d117904a65cb879a80fb211c3328c93104a064c259807d054622843cd8303172e221203ec847104a22841818ce51109017e0288129006601f402f8317104e212445181d9032612cc52481b105ae0c5455581d3889a238a02fc07d00a204a418a803303b2199414e805f0aae15842b5810b05ae0aac145837f15fa21740328c9303a5042e14e8665103a20ec08a88390966324c0fe863f14fa33b415c405f862a02ac0ec86450f5a264c181821f02160b5c57381c104220c54226805e83830a7416b828b15ce0aac10f86651086217442b821b0d5a07046ff410b853a199440e88211926359c59e8b250f4a35ac00481cf0b8e042c49f42118cca3452099c4b30cf9042e1438a9e81570a7433281d910460b5c155828b108a22dc09984b30bae15843da810b1ace1d441e58217116901f60288129062e00cc0ec807d104e077c42487b70f5e1ed425981930e121dcc3a888a3060602ac44341b1853e0a845cb88d881570c5c45188690af209fc102848b11ce2b5c05583171146) (ReplayFast.packedGroup 6 0x127c5308b6c811f0c0c422405d80f20764006803300ae0014043881d0966017439789c10c8a26f42318b330aae158441c882d1076300c1bc850b0c7a2f3a02ec005103a011440f807903b20034019805100ae021c26e80a7104207b441c89bd0ad61eb43d7898f13921dcc411822716aa0774073828304ea01740ae80ed0d121a2c41a86010ba2175c2f3883b0a46154c1a5882c80bb27242b5882f0fae000e04786c70d861bec3b586d500ba07c4001844d01dd039e0ec803300a2001440e80a70372208206ec0830bb2062434385f10dd2034e32e8c38814f0c0c411407d8e8e1eb43da898f0ea202c412e85f680f307640198057000a211c412819309662284181888509c2045c0944045800a076426e805104fe0114069806d01ba15e43a387ad0f6e1ebc3da898f139200d44c487170e121dcc3a88c41037e0cdc058825d014e17dc10a8c3f0b5606b403e82fb00f223a44738c4d02f101f60d685ab1146229445b82950cbe290407388b5189a01f2073c51d037a1b2c368854481bb011408540d3808a015c057c8bd05f62282022c27f041a001402b81d909ba0144019800d0cca011403680870af21d1c3d687b70f5e1ed44c789c9006a262438b87090ee61d4462081bf066e05d4058825d014e02bc2fa85f7042a17442d580cb00f2034c06e84b301cb138408b848b172e1e1a06ec66501a6217410d87fd095e127c2858e0316d9034e09988428197211444184b302dd02c60aa81570c0a0ada057c25d014e049c2fb4087907a217c0c984b319fe138408b80e4808b00cc332800500ae014400681d9108e234c3f48007096615e43d687b70f5e27244c487170e121dcc450830300f22cd2002cd2f00a20014395872f131e27244e08045089a191423185790ac215ac003830500bf208c3f388b5116222a443288b715320f0c10381f71ac1001e322857900ae001a01ac9c9131e17640f280ae800b0c140024007904a07cc433400580660c2407380050f9e27043228579020d0016073805700a2001c19b817d0009001e184803303b209cc13a827f00be041c04387470f5a1ebc4c787730162032c06980dd1142229401a8a770d121a2c15a86010bce14940cf8006806b057401a82b70b660d34304852281970764019830904e609fc05881070e8e1eb44c7805f066a09d409c80cb093204ec4508865114a00d453b868b02be0ad42e885d701da077445b846301fa37f2058c66510ca02c444140cb806609fc083844d0e8e1ebc3b9875f0f5a263c13a80cb114221944528dfd006a29dc34582b50ba2175c0ee8463116e03f62a988a8806b06fc266815d056e098c30282970d0e2ee42ea825a800b039c184805703b213740288033066e04f409f8177000a041c3a3844d006a1ebc3da85d90ebe1d4407e41078156219201ac747089a1ebc3da875f0ea203f42eb803510ca220c45b80b7116900d63a387b50ea21ebc3b9875f0f5a263c22681bf0196228462088a50d7e1b1c2f4876b0eb6041a002c17700a206fc02b81d909ba08342bc8747089a1edc3d787b50e121d7c3a8803501fa175c2ec8de70d721b4c37c88b1000a22d4231822081fb06fc34586870be217d4301865b0cba0f0421184d106721d9a002c1bf0d8e1d6c3b586bf0af21d1c3da87510f5e1dcc3af87ad131e113406580fd020e29dc2f482b7000a03ba083c7730ebe032c26883a5080a1974231842307e60d3c2fb8c7b0a361b2a07ec5790e8e1ebc3b9875f019606fc3db8709117e2fd40cd8bb9080a118c0a9830f0845032e1a685b307e102ae055888280bf00cc13d8275050607646de88a1110602ac45281bf09ba1d1c3d687af131e1dcc62086c70ed6017445b80b7116a017c344868b0bd218042f3812480bf130c26e87470f5a06fc4c78c410d8e1dac02e88b700be132c458828b00fb118c454405f837e1b1c3b5844d09a101764c785d7038e2ee202bc05100fa015c02e872b0e5e27244e0805f05f6077c475405f801a22e40ef844d0cbe307423186890986041a02ec05700fa03f410682b100660764028805d1812292417d84b311d6077c3d689c90242017c14182750262032a05bc583016d04c64758bb90366195c712412191d6155c2b0856b11d202dc473405f80a20cdc02b805d05f623ac0ef87b50ea21eb44e4899303b2302403e80fd00be137408a80cb91d2074c0fe863f05ae03ec55b8a1d17a1017602b807d01fa0b5c02f81d909ba0144019800d1172228c4228b7d0cbe12cc05586450f5a1ebc4e4877306421a243438d970ba2175431f81fd00ba0a0c2f380cb01f6308416840cb937e22d445287e511621ecc58f85010249017602e83368157155c2b0856b0241017632f87e50c8a1eb43da89c90ea20c843438d9702ae174412e85f70b5619f40fe863f05ae185c30d8a9b0f65015e03e80fd00be00cc00681d9043e015c39789c10e8e15842b581310606017202bc1d9001a00cc028807d00be03f410f866505ae083405583030262015c14182750196056453381a1032612cc1158142834337b442e4159853a0b5c44d863f03fa0b4407d8158819719143d689c90562175c005868b06e606cc2618b2b019605662268d0a80af0764019807d00be03f40068051043e02ac181813100ae0cda098c2d70ac215ac2bb80cb1132223444d80650596195202bc1750cca)))) (q (q (q (ReplayFast.packedGroup 6 0x35e074888081ab06ec13f806d05f609a446a88eb0b561a3c6ec40d38a76027c000863b13360b6c196868f0766220413f85d705f609c447681dd053a0b34194838c819f020c0498307015d032e02d8122818f187430c80eb0d9d02c63098428815f02ac00080a711761a3c25580ff170502ae316863115be22dc0e688a0814f0c2c4418c6f061a21140c984ad02dd024e0418089013e0034000830701d2253a044c007115d021e2eb86ad0f061dfc39187cf044e2bac34540839046345c41f809f001a20cc04182fb104e03a418183051042059440e408389720c1440e4081944619f203ec30d1039017625b84a501b10166032805b1a2501162da81b70e5a1cbc39887730e061d442958215070617da01dc3e10c26275a01cc03b00721502003c00700b2011446340598006119c0018b95117200343168adf000a000c655846518c1011600184670089015e31f81fd05a901160018057013e0014332804500b1015e022800503b2003445c885f00ae28dc25988170cca045c02f87a300f601741438285014624ec03cc12b0299017e40b82a5025a324c17b82671276043202ec817039e01ec162824f04b208c42e3893b04d62d9a02bc00503b20114006885f0966000c45c80db102e015c332866b10fe09fc181889d091629d4232892500ba0cdc39680d70e22130c50b88d3127e07840ca84fa80bb003400281d9008a217c2598665000622e402b887f06062274245896504fe2054487893d019e043c56b4057808a0014332800300ae027c02cc8b9108a29cc5ca405786320c54022800503b2003445c885f11a628dc14e866502e501160018467000a371c006809f008a0c24459868f010101462d381a90a2d011623080028067003c00c8c2c800f119c0014005983600cc04f800315be18b445b86311142189c45c8005018e059a002c033013e22ec18688450616220c08b800715be18b445b87e70c62228431388b9082e001463088a906f2318c5eb8799127e01641cc8d4f07f202f43704007806618b404f88b70c4e22e40028bbb1151001623280038006189404f862d0c62189c00280071172228445b82db07c22eec27c88b2800f000c313809f1172001400186310c5a027c31288a1116e2b7c16d80fb1b3a18840da865119fa1102002c003013e208a001c051008a0174001872b0e5e263c4e489c1021611343228007137a118c2b0805f16aa077417d88e911ce336446d400380ba00cc006823b182e01e400180ab05f6048444340038066003402881d909ba001402e8df900f2015c60b84b30e8e1eb43da89c90ea206fc5be807d010e122c0018083011209d41908cd70bb2062446b88e70d0e17c43748c0d01a5000e0ec805100ba015c006803309ba00140228c170e8e1eb403e828d131e089c0498df900f22df4259808709162d540ee89c9037e31043d7877305f623a447380a70506000c0ae80ed0d121a2c47186010ba2179c2a98b710a45029e0ec805100ba015c006803309ba001460b87470f5a01f44c78079010e27246208df9096603bc19b40939392175c5ed800b0d1610ec261809311c5021e3d6898f16aa077411380e31392195c5dc86890d0e130c2e882fb010e23a203ec05100ba00cc022800d03b213740028df9182e015c03c87470f5a27240df898f188212cc451865f063e290419086890d0e365c0ee80e30646130c2e8800305060cdc03e85ab0cfa021e30b86190c1e11043d9405780ae01740574079808a308c02ec045000a015c0288033001a0764332808700f20174053872b0e5e263c4e489c109da113432289bd032612cc231856100be089c071830301e2035427081170916039c3c340a780ba0764006803300ae00140438665014e064c25980b10ad6032c07280d58cca0352065c4b3032619941818208816300cc05381d9096601740c98079001a014402b8005008a021c33284dd0e8e1eb43d7898f13921dcc62081bf01ba02c414182750196089c5aa80e303ba03c407e84e1022e122c07387870006057407686890d161e4430085d10bae179c291878d0696154c3b740fd83ba1d1c3d6898f044e1ebc3b989c901fa057407686890d16225430085d10bae179c44d863d0aa626fc34285231a1103f63a387ad131e089c4e481bf1882000a078c86309c203c2065c193019502c6019805103b21374002800d00ae021c03c80a70e8e1eb44e487b50ea2263c19b80b101fa020c2ec81890be217d437683c10eb2118c1f940fd80a2076426e8005001a00cc02b80870e8e1eb44e48079131e3104259866501df2b4c03e40e780b6296a06ec7470f5a263c62087b50ea2272413d833715a601f42ec85f0814f0764006803300ae001402280871082023c42180a70ac215ac42e80b710b5029e03c81d9001a00cc0288057000a011404384ed0f5a263c420808f108a2d5411388430cca13740538273050609d406e821b10b612bc24f81d1058a2db206ec1dd09da1ebc3b987ad139221043ed88510006057407686890d16215c30085d10bae179c42e85230aa60d2c42740039392000a053c07903b20034019805100ae0014022808709da1eb44c78841011e210c3da87511392264c425885109ba0cdc058811510ba02dc42d8c0d01ba137427687b50ea21eb44c989c9022a21744c780b10fb6199403e825d0b5617d42e8867d095e) (ReplayFast.packedGroup 6 0xa5431a80d68263197c38e87cf02530bec6cb40d781d222c206ac8cb119e083c46840a7808a013c06a863901ae18c400680a7115e13743478cab0b1a33342c38949151e252c355830511262b5410182430fb1035606a804e824f001c06840ff800e3002068c8af013e029a022c06f008a013c06880ff0243297c528846b02071c4c45940ff81fe001c08140d1808a013c06888eb19d2001c34784dd05fe0bf442a8ad5112629cc1218203170903fe003891a81a31a3c07480fe808b013c037804501960344090812589562c4c653412195be003460040d181961a3c1004045819e013c03780d1008a23aa053c01f115d011602280a710de247413f8121123e1f245f6412182420bfc42740a781960114053812194e618644ed40a788b217b2022c0a7008a032a053cdb5001a246a022c68f09ba03443358109014e003443a89491b0e09fc17f885515aa29cc193867f0cc2198c0ba87d9066e171c022889281b7199465340d18cca034465380ca81a32b7c00688af003e1a3c06840cf80de013c18b80cf11d5035e31c8089013e007c00683e105b2232206acadf001a035c45740cf81aa033c454809f001a246c52f8a4e819f035406d840913ae297c4f383050606033a06dc089013e035e074801e81a3007c0688dd681ab0c6418a810915be003406a88a91236230c18280ab109d03560848adf001a035c06d80e9003e035456f80e9003e0c14067c46b019d035e1818309114222bc055884481ab02ac23588cc815718ec12480aa819f210c42c84e713ad02ae14e86650972286433e82f101922cec11e82d4809f28fc03780d7019e035c0278007129e04842c680d50c7231a4087837d0a1628940558c1a81ab035c06a412181ae013c03781091102048446a806d035e25aa090c0d7193223ac003894f1176042e181810a822b18e46d040d781ae039c027806f022a32842048068822b0c1c09040cb8196045448f41219166045606584551239035e18380d681570dec05582a505460d0a087c409192e32e463440ab8812188c33380ab09de283206bc0e701ae03be637830d1bba03bc42240d796c6013c037810901ae29b445082df16f203f603688b681af039c027830d0fce377407e884514ce12b406b40fd8cce19a405584a91751039e1838088809f01bc07e804f019f039c493404f81fa033c057804f110203b6463830510c212b440d8a4301e2045c4ed840d0f4e073c03d80ed02a1042e44f80d3821623d2027c0cf01fa259c493806f015e0424106804f021e25840c282fb060a23ac08a82df036a0df40698d56822b259c49385750376045418a827f13190456430881b14862c940758a2c821f043c4ac840902230c144ed8860821f01bc0dd881b060a21845218107118e042c46a828d0c6a1c7c3578ca4821712b440d80f106560ca449d8c590145041e18a831701e223aa07ec307019d03c607589da819f033c45d40e788d6258206ac9271aae01ba067c0af00de0424180830d11d6033c073863910ca377442280ef08320b6406a80d281df045c3f384ad13b610340758799039e01ec0b780ed829e27ac59b40cf861a02bc0378109041a033c073840901a60df416f884513b606d2073c8a901b7116445840cf860223ac18680af0c76036c2048afb1bba21144ed80cf06fa06d4071832b058223f4072cd1f09b1038e52e8b251b7d036e18088eb00de02bc45880db01bb115445940db861a1f9c6ee8845095a276c30c8a6701af24ec0b740d5999a3682069c63914e1033e20486f5192d032e235845912a102be044809f001a2f92053c0070c5d024e105836d079a094a037c06f117202bc04980a705f60c0c4758305113a0ffc42f40af80de22e446380a700de024c45c809f107a0004255866506060c1444e821310bd029e0378a3e805f00bc1a0409380de020e003894c80df020c049806f014e0b742c68bd50c4a00044f98d391bc9029e0378093010602bc06580a7013e000407480a7013e0004067858b06b60c1c4b5863713d2142c5448a35085e127425484f516d20e6c2de859b004e075c0d1854c819f027c00080cf095a23d2067c30712d618dc2bf850b01a610c41bd80ce81a7105c1d840cf979e152c136859b17bd032e053809f00020b6c1838368815f020c049806f014e027c00080e90106024c03780a70196220405780c780da2352057c81b0a76027c000863b05b6194c64c88eb053a0c0c44f80af093a12a467380c716d1032e041809300de0c1c05340c791f216f42068ca3084902be4d4829d0156032c05785e114ae169406382ce81970a7405580af0c3a032c2de8e028197102c1b0842e815f109c29686228157186433386691609029e055800110ca029c45d868f1336078a053c0ab014e0002037c06f0106024c057809f0002033c074896680df033c0418093015e027c000806f05ba0f9401d896b01962354146809f00020c0c44f88f507ca0b7420b8d39095a05a44ed87ef076223ac20089270cbe1832065c09f00020f9416e863b05a60f1419683e1124e25644b586470d561dfc44f87cf183a23ac69289fd12fa281c06587a680df020c04980af019e027c00080d301aa035c04f800105f623ac0748a4311ea12b44ed8a5d00dd035604f800113361a3c4b582fb11da290c08888f481a7020c04980af019e034c04f800101aa)) (q (ReplayFast.packedGroup 6 0x7e04f84dd003e00d432182fb060a209c40e8dcf148d03a62518da6801b190c00640e38ade1dd44e082bd0c89037e255842681bb07d412040db88da20ea059c91512ae02cc41e40d7832e0002069c1bb0429034620489da819f02ac4a140cb830e2b1c33c40c5894a352a061c07b0062172411a824e816711544af40af8612023a055c14f0166052a019c3bb002e00ca053c92d11fe20144f04089984e19644a040878cce34fa041c14f029601fc03b8af680df1eb44e48c2680db00dc0038833008a21540c98069096601b444988af1796045c0a8810d1bbd01b6003806b860622ba034c0071505019e00880090f49011600384e4806f00d4313800103b220ca01ac00d009e00d401b84b5033a12ac26a80451b822272022c035001a013c01b84170cd60c2423a4037809e00d4006803700de01144af845512ae323c1aa84d514c501160068035006e22e4182885f0606227402288c680bf19044e1404f801a28fa022c4ad102e045c5668b4d06ba017c1a040358106003601b8035008a10240278ce9196a0de40348037006a01bc006804505a6013c6748cb506f20dcc204806700d60c140368acf10b501b631c840900da2b3c42e406d8632021a035c06f006e003401a804505a6013c6748cb506e60de4062806791561f9445288b7116a22844598319030a175c2ac86ad00161dfc39587930f9e05fc66b8c8d07d616cc2f7404f806a00dc006804f0b220452027c00d006a0114204806b060e0442022c00d006a00dc2c880af000e32ac0684035806a0114044806f009e11546fe80671161013e459871309720c0c44b82fb11d61994027404580de003401a80451b0201b418380ec80db01bc0068035008a3604035c0ef1175019e18184b9112a10a425c86190816061c0f4867c809f348c0c385bf00e22d1a022c0d7060e1154458403580de0424053804f1a01003601b806f01a6036c0338409015632d41b98379001a21e4433831900d2061443e886b0fbe21c443d8d910d5a002c3bf872b0f261f3c0bf8cd7191a0fac2d98a68801b00dc033806f0212034c06d80ab196a0de41b9800d00da0b7c6328d1d070e323c25c80351c3223aa01ac185006a0c6402240359b22338413f89b10e561cbc3988733131e272400587030ea2242c40888d112c6310c01a81c3014a012c0c18a810196263403585ab113606b414440ab81b6019c2048037001a18e406980cf0156219403480c3118d033e0678bba8157036c033840901a601a403780d3001a019c06d84090c7202ac07480c311d6197c13f89b10e56272409440c388120a744e18acf053a19940618517002a06a4038813481870a741dc85a701be04d2055c315062e23ac332829d138601441784067806e01bc08480ab05be2eec01b800d01b601bc08480ab01a6037420b837f00ce030c33583190592358c45088d103760c143038d2304fe16ac13440ab8156308c037800d006e036c071886502120c1442084b90c76161407886528157036c01b80e3170e161400680ab0a320d6c51a86750ce217042e189710816085c18184c0815701bc07e80ab08aa254a055c0fd00de115407e8037001a036c075806f04fe26c4397870301c6042470688b11bfa23ac3d484b90156348c0ee84290c3a094207ec0db0c7600dc07185850ca6034c006806f021222cc08184b905f623ac078c0ab1a461eac15f8a4d176103ae03780d301b600340848315062e23ac055810308aa37f2071c0d3006e003406d863b00de04241bf806701c6030c432887b10fa1aac43183051082308c25c86651a4610a40c385bf1509030e6c8841701d200dc1c0806f04fe26c4395872d0e5e1cc44e487730e061d4422a81bf11fe25544588953177206ec6218c0d018503a66d8895d1166256c5cc85ab05f60c14475885901cf12e469140e380de042418a831711d6199414e82f30192069206ec87908aa21da033c58b00cd01b64ae806d1199036e09380d3801a013c044c4ab169a329a027c0e90111003601b806f0212036c071881b1176027c006894f0812013c20c82df17420c1452188f501d6045c5c782c1139a1e9a027c0e31176027c006894f110200dc06d8be701ba259c027896b04fe05b444f80d31741038e01b80db00de042407381270812106416f830718de0c346ee8845022e2e3c071879905822732073c03701b618e4073840915f62f9c06e8307061a37746de88b7116a21140838cc081bb16141bc810e81b7037407880db00dd03ae59280eb171210a206ec06f01e20c1c06e88b080cf0d6c1cb83910172019c0138a0481e301bc01b810901e20b7c5dd804f14da0c1c07e88a081e3029c07888bb02162e82078c0a7006e0c1c637830d1bba1f9c42280f106560ca44ed80a31276102c1fc84db1b75029e0448307014d036e4b080d788aa2562067c5850431031e1868842814f253c6bf800c809f2204063896a8077001c4494037807622e4463804f014e00ec067866519d2035c01b889c81af00ec18188b8806f298c01b819c81ab200c0168150819f00ec492806f08b2255a065c277036e2632053c083007701bc02780a7007633a4090403b80de032c01d80a7024a013a01dc06f0076032a022c891114100ee0538045019e013c037868f00760b6406b80db01aa23aa06bc6370b0e193206ac65f01ae035446140d78262) (ReplayFast.packedGroup 6 0x39611f84e681b7039406d41a380222b520d0c4dd0979067e26e84d8820f13ec083419d89fe041a0cbc197020d06360c68106831f063c0834195893a041a0c9c4ad020d06260c9810682b7065408341258966041a008c4ab020d00064948089122e01bc0008935007e02440ad81248003003449e800110e20f7c1ec809f0ae619143da875104fe00420adc5bb14d50496044891700de04941ad81db031104962e081248003003449e800100de056c04489170136061425580da8313006400b800f0ec5056e0ad800d000224f20bec7b10bdd056e006893d02b620bc233845b125233a4496415b926a0424036815b1a720c14428415b8112245c2558b0f13521d8c006893d11e60e7404580850ff20f7404f856b0e8e1eb44e485e903120c5446282d70ef504fe30c866102f9010e07a810f00850226006893d0aee056c083808910e201bc04f86450f6a1d446278c2f0b5609ec4478463125204fc49a85b1128212ac69182fb11b904fe0e8813e8113027c006893d0afa11a422b8463020e24b449484090c8a1eb44e489d70111066e1ee83df07b2196463b406f80de00d20adc4dd02b50616003892880df0614300809f00de27c20c2c09f0ac206144c987ad13e1062618c81be830b0f6c1ef853c82b700d4000c00108da041a01bc61919ce12dc1b1842c80030c1c04f80010c8620fc01b82fb104e1994182815b1039060e1ad899c83030a1c14280a2815702ac0a1814a820f041c459417f846a16f412b4107860e041a059c3bf06a202cc1f940f1821e03c2083c107116505f6108842882f319dc00d8c80820f041c00689610d2e0bec472850f0e2504d659c89f0820f041c4a34015802a08cc08b813482ef08fc2e540cf881203d431140098012033a06dc00901b505ce0048d54805f002401740838012020a099c009026505b60048ca282d3002447b416780120d020b2c009068d057e00483b482bb0024509415980120eda0abc0090689055600483aa82a700244f541438012250a0a0c009127d028e00480a2821b0d8c5a740ef80120edc5c487ca81a3002406f87a507560ed41db80ed0002034407740df80120eac1da83b7021204343d3800d01be2d9a086c0350012001c3dc8109068a26b44ed810c81a3137410880d081bf00243d28341068a119c4d680df0f7103b6313803480a314ec02840db81da036a09fc18101b5015e02b80da816f02dc06d413d8a76388a09dc65501b504e64df80da8267089406d41318f66036a094ccb101b5049e2a980da824b302c06d41219512036a08dca2701b504560fd80da822307dc06d410f86f2036a085c51301b5040e0fe80da81eb18f406d40e58b06036a04dc58901b5026631f80da8123160406d40678a9a036a021c55101b5010628880da807f142c06d403d8a760dfa00dc53b06f9002600480348027050417740118ad617d2004c0990086004c004803f0022024401e801b08a6201c072843e807b0244020881b021618ac0218013001200fc008803d00ce28442378409087e1fdc51384c301b6196408a8e0f0c8900f6020881b00120044009803d007e046c0c9810c8123010440d810b0c56010c0098009007e00443dc844d0222201c322843f0f5a130c4e48cde8083040c09080410fee115c674880680830484048880f022a0102048c4ab008600f41ad89710726102c1fa8c0307750106087812109561ed43a887af0ee61eb44e4898f021618ac00980090022049440380911026010469188d901ea10e45204041895616ac04d834906aa148c280842900860104309840b15ba155204dc043008200f45688427072618741f48b1d0aa902463d78773024a201c25587b50ea2042c04d80990122010c01e8503024e2bb469185ab0a460d241c983e914d1049e3d689c90f5e0a5432f80f508661b2a092c4ab008600fc20489d5191e289c307834901b6140c3824121821618ac0098009002200044d6410f8122026c04c810b0c56191408889ef0086010408781150fee159c2b884571026203c403863d193d04562ab8043007a0e5c1ad856b101d04462ab8041007e113423188070fee29ec2b080da8217026c04c8091008600fc0858111000e27544f74111802600440048035142200fc0098011001200d4313803d00021f9c1828a5b0f11043e59387e0821b0c343c4410b8216004c00480110fce0c143c48d3901dd042e3f58641100e18ec40b801300120044229801a8207004c004801101df001c3dc40db820621746cf896b000e252c45b830305f6226c47480db12ba12ac69185c70b7e2d0c335881301dd041e04f81d882070c1445b40fd879a10ba07ac65f0e3102862d580a081b7137400689690c4e257400080da819f0a9409680ce81e3104407a844281df04bc0a7808300f623da00fc01f107500ce310803281a30eec00c800f002e1f2a059c73b0ead01f63338622803f00d407580b3003e2414077883f01a201f2077c035003e24140758ce90165007e01a80eb0166208c1818a4705f6007c41084ab104e32c4214842f081210341ae8a1081db142c5448971144a072c5f940b381da00d432180eb016618f42048379144e32bc4d540ed920200d2075c0071065007e40f801f106e00d41818a47060a0bec410881d104e07b42598665107215e403687470f5e061c69187730b5616fc66d8b6b1ad5))) (q (q (ReplayFast.packedGroup 6 0x158402f8827062e01bc5ed40a9891600ea053c0ed014d017e06e801f006a190c075866500c6209402f801f006a02a441c85030cca158407580c704f600ec071877310461ebc0d740c78cca034c2d58561049502a601a864301d6061401d827b0152037400f8063104a0a7400886650ac2034c60185ab0b8231b40278315018e0bcc482801b09062f1a06ec035003e15842eb864301d6195c32c865f107e209c3a387b50ea2037441c80a9030a00ec13d85f10b56034a06ec0dd104a00d400f85610e8e1ed43a887af0ee6196441f865f104e180432b85d70c8603ac1e5803b01c6017e140805f1bb219ec2ce80e881c7004406980f90b5616fc0278b6b0a45037601a801f0ac21d1c3d689c9131e18142eb80ed0632002c15b868b087220d2031c063006902a601a8643050203ac68c80e3015203a206bc28101c5034e008867c819f000c45040cd8af200d2063c40b12e102c60858164813b02144fc40958f5a3522049c00d117211b422d8467116222bc0d280099836024c70488451bba003445c846f1152119c00488ae8127003445c8467115e11b40c98de28013045c0b78b4d001210bc1ae80de811b362401d405f853a02544bb840900bd02260428125091501ce0c68152801715844e4898f0bae18ac053860500160adc5c5868a807b03d401e403b9bba001c449803b11060c1428c8089110e199442184b9043a01cc2058971111900ee4498093018e19d401d80fd0b9900ee04680b110c600ec4428035113226f43d787730112221c04e88828163220c18288430162188456740b18076221401a8899137a02244438093018e220c18288430cea16ac3d787730f5a263c2b5866516760c5411181dd0162033c2818523069233ba063c03501260224443864302fa348a049c089110e143c046c1b1108502261728b7c80e701cc01a8457011901ce01a84690022064c063889e807b1024039403b910600f444c8b7d053a00ec5218df7010a07145be8089097202443c0403d807a220c01a809f0ae6191417d88871bba024c3d787731bee01b404ec665006a15cc4da84b90b56336c1a4842e8127001c4498035007a220c04f85730c8a1edc17d8887053a1c244c487b5037609fc2378ddd01a6310c18286650096210c4da80930b56056a01ec03d000e224c410809d006a11b40c98df6813b00d401e882108b622540038a5d1125022652185bb136900f601e888d10c60b5c04e88831bee290c08480350c8601b42878089035100f6431803d003902765248882812709fc01a8643050226c433d89d90cf235ec18a84a316b22cec3c0408d94ba225203ec5dd03ce0c6c68882470d15010e04d804280e7043c08d807313550106020807c80e705c40cf405b956619ba02cc02f085d000e084800300d900f622b80348007023416b803d00c2000c05180f7031e0472001c03d00b60194046800300e637dc0498799081a0162049c09d030207e414f81c9045e06ac049899c80e7016c03282d70312064c08e842f01e6082c0b3836d029203341d68136807b023416b811f02c6048c0798189007a1e6406e8df6807b0b5c0468123031200f40e78df6807b0b5c04681630246065c051818900e637da001c035003a042400188af007a115c454408d803a003422988b8803b0074080404582d6023200ec2d70c8203ec50e804505ca0bec70c8b7d003a384c3cc404585ae190407d8a1d008a228c5be8c09003a384c46c404585ae190407d83a9020605e4022864105ae03ec155832b1a4a028c030810d013e035c08c410d9c162112080c8b10202215c084806d06060c1c17d889512b2238c33284b915c20502080c305116103360fa829f05ae349411b86110c2606ac0e58058803b0a8416b801d082207e40664073850a01ca067c0410b36033c098403d80ca19dc2c7803d026502e6206815680630d9c03d8031018a05fc00785c5021a2afc54f80b90201010e0858111008506ce0d9845b103906ce0d98844836b00444d441b388a6042447a8c091bee01b400880e5085106a60328122833709f4639418593f621cc0bec281002103360798e0b019a028a0adc751131614ac05985f6827716cc0004133826603cc09d415382b6028a071c0850cf502a60428d26804315ac3a380e30f6e1ebc3cb87090ee616d40db8279042a14ac2fb80a900420e0c059413595e600d2090c0ed15c503fe0978d671bf6036e60088af060e2f94332811701b60a9417380cb0f7201ec3b481470cea054c12a40db810e020c25384bb0fb102ae084806c814f04d45dc40918cd204bc055408d8906067a045c0f5081206a2044c281031100060008bbc810b021433280fe810b021425a8b12810b19843318361010a005c00c80d0810b198c3308619001e12d4216404f802e006400780d0807f11fc1614001830a013c313803f126a00044a085b10ad6066a01fc089007e0e8c1d0839d011a022c042845315e2029a044c03f06b611a448b406f96721d1a01fc8ab000225041d183a1073a02340458085001a0224037893d122e00fc04885790ad621c462280db0242064c0e88c550622223a048c3df07b205f40d9403f8112245c037800112820e8c1d0839d011a022c04285ab0b623114048803f14d506ce006893d035f027c32241a9821e10f2027c001009d069620480110851000645580070001) (ReplayFast.packedGroup 6 0x29b413f800d014a047c01a80cd15e600143d687b70f6a270400989c913121d440188193066e259c5df80bf02f6176409d8b0a801b0c1401d83031742045c18383af077203643d3810f0052003c043812b00f60064536827f02da0c54333809f01460464071800d01ba009c01a82e112ce1cd40ba812280530c1c0be83050052291c02f8959007611540c9402986060c1401d8ba1022e0c1c0be80290f4e01ec0b2814f005e02d405e80bb00b2045c01487a7006e01ec062810f05da0ba45b4807501850166182803b06062e8408b830702fa00a43d38165005e02ec03d805900c900be08b817d00521e9c03d814f02ca0584051833d005d00c606e803080b30c1c182803b06062e8408b817d0052016202fc30702fa29741818ba1060e05f41828a470076064c08b80290f4e10245c78d8280530a94014404b81e608b4194832b02e60502020c0070047292c009c06b115e019c5c688e1129e02340208875024a22bc034801300fe058c011816f00e601e2009cb8d11c2253c457801300be045c02088750262013c086804a80bf2e3407f88e0802700d4046894f0c4e2e344708665024a141c2b586450f6e2624457805f022e0a7415281570cfa2324009810d063201ec3ec833702ea09aa046c94f171a238433280350c86023445782810606032a046c4e50075019e182803a80bf253c5c688e1008221d402f806904e6019c0b187d9025e036c177809b00e6052a034c66501d203ac06882a5060a00ec09682f701360444039814c80cf1994086867c80bf253c18281a28097199460782f702d60c140b7803b02ba04b40684041915e00d43218041019a189c32287b7060a00ec4a481bb0e121ed4036894f171a2384332827f060611bc56b8c430196012c14081a317d6056a020c035129e190c457830500760c0c020405588160654214405382a200ea023c29d154900b6252803a80570d7c046401b801a22e2009c15502b2057c02787a6801f0a94151800f0f3205540ac815f009e376a007c013001e02ac25c80d4801f054c055800f01ba18845c78198801f01ec0098151028e11f4176809700320a7431086150c3e040403285ab07a2003c08e810b0b3600ac12f802d003606845c7800d006a2d742ca83070632019c02388808037042400d402d891200341fd88bb130a22e2015c07b0026051c176809700320a740518055001a0b84091401b832601b200cc16f01d60192009c1730026006c0a9861b0032071402940198032366c00981890c3e003c097814f005600b4029877701ad004e02980130032062430d81c5001e129c00680d68027014c00c8173000a004c0a9807b013603740a48031020204bc07e87d8802705140a9809b01ba038c009405d861622ea029c0190c4204240368b8f1459006602e801902e608e430d861f00a616a430a805f022a04e40bb801b80f6006a02fc00d00ba05cc11c861b0c3e014c2d4817500be054c085405f947e0a745ae806900be22d2034cc7500bf18ac536827f145101760c48109001a0a04287806c803703ac0114019821201b41dc818b0312067c006829d0c4218545c7801b1356017c01a888b08a60064031405382e608e40c4826f002600341408053067a01a2017c09b169a10bc178802f01c500a602e8028811f062401d4085810a02a2044c1930075010604e8281011100ee047885b0076003442f80a10082156c3da87510b45028600684ed10bd00ee4228307108a003442f84ed10c22ff405b8665000e21543d78773001a217c047885b0082140c2ad82810075023e422808f03010106057817110b62114006885f09da010417d88490f5e1dcc00388550ffe218407280b70ad6028414081a28143348c050842c82e3060442240418082003442f884505f62124183886102e215ac42d4041908a23d442280410c42001c42a800d05f6212405b8281034610a205bc0071bb205e40294041830a21040bf800d10be211427687af0ee6001c42a80b710b623d460480e50082270c1f185011a4616ac2918349084d02de42280b711e90616422820d0ffa060617d884911e205c60038855001a05c20bfc00d10be03d40d9885680b71dcc3df805b19b505f6003894e803319644ac40178032005a06fc35d0022109a00bc017001e037c3d24179821a3882071c26704c20192014c091005100ee071803a8113022401d40f981f200ea06dc0db007500a6014803a806300c401d4171830a00ea00ac015007505be0c0803a82db2c8c01d4129825200ea0b2cb970075058e55d803a8103020401d40c3818600ea011c0230075017602e803a8197032c01d4083810600ea043c0870075057667b803a816f02dc01d4157830e00ea072c0e50075054e11f8ddc82931da401d4141961200ea06cc0d9007504de0d3803a822f045c01d407580ea00ea099c16d007504c63ee803a823f2b8401d411d94fe00ea08dca67007504660a0803a80ef01dc01d4111848a00ea087c235007504362df803a821716f401d407b80f600ea082c2330075040612b803a80ff01fc01d40fd8b8a00ea07bc5c7007503b62e1803a81d7073c01d40e9839200ea06ec1d50075031e143803a813b027401d409b846200ea032c24f0075010e07a80f1021e019404d8043150e057204ac093104501be2b481051326025202fc2810a1d007e68c8035003e)) (q (ReplayFast.packedGroup 5 0x34017801d002e19f414086190095008602c801e803b001400e88a3001a0bf4020802f021a03dc012401d808200340178035000a190c332801d05020254047805f004d003601a80410c860c240108281002234bc3328067001a0096500804e80430194697401d805e19ea00bc6790cfe331c33084b5009d002e0058005002e00d4020813f0022189c45a856b0c8a1eb43d7898f0ee600746918067001a16ac027840b03b6037c1a481690a4614ac28086090a0606b402388a106320ad40ee81b50f3204140d5401d806a189c2b586450f6a1d443d787730f5a27241c0841704f600842da85df009a17dc43285d107d2007439a8175015a041c26186890c02148c29280250165007618a831911420a74001810300ae0bcc09380c8802f08ec0208005027e00440da8b0f0f3201c4040400b806a018401a806900d6001428a80410cca10c4204801700160a7400e864101f626dc4e18051027a011417b401788122e3c01e808b002e03d40b480b1007d002e01a800511420c644fa800b0f5901ae00288b480d300d4020806905f6145417f8409005e10a2034c0051145019e330810d01a50196332800d1bb2331c086804e80c311b400f405f8416014a023c099008d01660028092809b15ac1e5404b811210a2016c02d1401009e044842e802b041400a802705ed00ee0a5803a8093062c01d403780f600ea018c191007500be25c803a805312dc01d4027825e00ea00cc12d007500561518014802f03d40784013809a066a007c0b90855003625a80f8800b0014182803b008212e418182fb022600343388c12801b0c0c002800d00820c1401d801902ae01c400b400d800a0c1401d82fb06060424006802700260c1401d800d03220c0c03b800505f6009c1358665001d009e00c8ccb023d00360848005060a00ec17d8303001a012400c8ccb00da044c1408055182603dc5b740198cc204344da8040801b0424002830500760c0c0068013821a039c036400d860a00ec002866506060034097800f82ae013a006c3050076003c00286650606045c084830705ee050c04d80a300da21b45c4816501dd0016182803b060e0c0c5d08029001e003400988d506320014013801901062e240204019822e04b409587a7014601ec04d8018804f01dc030811f0322031c0a380c1025e0f1c5b4400594da0c1c13f800d17420c1401d8029001e0c0c04f800501222da403f815102ea0cdc39789c1026900161838305001a001422340138076045c02587a7000a004c2238037023e0462006cba1060a00ec014800f060e0c0c08b88191226027c1d783b9021e021c0b680d902560c543d3807b0032) (q (ReplayFast.packedGroup 4 0xd6c000c01b006a000400288a48003002c18380190016004c035800700460094000855b003e26141808489003a228a000c0090016007c00380230026000c432801900d615cc31386450f6a1d443d689c9013226143f2848d002e0c7418d8331000100765a680150236007200fc0610011005e32c800914b2048445884c308122bfa009c0090c4e01ac00580310a06156c00c801701c2261418387ad0f6e124c4c987090072228403785db0025005e00583070062002c32c8027003e005c43240139326272403e800900d60c645db82f5175e004c63f403180160024313806b006215cc32287ad139200644c2830711420c6426f81208063009c00f80050012001c011886508a622c40218cbe804f11b400440198d66002a004c041006a006c0448643001619ac348806b0b6200242b98b2700321ed43a8827f0bee0fa40ce808f01290066004806b0ae61d1c3d786590b62016a004c0090eca002a00acb4d002a0062004c0090016009c64e806b0b62196401a856b004a033c4c2830d00c61224047812900310026005866b00110066029842f007600dc00c8166804f0c1c0054017819e0c6400b4009803e001400440258616002a00ec0310092028a00ac2a30029006e186800a802f029c00d400b8016003600288ba8017002c01a80410c86) (ReplayFast.packedGroup 3 0x38023000201540018011085e005c00c4003800a008400088bb00ba0c0418688a30112023c00a4001806a002c184800b0012322423483051152009c00180370002006c007400b801600bc00e80128017002c004824c80170024012800c801300d4002830d061632fc001801d003e00b4014840d17522f3400480310015009601780248027001465f400b801610ac4158013006500060158000806f060c000403182660002013c0ed000100960428000803f34f4000401d9212000200dc137000100661b08000802f300c000401382160002005c5370001002628680008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h30 h32 h44 h56 h58 h63 h74 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3921,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,Z2064,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z304 7),Z3997,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1201 56),(R u101 Z2316 101),(R u63 Z3225 63)⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R u32 (R u30 Z1504 30) 32),Z2488,Z3509⟩,⟨(R u32 Z775 32),Z1818,Z2676,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1012,(R u44 Z2132 44),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z332 71),(R Z4017 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1277 121),Z2359,Z3322⟩,⟨⟨(R Z597 u108 108),Z4108,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u63 Z1568 63),Z2560,Z3578⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),(R u101 Z2738 101),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1094 30),(R Z2219 u108 108),(R u121 Z3041 121)⟩,⟨⟨Z386,Z4037,Z386,Z386⟩,Z1373,Z2379,Z3385⟩,⟨⟨Z682,Z4128,Z682,Z682⟩,(R u101 (R u65 Z1692 65) 101),Z2618,Z3645⟩,⟨Z884,(R u37 Z1908 37),Z2796,Z3875⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,(R u71 Z1163 71),(R u44 Z2236 44),(R u121 Z3136 121)⟩,⟨⟨Z462,Z4056,Z462,Z462⟩,(R (R Z1442 u90 90) u96 96),(R u44 Z2440 44),Z3439⟩,⟨⟨(R u71 Z733 71),Z4151,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1755,(R u56 Z2652 56),Z3710⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),(R (R Z2853 u120 120) u127 127),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3925,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z314 7),Z4003,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1233 u96 96) u120 120),Z2329,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,(R u32 (R u30 Z1514 30) 32),(R u57 Z2499 57),Z3515⟩,⟨Z780,Z1848,Z2683,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,(R (R (R Z2166 u74 74) u108 108) u122 122),(R u57 Z3001 57)⟩,⟨⟨(R u7 Z340 7),(R Z4022 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1293 30),Z2366,Z3328⟩,⟨⟨Z626,Z4114,Z626,Z626⟩,Z1590,(R Z2566 u58 58),Z3613⟩,⟨(R u65 Z856 65),(R u101 Z1889 101),Z2748,Z3841⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,Z1112,(R u44 Z2224 44),Z3085⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1387,(R u63 Z2392 63),Z3395⟩,⟨⟨(R Z700 u74 74),Z4134,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1712,Z2633,Z3663⟩,⟨Z891,(R u101 Z1934 101),(R Z2800 u120 120),Z3880⟩⟩,⟨⟨⟨Z190,Z3983,Z190,Z190⟩,(R u71 Z1171 71),(R u44 Z2240 44),(R u121 Z3150 121)⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,Z1487,(R u44 Z2453 44),Z3470⟩,⟨⟨(R u71 Z742 71),Z4159,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1759,Z2656,Z3756⟩,⟨Z926,Z2011,(R u56 Z2866 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z992 u28 28),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1244 57),Z2341,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z567 u28 28),Z4098,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1520 30),(R u121 Z2525 121),Z3564⟩,⟨Z795,(R Z1865 u108 108),Z2693,Z3823⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3950,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1051,Z2170,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u71 Z361 71),(R Z4026 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1341,Z2370,Z3339⟩,⟨⟨Z637,Z4118,Z637,Z637⟩,(R u32 (R u30 Z1608 30) 32),(R Z2588 u122 122),Z3617⟩,⟨Z868,(R u101 Z1895 101),(R u56 Z2764 56),Z3860⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,(R Z1124 u94 94),(R u44 Z2228 44),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z444,Z4045,Z444,Z444⟩,Z1391,Z2404,Z3424⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4140,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1734,Z2644,Z3674⟩,⟨Z903,(R u101 Z1939 101),Z2806,Z3884⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3988,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1177,Z2276,Z3186⟩,⟨⟨Z520,Z4080,Z520,Z520⟩,(R Z1495 u94 94),Z2469,Z3489⟩,⟨(R u71 Z749 71),Z1763,Z2661,Z3775⟩,⟨Z940,(R u56 Z2031 56),(R (R u56 Z2881 56) u64 64),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R u44 Z2121 44),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1251 57),Z2347,Z3317⟩,⟨⟨(R Z593 u74 74),Z4104,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u63 (R u32 Z1560 32) 63),Z2541,Z3572⟩,⟨(R Z808 u96 96),(R Z1869 u108 108),Z2722,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1064,(R u44 Z2177 44),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z367 71),(R Z4031 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1365 u28 28),Z2374,Z3353⟩,⟨⟨Z652,Z4122,Z652,Z652⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3632⟩,⟨Z878,(R u101 Z1901 101),Z2778,Z3866⟩⟩,⟨⟨⟨Z180,Z3973,Z180,Z180⟩,(R Z1128 u94 94),(R u44 Z2232 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,Z1429,(R Z2432 u127 127),Z3432⟩,⟨⟨(R u7 Z714 7),Z4145,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1751,(R u56 Z2648 56),Z3692⟩,⟨(R Z912 u90 90),(R u37 (R u7 Z1962 7) 37),(R u63 (R u56 Z2815 56) 63),Z3896⟩⟩,⟨⟨⟨Z288,Z3992,Z288,Z288⟩,(R u56 Z1195 56),(R u101 Z2307 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,Z1499,(R Z2482 u108 108),Z3501⟩,⟨(R u32 Z764 32),Z1799,(R u56 Z2665 56),Z3783⟩,⟨Z948,Z2055,(R u57 Z2919 57),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,Z958,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z305 7),(R Z3999 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2317 101),(R u63 Z3231 63)⟩,⟨⟨Z540,Z4089,Z540,Z540⟩,(R u32 (R u30 Z1511 30) 32),(R u57 Z2490 57),Z3510⟩,⟨Z776,Z1831,Z2677,Z3792⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3942 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1017,(R Z2142 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4018 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1279 121),Z2361,Z3323⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4109,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R u63 Z1569 63),(R Z2562 u58 58),Z3579⟩,⟨(R u65 Z840 65),(R u37 Z1880 37),(R u101 Z2740 101),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1103,(R Z2220 u108 108),Z3052⟩,⟨⟨Z387,Z4038,Z387,Z387⟩,Z1375,Z2382,Z3386⟩,⟨⟨Z687,Z4129,Z687,Z687⟩,(R u101 (R u65 Z1698 65) 101),Z2619,Z3649⟩,⟨Z885,Z1931,Z2797,Z3876⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,(R u71 Z1165 71),(R u44 Z2237 44),(R u121 Z3137 121)⟩,⟨⟨Z493,Z4057,Z493,Z493⟩,(R (R Z1446 u90 90) u96 96),(R u44 Z2442 44),Z3443⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1756,(R u56 Z2653 56),Z3733⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),(R (R Z2856 u120 120) u127 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3926,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z315 7),Z4004,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,Z2330,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,(R u32 (R u30 Z1515 30) 32),(R u121 Z2516 121),Z3519⟩,⟨Z785,Z1850,Z2687,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R (R (R Z2167 u74 74) u108 108) u122 122),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z341 7),(R Z4023 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1294 30),Z2367,Z3331⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,Z1591,(R Z2567 u58 58),Z3614⟩,⟨Z859,(R u101 Z1890 101),Z2753,Z3854⟩⟩,⟨⟨⟨Z158,Z3966,Z158,Z158⟩,Z1115,(R u44 Z2225 44),Z3096⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1388,(R u63 Z2394 63),Z3397⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4135,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1726,Z2641,Z3665⟩,⟨Z894,(R u101 Z1936 101),(R Z2801 u120 120),Z3881⟩⟩,⟨⟨⟨Z247,Z3985,Z247,Z247⟩,(R u71 Z1172 71),(R u44 Z2241 44),Z3158⟩,⟨⟨Z509,Z4062,Z509,Z509⟩,Z1489,(R Z2459 u64 64),Z3471⟩,⟨⟨(R u71 Z745 71),Z4160,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1760,(R u56 Z2658 56),Z3757⟩,⟨Z932,(R u56 Z2025 56),(R u56 Z2869 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2343,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z578,Z4099,Z578,Z578⟩,(R u30 Z1525 30),(R u121 Z2529 121),Z3566⟩,⟨Z797,(R Z1866 u108 108),(R Z2696 u120 120),Z3826⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1054,(R u44 Z2171 44),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z362 71),(R Z4027 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1362 u28 28),Z2371,Z3341⟩,⟨⟨Z641,Z4119,Z641,Z641⟩,(R u32 (R u30 Z1609 30) 32),(R Z2589 u122 122),Z3618⟩,⟨Z873,(R u101 Z1896 101),(R u56 Z2765 56),Z3861⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,Z1125,(R u44 Z2229 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z447,Z4047,Z447,Z447⟩,Z1392,Z2409,Z3425⟩,⟨⟨Z705,Z4141,Z705,Z705⟩,Z1735,Z2645,Z3689⟩,⟨Z906,(R u101 Z1940 101),(R u56 Z2807 56),Z3885⟩⟩,⟨⟨⟨Z284,Z3989,Z284,Z284⟩,Z1182,(R u37 Z2278 37),Z3187⟩,⟨⟨Z522,Z4081,Z522,Z522⟩,(R Z1496 u94 94),Z2471,Z3491⟩,⟨(R u71 Z751 71),Z1765,Z2662,Z3776⟩,⟨Z943,Z2033,(R (R u56 Z2883 56) u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z2126,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1254 57),Z2353,Z3318⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4105,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R u63 (R u32 Z1562 32) 63),Z2547,Z3574⟩,⟨(R Z809 u96 96),(R Z1870 u108 108),(R u101 Z2729 101),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1067,Z2188,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z368 71),(R Z4032 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1366 u28 28),Z2375,Z3372⟩,⟨⟨(R u30 Z662 30),Z4123,(R u30 Z662 30),(R u30 Z662 30)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3635⟩,⟨Z879,(R u101 (R Z1904 u69 69) 101),Z2784,Z3868⟩⟩,⟨⟨⟨Z181,Z3974,Z181,Z181⟩,Z1129,(R u44 Z2233 44),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z456,Z4053,Z456,Z456⟩,Z1430,(R Z2434 u127 127),Z3433⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1752,Z2649,Z3696⟩,⟨(R Z916 u90 90),(R u37 (R u7 Z1971 7) 37),(R u63 Z2817 63),Z3897⟩⟩,⟨⟨⟨Z290,Z3993,Z290,Z290⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2310 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,(R u32 (R u30 Z1501 30) 32),(R Z2483 u108 108),Z3505⟩,⟨(R u32 Z768 32),Z1813,(R u56 Z2666 56),Z3784⟩,⟨Z950,(R Z2060 u120 120),(R u57 Z2920 57),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,Z961,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z306 7),Z4000,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,(R u101 Z2320 101),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,(R u32 (R u30 Z1512 30) 32),(R u57 Z2493 57),Z3512⟩,⟨(R u32 Z777 32),(R u44 Z1836 44),Z2681,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,Z2148,Z2999⟩,⟨⟨Z334,(R Z4020 u90 90),Z334,Z334⟩,(R u121 Z1280 121),Z2362,Z3325⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R u63 Z1571 63),(R Z2563 u58 58),Z3602⟩,⟨(R u65 Z847 65),(R u37 Z1882 37),(R u101 Z2742 101),Z3837⟩⟩,⟨⟨⟨Z141,(R Z3962 u90 90),Z141,Z141⟩,Z1108,(R Z2221 u108 108),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4039,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1377,(R u63 Z2385 63),Z3388⟩,⟨⟨Z693,Z4132,Z693,Z693⟩,(R u101 (R u65 Z1703 65) 101),Z2626,Z3651⟩,⟨Z887,(R u101 Z1932 101),Z2798,Z3877⟩⟩,⟨⟨⟨Z187,(R Z3981 u90 90),Z187,Z187⟩,(R u71 Z1167 71),(R u44 Z2238 44),(R u121 Z3138 121)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,Z1447,Z2444,Z3460⟩,⟨⟨(R u71 Z739 71),Z4155,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1757,(R u56 Z2654 56),Z3742⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),(R (R Z2857 u120 120) u127 127),(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3927,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u121 Z2100 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z316 7),Z4005,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1239 57),Z2332,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u44 Z553 44),Z4094,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u32 (R u30 Z1516 30) 32),(R u121 Z2519 121),Z3524⟩,⟨Z788,Z1854,Z2688,Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1044 u5 5),(R (R Z2168 u74 74) u122 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u7 Z343 7),(R Z4024 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1305 30),Z2368,Z3333⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,(R (R Z1603 u96 96) u127 127),Z2570,Z3615⟩,⟨Z864,(R u101 Z1891 101),(R u56 Z2754 56),Z3858⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,Z1121,(R u44 Z2226 44),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z436 u74 74),Z4043,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1389,(R u63 Z2398 63),Z3410⟩,⟨⟨(R Z702 u94 94),Z4137,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1729,Z2642,Z3668⟩,⟨Z897,(R u101 Z1937 101),(R Z2802 u120 120),Z3882⟩⟩,⟨⟨⟨Z258,Z3986,Z258,Z258⟩,(R u71 Z1174 71),(R u44 Z2242 44),(R u30 Z3178 30)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1490,Z2463,Z3472⟩,⟨⟨(R u71 Z746 71),Z4165,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1761,(R u56 Z2659 56),Z3762⟩,⟨Z935,(R u56 Z2028 56),(R u56 Z2875 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),Z2112,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),Z2344,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z580,Z4100,Z580,Z580⟩,Z1553,(R u121 Z2532 121),Z3568⟩,⟨Z799,Z1867,(R Z2699 u120 120),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R u44 Z2172 44),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z365 71),(R Z4028 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1363 u28 28),Z2372,Z3351⟩,⟨⟨(R Z647 u69 69),Z4120,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u32 (R u30 Z1620 30) 32),(R Z2591 u122 122),Z3619⟩,⟨Z875,(R u101 Z1898 101),(R u56 Z2766 56),Z3862⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,(R Z1126 u94 94),(R u44 Z2230 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z450,Z4048,Z450,Z450⟩,Z1393,Z2415,Z3427⟩,⟨⟨(R u7 Z710 7),Z4142,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1749,Z2646,Z3690⟩,⟨Z909,Z1957,(R u63 (R u56 Z2808 56) 63),Z3886⟩⟩,⟨⟨⟨Z285,Z3990,Z285,Z285⟩,(R u56 (R u32 Z1191 32) 56),Z2299,Z3198⟩,⟨⟨Z523,Z4082,Z523,Z523⟩,(R Z1497 u94 94),Z2475,Z3495⟩,⟨Z758,Z1773,Z2663,Z3778⟩,⟨Z945,Z2048,(R (R u56 Z2884 56) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,Z1004,(R u44 Z2128 44),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z330 71),Z4014,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1274 121),Z2356,Z3319⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4106,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R u63 (R u32 Z1563 32) 63),Z2548,Z3575⟩,⟨Z811,(R u37 Z1873 37),(R u101 Z2732 101),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),(R Z2217 u108 108),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z369 71),Z4034,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1369,Z2376,Z3382⟩,⟨⟨(R u30 Z664 30),Z4126,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u37 (R u1 Z1677 1) 37),Z2615,Z3642⟩,⟨Z880,Z1905,Z2786,Z3873⟩⟩,⟨⟨⟨Z182,Z3975,Z182,Z182⟩,(R u7 Z1148 7),(R u44 Z2234 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z458,Z4054,Z458,Z458⟩,Z1440,Z2435,Z3436⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1753,Z2650,Z3707⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u63 Z2824 63),Z3898⟩⟩,⟨⟨⟨Z291,Z3994,Z291,Z291⟩,(R u32 Z1199 32),(R u101 Z2311 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R u32 (R u30 Z1502 30) 32),Z2485,Z3506⟩,⟨(R u32 Z772 32),Z1814,Z2667,Z3786⟩,⟨Z952,(R Z2061 u120 120),(R u57 Z2921 57),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z311 7),Z4001,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1220,Z2325,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z545,Z4091,Z545,Z545⟩,(R u32 (R u30 Z1513 30) 32),(R u57 Z2497 57),Z3514⟩,⟨(R u32 Z778 32),Z1847,Z2682,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1020,(R (R Z2164 u108 108) u122 122),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u7 Z339 7),(R Z4021 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1282 u90 90),Z2365,Z3327⟩,⟨⟨(R Z623 u5 5),Z4112,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u63 Z1572 63),(R Z2565 u58 58),Z3604⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R u101 Z2745 101),Z3839⟩⟩,⟨⟨⟨Z153,Z3963,Z153,Z153⟩,Z1109,Z2222,Z3083⟩,⟨⟨Z410,Z4040,Z410,Z410⟩,Z1384,(R u63 Z2388 63),Z3390⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4133,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u101 (R u65 Z1704 65) 101),Z2630,Z3661⟩,⟨Z889,(R u101 Z1933 101),Z2799,Z3879⟩⟩,⟨⟨⟨Z188,Z3982,Z188,Z188⟩,(R u71 Z1169 71),(R u44 Z2239 44),(R u121 Z3149 121)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1484,(R u44 Z2448 44),Z3469⟩,⟨⟨(R u71 Z740 71),Z4156,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1758,Z2655,Z3752⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R u56 Z2863 56),(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z973,(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1242 57),Z2335,Z3302⟩,⟨⟨(R u44 Z564 44),Z4097,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u30 Z1519 30),(R u121 Z2523 121),Z3563⟩,⟨Z791,Z1856,Z2689,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1050,(R (R (R Z2169 u74 74) u108 108) u122 122),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z360,(R Z4025 u90 90),Z360,Z360⟩,(R (R Z1312 u28 28) u58 58),Z2369,Z3335⟩,⟨⟨Z635,Z4117,Z635,Z635⟩,(R (R Z1604 u96 96) u127 127),Z2579,Z3616⟩,⟨Z866,(R u101 Z1892 101),(R u56 Z2755 56),Z3859⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,(R Z1123 u94 94),(R u44 Z2227 44),(R Z3100 u122 122)⟩,⟨⟨Z443,Z4044,Z443,Z443⟩,Z1390,(R u63 Z2401 63),Z3412⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4138,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1732,Z2643,Z3670⟩,⟨Z902,(R u101 Z1938 101),(R Z2805 u120 120),Z3883⟩⟩,⟨⟨⟨Z262,Z3987,Z262,Z262⟩,(R u71 Z1175 71),(R u44 Z2243 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z515,Z4079,Z515,Z515⟩,(R Z1494 u94 94),Z2464,Z3475⟩,⟨(R u71 Z748 71),Z1762,(R u56 Z2660 56),Z3763⟩,⟨Z938,(R u56 Z2030 56),(R (R u56 Z2880 56) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z2117,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1250 57),Z2346,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z589,Z4103,Z589,Z589⟩,(R u63 (R u32 Z1557 32) 63),Z2537,Z3570⟩,⟨Z802,(R Z1868 u108 108),Z2700,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u44 Z2175 44),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z366 71),(R Z4029 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1364 u28 28),Z2373,Z3352⟩,⟨⟨(R Z651 u69 69),Z4121,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2592 u122 122),Z3620⟩,⟨Z877,(R u101 Z1899 101),(R u56 Z2767 56),Z3864⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,(R Z1127 u94 94),(R u44 Z2231 44),Z3105⟩,⟨⟨Z454,Z4051,Z454,Z454⟩,Z1428,Z2421,Z3430⟩,⟨⟨(R u7 Z713 7),Z4144,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1750,Z2647,Z3691⟩,⟨(R Z911 u90 90),Z1958,(R u63 (R u56 Z2811 56) 63),Z3895⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,(R u32 Z1193 32),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R Z1498 u94 94),Z2481,Z3500⟩,⟨(R u32 Z761 32),Z1787,(R u56 Z2664 56),Z3780⟩,⟨Z947,Z2052,(R (R u56 Z2885 56) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1006,(R u44 Z2130 44),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z331 71),Z4015,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1276 121),Z2358,Z3321⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4107,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R u63 Z1566 63),Z2551,Z3577⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),(R u101 Z2736 101),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,(R Z2218 u108 108),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z370 71),Z4036,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1372,Z2377,Z3384⟩,⟨⟨(R u30 Z668 30),Z4127,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u37 (R u1 Z1678 1) 37),Z2616,Z3644⟩,⟨Z882,(R u37 Z1906 37),Z2788,Z3874⟩⟩,⟨⟨⟨Z183,Z3977,Z183,Z183⟩,(R u71 Z1161 71),(R u44 Z2235 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R (R Z1441 u90 90) u96 96),(R u44 Z2436 44),Z3437⟩,⟨⟨Z728,Z4150,Z728,Z728⟩,Z1754,Z2651,Z3708⟩,⟨Z918,(R u37 (R u7 Z1974 7) 37),Z2845,Z3899⟩⟩,⟨⟨⟨Z293,Z3996,Z293,Z293⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2313 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z535,Z4087,Z535,Z535⟩,(R u32 (R u30 Z1503 30) 32),(R Z2487 u108 108),Z3508⟩,⟨(R u32 Z774 32),Z1817,Z2675,Z3787⟩,⟨Z954,(R Z2062 u120 120),(R u57 Z2922 57),Z3920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
