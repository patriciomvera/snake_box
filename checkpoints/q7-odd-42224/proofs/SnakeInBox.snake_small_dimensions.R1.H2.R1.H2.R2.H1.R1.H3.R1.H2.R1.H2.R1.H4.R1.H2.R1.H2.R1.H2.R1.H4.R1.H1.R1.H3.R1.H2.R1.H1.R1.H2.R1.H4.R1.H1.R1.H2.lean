import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139653412798566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6936768500368374268044) (lf 53332287332377) (lf 3375413)) (node (lf 46731190509587) (lf 104465954168998) (lf 15101272225) (lf 3244397)) (node (lf 119857371906203) (lf 34638576148511) (lf 15906726117) (lf 125354526933016)) (node (lf 55528894275589) (lf 1712333) (lf 17114579134) (lf 139650191573046))) (node (node (lf 1630343) (lf 16040452267) (lf 123709622395033) (lf 3440961)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 1603340847750348836) (lf 3449251)) (node (lf 10805829783) (lf 11806208975238779502624) (lf 17114718443) (lf 126454307012636)) (node (lf 56628540137507) (lf 12396644407632502292496) (lf 3293443) (lf 14362001472))) (node (node (lf 1155085) (lf 11879653521) (lf 15101239453) (lf 3244369)) (node (lf 963857191877664902) (lf 68723570860061) (lf 57731273498665) (lf 12080701492)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 974931) (lf 11543248940)) (node (lf 10920940892388331929608) (lf 48933972254741) (lf 3293455) (lf 125357748158536))) (node (node (lf 1140957193) (lf 846777897163456660) (lf 105785658223678075989245982) (lf 3318163)) (node (lf 119307280507017) (lf 139100906021021) (lf 7449976939) (lf 16912449543)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 8389615723) (lf 117659824472116)) (node (lf 32438613270563) (lf 999917878962077846) (lf 3522845) (lf 126458065109076)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 6510288969) (lf 3506485)) (node (lf 46731190542357) (lf 101717107974313) (lf 1876131) (lf 3285391)) (node (lf 10478020867438799962124) (lf 140200551866543) (lf 16980484325) (lf 92369446043676)) (node (lf 125905424130211) (lf 13758931085) (lf 1040481) (lf 116560715481146))) (node (node (lf 22541666230281) (lf 1450033) (lf 1794139) (lf 3211591)) (node (lf 30238650343447) (lf 103366643761306) (lf 1892455) (lf 3187075)) (node (lf 14966579355) (lf 1613893) (lf 140203773485287) (lf 11274813480)) (node (lf 100616656707747) (lf 15101206729) (lf 3449251) (lf 16912449600))) (node (node (lf 95118293082253) (lf 3557187603) (lf 16980287693) (lf 3473749)) (node (lf 13745439023113) (lf 35738221912093) (lf 7047258153) (lf 524295)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 679987) (lf 117659287601196)) (node (lf 101716168335497) (lf 1531272257522401300) (lf 3211543) (lf 14227767375))) (node (node (lf 11879456905) (lf 103366241058964) (lf 123710025162911) (lf 3514795)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 1941739) (lf 85772107743256)) (node (lf 1400995) (lf 8560262142083443769480) (lf 8255135803) (lf 138550545711156)) (node (lf 102815948431523) (lf 122060220711062) (lf 3211559) (lf 125358687682646)))) (node (node (node (lf 78582687194285503361908741) (lf 7449485359) (lf 119311441764553) (lf 3473719)) (node (lf 46732801187861) (lf 101717040857256) (lf 128658297356450) (lf 3359091)) (node (lf 10537312397) (lf 860289795624386718) (lf 16980484269) (lf 102265050841116)) (node (lf 125906229502117) (lf 647239) (lf 8389402689) (lf 126456320278586))) (node (node (lf 79791760533807327459983364) (lf 26941055115281) (lf 14967070875) (lf 3457353)) (node (lf 47832447049751) (lf 35738222026797) (lf 13208400238713586106406) (lf 3441021)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 16040960177) (lf 117659019165736)) (node (lf 127005875298467) (lf 8265082710607389065360) (lf 3547567) (lf 14362001475))) (node (node (lf 1187975) (lf 3959840803) (lf 1135030266031145116) (lf 3408215)) (node (lf 10330573015638421454868) (lf 68723570810925) (lf 15638257865) (lf 1695879)) (node (lf 123705863938193) (lf 48933166948361) (lf 974935) (lf 138550008840236)) (node (lf 6789194545579406164104) (lf 48934106488855) (lf 3408153) (lf 15302516836))) (node (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 8265145767599913156766) (lf 3506533)) (node (lf 32437673631771) (lf 1135011022027194524) (lf 1925291) (lf 102264782405656)) (node (lf 55528357404707) (lf 1794253) (lf 1711436586065690684) (lf 109963377180726)) (node (lf 59926672416805) (lf 5973401685) (lf 3424553) (lf 125359358771296)))) (node (node (node (lf 581639) (lf 7449600047) (lf 119311441666201) (lf 3391803)) (node (lf 117108525703317) (lf 34638576115739) (lf 1603340847951945796) (lf 3252619)) (node (lf 6375596059) (lf 4362592317) (lf 9298226494919463764140) (lf 116558702215196)) (node (lf 56627600613411) (lf 1695943) (lf 3227907) (lf 13422362688))) (node (node (lf 110512261177481) (lf 11879702697) (lf 16980336853) (lf 3260747)) (node (lf 118208171548823) (lf 33539064504349) (lf 1071984270166769830) (lf 10201653272)) (node (lf 53328528793629) (lf 125358017413317) (lf 130857723101360) (lf 138549740404776)) (node (lf 1384489) (lf 6107619411) (lf 3162383) (lf 13422420040))) (node (node (lf 1433735) (lf 1387137825643986964) (lf 53332690034775) (lf 3440987)) (node (lf 88520954929301) (lf 103916399665309) (lf 15638241449) (lf 14362402902)) (node (lf 1008894837687255184) (lf 99135754527527676485877768) (lf 7986667575) (lf 12080119860)) (node (lf 8560118009301034123400) (lf 103367511432038939215151126) (lf 3195163) (lf 17047347326))) (node (node (lf 1220629) (lf 11437512784544503480342) (lf 15101321433) (lf 3457383)) (node (lf 10404224882845128286226) (lf 35738356244511) (lf 68726792429645) (lf 10201194520)) (node (lf 55528894308389) (lf 128657491869900) (lf 8523833407) (lf 123157516910646)) (node (lf 90673421238059478307651620) (lf 48934106505241) (lf 3440941) (lf 126459138850916))))) (node (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 5973385289) (lf 3391797)) (node (lf 46732801122323) (lf 104465954168982) (lf 1013431976446263456) (lf 3162479)) (node (lf 1286173) (lf 69823216705591) (lf 16980484331) (lf 126454038577176)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 140203706269886) (lf 12482773050))) (node (node (lf 1122313) (lf 12819226791) (lf 1008925627905638600) (lf 3522881)) (node (lf 17044108140563) (lf 94905178115550791936065562) (lf 13134568226422339960868) (lf 3473785)) (node (lf 12819112095) (lf 565315) (lf 17114718439) (lf 138548935098396)) (node (lf 56628540203047) (lf 14027432137) (lf 3326211) (lf 15033172032))) (node (node (lf 24740957921293) (lf 3691421747) (lf 16980385997) (lf 3375445)) (node (lf 963870386419851398) (lf 35738221977645) (lf 7047274569) (lf 12214255623)) (node (lf 35736342732817) (lf 127008023060679) (lf 974899) (lf 109962706092076)) (node (lf 10920940892388331913224) (lf 1531272257522516036) (lf 3326223) (lf 126457259802696))) (node (node (lf 3288473609) (lf 103366442524836) (lf 123710025195735) (lf 3342687)) (node (lf 119307280490633) (lf 103915996946589) (lf 8255299691) (lf 16912539772)) (node (lf 1351843) (lf 7969930299079227113608) (lf 8389615707) (lf 123157382692916)) (node (lf 58827831877675) (lf 122060287959190) (lf 3359011) (lf 138552693194836)))) (node (node (node (lf 2483200005) (lf 3288719403) (lf 6510288921) (lf 3522869)) (node (lf 46730922074117) (lf 101717107974297) (lf 1925351) (lf 3309935)) (node (lf 10478020867438799912972) (lf 140200551866527) (lf 15906676941) (lf 94568469331996)) (node (lf 99517413499043) (lf 1941709) (lf 1040449) (lf 117660227125306))) (node (node (lf 40133852274697) (lf 26941189365801) (lf 12765696389844703002650) (lf 3227975)) (node (lf 47830836387863) (lf 104466155389082) (lf 57731273252903) (lf 3219847)) (node (lf 12819095703) (lf 55530505183301) (lf 140203773485231) (lf 109962437656616)) (node (lf 100617059377319) (lf 123709085524113) (lf 3482023) (lf 17046683712))) (node (node (lf 112711552966797) (lf 3959873587) (lf 16980287645) (lf 3490133)) (node (lf 48929945346069) (lf 68723839311917) (lf 57731139051561) (lf 1105984)) (node (lf 123705863954589) (lf 1646665) (lf 1666398940255895602) (lf 123156845821996)) (node (lf 128105521160359) (lf 118761551593620) (lf 3227927) (lf 14228774996))) (node (node (lf 14026940553) (lf 1499191) (lf 140202833862815) (lf 3375461)) (node (lf 7969822186296669536392) (lf 851282596235411612) (lf 15906726059) (lf 92369177608216)) (node (lf 1351717) (lf 8560262142083443753096) (lf 2072701) (lf 139650057355316)) (node (lf 1053937981860438178) (lf 1777753) (lf 3309863) (lf 126458199326806)))) (node (node (node (lf 73735) (lf 4228243499) (lf 119311441764505) (lf 3506487)) (node (lf 46732801122309) (lf 101717040758936) (lf 1876069) (lf 3391859)) (node (lf 1302559) (lf 1144019321196298414) (lf 15906480301) (lf 10469507100)) (node (lf 1026919682631049378) (lf 778319) (lf 794689) (lf 138550948364346))) (node (node (lf 79791760605864921497911300) (lf 35737416605713) (lf 15101288661) (lf 3490121)) (node (lf 84023517438318590189256710) (lf 35738222026781) (lf 108203214782563847118569510) (lf 3473789)) (node (lf 1318945) (lf 55531042021381) (lf 16040730801) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 3178761) (lf 15033172035))) (node (node (lf 1302673) (lf 1482805) (lf 1135026967093543068) (lf 3473751)) (node (lf 10330573011789929414664) (lf 68723570810909) (lf 15638257833) (lf 14227767303)) (node (lf 123705863905425) (lf 57729259970569) (lf 974903) (lf 139649520484396)) (node (lf 8560118009301034123428) (lf 52232641470487) (lf 3424537) (lf 16912449615))) (node (node (lf 1543675923) (lf 11437512784544503578662) (lf 9371950412022486253726) (lf 3539301)) (node (lf 32437539397651) (lf 1564735) (lf 1941613) (lf 10201071640)) (node (lf 55528894275619) (lf 1925325) (lf 16980484285) (lf 13893025846)) (node (lf 59926672416781) (lf 48934106603545) (lf 3457321) (lf 126458870415456)))) (node (node (node (lf 1122439) (lf 91277957943850287122169894) (lf 123709622493385) (lf 3277119)) (node (lf 117110136316053) (lf 67624193450011) (lf 1603340847951945764) (lf 3375481)) (node (lf 4228112407) (lf 4362592305) (lf 1957999) (lf 117658213859356)) (node (lf 30239724216359) (lf 1827023) (lf 3252619) (lf 647232))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 16980336797) (lf 3342667)) (node (lf 118209782161559) (lf 68723570860085) (lf 1908841) (lf 10470088732)) (node (lf 35736342749209) (lf 125358554316997) (lf 130857454665904) (lf 139649252048936)) (node (lf 57727649128457) (lf 5839151123) (lf 3211535) (lf 116561655005256))) (node (node (lf 1433759) (lf 11363464594523139899412) (lf 52232909938719) (lf 3490139)) (node (lf 84122774184073) (lf 139100906021045) (lf 15638012073) (lf 15033171975)) (node (lf 2617548835) (lf 99135754527527676485861384) (lf 974937) (lf 109963242962996)) (node (lf 8560118009301034107016) (lf 103367511405016791359471638) (lf 3277083) (lf 117661971955796))) (node (node (lf 15944596496403) (lf 105015777091751) (lf 15101321425) (lf 3506535)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 68726792429613) (lf 116558433779736)) (node (lf 55528088969221) (lf 7315529805) (lf 140203773386943) (lf 125356540198966)) (node (lf 90673421238059478307602444) (lf 5973401625) (lf 3457325) (lf 138553766936676))))) (node (node (node (node (lf 1327238) (lf 8707709974640019669132) (lf 48933972287513) (lf 3424565)) (node (lf 15944596496389) (lf 101167352037526) (lf 1892581) (lf 3211631)) (node (lf 85835946946058649289785356) (lf 96114251522628260181950494) (lf 15906726061) (lf 138548666662936)) (node (lf 95119098552483) (lf 1679557) (lf 1040509) (lf 109963645616186))) (node (node (lf 22541666164741) (lf 16040452263) (lf 1008925627905638552) (lf 3547567)) (node (lf 30238247673875) (lf 104466222637226) (lf 15906676933) (lf 3506553)) (node (lf 10671579287) (lf 581699) (lf 16040911023) (lf 139648446742556)) (node (lf 88858040197222780681601030) (lf 15101206733) (lf 3350935) (lf 15301640256))) (node (node (lf 24740957888517) (lf 3959857203) (lf 15101173917) (lf 3391829)) (node (lf 1253401) (lf 35738221977629) (lf 7047274537) (lf 12214919222)) (node (lf 53328528777233) (lf 963883583378350214) (lf 1007699) (lf 13892943916)) (node (lf 101716705222823) (lf 1531272257522515988) (lf 3490067) (lf 138551887888456))) (node (node (lf 5435957257) (lf 103366442524820) (lf 140202833862875) (lf 3440993)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 7449960491) (lf 17046683655)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 8389615675) (lf 125356405981236)) (node (lf 58827831894059) (lf 118761685827734) (lf 3457315) (lf 139652204838996)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 5973286937) (lf 3359031)) (node (lf 46732801155093) (lf 101717107875993) (lf 1892515) (lf 3342703)) (node (lf 10537361557) (lf 140200551833775) (lf 15906676909) (lf 98966515908636)) (node (lf 99517413531813) (lf 1679501) (lf 1024097) (lf 123157785346106))) (node (node (lf 40134926082057) (lf 35737416622125) (lf 1827035) (lf 3342663)) (node (lf 47832447000599) (lf 1548349) (lf 13208400242012188368966) (lf 3391869)) (node (lf 14966579351) (lf 55531042054213) (lf 16040960233) (lf 11274936360)) (node (lf 127005875314855) (lf 14027399313) (lf 3514795) (lf 13422362691))) (node (node (lf 112161730035853) (lf 3691405347) (lf 16980222109) (lf 3539285)) (node (lf 18143619768329) (lf 68723839311901) (lf 7047028777) (lf 13422362631)) (node (lf 123705863954585) (lf 48933166964805) (lf 1040503) (lf 125355869110316)) (node (lf 97318121808009) (lf 1761367) (lf 3277079) (lf 14362001487))) (node (node (lf 11879587985) (lf 30239992635415) (lf 140202699612375) (lf 3391845)) (node (lf 7969822190145161576584) (lf 1135011022429913244) (lf 1958123) (lf 98966247473176)) (node (lf 24741763391523) (lf 12175328519692063703106) (lf 8389615725) (lf 102266795671606)) (node (lf 1417261) (lf 53332287348821) (lf 3375401) (lf 138552827412566)))) (node (node (node (lf 188423) (lf 4228243495) (lf 123709622509769) (lf 3522871)) (node (lf 83418980840616371454885892) (lf 101716906541208) (lf 59930430971973) (lf 3473779)) (node (lf 4228128799) (lf 1144019321196298398) (lf 139104127590573) (lf 109961632350236)) (node (lf 1368103) (lf 909391) (lf 3162371) (lf 139650460008506))) (node (node (lf 92919001391241) (lf 97318524526761) (lf 16980386011) (lf 3195211)) (node (lf 84023517546408279781031942) (lf 68723839311931) (lf 13208400242012120989734) (lf 3383707)) (node (lf 18144022470681) (lf 97926090784102505085681668) (lf 130857723298000) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 3211529) (lf 16912449603))) (node (node (lf 1433745) (lf 1387141674136125476) (lf 1135030265628426396) (lf 3490135)) (node (lf 10330573015638421454856) (lf 68723570745373) (lf 128108608430249) (lf 14228185172)) (node (lf 1008894837821505688) (lf 99135754527527676485877828) (lf 7986798679) (lf 100067638165556)) (node (lf 8560081976655523119240) (lf 52232641372183) (lf 3490073) (lf 16913129596))) (node (node (lf 1812127763) (lf 11437512784544503578646) (lf 1843297) (lf 3359079)) (node (lf 50029725442067) (lf 35738356244535) (lf 68726792478821) (lf 10201096216)) (node (lf 29140078370853) (lf 1794255) (lf 16980476092) (lf 116560447045686)) (node (lf 59927477723173) (lf 6510288983) (lf 3522857) (lf 138553498501216)))) (node (node (node (lf 1237127) (lf 12819243183) (lf 123709622493337) (lf 3375425)) (node (lf 117110136348821) (lf 94902964506261946789871642) (lf 13134568226422339960868) (lf 3408249)) (node (lf 6375596055) (lf 4362592289) (lf 13503584176538449985582) (lf 123155772080156)) (node (lf 56628003282983) (lf 1958095) (lf 3260675) (lf 1695808))) (node (node (lf 900803498022609030) (lf 11879686313) (lf 15101239501) (lf 3178833)) (node (lf 118209782210711) (lf 33539064438813) (lf 7047274597) (lf 11275395112)) (node (lf 18143888220177) (lf 1630279) (lf 129757943038128) (lf 98967589650476)) (node (lf 10920940892388331929636) (lf 1744981) (lf 3244303) (lf 117661166649416))) (node (node (lf 927837191354318982) (lf 1387141674136010772) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 119307280507029) (lf 103916399599773) (lf 1049465172316979368) (lf 15033491552)) (node (lf 10699336765825203077155) (lf 119311039013063) (lf 860249) (lf 13893009460)) (node (lf 1400875) (lf 103367511432038939215052822) (lf 3391773) (lf 123159530176596))) (node (node (lf 46730922074131) (lf 105015642742935) (lf 15101321377) (lf 3539303)) (node (lf 102815008792731) (lf 35738356211743) (lf 59930162339885) (lf 117657945423896)) (node (lf 55528894341157) (lf 7315497029) (lf 17114710238) (lf 126456051843126)) (node (lf 103915728511141) (lf 53332287332425) (lf 3522861) (lf 139653278580836))))) (node (node (node (node (lf 1409359877) (lf 8707709976289488437388) (lf 5973385241) (lf 3473717)) (node (lf 29139004497941) (lf 104465886920854) (lf 1925349) (lf 3244399)) (node (lf 10478020867438799962132) (lf 140200551866551) (lf 139104127639725) (lf 139648178307096)) (node (lf 99517145063587) (lf 15906480325) (lf 8523849793) (lf 13893058618))) (node (node (lf 40133852209157) (lf 16040583343) (lf 1008925627771322520) (lf 3178821)) (node (lf 47830433718291) (lf 104466222637210) (lf 1062977070777794724) (lf 3539321)) (node (lf 12819095707) (lf 680003) (lf 17114718383) (lf 102265856147496)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 3416479) (lf 15435874368))) (node (node (lf 42334217805837) (lf 3557187619) (lf 16980385949) (lf 3424597)) (node (lf 18143619768341) (lf 68723839311925) (lf 7047258185) (lf 12483354682)) (node (lf 35736342700049) (lf 1035941177416278150) (lf 1007667) (lf 116559775957036)) (node (lf 97318121824393) (lf 12544182333624451366932) (lf 3277077) (lf 139651399532616))) (node (node (lf 10805715081) (lf 101167217803412) (lf 140202833862871) (lf 3490145)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 16040960235) (lf 17046757502)) (node (lf 1368227) (lf 8560262138234951729288) (lf 8255266875) (lf 126455917625396)) (node (lf 102816082665643) (lf 999917878962077846) (lf 3178789) (lf 123159664394326)))) (node (node (node (lf 4630814725) (lf 4228259887) (lf 123709622509781) (lf 3408183)) (node (lf 46731190509573) (lf 101716973658265) (lf 1925283) (lf 3482023)) (node (lf 12684861595) (lf 140200551833759) (lf 16980484301) (lf 100066027552796)) (node (lf 125906229469349) (lf 663631) (lf 1024065) (lf 125356808634426))) (node (node (lf 79790579942186610048679940) (lf 35737416605737) (lf 1794203) (lf 3408201)) (node (lf 47832446984211) (lf 35738222026805) (lf 13208400242012188368934) (lf 3416479)) (node (lf 14966841503) (lf 55530236715013) (lf 16040960209) (lf 116559507521576)) (node (lf 100617059360931) (lf 15101206673) (lf 3522821) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 3691405331) (lf 1008926177527169180) (lf 3359063)) (node (lf 48929945346057) (lf 33538661785629) (lf 15638257893) (lf 13422878792)) (node (lf 123705863938201) (lf 57729259986953) (lf 974951) (lf 126455380754476)) (node (lf 128104984289445) (lf 48934106587159) (lf 3375385) (lf 15033172047))) (node (node (lf 14027202705) (lf 34638307581975) (lf 140202699579551) (lf 3457381)) (node (lf 7969822190145161560200) (lf 1135011022429847708) (lf 16040943787) (lf 100065759117336)) (node (lf 55528088969251) (lf 1695949) (lf 8389500989) (lf 12214337590)) (node (lf 26941055082509) (lf 48934106603593) (lf 3408169) (lf 139652339056726)))) (node (node (node (lf 319495) (lf 7449468967) (lf 123709622509721) (lf 3359035)) (node (lf 99516339658901) (lf 1531963) (lf 59930162274341) (lf 3539315)) (node (lf 2080595991) (lf 1144019321196232862) (lf 139104127393965) (lf 13892812828)) (node (lf 30239321546787) (lf 1712335) (lf 3195139) (lf 548928))) (node (node (lf 110511187435657) (lf 11879702701) (lf 15101288605) (lf 3244363)) (node (lf 100615985504407) (lf 33539064504365) (lf 131407143297191) (lf 10200743943)) (node (lf 35736342749213) (lf 125908377215173) (lf 130857723297968) (lf 126455112319016)) (node (lf 8486322024707362447494) (lf 5704933395) (lf 3227913) (lf 17046683715))) (node (node (lf 1302663) (lf 1387141674136125460) (lf 1826911) (lf 3539287)) (node (lf 10330573015638421438472) (lf 103916399665325) (lf 15638241481) (lf 14362001415)) (node (lf 1008894837821505680) (lf 99135754527523827993837576) (lf 7986798647) (lf 102266661453876)) (node (lf 8560118005452542083208) (lf 103367511432038939215151174) (lf 3522841) (lf 17046683727))) (node (node (lf 82814444134824463330082835) (lf 11437512780695877238806) (lf 12986944728738332016672) (lf 3408231)) (node (lf 50031738724379) (lf 35738356244527) (lf 59930565189677) (lf 109961363914776)) (node (lf 55528357437477) (lf 1925339) (lf 2089087) (lf 117659958689846)) (node (lf 59926403915789) (lf 5973401673) (lf 3391789) (lf 139653010145376)))) (node (node (node (lf 1368199) (lf 11745452199) (lf 119311307448473) (lf 3408193)) (node (lf 98966516727957) (lf 94905178124558541550665770) (lf 1603338648727093284) (lf 3424633)) (node (lf 6375858207) (lf 4362575905) (lf 16040943847) (lf 125354795368476)) (node (lf 56628540153895) (lf 1712209) (lf 3285391) (lf 14227767360))) (node (node (lf 900812294115631238) (lf 11879686289) (lf 16980386005) (lf 3211601)) (node (lf 819742003801809030) (lf 68723570860077) (lf 57731273498697) (lf 11543830572)) (node (lf 35736342732825) (lf 56630687899719) (lf 1007735) (lf 102266124582956)) (node (lf 10920940888539839889416) (lf 46734814781461) (lf 3260687) (lf 123158724870216))) (node (node (lf 1187857) (lf 103916265447573) (lf 105785658228184424664121374) (lf 3277151)) (node (lf 101715631349911) (lf 139100906021037) (lf 1925227) (lf 15436144742)) (node (lf 11208532131) (lf 128107668906183) (lf 206716105719896) (lf 116560312827956)) (node (lf 32438747504683) (lf 122060287959238) (lf 3490077) (lf 125358553464916))) (node (node (lf 29139004465171) (lf 855785096552431766) (lf 15101272273) (lf 3178861)) (node (lf 120409073885339) (lf 34638576148527) (lf 13429788191944845393964) (lf 123155503644696)) (node (lf 55528357404677) (lf 5167947789) (lf 17114710206) (lf 138550679928886)) (node (lf 130304812884133) (lf 6510288981) (lf 3359023) (lf 138553901154406))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a742af84bb0752267c241813312fd267e0468407082a11e43d083b3078a192c334860904ae212c2c282430f061eac3b783070b0125fe04686030c121abc33485d10c9625fc1e48023133b0ca41b5499b89de07aa4ccc51b0a4612bc3d345958d5216540004997815a034a4cac0a107b516de34c85b69127224c1e1499384ae264643083c4931f0b1c3d5463b810e262a1b6c63b06d9263616b826890c7218c1e2495d898224bc4ae849a9317035c4328256931309141578256930f090c13b4985899213143fe84851001260e15c825693030a0c0e4828691730a141418223117125fe04680d68d67151c2b886b3093520f617a824b064220f44b8497d8a8a0f124bdc0a9014a166a4bcc1791185212e15d884a92ef06541424975865a12624b9c259116b15241e245f3916a17ca484c57112120f1243bc1a910ed25c6056855904e925be19f84b092db1acc24c496b895a146c29c46b38d6619ba2e9c6a10ba5175e35380d70b6316c42eb45bb8b76013a4b4c86501ad259e04d8264925b24b42af48d591aa17ca2d5c5ab0be524c6422855e8b4f169c4984965902e126a4b1c5510766157c4b0c893078917c635085f0929f02244a7466d8cda169c34e855f0a82127c45e83c692bf154c3c046378c6e0db2336c66d093d218e431864492bb22cc2f7495b81760f924acc0230385255e1fe895292ab0cb44554953865a0f224a8c0bb0505253e0a08948929b0ca41e4494b880a252601680d6928f153c400494581760a341414943811a0f1a4a0c8bf02b124fe2a78403127b130c2af493b89b614f231cc1a90501167e1b6859f0c71175633485d492730adc122885690bf053442f493781760a1249ac557033e09ca499c015002e09da498c66d093524be260819f037924b640a82549257023412e461b8d6a193a182c04f060a16fc344861a925314842818534923f11942be482190421aec48f86bb124f1234002491f8e4212f441b871e9043247c41085510e36153c390854d0e4a249623389238a4615f2410c8210e4a162c38948218abe208438d83f50e3a0fc438c843f0e4624862c787129043208448fc71d0b261c4a48ec3ad00b9246e28783789043119c38b87130b1e1c8c2be85211041246605d83e282b309141578254815f09d413980af034606842cd415582aa014c0ac491789c2126248ac3b307b1244e1ab806506a9244612b8549078d243e24f882d905a0952486c527047214ea485c14f0f45242635886478d42191a483c58f0e5124160f482a49207164c399490186860fa231ac63506d9177e16b82a68b5b16b42ef48ff85621e4a47ec3090616017247dc4670b010c0e18187aa91f307a415448f78b261de247ac5930f1923ce2c5872491e30a3c04b826491df0c2415248ed8e0a23ae2c786f291d311941bc48e78b261c72472c1d902be076a471c2e1054d238616182c70ea1237e247837891bb0e1419d4891831622422eec6af0bb9236e11e85110a792366243882091af148c2bf48d58b561a8a469c2f5064123461a183e4919f1a8c415888c919b08e402e48cb8b261d8a464c18d047a076a359c68f0d65231e44687a4918b219c12c48c384860962460c1a9000922fe416849e917b19bc34786489177087445cc12300b922de0d48284916b16ac30345e18b6217822fdc68f0bf5205e40b866c91671abc336488587fe228c44248b18d8220da457c18704c522b61f888ab87660f1a454c5110ae9229e23383e2914b0e1c29e45d98d5617622fbc6af0bed17e62fc8604901b1b2c40645f98d4217e2451c8930abd228644983c886cf0da41b383a30675227e3608004913b1a742af489b8a2a15d244cc8130c3d1afe35f8004912f08f43a04895878e224e411869c91230b94131488f851e1d62446c4bd093d222e365800491131b3c40648878d8e0012442c3ff0791220e14787289103119c2be483f85ea20fa43fc83b0bd90ce61c2833890fb058c131487b81a2183630686b50b9d21e6027836d0b761aac31a487785020a1409580c090eb14242ba46678cd2199a0c8c19104c518562d886148d3f1a8434f4873895e21c6420869a90df0ab4436c4f30ae921ae222843706f121a61fd87bc90cf16c430548658c06218e35785d090c321343044839897a20e242fc15300b9217626287c290b70e3402646918d22152a2d9c04f006616e435485b290b30b6413445c38aae12ba2d2c04f0b4a170a42bc17504a92156168885382fa0952428c329078d213e0bc8254909b16b4325484b848a095a424c433087a0de2356c6af0d59211e2c78798908b20ec34d48438aae05dc0cf849b095e19ac420c6b50ce920fe2ab822f033e0c84139883d8c3a20ee35a860c90731f0436788378912001241ac4d90482076c035853c9067058c24848318d3e1a84310459b8002013c2cb86ab0b751666000859b0b3120be24d882d8c0e20ae347866e90530ab42ba48278486095a311c5b10c452096050827490471abc3224821886a110c1bc481f80a60154188481d80f209a240dc00106da166434c86368b5316a43024819875e090429d45a3800216942d148178d5e1a7240ac69d10271abc3014151831a098a0a5c15102960172408c5270afd203e25e84c90f8606b4395480d830e0012405c4d3035a0762404c19f095d201e1fa840b0df920163ed83f50fb9) (ReplayFast.packedGroup 6 0xa462c287ab05221ca432582ed0ad60ef44e684508523192c176831705221bca18bc713012215ac1de836f08a2101c2c287ab0b0223ec216847b0f42276425d896285230a44176828d0d962722176c9ff05e6192c389809105a61b2c2b583bd06de1144148825313f21e0c17682450aca180c379864f062e1ca412b85850c0218143d586b50d42271c30b86b1075e0a7c2b881dd09e614e410189d302d62752327c6cb10be0c344ee46038aca091420389a70b0a095c3d586030c0a25fc35786a10f321a74358893f0abe15c43d384bb09e6114a18bc56b0c961b2c1de836f052227f44fc805500a60c5c2b583bd0c96114414889c5006a26b414687130122202c32787a708f2108420b87990f4215f426183b3067e146c1e286430ceb1ad433a84ac93f30a4418389dc90d702ec1f0427f803a007c13f464b937e1e7443589f90c9627fe11f86cb0f3a0a444fec9c713b927ee01d80ee8c97192c4df879d10d627e62c287ab13ef14842bf464b937e0a443ce886b0d96277432589c693eb148c25c49f387020e2c29c4291809a0a443a0499f898e157a325c3af12150a462c289bf05221dbc3cc87ab0486100c4f9871305a6024432582570f4a180c357869d127e267a4f9c6cb0f3a21ac29089f3047e08dc02e846b0af927ce290890b08f615f24f8c3bf078527be19e83e488a7148c29b43e788060ffc3df437586860f9a1b7c36f06ea114a2dfc6890b7d257e2a6895e93db090c49a49eb87fe0fc43f349e9885e0a9a4f3c5510aa61dda4f2c5130a71278e26889e18a4614ea4efc4bd0abd270634e81790b4d26760818452933302444c9490b8a42141429c464b85a60244121855304ae180c30286090d5e1a84334869d0d62192c2af83c50792151424a8570904b090c2a984c902f224b2337c2f310490a4633787290ede094c14889c1009a1d044cc80790122023438986f30f3a16342c287a312161eac222843708420ea41bc80ef0a0a148401b8539046e26724ccc9bf048601343a0899909e614343d28179105e09624ccc2430aa601343a086cb0f3a16143d583a9133214f429a8229047e08dc29085230f4e067c4ef87a50be605ac253838506f210dc38982d304ae25fc379842110be26722f9c2590be606f24efc24302f224bc2f982589333090c26b84d10f4a1e9c0bc819f04b2180430186b50d5e19d42f78999125e08a429c466f89b61dbc2a982430cdd0efe1df849e8cdf1e74026858d0b0a1e8c44b87ab0752276421b871305a6024412b86030c1225fc35786690de61a74325866e809b01344eec5850f55270626484c51381276e1d983c490b71b7c002485590b621524ecc53b0a7a0e2c273837893af10b41ef49478a9a251a4e8c38507020d824e5c01f004212e242ec46707bd212e2a9877c8943128426684c30e6d128642e872a809b128402689bf10960b443ce86f30e521dbc0ba85530486272c49684c9099a13143d287990f4e0ea429189d30afa0e2c280842d06f1272e365879d07d6100c1f887990f420ea4113c4670b02120c2be822710bd128602689bf09421ca40ba86cb0f3a0b444e8830d060e271c42f8783048a159449c86030c0a1abc350869d0d6215c427984fb0f4a0ebc4e989d5139614d24eac57b0a46120c3d383eb0a9e24b24e9c4bb098a14d429187a693a326fc02689cf8e5227362c0857f08ce10b43d083f10f3a148429183790f4e111426287130122258a4e5c4cf09ae1e9c49f87988943212c379404d937e212c25086f3009a15443d0847f882e2462026c9c50d961e740f6804d08fa054c4e6404d8f3a1b2c4e5828d0c9e11fc23c89cd048221541c6857d0a420de421b804c939b271c2c049cb851a00d44e389c991820a024e3c30d061e0172327c6cb0f3a03bc0768079014202ec05b87a107660f1432186b50c9e0f6422b8483075e01741868580938b0fac1f887a11233119c48c49c3817603b24e0c99f0f4926b614685510a9e1e844d687a69347186c34d499d89060e6c235805d003a006c0764855806a01c2250c9bf10960b44379876f0aa6090c25087130122095c30186090d5e19a434e864b0cde0ea423d879908060f144d183b30f4119be365879d0cde0fac20183f10f321e8426d8467121a217c241466f8d961e742af83c509760ecc48687a110be105c4ce44a18aa6212c379879d137e111421b814f06f2215430186070d5e1a3c34e866f0942157c1f5840307e21e643d083a9133b119c24144a18976121c3d2817d09f6131c3cc83a9007610844ce84a090ab1e74222843706f2090c42a84870f4926fe2c687a2935f0c3c4d749bd873a0e5c29d49bb8a9e267a4dcc541078926de1d983da936b0a0c00e80049367131422ac4850fe5114622a837108a126c614081ab00ba26be05b8282935b02ec4d5c1ad050926a649f87be934f150c2a08992934b02841f149a3872e0ea423f83e307be00744918346934312143f5484b85a2101c046858d0f3a1b2c3d189a104ae097442585470a92090c0be81750f0624243b787a50e5213cc26c85850f560c1c2c0857f08f611ac293853d048201724d0c2d1080e023430186050c121abc35086690d3a1ac432583c50a8215142af857109f61e944bf87990986267e24287a692ff101c04686090cd2192c1e283b30f4216343d185410b0a1eac23386030d5e)) (q (ReplayFast.packedGroup 6 0x2a86291857d025e15fa54fc58f0f052a764b2855e95372a5428e4a9990e212ca54bc8b314992a56459889c952708f429b4a918b620352547c33f07b92a3632e83a0951710b44cd41b38a46235c25c848d044606ca544c54907b52a1e27a816f10352a164598498811701f40458596950717943244a4f88ae293a540ca3d08bd25a6043813f12d2097253fc32d0145178e2f1835a89c7138c3274a7d8136099a53dc4c1101121ee43d85e694f30ecc1eb4a61893e008c5304a778a2229d6172857494e70bcc1904a0982f22822510c5490a822882538c2e70ae9213e121884e8da3023436848bd893222f41e14a6f82fa0972536c50706f1028e04680a294030f6450080d090ef0a2443b4a6b82820342534c6210641299e0c38886949f293c2be4757858e0ad43ab41eb843e07aa532c18104b1298e4828688949725c4525869283d705940f548cd84822332530c32906c5028e0bc80a2817f048405f4a5f87520daa4c1c0871305297627b89b094b70a2c1424a5987720eec40d4a578c6e116c2d0459b8156029c2cd4a55849a093c2cb49e5847e0e9c4f24a53860e27da528c52b0afd293e28d84ac949b13ec4d8494b811204fc4a54a4b8c62184a455c3f31155178e2f1864894930fcc4ed40f181e204d40834a478316222a17fc30105fe1682522c7bf06861f9a521c4851483122442d4a3f876e0f1a51ec217042206f250dc24b0152286a51dc5210af928e60b5849e946f028419e83e8946b22cc519c33302f6127a15dc2b505761d62518c24b1269289e51387f0945f0ed41e14a2d8d52123c4454a2b8dca1edc43c4a2989121962513c4890d1d289620687ba92670c9c19183c28d8724cc361485180f22142511c5230ffd2886139819b04e9287e4fe87fa943b070c0ad81c094370c0413a47d58faa0de23e5c7cb06f11f4628487d09237143c354413d805204f406b47d18fa2246a50cc55112291d36284874c942f154c3aa4a1585ce1c4a32fc2e505ce1c2a1d8c8e90b7e197c4ed83b0942708a40de4a11811a2622507c7fb09121a22506c75103161a224f5c4bb0a7923a61da83c48bf7143c474436d85e6146c2bf40a3893e19cc3388867109a09642a4894280ef05d449586070bf618244f581fb03f2011c022808d048a07840ef81e30c6e0db42cc85a5076e03cc05180768d531e741bc462b8c561aa41a08259095a282e2f286069413130424d4a0593fe17ba4a7c089140a253a503c673093d28162e8882312ad1d763ae83789407052409f871c8ee71dcc1bc4a018c36173a200c40101120f124ffc8b3093d27f624287fe93230ecc200899093f3132c196849e82bb07840ae4025804a06fa4f5c231008607ea4eec745123527661db83c48acf159c14f49d5811a095a4e9c18b04c5273e38189cd891a1a0a4bfc4cb12fd26f624683989123224432d419b833626f24e2c2f30b0126f60cb897a936305dc24d49ad91a21fca434c8690e160ac4388486985660b2439f483f82ee070a407c7f109921cca403c3af0a79072607381c901d11b5640387e707f61bfa368c2430bce095c367c8130c1d1aee383840d0f8d1ad635a88690ded1ad61fb840d0df91abe35786ff081a1efa357c40b08121bda355c30705551aa612382490b311a662a689470362196234bc70902f21c7a2f3c24304e9060e2ca85990bce18dc27c81828d2b092c41f46938ab2203a347c6dd00091a2637180048d071ae400246798d8a0012334c6d50009198636c80048cb71aec00246598dce001232ac6cf000918d6368837887330084002434987320d221a2c39906890d1e1cc834686830e441928340809f198402740018cc200022cec6890b39172e34c85ca8c571a6431546338d5618d22cbc6ab0b2d16be35485ae8c4b1aa434140118c4a00422fac6250be917f631285fc8b831abc2e046198d5e18622dec6690b7901de33480768c6319a432a45ff8cd218ca2dcc68f0b71179634786788bc71a3c318421b8d6a086a0aec6b502b9152e34a854a8b8b1a5c2a545c18d26152a215c659085516f632d842a843717fc10d415d8bc605722dcc5e502b901de2e28076809f170402745af8b72013a2d0c5bd009d00462d7801080031684000459d8b3a0002057c555015d266e4de89d892f700544bd494f87fa253a4b1c3f112c520fe158883e9087130442145b3802616ca407c3f31359147625e849a88c3131c40741a5802e06920d3c017034d117e1ca851c88bb0e4c23043b1872611721d0c39308bd0cd619183348067004c0194031802600c2017c013005d0d0600c8340871f0e3c1d040b5802a02d2059c015016500fe00d803e807b006c01e4397872e0ec2060c01d0181030e00e80c2817f007405f41b7803e06da0dac01f036906ce00f81b2900b27ac4024473873611ca238c39b08e10886110899a935b0ecc05683d88b7f16fc02745978b2e00024bfc32d06ad22ee351882b0945185e35a861680db01b445d48b588ca1602350c4cd0abd1a4611f823700b9193e35a86908c971b2c0b18004862b0ca41e143138d6a0ed43484291862a016c189404d809a0a443a0464587e2101c37e460b817a0a0a302c4510abd180e216858088a31a9c34e86250d5e182c322836f916a095a176c01d003e0a1a148c56b077a192c228804d05da0a442c287ab112e273a18bc28d1361) (q (ReplayFast.packedGroup 6 0x1f1a31dc5430c75250e39d87fd14fe1f92430c86112852d3e3ee84470e312d363fb84470e49298e1838a62969710ec1bc4b498fe6155c3bc4943880a250a5a3c8fb0fe92d16174889a968711243544b41890e2bd246fc1270cb10e6e1cd88de90930e6c424404b8736012a093c39b024d24761cd891c919b0e6c466437987360de2036c39b00d9271e1cd89c691fb0e6c47e431787360c5a348c39b0d2122e61cd88b891b30e6c46c485f8736217a02ec39b00b9052e1cd814a967f0e6c093800494db29b43bf4b3d8876141c57a4b3b891a196259cc92710012cde3bf85590fd92abe47087a905a21d024f4caaf0e460b1c389498f931e200a1cec9e9073919e62468678966b122c3544b338f7a1f6c53f87e896631fe453f87c2965f13441d483608b97122c3ff40b58b9602d24a1c32d12852cb6170857496570b9c59549ff93fe1a7219cc03b06711b4605686d08b8f0cfc1eb40958b3a171c04a4b1182f22c42080c10302012cae04b8b20965316dc0184b2785be226a31dc1410c752c961458266964705d412e4b218516099258fc2db04c92c7601885b70b41216604e88589637067c10048bb88060cb445d855e9633059c0da47d9916628623cec179037d0e6e3ce839b0fb12c2e58586068fb3162c3ec41f9845e05d40fc40a5849e029413b482d82f220b45044b1382d20a9243fc4890ff92196121825484f3046c068427190fe24ba100c2790a8609c20f4c04d0f3d03fe43280d08097012c0f480ff05ba2c4c1004b179166282258ac3b3015a0f6a589c8df15d529b6163876e840b205412e412785ba049c482420182c60812093c201000629b4093869094db07a416e82a88403012c0f482dd02c60802025c0ff0095237e28b8a6c8097012c46f48f9871615d207fc2dd01fe23e2588ca9d04b12c3e04683c493b301f44ec43838a760e0c29b4b0d8d3e157a585c82b0a39278626789e09613131c4ba48c5918a1a9a4b9c04f0d1525b627d896c8b9b1a9c34e8867104625ca275c0ff054d125627582a481930ecc52489150786032424b8495038516fe2df85cd01692c1e28585010fa92c1654a89b08c1b183413a4a698be229a2581c4cb107d256626081790b5620ac504849f09e60ca429e836b0452256257fc4c115fd2c06293853695ff155c0cf8979141612c2575c5130a0a1f5243bc00310ed01de167807687630e4c1d843578aaa0d5a510c32315d50c9e1938a209013155c404459b802a166a52bc39314ad19d62aa8674866b0c8c19a4969858a25a2531c2dd14c529661938a5894571f5c51548b995be22e24c1c24513052bf6128815c943312fc4ba49dd87e228623c3c51113b91a6634c895e8d07025c341474d8a221d323a2c74506f10d263c38378804300841a4434780420d1a541c165036917164b886150b890f1e1d9833f07de0cb42588a83078d0d5e1f7833f076612fc196849f0cd619c430d85ff109a0f6c1ab83c70142008c03c80ea95f717d40de40c38f0a030a57cc84115d92bde0c5865895eb1f641bc4af3915e1962578c33f0ce90d7e1f4835f07c50f9600e802107c90d1601083448bc7178c1e14aef8112255a576c4bf09612ace3568570807b2acc01e496f897e25ba575c32b065e206a01ec03d03ad2ba6142812b050125b6196896c95cf0c1c2bf4ae5876602244844ad586e62b52460c8c105092b2e1e68aca95c718c43384ae1915e1a224b6c96d0ae10ce619c83ca95bf007400f828495bb06ac18682808c7318e444f4abd957a0a1256dc2811183007c4604ad980f2099a56bc80d04c52b561bb844e957f2afc1404ad3830e1982568c1870d7d2b3e0c38658959b0b6c1534acb8dc621dc3444ac9830e1a3a563c38706752b1619985b295870eb429e4ac1830e1a2255fc1a90cc12af60d4889e8c6f0fcc3d041db8076076a092c03903b5030609280c083cb18dc0f285a0957706c41424ab9807e03b255bca450dfe1f743998ab58fe229fe20284cb14fd2ace0e9806903ad2ac604880870df52abe16982c50f511c5e38b837890eb21d41568992955313541a184b8954b090c2a9892c873b18d4002439b873a0e6c2be4a9f8122258a54ec5431539089e11387828e4f154c12182cf15511b1e27984988c4f02ec20983e48bf713cc4b24595837a114e46a855e866b16543138334844f1e1c36382c508a62abc3c480910bf61e4425e85930f1a163c2c587930f2a0ea454f872702f20974409869d154a0fac1f884070f16089c3784a9f875212f426d88db0e7e05f412e8607102620ac34e888d154a0ca41f5840714be00ec37845fb955e1e240488453058a2a7c39384c902f20974409869d154a0ffc3c684d10bf52a7e22984d50b261e342fdc58f0b161e4c1d485fa90bb0d0c42e4911851a02dc076478581de0484075445388a61e1426382c50b261e344888aa50d4e219c12e80910f1210fc54f879292231e142018ab088a71e14229891115631e24557c5930f1a163c21f879292230b1449f8091065a100c353869d10ce208c4884aad84220834257445382fa1cfc0bc87270f22163c2c587930f2a134c288823d08a517ee3c387950a4624a42be85fb0a692a962af854f0aa21e44552878a955705cc2cc4aa982fa24b2553c32d1159128e0bc84a2954b162c2c98795124a1e3248ec9e315422472551c5030ae9) (ReplayFast.packedGroup 6 0x269e2c587f6934304dc0a185a092b70abc3c682c512af1c74161874b024e1a3a36bc015003226dc36b48e1845e165239ec8e10ed20b2c39e4919865a22cc41189f112ad1d5e3ab82bb0ed1240e1638688807f014c091803f01c90f96162825c813f05ac0e1822f15ee1d4a025c04b0a9e0f943f98947013e1c0c208855308fe1df243ac2e90ae90f962a78b33009721d41f28ab710ea0f94492804b07ca21d42a8809f0dfa0a3429184d310322d72025c3e5009621d42a8809f0dd611fc398467989161dca1f2c5530cf2027c1f2804b0aa2250c05d8b6312050f9637f85930de50e661cc8626809721d41f289250095229e2c7870490bb16343d4404b90ba0f94025809f0de610643cc84130f3e1e8c24287a502f227e4338884d134d217645383e5009612142c9809f0dfe1fc420984190fba21743df48a7855e21d42a985930ef22dcc3c643e5809615442a7809f0f421bf4597841d08421f6c3de83e510ba26843f4485d899a2d5a1f2c551058e0b141f287ec809721d42a98551139a012c42e87a112321dba42ec04b139a154c453885d121f163c3bf485d90ea24642a8885c914f012c4e688750aa626ec233857d0a52229c05d84350b23110c3b943e58aa2111c38d404b87ca154c025890f0ef216443bf490f80962ddc5b88485139a06e443a8551121e0b1c5b7404b96ee2dc424289cd0aa623dc0dc85510096243e2c9880f0fe205e4487832d148a256a025c8750ad60b0c1578b550b261d2c3c6804b0d1d2d565b98b5496ef18ec5b889cd0aa623dc43a80bb0b261f741f1846d08922dd6245837896e70c1c46b4b718aa21aea5b7c2bb13d2298c557469981761a641424b6d875a278a549c4d315252dae236857c939b027c4e64b6981d203bc05c803500b92d9e16f857494ff10e453f4b6591f22d2a405c8cd10152d8e0d6828d05092d861468b5c96bf14d4037c06f0a6d2d7656f89c7062d2d6e179851b08ae160a5acc6fd0aaa1c0a5abc179065a243e2a1890e967b00dc02e49a78a820cb41fe83c2931f10ec57a484b8f4e0f96246888a832723e42ba8725167a1d4a04fc84b131e153c04f87e1011a101c4d3409f931e153c2a9877d0326251c2088467013e103c1ef83e507c60d1c05e84db07522334219899a9677163c3ff4ab7924a279a512c407144927f626989f4931f064c43a8925156e027a43ac54d1675212e43a898f0a9e212a4c7c875128e10440c9854f0f4e0abc4fe879090eb21d44c7855314d9263e43a81930aa61dbc16284470e1d21d60c9809f0a9a03145ab898f10ea0aec4fec30711f50aee12989fd05760b1c3c149fd93fa1ea243ac5510f420b1c43a4b578326027c2a680c50ad62cec43a88fb060e111c4dfc9bf16ab0b1415787109667164c3d34b318b261e7a4fec2af0f25272e3cf82c70fc526fe3c182b90e2521d62a889fd0f4110462a785510fd5064e0c989bf0b1e064e2a985510a9e21d404f825308221e9c3d0876f0f5206b424284d30a46272c24681928823153c208855311ee027c43a8ab709a6148c4e58253035a12342428193161f164c3fa419396a2090429d853700d614440c981d4956f134c29189cb13ce06b446b84b915420c341a288cd123927f62a8854f13ce1fac3f681ad13f929fe224837894270c1c14349fd858a0abc38d878b060e238c060828690eb153459d89468ab710542414375899a13243e040a38a420de204fc375013e028c2a8873108ce153c491873686eb156c04f80a306ea15443d0854f124a1e9a1bac58f06e91abe1d4825886eb027c35783bd0aa2153c051837513fa119c43a857d0a462cc243ac54f011a21d24fec9a116650dd6051809f0aa6153c4dd8467082a27f43bf87ff09a20d0c5aa837493fb027c05184670d5e02342a785410a8615f4291844713260b14390487590ea27f24ddc5510a9e1fac42ec48d0cc11abe2c785510a9e027c05189bb10ba1abc3ff89250fd91abe2a786af0aa210fc599485d8aa2153c50987e30ffe1fb420d885c9427153c3578551087e1f6a4ddc9a113fa1abe233857d087e148c3f042598a46134429a409f8146027c35787dd011a154c3bc854f0fe61ccc2a880c50a8626ec3f88a7f101e2adc0bc87bf04b2181c29184d111ae16ac4e584b9061a24740ca8a129377153c22a46af813e164c3cf8729011a102c2a0854313761e940bc82590c122134587409f813e1abc468c9bf0f511abe04f863b8b26163c3fa409f9206027c2a788d0813f027c06286af090a18ec3f887a30f7e05e4016896908961c7231dc0a3013e031435785510b261e843cc802d0a4615f4236891b0aea112c156863b0e25246e281891a813f027c481c9030e512cd628783a30a69027e2a7809f11a31e9c208c5930fe5027e0518b2f082203141298543068623441ef80a108da027c59a85930fe205e42258a030e3a021c12c86090baa156c0684b3588922cd25aac8d70a4609f425c409f88220cdc1e5844b013d2cbe2a889438f421aee2c987e6814703142a687ab0e762d5405186bb165e1f944a18b57011a21d62a0854310e92cbe2a68b5916a9028e2a68b5b0fca153420385510fde10544a38343165e121419487fd0992028a5adc54d16b31eac21f8b578b1e200a5aac54d0f562d4e2c987f696a3271c2c0857f08de2ad6293805c94ff2ad43ee49439286)))) (q (q (ReplayFast.packedGroup 6 0x12bc3ff4221960e1ce426487fa82d3163c0b485510dc60fcc1d982f317421c8c09f8089161e2ad402a85810afe115c2918a01014208825d0c58f05e618ec4e4c57f116a148422287d482d3163c3bf858f05ea1e4c05686e307e60bcc2c084570d26195c2d889950e460b6459f8168896b101c179862d096a250e2bf8521128622d42fcc44306f112d631684b50bf20bcc47d88ca8bf30bcc47d89c914060b9c2fc49c985e60bd417b8ba105da23ec4e4859311ae2d443e787330bf21fcc02f82e70a9e131438e855f01121a9c2d885e117a626525d8c44d0afe180c05149c985da0a244e44ba191f623da0b6c16d03322bf25a3c723088a1fd2316c5930b1e1fb41798b4689df13bc1bc416182c21a2225ac2f30b1e12d43f6876117421e2a25ac2f30b1e12d447a858f05e6232c2c987f505b617e62c0857f11f211b405144b591f61fb43b08bb50f150f1e5d88574860b06541e34115822a0c1213cc3a7047e2f1a0fcc17503f217e44954115822a09e2137c6db0f9e169431689a10c121754300884104860234025898b01a209bc25a84af069e0d025f0c08d13420fcc5efc0ad01fd2f6e02f8ab495f71304526817715f619ca0a8c28902a12ad62c0857f08d62ad2110c28704420a0a58cc74b120a1a3a110c289163105a62bf82a502d208820f5c4ef03d516f62b185bc958b018c5ed8ac4962315d447c844717bd1d1614481248d7f1d1424786be950f28bc24f8a8709311d36279874d09922c425c5c2cd17c1221e2448689056a221a47fcb8b059623fa5ecc2e7147d299e14784db17b123c614788af0cb623c404b8a6697c30b143b445cb8b961f521f2c09107c92f7e2818bac97bb136c29d4bdb943207c44704bd9807623225ebc945017605925eac28b12a125ee1398275034606844bd4bd3802a041a5e8c18d052526964d280d094d300b45344861876621845084bcf827e021c43d4a69856229a20acc17902b12f3653b874a9797092c4b84a69845e29a458149bd937a0d1a2d7c5af0c7a0e3a544c0ad1076186c5444bc98b9e03425e3c5130a792a265448970978b21dc0024bc389b6233447246cf909e1b3c4f64bc1889210e45dfcaa306f11f0626184bd0f812ef600c801709612eee27c849880eb06b41434015822e01d400a49ab851226aa278c4f102d212424dac2db051222bc4da4bb9831a2632306c60d13292ea61e4837f02152e9e00d836294cf299c1304b7d96fa26fa478c2e111e12df61478b7c937f26fc38645bd876a16f25bec8af0cb503261f980c880230214008491987fa246245dc4c7117529ee2a78ba8939b155c53d43ed87da2732315c04b0c5502be5be80ae8b8b15642e24011865e004244cc2c311312b7e56f8ba6975313045824b778aaa2dda01fc12b007d21ee025887a925b012c4964ad7851e2b5a5c2c44b170908d600182348da3156436843c78aaa0f1a5b8c55517512c7e01c8b7092df15544b745e78096179a575c51115d52c1e2848b068d071a0c58f41d1806a07425dbc01d017a01724eeca5504e9265609f808901a10c5e05089b684ff0a3413f83168bbf277406085de92ef14445b3495587662554321833f0c3626544bb49a1848627523a1c9a10b6e28cc018439b87361d0a5dac2db176715d447c8bb18a062ebe21a8378940b08bc0bb8a05125d2eb621a8716940f22cc4ba4011808a05fc0138011140d049626d88cd024a06ac0e9412589b62334092805c95db00d40774977908225dc5764a399472099a5d5c33107852ea61d983ef0b8d0f1e25f83c696df0ecc1f883c48e7f2dbc3c982e50e7d2dbe16d8b6e95a3063456845bf8efe0a2439c419185ae064200ac0150b7d26ce4d9880e974f2ba446681d0974b08bc581468385ce22bc3414ba385ce2ada5d0c2db159a15d447c842f092a0de210ac215095d2e7e28b86a8970b0b845c24899845e05d4190889904b92e761da83b701f52e6e19883c891bf237c3a94af3851e2bca5ccc50315e92e5e0b5898c917f22fc432427184e224d20c4c1890d1d2e5621d844d16792e4e26389169723059c0eb4b8f85961afa532c4bd0959024e0498a64947f0a3c45786688107020c51f4b8d8a060de2516c439089228b25c5c751056a1cfa448c89109652e26482888a970f10ec48d4891867a0f7a385c8910e152e065c0873c9637269458d40b981720f825c2c8f90aea10ec5c1c5030f952e06093889e96ff067c26285c2948f291c3a04b7d802a005c1004b578e82291c13448cf927e0cb446748e1865a2232124c19f11c1091e12e8255093e126c1238249001a2d5a5bdc8df0f292de614688cd048202dc45c891096ef24545bb4399851a02ec45b839896ef0f7419f87ba96e3136c1d68368968710e45a14b6f85ae1d42526c4c114990cde19b84d706c12d8e05d8b5d81d603a403388b896af0df419a4b558912198259ec48706f108ee0ca833d096108d60c281d1046a08ec02e4b2f8b2e17a40d24187830e19a257bc33f098612c2460c0bb051a23020afc15f14b52ade2ba8a8391f2140c5a5498f8a06263a1b7c81310460dba10fc281043e2a0a4fcc4870d5121fe43f865893e3113457a416582ca27720fcc2c303f1006e00d8b3c82cb0a1c0b282a493bb0a1c152821f0369276e05089dc939b02444ed478f844e1e3a4ddc9bb0f5616243d149bb8b26) (ReplayFast.packedGroup 6 0x5a2045c4bb097a288c40c40778052163c391877f05b20b8c20385530f261d44125863b00ee1ce408a87ed076602b44b88613107618c434d83db0abe0cf425d84c503661ffa03bc7d30dc21dfc3da87930b2618ec1258553080e1c8c014858b022a1fb41d989711496183c30c88230b8a15a44be807d00ee04ec0a383a1011619740ef85d901f60a7203bc0290e46101c3e986e10efe1ed43c9863b022a1fb41258a4b08ae25c43098631015a0ecc2a983db10761a6c2af84bb0426175430785930b1620f406a8233045a0d3c04587c502260ea44868310808701dc2c787230c7609ac08686e31392271c2228279001f08843f68551080e00a414a855f0d4e010c31183210aa2101c2af869d10461a9c2fa86e3138e017c1d987b50fa611940b087d5019a031c0e08a1d038622ac007848b0b3606743ff4295899a131426487c50ffe1fec3578523123e2c1a13cc3af045208bc3a880a39216028a110c0750c7504362df8ae10e7101de014807707e6163c391877f015a18ec08687930496292c22b8042842711142c18521014504361e68b370e461b8c1d9810d11fa010c0b0c3af08ae11942bd83d90c361a6c2af84bb1032088429a410d8e460a9c1528161021a09a2021c437008505a63f6863b022b119c2be8521088a028e21b87d480ef163c31d872300ea1fb2021c0430af901d644084370087111405140298632010c1f9858b0b1e05a440182f300ee1dac08a813f17c20c6c3c0821309e6144428485030a1e1d4c3fe8af502fa10a449580290c12181c39d85d51056265428e8074842705a42c5804300ee1dac08a813f17c21e042c987f7011a0fcc2c7880305e6031454f836f052907e62c788030b262d3203bc1690b16163c401811503f20b6c3ca8043076615440448a490c8619342f0807705360a6432741f98b16163c0b488030aea23e42c980470fed04560b4858b0e4a162c2c781691006111c5a94077827e022408340759002028403a404382d2162c2c7880305e6010c3b582ed04f100a6046858b02d21edc3eb86e502ea01dc0fc892b12d2084c30480290baa0452176c2ad05860abc47c85750ea61e544828507073909e62c981690b16163c40187f700c2162c0b487f7080e010c3b5808d009609e42c7880305e603145a6845106de157c14ac5d1132a028417882870752118446c87fc83270ab415882b30325010e2c5816900862d4a00ac0890b62005406b404382d2162c2c78803008601862b9806084df131c2af881712e9018647c8047886a2e62021c40702d2162c2c78803088e1c9404482f304de1e54159813f05f20bdc13c826b0fae15d41728443086a1d4c57a84df0086035c00a80610c9a26e2021c5d10bba208c08588e9008e010c5154061880e022413581690b161fbc3eb8023002a193435383c90abe0ca41a984bb0f8e105452f4015811204fc2d885e1132a041c0858061002909e62c581690fde2d4c0b4858b0f020bd43ca858f1006111c39282f304de1dac162824313aa204c34e86090b5a022409f82fd05f6257c20388f5131602842af82790a06143c2848af50ffa118c26384bd0f8e24044004279888e1c945b38443086a1d4c4c9810b15ea0ed4023806109be28aa137c2db11f215d421a849515e9072e290844d06f107162ba844705d505a618e831904de09e40b482f317c2164c1d38581085a0314129808d0766012c1f9858108ae2804050859111ae15fc29081c50f1a1fcc1bc8a110a1e1804178861b07462dc43df41c591ae094c1768283050e072c55a829503520714403850f0f0e1f441a4817d10b6091425e892c8b2315fc2c08a130b2210c431682a68b2315fc290859105e20e041bc462d8d560b7c0f545918a42143c1bc43a7874e1de2285ca9d12590e9e13c82f30afe22d42c841cb85060a1c0e5829484df101c18e826f04f20bcc4a1426f8b260bcc47d816904de256c179827911f61b740b4808d04a603142c0857f16a211b429083790a1e0e9c28580d101420bc2285c36f0ba10bc61418287052a072c0e2853c84df0bcc47d81690ef2218c13782ad05862c62137c16905fa0bec17988fb0dba16042bf88d708de146c29387f300ba017c13742798b1e101c3718169011a012c12982f3018a23dc5d087230c5a04fc2c983cd07661fd42c0857f116a2ad41d784570a46148450080210faa02841418287052a26040e581c504f214f417881eb0a160e1c15287fb06ca1e4c43087c491ef163c3bf816911ea02b431648f58632101c04689a1063a03fa443c08912c5218e3c682f50ef109961348bd104c912d626488870ff506d617a877e82d30c6425a8169036a232c25a8169036a0bcc45a857f0a42110c3ae44ef87e6111c3868089076326542e8882316dd06d627783b1036916962bf86030b4906d6179855107e60ecc2c08457036a245418e861b14021a6c0448820836b0bcc2bf80a105060a1c144822502ce235c0da45a591f215d4273837889df169417985810afe13bc47b82f511e91a4e16d8b110112218c4ca46638b22160c3b9847b0caf258c25d89288b4b111c17985810afe22d422b84ef0b220fcc17a80ad0d261c4432b85b113291646290859089df2b3416d82a5086223e427743b185e62ec20b4c4b50b1e05a43b4408b904616ec2d283b10116198c12883a10ad21702587c51b0a46)) (q (ReplayFast.packedGroup 6 0x1062a786dd0f9e08a4135800f020603140aa8089027e010418389c70f1a033434e882316de0322066c54f127e157c3df84bb1585010636e83bd0082180c3f3844f12c60e044f540b5801e005431d84070112009c30f86211026208c34f859316921fcc3bc855f134212ec26284bd0ec61ccc3f8818f00df14244a684a6804f003c00a863b080e022409f8029064208a42c98b490fe61de40668575016a01bc1de810301e21de42038029018a15f42938027014204ac5e7831105b61d8a078c57b085a27cc22740cd8f9e022409f84f30a2214243a587f114f608b425e855f0d4e1a742d888b3132a035c24c80a9158902d636e8103018a0554044813f077a0104037c7e7015a0ec2020c57f0b02180c293846f089e01741c0838d0a7a01c425d80230bae157a013c3e307d202d4213835d0a79005600a84430442003c013801503be110c203813f0052104402083af0531010622180c7008228ec21a86348083110c232863508f609e200ac00f0b1e1b8c2038027011204fc01480150fda15440638053075e01bc0208b6d13c21f143fd84c711462a9a020c029001e04fc01384070b1e00543f685510dc6031c029806f075e02243ff802116de258c32684c50986178439c87c5021600e458f8041090201c2037c6e30452233419087390c420a545864015801e163c3da87d30dc61b84203826b011204fc01483cd11f622044928b51060e1ffc3c980150a5a01bc353869d0c46208c19080c9878a15244be80cc80df1ffc1de80c900dd033609f8029019901be2a7855f127e13143e28739082a00e452f40158a9e101c044813f005203c4037801512f903c62a78407011204fc0148549078a0056321864d1082188c00a8321155a08a425d880680df101c044813f005201bc07883210c3e17744118ba880df017c2038089027e00a4078806f064103c6203813f005208a440384bb0abe033634d86a70c2e0054105829e816b0fa41af834680df187430f86210c2e17742e9829f01e2265441183c513b20ed405a81e4804f033400789e70436110c03780270eee0a6c3be85230afa119433c429b8886101c0078089027e00a414d84350ee50a6e13c83a90ee2130c4b14027801e279c10d84430442101c0078029004e092c3c8878b015a26542e785d51076044c35282010956157a013c443080e003c044813f0052183405687cd0f621fac01387bd07520a665d782798a42140c4948539097608a42af8831064101be00789e7043602240378777086a1b1422187730cc623f41d7865680df110c03782218a4615f4245822080df110c037824304f20b6c1e342798ec202b4277422188ca0de2037c443080e003c044813f0052183405687cd0f621fac01387bd07522ebc28189290aea2d9c26d82db00de1d8210dc58f13ce101c01487ed0efe02b44ca85cf0baa20ec08986a504020cf42af8195097612ac4fa87fe819b03340efc44308ce28ec5d740cd801e077c4878089027e00a42c7879304961ed43e988fb1102249429387ff019a009c08687c483bf243c440851b124a101c00785530b1e1ffc03b8739052a07362af869b1082202203bc8fb0dc623f41d789250ffe220428d830b077a233403b81df0f8a105426d80390399077e2a98407127e130c34d86a7108216c4257826d132901de3da87d30aa6119c2038089027e00a430680a1004e01dc3e240278aa6101c49f869b0d4e20ec2d8802701ad073629e836b01931294563400f83be003c473406f8e922264398400f83be0734064808d0096003c203844d087611440378379039628ec2bf830f08e101be21d844d0b26157c36e8379171a12ec5a881cb00de24a20efc1df0192023420384511041077e223800e839b0324046800f0436111c203844d087611440e682e10ae6077c4c9822107661aea110c04b06f2148451d857f08de0c4410e85370976157a10dc70f1342205441041df848609143b6414b83be086a064c0c91196032400784470e190326064814b11cd073647c8bbe82d3140c3e8414b9746003a0a3c4e906f1044e2ac8a88819b048c18840c98226003c22388210d3a22cc41186a70bea1a6c30d8407077a088403c80cd0e2a0ea40a5871b0aa205a438481cd0e3e051c2908503147614e42ba86af08ae08a432f8721019229ea0e6c3a9028e135c494416982960ea414488d909b6099c38f892902d623740b486af0a7a00840e6836482d313cc287851d0e2e1c842328922819b111c410869d10461a6c30d840702d20ecc13c871f090a051c39080cd147509e619683c28443208c223814b16de1c6a089c00f088e1c3c08981698e36052e2338a3b028f110c5d64113888e208434d883b080e00a41d980ad12e21a4c1258710801f003c2c78723022618ea09dc4af09ca16e2089c7690226101c046804b028e27543048813109a1a742af813b080e157c25d86e302d21f141d4890d029604345b787ec842700e41b24169927e05862638a1e828f09143c983071391044e3b4804b00521dfc4d086d110261fb434e84070abe12ec089813b852a1ce2089c6e3124a1ffc49f87c507520434486814a821b0ea4233855a819b115c5b840c7938e2ad203bc41507c5009e015802712f5010e1838280801f010c03b858f0e460b8c3a880c70c7608bc4e48445001d031e02180770b1e1ce406287231596) (q (ReplayFast.packedGroup 6 0x162c3f587c3021a2002129c54f09860cfc12942cd87120cea165c3e707fe26b215bc3bb077229645108bba816709dc139811b016502fe06c80be856b012c2a8876085670b0c537429b85361d020fdc4fd03f60dfc24e429d88ae2a3a14dc507173d0a662338a3a852b13242af4279970e1c4a129c0ad0c36044c33a8b5b07b9093e0b5898d032109362168378847f0eb429d4235848a05f415b825484430234043821b8f3e112c389420d8816157a105c40d133d07be2c287a883cb0dc41bb851883770fdc2af41a7898e1034496419b835208d20c9c9a30abd03ae02583fd098e157c48c869c8187030c07541918f4a1d040bb872882c30bd4518413d8dc6163c365412b8e82163c3a840ff8896110431d88d081ab0dac1b184d1004103260a989ba812b154457b408b82f2070a020c3f70a9e01044b7402b872a25cc22f40278c7603c42c787510efe03fc3f680ad07f6009c39e876900561104391402b827e021c06440278b1e03fc3f683fb0efe02b42a986e10f6a003c129808b0abe1a6c3538027107616c4164831f063203540688971000e093c1268094804f163c07f87ed0efe1a6c41d8027027e0c743918971049604aa013c6a70b62188c34d883b0fda0fec3bf80ad0aa61b843da80d501a2001c015802712e2080419089dd049a083411985b50bd2069c19f80328057001c2a986e30fa60bcc17d82fd027a1c8c03d802b06962f6c2d9402b8fda02b437087b50fa61f1401585a10b76166452a82770342235c3ff408b81fe1b8c25d8161075224340c887fb0116017421e843308d628ec3ea41618f8a130c0b0419188360ea40aac48500420cda09ec2f502571e4c5608858822b092c17a897081ff119c51d884881e3003c2c787e2819303fc41340a3835a27f203bc17d10c901d65ef882680530604555400f8052162c03a876b001e0b1439282c30ea60abc5bd40758052003c2c580750f2a0ad40c9880280eb00a42c580750e4a003c1648753059a29dc40140758b1600a400782ad00ea11344c7857480eb00a42c5800f10060b2c46f406185920b0c386402980ea00a4030800f055a22a400785930e3a0b243a540758052003c1568575086a0ab407882c9162101860648029801e018401480750f260acc3914075859a0ad43884029801e01844f482ad018a163c3b4872305921d44014807700ea18ea03bc1510ed100a6030800f13d2163c39182c90ea202243b487b50fa6101c01480c50efe154c03b82930e7206443fd84c90abe1a6c353869d107621042d88823146a04f44ca8327033602b42008b0f0fda22043fa40778c7601842c7877f0aa61c8c0448407005201dc4ca860d0ba2152441183c480ef01842c78723015a01dc3f64075860e241447d857f0a46177a030c00f00c223fc03a858f0dc618ec063823f075e111405140758c760184007858f0f261dfc1258553080e00a403a8739022a12d43f681058abe21144b8407580c2003c3ab88ff0b1e1e4c3bf824b080e0ab4014818d063e04543f680ad12e2184c2ea881d01a1018631d8105001e0b1c5578a63020a003c163808d080e00a4536831f00ea01843f64105820a2e0400741058c7604ac08281270b1e1a22082c00f020a0ab4062800516260c1c149887c8257003c222843706f228ec290846b08f613a429c88cd047a04160018b8f0dc503c628187868193003c1568ab680c302b443d404788da0f8a01ec38306f1003e203800f0052162c2c78803007a1dac025808d0b261fdc02380610e4a04fc064873b11321d4c16f8795142209142d4898b08a218842af81bb06410326007858b007a1dac02585930fee02342c78803080e1b9c46c87fd019a1f1c1d484db11b61d4c0be892b10261a742af84bd16710186007858b0b261fdc2c78447100500f62c5800f0b1e200c20386e7005200f439d85930fee111c023872505ca04fc3a9822f0642188434f88d90ffa1324064855e807b162c007858f1006101c01480c50b261fdc46c84470ffa1c9409f808900c200f41d484db008e03c411483210c42174c34f8995014226ac400894713bd03c62b9853c808f110c0238574807b0a243e384c7065a0334336894702d606b4269803c80c3003c2c5858f1006164c3fb84470e4a022409f88d90ffa110c203878112be03343e383a909b6018429a85750a7a0b6c21a82290f2a2bd4469851f0c42200434f89de80c3162c2c980610fed0336263855f0d3a208c4a940c9924e251a05ac05d11fa2042020c8710abd009e3bf81130fd900561d6893a801f003c00a863b080e009c30f86210b26204c45985d30dba265405080b50082235c2918aa1061a0c1c4e3878d14221d8c4d5873312961efc48e84d1075a1a4429a874b09e614243f8880f136102d600a8407001e009c31085d3132a164c36e869f0c7602d43bc85231542154c056855f0fce12ec2428b6b101e233429b83831719009e0078015080e04fc0818029077a0c84114802701920102013c029001e04fc1908229002a040c1de80270193235c29180f10af90106007863b0112010430f86210b26208c34f87f30a9e157c25d84c5097a1ccc3f8806f031e0dbc3b14041801e18ec044813f00520c842c987cf0fe6153c02084f30a2214243a587f114f608b425e855f0d4e1a742d885e11166265406b851d093207bc56281170209) (ReplayFast.packedGroup 6 0x264c326824310ce1de412e828d16c205ac41a41978fba1fd4048871d032e21d415742cb85b20bec26e42af8e961f74048871d055e2e543f842af8fba024438e857505c21e3402587a30b161fdc226843b06f205f411a8607102620ac34e81cb041e13442af420f897613720cbc7dd01221c7402387330f461fd428487f1032e1e341708a8280af015c3fa419780d2015c3a5406989e61f74025858b0fee05f411a88bb0c02181c3df861b1056147417c850f05b20d7c1ae857d0942115c1b7822305be140c1bc8b6b067a0d4c4028a7880af141c28b8b4a808f1fd43ee804701221c7402b878d165a140c2878b4a80af1f74048871d03721e8c2c587f7048a0abc5ca87f1101e05e40ac892d0c0e0f9c1e0882b0946223427982ed05b21372023c7dd0f46162c3fb800f0dfe1fd4034816b02f205d43f8874b164e14545a2878d15aa26243008609107621345b787e700ae129c5218329070a0f241bc83eb008e02ec10740579312204c34e805680d31f743d187f500d21a9c433898907ca09744ab878c80d31f7402587a30b161fdc00786ff09aa157c40282cb118626241f287790f1a1c740cb80688597012c3d1858b0fee13542af83e707e2100c1f5800f0db61f3c30086071076210418d87f1075a12943bc84d305960d7a1d6c82b0b561bfc025805f075a00dc22a82ed0a3a223451984f306520d8c19e84ad0a3628f4270853908be08a43438b29011511564ac835306d10c6e02587a30b161fdc26a855f07ce0fac00786ff00ae142422a84dd0a420c6c3bc80bb094a011c1d6803706f20e141b5431b848627b40cf831b0be513762bf857d0a6e2d7c0978491043a125418844d5837226ca269c607105616ac300883b111a0ccc031405780ae135c4d442cb87d60bcc2f380a1059513461e0888d0279133e05b805c841f1de443189ec82370cfc2aa89b715c62862031c19f0486012c13b89ed023624bc3ce820f00c62c7205ac9050009000e00180b4899b000c5e244b980061d1225bc003178504960018124896b000c59f44ab80062de21d8c003076112a60018b688713000c1c444a580062d421b7c00306dd128600188cc80db000c03644958006271a248c00311f9123600186908917000c41b405d80060172242c3f7127912060bb88ba88ff101c2af446f859e2c8a231c08714d5092626282488427136c1d6821288c3021c1698826800b000c002425b81220b4c200825b0c1216a442686b1082325f42b844018a8e152448441978952065a063c4a9018d0ff625484f080d32dcc03443c796ea01a2051c0a300d10ec6493806882cb12a40b243a7957601a21d0c4a916b10e765b68068871b2a4c0344389901601a21bfc4a9128d096612c806886e32aa4034436f923a01a20d9c1b300d10d7e46b806886bb2a840344353948a01a21a7c4a909410d264f18068868f12dc03441b1836201a21a1c34300d10c9e2928068863f14a4034431d891a01a20d6c1ad00d10bee269806885f3135403442f189521372176c4d100d106de25481b685bf12e403442d98a4601a211bc4a91065087e2548490827b122c03440218952008202cc4a9068d015e26780688007000c09e40519082025200ec24310a605f45854003846e000c028865b003a09ac02c8057043e1b7421f86691116162c32c85210a06220436c83f107660a64360857505b60c442bf429984860b144cc4237800608dc21a84430c6901460018051046d077e046817d11850146223813c803f05d42628aa4803b000c00e868f0b26222a00ec00303be19a4362801f003a222c00786b914b61b0400181df0cd21b1409e82d91116003c35c865900a2110c5b086bd086a18d4245829900d21b642628447153e196a16cc58b0d95077e00181df046f1a3c10fc5930d95077e21f813c80d301a43d341c588061a82086c4fb105e1acc42b40699676071410f82df16661fcc034876705861f842c58801038a043411b872105da1df40ef82d885db2ccc3f98a53086a17e216cc0690ece090c3f583b3133108de59984470fe5071616c8791046e07b40348b33038a1fca16ccb330fe6140c2878bae846f162c4008b330fe61d3c0348767088e1c8421f87e101222624409869d00d22ccc3f98511087e1f8416c876700961b7c086855f097608dc42f82ed0a420bc429e83a5175d0bc616c8b330fe61b7c11e86910a661284235842109050bb625d85370a6a08f41d484a0846f08dc580410d85b22ccc3f986df021a0fc442f87eb0a4e220216cc7a716760b7c3f08703001e1e9a152c4191385087e4bb874e834f131c54e81a6832f0c1c17088e30b0213ac5eb819680d31e9c034877d0b1e1ffc2a98b330fe6087c3f0800f0e0629043fc858b1002077c22180210fd60fc41d98a770e9e2ecc21a857306f20a942af84bb098e24a41d487c2854b1484353869d0bea208c1e18329065a1f0c21083a9125214e41b184bb09b608a4011883f0e6d087e3d3858f087e1ffa0cbc12908e104d6264820c815302a409a80d082bb065c0ae40c7854a26d410f40698f4e0bb43f0800f0e060b6459987f30dbe0bc423f80210886031c1d78053086a0de42818521147624a429c8479119a01a424384dd05ef23741b142f196761e9a176c7a716760b7e599843f0fe50b66400858b0f4d074614681a903a22d82086c3f10806))))) (q (q (q (ReplayFast.packedGroup 6 0x15d447c850309dd155e1d483688a8f0ebc0234533970a1c62294ca3b0f9514961e0858088e3136c2384523874a16020eac03903a9147e250853a8913122433445158b161e7a278c38506f113be21987ca819b014c06644eb874e1962270c3cf04ed13762a887ef00961dac4af828b0d3113562c284d38b1e1eaa1bfc4c506fe157a268c593062111be25587e509a211bc225872489a3102c188446f809611bc409869d130a157a237c08708de260c3a6875316ce1e52255c00f0f55129e09e87ca82d30e144fc406382d2018a15bc169056d128e0b48a86891f05a440d448582d216ba227c169089d120e0b48a5885ff05a417f447d82d221e223dc1690b3d11e60b48632809f05a4027447582d216820c1c169030502be0b480ae88d70234462847e84db09b404a446987560d8a06fc8410d3611fa05fc0df017e099a16fc343082a0d820e3c53b038e0b7a0b4c1690fa6163c3cd43d7851e29f21c8c42106f1076e420846a82d31e6c0ed81690722162c3eb8393874a28ea1c8c1db04130e14232416982d2076e2c9879a82d31f34104879b076215541c9839106221f2400783b307e21be41eb86530bca11a43dc83a903b610740238433029a05a2104c2090fae162c3cd4209875a0f043e682090f7205a423c83f108e911e61d8855507260e440ed867b0c6229e423ac3110f9105a61d884bb098a12f43968169094211c61d4853c83b7076c1d842098762130c3e6820908d71a6c22044698762130c2aa81da841315541044467874a21aa232c43306f111561d2857c889f155c4bd44478aaa2552086c1750219094e1fc8252804f06e401342af8aaa0aba0aec17102b9111600b8b2e888715542e344418aaa1212020c4bf008101de1618076887f0c445a7442388ea108a213c475084d109623a842482af11d40ab443d88ea113a1cbc475072d10de23a8470808f120c023415382a6011a0a6c14d008d10d621b8046886710d402344218866011a207c40f008d105e20b8046882b1054023441d8842011a1d7c3af008d0eae1d5804687530ea4023441b88fa011a209c47b008d0f9e2348046878311ac02343ad88ca011a1d2c467008d0e761d28046872b10f40234389888a011a1c2c443008d0dbe2208046829f053c023435d888e011a1a9c479008d0c6e20e8046862310fc02342f98836011a15cc84f14162732157c1fb1346121212fc2cf10a50956206893c841321040ed41fb87ee171a0edc391072a12b20acc7fb0f26056439c41cb891e00120d9c245125906262428af10d35058e26d81da81cf1ab441182d50821011e073804681470a34051838900760d1200ec2d109f60072073c7a30ad618ea066c0b71571015e06e8a5a808f1e8c02387630fea2f3402b8a2680df22542af4057819a1ccc023876300de1de44d380e70e3a015c37f828b02c61a3c0c4854f0aa20e9c05d87e683131f7437f828b059205dc264822f031206f42ca85f1100a0f9c310895105e60c341878321003604cc15241898fba1bfc1648177099208bc36d87cf032a296c05d87e7100a06242af84570d4e1a7431185f51166070c26485810afa0b641798495119e0674190805f0e8506262a883f10abe165434d81950c36276c52d416380de1de4023876300ae1bfc07fc28b013603fc133413788262d8a07fc1630009015e00780570fb9039e02387630fea2cac07f86ff001e1f72037c9a701ce011c3b187f500de1e3416d80cd0e6605dc117886d12ba011c3b187f505b623e40c4844f085a045616c857c81cf011c3b187f500de1e3416d80cd0e6605dc117886d12ba1fd4023876300de1e3416d813d16c901be3fa80e70dfe003c3ee806f0896280a037c0e70dfe033439984c900de0f34117824b02ee0bd4138826b14d2162c3df83530fee0bb40d940e7819a1ccc117824b02ee0bd413882b1052e154c13584c9008e1d8c3fa86db0f661f3c4dd835f05b20d7440f83110afa082409e811505ce1c740e58275014207ec2af83eb01ce008c0e185ed0bde17c430b85f71166188409b41fb856205dc117869b0d4e1a7430b86230bfa22cc09b41cb856205dc117860f107617dc30c88b30c3a04de0fd8a5d064204dc0a188790ad203dc15041158fea06245b288f9085a113a073c2e702ae039c12f80ec819b011c3b18ac9008e1d8c08a828f0f46099c347858b0fee03345b088b703a200d406e84aa819b04540238763051e099c04d87dd0d1e01e43bc855309121fc406684db00762e42066c7bf07ce03320cbc2fb05bd06265e087f4822b1a3c3d186ff001e1f743fa848f14fd01be2a986ff0fce1b54498811480d3091415c8254808f011c02bc7f514fe123c34740478fea1e8c0238733032e01bc02b8189100a13cc3ee804b0b161fdc28885090e961fc4034817d0f1a142c45d84bd0f7e0d7c1ae849109420e720c4c4f30fba162c3fb800f0dfe0be412b8607105614443a585090a1e2e343f88b6b02fa147416c40578fea011c399819700de1e8c16282c30e3a015c3a5406f8aea1f7402587a30b161fdc15682cb001e1bfc03783eb100a0f9c17c84db04ae1374300851b1082122c3f884bd095a0cf44eb89d10396113a037c04b0f46162c3fb82cb001e1bfc228855f097612f43f882af0fce0be412b8609109a062403742f9848609143bc878d060e2512157c3b316de) (ReplayFast.packedGroup 6 0xbec25d859f0f420a342c9858f0fda19840d481cf008605ac569878b0ec225040c2832d087d16b6330859f16c200d4146824111c9167e3d0858b0fdd061602c81850b26119e20b8466830b16bc16281850b3e02442d687da8b5f0a34122878b060e2afa2d6c5930b1e168618887ec8b3f095c40985930b1e1a743f6893f06221f6a0e8c217088906163cc81850caa167c0e7c1d104822d820c2c5a10eb616b40e78655030a1e642c585930b1e00c43e28b6102a60ebc1ae88548b4322242d0828d0caa06a456f45a18f3200d42d045ad851a16b401a824111ca19522d6c7990b432d842cfc58b0f8d166e26188388b2310b421b455d82a6053402e42eb83da0baa1d5c3ab00b915661d28533092a148a299c1530756011a294c41d13f5145634d84ff90822dfa277c3a90a69134e16d878289a323c437486830de1129e01d841f01dd12264578004834f05f427d81a688df0cc4247402582f60092227c04b130d109e213850307fa29c43b54427887627c21fec0310f550fa604382d30096101c228847e87c30d0c3f743d789a60c4440143818752266a1b6c4d3100503d63d580f5069b1f9419dc58f09a2200a07ac0f509561c1a158c33f065a1a6c34e86a50c36210445985ff16e226dc4b784ad1226047410b8917005503d615887c706760bdc01d8a2901ea2374152c4db07520daa064c2a50176032445c433b883a0bde2c987aa837b13f427b81bc856303d43f28a290ffa1edc372832d098e100c158869d1166134c4018af305ca0b9c3a98725161213f427b81f885630ac451487fd098e03d43f284030abd0ac6147854f0aa2257c0d689370fdd07e641188b307860f241da83b7011e0efc0dec171091d050e2638a0681eb2b3c1eb40318b26163c401834d00621cec2c788030b260c443f2800f0e0e03d43e3841d028503d62c9858f100603d418887e50096131c196855f0d3a208c5a680910791050e24983a909b600ec1b58385067503d6018873b0b1e200c2c982f70ffa03d40be8753047a144423887c708060ac207ac55d07d600c439d858f1006164c02583110fca003c20183f10e0e1f1c3f783a909b600ec46d836b06d21d4c194833d06860b0c446866b117e21043c084b1051a0fa2018c58f1006164c15883b105ee1ff42c9858f100607e41b683eb130a233c1f887c70752233c3e3858f100611bc2c9804b0f6e1b941c28b4d08660b1404883e515ea1804304860709be21042d685ab105614744468a3306520df41c084ff045e06f40e1819d0332008c1b1833d095a117c34386850b6e166423c803101ea050c08343818f6e1b94340867f0c56189454042f78b26163c17b880286db05e41a6c7fd05ef0e142198b4083f3164c2c78803130a012c2af81f902f205d43fe875311360c445a682ad0fca024422841f98b26163c40189850096157c353886703f20f94158c3110fc9094e27982b10fc620a412942b180da1d7c2b589cb04a701b43af87750fca0ae41b686ce831305f455241878afe0ebc24a41498986062208cc52114760f042ad40f187520d8a05fc2db0ae901b6244806c815f0eb408a406d8b222cc43f180110f3e162c3f28115075a0e1425340118f3e164c1fe874700da1e7c11780af0df61f7c0bb80110f7612f42a783a90b161f9405f87db00420fec53d855f09f6009c3f1835308660e1429440bf874a28ec2c787e308660e143e5406d8f3e164c05786fb0e5e03c403680110f7611c42b984ee80db094c39780af0df600443dd87df097a153c1fe8747045212843cf80f1017e04642c983a9078201b42af86a70c462714190406d87d60fec02387db00da148a08cc149027e10fa05fc2b1059214cc3c440af966200443dd83fd0e8e0ea43cf858b0fca02bc099814d02a6017429380bf0e5e163c3f184ef05b61e2434a8775092a15fa05fc4db121902be3cf858f0f3e162c3f280110f760ea420e8047074a00841e0842d0fc60e142ac87cb0a4214e4057801b05ed02be10e8a50804f1a9c34e85f5116629840e140118f3e04643ba87df07fa1d1c1a6872f015e1bec01387e30022164c27740af815e1f6c3ef81190eea0d2c02c83fd0e8e0d34397858b0fca164c20b83a513ae28ec1f081870f9602fc1c08046869b12f42a78177033e28141178249037a0d3457c85ec8023153c10586a70c461a6c41d84bd0f5e0ab417382db0e321e2409f801104960bd44698233089d009e2b58587004e1f9208cc79f0b1e04621f4c195126d04663cf80af0fb60d2c02c87e30a2a1f9408c83e914761f2c2c9838487d3164c1d24119886610b44eb83e90176109a057c79f015e14543ef83fd0e8e166c3f2833f07ee0d2c25e854f0da6010422081950d36010c14282810c2e186c420878901420bcc24a84ad05622ddc1ed805f042e15242a282a1053e04640f1802a8b370a2414584410e5e1bec353802d0bea2e92057c0af04a714543f240af8fbe1dd407b872f097a0ff43a384410d361a9c34e883b04a6188c45986fb0f3e163c3f18a3f05b61e24057817f065e127a057c54f0f5e0ac412582f50b1e09d43f180b117b202bc38c81430466234a07bc19f008103ce07980f7091d06360c68289035a0bec11e81d28a4b0c3c29243fd87fa16443f143fd94ea164428887e285530ff415445918b1e1e7a2adc48d0a7115662878b8289df)) (q (ReplayFast.packedGroup 6 0xd4c0bb8026822b0c441d482cb04b2153c2bb812b0d3620ec08a8575055a135c26d87010dd620940b086ed05b61bc2165c3550df504ae37d870705961bdc09584bb0abe0d56322839304110b2e49f840305961a84375412b8e0e04561d48929041102d616b80b480cf0dac20a8020805f019c023402991d61c14379859301061c0401788eb0e0a1bcc2c980290dda020c38081150256140c2878464825729d40768433070a005c1bc83930df9020e2198385167900a647587050de6164c08a80290e0214241ae83110aea1ba437d82ad1562017e2018451127d00a647587050de6164c014802f865a0c4437d402991d61c143798593022a130c2bb83550d6e1bd418886fb0806233c49f818102e605e434e86a50562208c45985ff0dfa020c24c84a50052165c02f86410b6a00bc1ad812b071d045647681150de6164c1d6813d09e10d9e4f280ec86b30e942c143558a9e273a132c26501d90cbe114822f064714f418bc50d01d9098e325826283ab06540ea42fd8a9e29920f8c3a903e1014e029875485bf10d410b4275885a011a136c4b501d908b654580468433003c3804217842e0e145a342178faa0d7438b41fb8b1e1d620f8c55d008d076e203875f0326072c53f41938eb2163c3b44187899610141968185904622cc51a8184801700b42658405065a178c1ad862f104622cc51a800a830b002c1e1411f8aaa0cfc30d8841149e2dc2088c521030e044208cc4330eb904462828118816306142c040ab908603b2053c3a9093a147419482ed05bd013e4c1878e802f0fdc2a7801702fe055200bc3f70a9e05540ed833f07ee131c00b89130bfe1a94220401792de0cfc263854f095a085c0b883f70b26157c19f83f70a9e131c34d869d0d4a186c42088b30bfe2ef4256849906aa2e4c27e848304321212009c593098e08bc116801702fe05c40f884410d3a22cc24c84c70a9e110434d8841177a25bc35285ff0c3620ec19f83f706460cac027801306b21214055838f023e04744ee863e8027131c1fb84410d36186c420832312de013c19f854f095a20ec00980a7015602c4271826d07b502c62a483bb07a6166413a82fd08e902ae19f83f70a9e07ec1ee83bb0b3202c423a40a780260cac191833f07ee153c2638483014e295c15740a7802616dc2cc802f014e064c1ed4017845a08bc19f83f70a9e131c1b3832306560cbc18b858b0abe01040a4869b0d3a1a9400b861b116617fc28e835909ee0dec22f802b005e1a14055845b022102ae19f844307ba0ee4055847c86f713dc19583230b6a16dc0888a570772110a1b3c3f70a9e055218bc22d07ee164c2a784c706560e3c31e86250b16157c0a4869d08be22cc27b851c860b1a6c4208bbd0b160ac2063c2db018d044627b84fd08f1013e2a7833f095a085c5de8111088a17ac1dd804f04330f6c08e81fa842b086410a42cd89fa13dc41184c7065a24cc0fc4169886605a20e2c04b03890a162e480b284fb10e448d41cf82fa1272066c173019904a62188129086d06be44b84db0a6d06961f583ca830b14cc248415f81360a3c2534155897a2a54446400b876e2eec2514007800e002c0df414d8aa613140e640e58766107402a803701ca2144077412b86fa0dec1ad411b832a12bc0d64111895a12c410b81a481ff22cc36340f187520be40aa40ed82561d042c98433070a1afa06ac40f07bd033626f848e81930fcc27d8ae48147136c2ab407180e203fc3f2407180e221fa04fc28b082e2d8a038c593007e1cec04f807109920a2c26e80cd0f8e03243f783f10abe1a6c34e861b01460ca407280d505160a040d7865881ab032414580d901aa0a1406d826681ab0ea406a40e580ba006c0a9846901da0cf418b40d984fa088c02e801b030903261458bd5126e0324111801a819b0a2c201832d0d421a7441180a30fde2d8c03c83c88147208c1458ad9115901c60388593082e028c3f7407180e21f1a04fc73b019a1f1c038873b019a1f1c0b584c909260ef42c984dd01b2028405d87ef07e2157c34d86a70d3a186c2fa88b3136e027c19e802306ce0bb406ec88d065203c206cc15f0cb10336196816b0992100c26e89ff0d41028e14582670cb201e406e8285060a0e9a028c28b16b900fe2c5828b135e02dc02887e501360a0c091803f00e203a2028c28b016e0a0c2c980b714b60a2c4d780b709d6065409781230e7602dc05187c7019a24fc20b869b00a21fba051c41d07c603a43f7807907e20ecc4b0837e80e3164c20e4053851a164c24a805300e2167c0e74071892a014c2c98153006a0a342cf814d01c9014e2c9849502a600d402988b101b2162c3b580430ebe0ecc3b283cd051a028c25083af0042155403882cd04261d6c1f784bf067e04440a680e501420f6c08d865309e617944b5414d851a037455e411182a600d403880ef0222215206cc593051a053404c889f0b0e16bc05b80d9033612541d7824110a916be2c3859306360a340e788b901d9161e01a8494829b164c18d828d0b0e00d42d7805d016e053407445af8b5e1dac2c983110b0a1da22d7c28d15b9161e2c9831b051a03bc0a98b610ed6161c18887688b5b11e45464557807610742ab459f816e0a3401a819b113d12562c5876b051a125431c40439182010a0e7c035030b054c07640438b5a136c3de8b550fd2) (q (ReplayFast.packedGroup 6 0x1c5402c8467023e1c6a00dc7131242162c3928525001e1ba420e85590e3600841f883b305ca017400d831508d10b961868a510b020eb410b40e58d3a208c34d861b01c90a4e389858b0e1e003c3748043079a0084051829281cb039402e42938e26003c374870f00861c94410869b0e2a166c08f411d823a16b2115c29304550b8e17b83d709561f92123c8671166091a16ec0ab08e10b5e16a896c81930b54064425b89f6096a0fec2ad058607f2163c705001e1f8a15cc0290e0904162a9810481030edc04083c48533032c3c142538ede1dd400786ee81db03b43ef424f837e2d0a115c22b000908661ca837881db08643d240bf817e001205ac0b501d908f65dc80ec8463156c076418d831a03b2115c9d301d907b61c680ec83cb07b40f2419b833603b20c8c1ed032105460a880ec842b25dc07641eb83da07aa103ca6701d9080e59380ec83ff07b439e41fd915203b2093c12701d907ee57580ec83cf241407641db83da21a20e6c48d01d9070646480ec8093012407641bf8a0e03b20c5c1ed0a3105ee17480ec82df145c0764169840603b20a6c20701d9052e0f682ee8233141407641158a2603b2078c51101d9033e0ff80ec81970b5c07640bf831603b2058c1fd01d902ae11e80ec81070b74076404185c603b201bc841147a08ac0ce8215029500c61d985c48057205423f402583ce03b200cc34108be0bf2004c76f00861ca2003c2310055000e0048003000e0e9401284170a460bcc0bd8b1a800f001c00480190062162c2c287a909a62a8c10440318032001c3d587950b1e200c05580be8033092c00c817b1269006617a8302800f001c3ac80070012000c2c5858f0ed61da41c983850231001e01280090006105c0cf84c50aa6090c00380370b1600c41d28019126a0bcc291400784860094062819f098a154c13589cd02f2053433e86770c2a17d445986c30f3a22341a88006806f002400187a502d21ea42c287ab019e07a200cc6110bca2242001c0210006006401b80410aa613140cf82b9001200940dc858f0b0a1e943ac87990f5604544e6841d0136053433e86770c2a17d44598a4d01da02c43c1824f0106231c0df84910652008c23440b18496159427085c081070b5c5c44041806e000c0208553098a067c15c88468083010401b800901e2076c0364041803207ec0014037806e000a00cc0030042006401bc58f0f41006600c8553098a067c15c88470012009420e83a9066e0b1a00cc553098a067c15c8025018a05341f886d3000e00642f6883b1082113c1e884b2803305bc2a984c5033e0ae4004814d07d60fc43dd83a909ae0da401181bf038205d41148322800700840048025018a067c262855300321b843f680030ed20ae43e2841d0752001c3fd833709ae1f8c1b483f10046032c3d4832f0381001e0cf89cd02f219f443386150bea001c4bc40038f521fb400181db0fc5000e3f680210012067c26285530b16200c00187fb01e20ae43e24003804a026c004831b033e2734020867d0cee1f1430a88b3075205843c9808306520d8c05880370782000a041c4c5140a22345cb80ec803300640e6858b0f420024121819f098a154c04186110d46113c4f6855f079e15e42a540838bca020c14c41cd803205342c58009062200441f887a0815713cc284851101561ff200cc01900120c4408a825303990ae619f8a990881094e004808283b70fc40a641cd80120c440b7c4c50aa61f7c1f881cc822b09ac4e6814d0cee0fc4459801104a6282200cc0190aea002408a80830fd1045615689cd057219f43b0861505b61e840b0878a803313cc284851101561fa2004c14d07ea164c00487a0802301b43af4009891616240a683ff04d600243ef80110ebe27341298b170ced00262c4814d0b1a164c1fa8409098a154c08a80a102de006419283410c5200240bdc6110bca2dfa004c593033e13142a982770b86295433e86770f4a17d4459817b037e0024446416f833e12cc33e861504ee080422787ab04960bcc3ac87a909a6169208ac14d0b1a164c20483eb004a067c262855313de12cc33e86770c2a17d445987a5018a13140b786c9022a1d620b7c4c501360f2c194888d093205dc27980ed14ea1ea208ac19f15fe05e4003c00700c500962458024819713142a98452804b04540cf84c50aa605bc0ed84ff0bda1a6c23f82e5081a0fec1aa89cd0cfa18541bd806d0f5e1d7c012844f01962bfa1bdc4ff0d3605bc08a81db05ca0fec2d0831108420e543ea839310060d6e2c587a886ab1fec18887de85cb13142a9855e83b713142a98515041905be08a82c70b1e16340a683fb080e076c03684d50f42033e1c980a5872a10843544025804a029400c83410c5229542cb827702de033c0df42c7858e0ae4165c58f0f490b1e163856f059619ac50487a48597210414cc9cd0f49045637988eb022a1c12063c307018d096617280ec825729dc07641158b2600a601487070223162c3794029805208244948413147500a608886f7022a00a4377411589760d7437483110df6082428183930dfa044437b86f30aa20fbc1d985770d6e0a6409586ed0d3620ec2ba813d05b60ac4378870102c21364375411184120e4c25d82ed09ae136c1d080210e021bcc18882090a42140c1d4853904521bac2bb81150dde04ac0888a3b01da) (ReplayFast.packedGroup 6 0x1ea206dc88b03520a3432588b701b62b7a1c7c7a107f602b42a98799068a082c016869b0e5220ec0898201067e06541c6c2b1032d0e26207834d07c50d0e20c802080cf15443d084150686019a1c2c58505620dfe17684ee848f1a9c123869c826b012c0bc81350d4e219c12e81fd10b90df613d830a86f70fe44cb412982520c3218fc16f049f093c2ba42e182f60b8411a878284270c7c109436f8a36024e179830a80c71d64364876f0486024c031436d82f615d21b1c4570619084e19d86a882470d0c31b833d06862c543d04067869a0f7a018c2f3058a0b64091876f0f06011c1258565082a00c43d0403989b60ea402e84a1042600e41af80668427128426d835f04250d862508bdc86bb0464118435585760c2a175c51b02920ac2081c10305d5052e081814a82af040c0ab4041820610f200dc041003505ee0bd801a86a30d7400d43478712006a1a0c43500350126024801a864b112c00d42e185c2006a173c2e70035025e04b801a863f113400d410f821e006a07ec0fd00350a462bb8290861f15dc23940718afa01c2186c58100e10c2e2bf80708613160c0384307878201c2182c31f00e10bde295807085b70c2403842d9861601c2168c30d00e10b161878070858711b403842bb8a4e01c2159c52100e10ac616c8070852715ec038427b860e01c2072c55d01c9018e0bc806284df012c17b42558aaa0c12119c55505610846201826e820b0fec08242038aa6080a003c211000d004e119801281b309ec06c41498aaa05220e3c2fb038d0436168810c84a31304502424184960d52074c28d01d107c620e81f0844310344a442058a9e09520aec25102b9031e12080c683fb01d41104015848200520dfc40d05b505be1a8879e823b0ca41524075891601d2068c3ad00e101d62c980750036003c1b78350817b02f41f383e280eb0d1c1a0813f010e003c1a881070096163c2c9858b00e2072c06882b310261a740b783fb00ea07f42af82050efe1ce408e8325094103462c981cb0b1601c42c7813f010e003c1a88107009606fc0fe87390156081434d86a71082219c2d88827009e03443bf80a115ce284c28d811d02350816105855f0f8a12f414941fd820e05e4102826c837f0fec0b7c58f0fda0e4c093c39508421f52085c01b0aea06fc0b78b4a820f07f4162801b05860aec0938902808b041c085804501e50d7e1ce88a486b302240a0810a86ab0bd41394025804a01c2041c0830035009601288ee86a3164c2c781cb0fc50d361d2807086931e941a083478b26072a1a0c58f0ff50cee21d801a85bf0b7c00d42db8f320b6c51280c50d6a102c4de80d485b7102c06286b5074a0b6a19bc42104310cbe16387a8864b0f041878582862b01c44fb82f3062900ae015892a8377131c0dd429b875214ea051c2fb0752028c01d853b068e0762104c40311660a6a0e5c1cb041106f60bf81bc813f027c3d043238aba105c254431d82ee233a18cc08914910c56367813c860713dc24d42f7880e11fc04685cc85df1ca4007872e85d312f42a78a9a82eb10cc1c286a8829f0ea420e82c30b1601c40258739045e05d40a7801b07ca16a440986210d3a157c1f887ed074a07c40238527026629cc1ac414f875210740a7804705be0e9429087ed07e22a94496877f048a2b9c3c941598b1601c443283e500360d7416f815914a61dfa0f4c75903d21ea216fc10305bd0b960258a16813b027400d42e385e60a5200bc005002e0c7216dc58b00e10b3646e836085370b34584429787e2111a14ac35f00e10a4e1d48348815f02bc038425b82fa096a136c04b052908fe2c581ee843710cc14d8574842f053c00d40998132006a0b0c2c302c1076e263818882c30b3c10d40f586de006a074c55d01de03a401a84ce80e301c41fe876a80e328a43d581db0ffa03d439d81610f8e01c44af834d08061a8434e88b306da1b94213801b16120b34095420389f612020b0c7ab02c2080a107c26d0035080e2c7812b1005058607a87fd06761f94007870700e2257c3c0873b099205dc1178593083a0ea40b08673116617d434e892f0386157c176802307e20f841b441618ffa0cec3f2858f1006003c3838593083a03d439d822f02ee01c44af87810992080c2f685ab10761a8c2af83f10fde029c279857505b60e14219879515ea058409e4203875224bc0e182ed004623741b541db85c61c1a08fc7050fda2f2c3c9411d897a0b62034c22702f201a2063c4db047d006e38985930e26006c2c7843f0e45018608e83da803f15a4237849e80370ec4389800f0dd2006c15680c716fa031c00d871312421c8c00786e9052e007c0308214818f006c38989210e46003c374811f0e1e076c374821500c20a2c06388f283b71c4c0ed89bf05161c2a08fc7130e12208434d883b12420584388820313da1c342c9811e84071c4c18c801b8e26164c00d401f851e0b6c268401b8036248439185030a1e10cc38b401b92421c8c00d87130b161c94410800f0dd2153c21983850e2e121c1c985210e3e1c6c010820f07e20c1405187148037248439187130b161c9400d88210d3620ec38484c502c2000c388851b08aa1c6c1f8811f0e1a2a9400f82030d2d047e39182db0aea10cc281821680371c4c2c9871310421a74411869b0b161c94387800f0dd20a4c38484c50036)))) (q (q (ReplayFast.packedGroup 6 0x154404b809e830b1ca410b8349045a1d6404b801b01ea05bc0c2841d075208cc023876f00be0c1c0e98230830b006c04b818504661dba0c2c79908060cb439484c90f2e1b242a986a1030a1a72119c28b148e0982116c04d044b03d40b7421f82f2233c425421d85b60d52104c05f05b9081e18381f083d702ec1c44099842e026418d80e905a207aa0f7c51b00060c120f5c28d15da09fa0eac1a115f900ae025802a83a7146c00182b08393154c1fd80ad0abe211413b41c185e60c320dec2b306f906de13d8282836b0b4414040fd83d60a0205ac2f30169020e16c808301fa0a9a0cec05701d1058e0cc81630f5106662a8855300861dfa0b1c58b051e164c0b140b9882e0c1c05c416381361f8c04b8163094208e418381f10f8a283c370807282c72b0404d87e3012e1b840b1848b0f8a01cc3fd418f869a0354184833d0a360bf41584167856201c20a3c1b50f25047e08f879305ea1ea208bc02d0416235458141118096157a061c2f9051e026c01d80c2804f008401340ff941a09a206fc05f008e14e4216830f0525033e0e583bd019e107419740cf83960ef406f837306ee26741d4806d0926017c06782cd004203e60e580f8819f0ef41d481cb019e008407cc7a9065e162c10b834d008d033e0e584db0e7212f42a787a902ee0ea42c5822f019e009c2af40df877a0ea403681cb097a153c249805f05be00d4067855f0d361a74420882301be146c17e833d01f20b3426d873902ee009c11787a881f3107420a870506321fb206fc05f006a033c0e582df00da153c25e855f0d3a208c04088b30d3621041d487b50dc214d429c84db04521ce40bb8a7b146629742ca84fd03320674247859711d21a14044845f0e0a0bf420e833d004d033e1d481cb080e0fc438287ed069a07c415d8539043a0c22036c1cb00da0d6c1584073898e100c104889c80db072c03687e309261ed4370805f00e615341bf87c50222131c201832d0abe1a7441188b307860f241da83b7037a0efa039c1cb00da1f8c02f837f0f8a131c201832d021e03b43f6406d83960e5421085ca80bf00342c2800d006b162c1c9400d8396003402f82bb00da10b421081f101c6017c0368421039600d40f4406d80be14c429683810019017e10f814680af0b44185400d871600342808379043e003418b81cb006a0ac402f80570a020e2c1bc842102dd017e3e28b070ed20d04167805e80af00d40e583bd0b1e07a2006c00d00ae072c27982cb0221003600687c1098e0dd415881670e5500360e580570716033c1bb899d0232137c07f806d01be03b43de85510abe1a7435686a50d361eec087896309e604442d3861b0662003407687bd07661b343d6817100e2115c1ec8073091e16742b185bd0bb615c408b82bf01f1033e1c580cf01bf015c07f87bb039613cc08880350eb6163c026406d87161eec1f8806d0f7a03b4273852f0576037a07fc05701fe100c0b740ff89e600442af869d01fe0cb40b740118a82012c008812d865a22f2088c7c50ff61f8c2638403065a2a1434e855f0a8222f2087c5510766224c2af40618aa2131c1fb855f0d36186c2a285610ac615441fb833f0656018415740d5869a0352076c34d00e1017e21083410fc6024402f40cf843e0de2036ca2508061bda02bc4e9019d00d601a851b039601b4145828f00ae1ea4070858b0561015e0368035051e0a2c2c780570edd037e2ae80ec80db00d4297853109ce14b41c581cb06f210b42178421068201b406f82bb05620cbc2c786f30112043c15682d505820c5c1548782821f01b43798407065e153c27980df0802043c307869d08fe24fc26287990e52063c1448253061a153c179803104e6075402e410f90461ab420840df8222003c0f740cf87160e4202bc1cb047e09ac0e5851b056203840018906806b0e2c27381cb046e00d418b80df00ae026c4b380cf1649015e02b8317006a037c0e5852f09ce0e2c279806d0b160aec158855d0a9e03b42c787fb03f612f4216855f03e21a743ec87c481db0fac126804680af0c5c01a80df09ce0e2c02b40df8396139c1c584f306f210b4210834100da03b407186f30f521614158830d0a9e12f413d847f0f061a741608565156500d618b853109ce14b41c581cb006a04b4087819506f21084036825301da154c071851b0de61ea42c282b1097a037c257412d806a139c28d838b03960de4210825301c61ca43d480030b0a0ac2071c58f058d00d629884e70a5a146c1c581cb006a089419382bb021e161407040358a62139c296838b0396157401a80e3021f063c0e940e3862e14bc298852d09e608b40e5851b07d60c6c20b841d00da279c11f82b1069e157c34d869d0c3622cc36b80e300061dc450c877a81c71cd439882330e55038639c80030efd00d60e58035036e08fc1584035832a157418b852f09ce14b41c581cb031e0704103803500ba038c13083230196279c0708353025a0722070c1cb0a5e146c1c5804707d60384087829105621f04439855e81c7026c04b80e304ea267211bc48b0315063e0c7818b15a1087e216807082cf0bec038830b082604bc28f413185f606b40e940578d5210b40e587a90b0a02bc186807105a208dc10f852f0aba2c940b38057008d043e02381310636043c217899c828f0e2c0a343a187520bb41b543938396) (q (ReplayFast.packedGroup 6 0x1d640b7802500160d2401881b9098e0cb420180490de6022445080688093131c201832d021e1e5c36480c50012154c2af869b0d3a20ec41188b302860f0c1e48a2f010213d427c8549011e0efc0c1847902b60a1201fc16f004a002c1a482d30122225c01f87990752136c16e853b0232045415d82b10d5212f406883e903e21bca01fc04b098e100c3024029856207b2012c00b0692225c0148025006308243cc402582de06e4568801b00621bcc2038797098e0cb401f80690d361a7441d86171046050c51784f309ea13e423d8169029a176c0ee8049004a1e0c2b2806f02a21dba037c4070aa6092c50d82a3173a03ec03e806e80d311fc1028553031a1dba01fc16f03722b4400d80310de615bc263840702861a74008847e8063025c4418260805315ac0f440278372085c04b88830a51002e005814f120e002e0058029006202c401f822f03960d240bb84c90572019c3f6855107f6045c2af87c50d4e0be41d485f5004d00fe014803f05660cda01fc08b069213240058031016200a401f80690692072c15c822f02ee13243bf855300ce074c08b87ed0f8a0fec2af82490bf60dfa034c2b900d208ac12c873f0efe051c125810500ce1fb2045c30b05a20b14023c05d075e011c068807080db139422f4069819608aa01fc58f057201d406940318052002c01880b100d201b40e58421007e1dfa036c1cb001600a405880690842022c0368051043101b6117834902ee09ac0368793028e092c13883b080db0d2403687ed0636094401080f706521f141d4805b043a2e9a045c1d308420d240fd80ed0fda022c0e6805b072a02dc04f87d4811714e429b83a9073a0bc42e540698692132400580b100520c6c01881cb0ed22e2c0bc80df0efe07ac3f680e506fa03840348227045e181c12285ab105624b404583f700461f14053802101b903960e582b3024d03861be80bf0366089a06fc34903961da40bc84c903a6213c55286070b5602fc117892f00d902fe0e580ed0fda0fdc3e283a900b6039201fc09b007e02fc592403f81360a2c01f8b21029604040414029801605bc01480e281b3163c15c4029805205bc00580b1039603640768417069a146c15d82b101c221ac0f8805881b30d2426487ed0aa20fc42af86a70bea03643e2841d0752016c06f80e502ee08bc013c1c30046009c05340e5801a08c206fc3f10aa2074c15d877f0516039206cc4c907e20cb408740b78f8a09642ba8433073502c62c7800a814f0ac41d0813d06fe0e1c0c540298692002c01880b70b1e034c264834d02de05e40e280b10c0e20ac0e580ff0f8a00a427980a6816f002c1a480310b1e02dc069c1cb0ed102de0b780b110261a7413683f103961fb2058c17907c9021e162805c81070df413d80fd055500b627d812c80530ea402d81f1057608c2005c393069200a43798031001605bc0168067872a0e44028c2b301d900b61a4803100521bcc005816f09921e842a883fb0abe1a7454b802c808f0d74041402d872a10841bc82b300e20acc183841306b9002e04484c912c61e841a687970d9200b43cc841500be002a016c34d080e00b40c385d10c5e034c51b897e8017132420389630f421e5c364800b0f320ea4023813300a211fc2a7838480a31a9c2d889a48017002c0c3839f0ba2011c099822080530d24018802900ce021c04d831b0ad60e541c8805f056603645908051164a01c41be830b029602dc05884130836037a06cc2b30ede03641d4805b06fe14e41ae819f04522bea06cc76f0f421e6404fc0f70279021e21081eb0ede0e541bc81ef01d9019e0b783490992019c3d0855107e2157c087869d06520cb454b8799083a017c1d4805b04620aec1588021174d016e02d820680cf0d240188029069a105c033876f051624dc5ea886b11160b140d880d900b1019e0e980ec80531d6403387a9013e00a404380f9062205ba07cc40701f1027e03387a9013e1d6207cc1790b9a09b204fc17909920c440ba816f153e1e841a6841701da0c3428d830505ee000c467855d0ede1e6402382c50755019e3ac817909920b4c42580670de6021c137825d02de181c409882b0d3a2824526826d09e60fac0df83fb07521e841a68389008e0e540908421030a1aa2033c75905a615ac3ac84c903d210841ca810d06361aa415980ed062a1dbc0338071061615741838413039a037a033c2f700ad00c604f80310dd603d41774031813e03e41c9809f0de60d2401880f509f613240bb816f080e29ec0ac879912ca019c23f415989f6101c2648177002222ea018c09f006203e611280e3877a003c01480e280630d4404f83490f52089426486f3080e0d041a3805f06f20acc07687a1021e0cb43cc83a904620c1c0188308813f027c07c814f83961ce207cc0f9013e0d2411280cf03961f1418e806c81ff072c264814f038a1f1207cc09f043e03e404f83510ed2006c04b80fe81f30d2404f821b020e05e40e580f50fc607143e28159083a0ea440980f90d3a1fb41f8826c838b05e4264832d13fe071210dc7a902f6086a10fc3510e71027e2c7809e84070ad40f582e4830b0acc118408386ce0de2012c01b004a020c02e409f8e5206140c88225069213ec10b809f0f3210741d4804706820d1c02f834d0d521e8415983f114f60dfa04fc4fb0406087c45d876f0eb2) (ReplayFast.packedGroup 6 0x285413c8574802f004c3ac84c90de60ffc08886a710ce0b8449c8783002e09ec153801b02ca02ec094401b85620df200bc4c90eb20ffc08886a710ce17d434d883b01d6018c09e821280231bcc006800b069200440bd809716ad00460088013864a05ba008c01109e60db2008c4c90eb20ffc4e08110801f0b0c1e3400d8016164c42e400b8396003c008800b0372007403a800d00721da43bf85bf008603d4023807d018a13341a68389081e02f45db8005033601ac017400d802200741a4800f0016154c01c800d007a0b2409f80670fda0fec056801305f2136c1d4804d097a00842af83690d4e008c54840138fda154c3e2820b05d61a9c311801301260c82009c22900260092006c011003a00e4007800b06920034062826b00ea1da400b813f0aa61f14105869b1076019c3f6801b023d0136158805f06fd011e0a5827b15b5010e1448488803b0044453800f0022002c1a4804d0406011c0298051007a163c3bf804301ca0df4113823510261a740dd801c80a30044005804d008e014c083800f04060d240dc80390f6a1dfc1468043013202ac00680e50f8a02fc1be84c7044e157c070869b0d4e05ac0b981811082219c0988989012a052403f81d0809b003c18d800b051e026c19c80ef066e157420d82f700e1011e008826b001e002c1a48047032601dc1218601107621042c7804d00a21fb41fb80e5003b00743e240518aa60e24337818e808f003c008800b069200e43b4803d001a011c06a80ed00b20ac2023c7c5098e1b843da8243020e154c13587ed068a0fdc175855f154a1a6c3538173030220ec30b886704ae01fc2d1868d008e1e4c0a38241032a0e340d1814908be01b42b3404786160b6c16c8046807b03d40074025815e0ac417d813d0079006e1fc80ad076202d411e833f00f2044c5e4401780360274132400f83960044012800f02de00440058349002e00e402880cf0f8901461e68043080601341478ac102c6099a00bc3490022002c01c87ed00a20a3403e855d002e1f1420e803b122212dc3444017865a005a028c7ed07e20664026828f02c601443e2841d007614a43c2855d07520aec1b040518fda0fc4263832d0abe1a744598a38809b1dfc0c981ff03b6062404787c48073163c008401d875201ba007c01102de003c06c83490016004400e8417069a0034076803905760ac402e8059017100e60a98546803b0074012402d8a36046a012c0e302dd00760b780250086163c00687c5098e0fc42a8801c804b279c2c787ed07e20094006c0ab001a11c2012c7c5098e00762af83f105d609540f680af03f500460e5802d00ce004401c801d0de6009400587a107f601443ac828904c601340a54051804a00443d482d5069213ec016801d0de605f40d3850b0f3212ec028402d802200e400e802500160d240b783930de6101c12d87590512015401384a1011600b43cc880d0971015637987a1019215943c1804d810603040db401181ea072c0084027858a182a008c7a9003a1bcc012800b0692015427d816f080e131c00880268073013400e876f0de6002c1a480670072136c028c3a9072a108402840398f4202b41fd85530f320d1410582eb0d3620ec30d803906120bcc0898201067e06540cb403988ae0c1c06883dd09420cfc01c404d83960d240058025003a1bcc3b7855302de01343cc84070f5213ec02d808901ce194434e847f09b60ea425e838502460ac40f2813d038e0d941c386a880b70d2400580250ede154c0b7804d00ab1e6426d83a906820d1c028c05f0d520acc29a404d8726009e27d8210803b002c013831b003a036c074805505a209fa00ec027001600941a48051009a0f34030801d01861d6200ec76f03961ea400e805b0942028a030c05100160d24030808f897a0ea4158806f80b60d82030c3490016223c012802700a203d43b7824304be181c415803b0636018418887a880c313ec08e81ce80a31dbc013802500160d243cc84c7009a0fdc07a87270eb2223c037404d86921dbc01380250f420184026805100df009c0058069901a29f2028c7a1071202841a6875904860142030c027071202841a68349001600944478243009a014612f8601107607042f3404d81ea009a016c2d70a8a00b201cc2fb056204f41c186a880632034092402782de0e4c00581b90092009436483490ad6009c0398799083a00ec26d83a900b60a941b084a106be0acc0c58470804f00c43cc8027009a1d62018c34909f606e40248210804b0e4c005803915a200941a480510de6225c033808b00d21dbc030803080d321dc445406186960d143d082eb0aa20fec2af86a70b621a6c30d883b015a0184125897100d20722030c34b0f421e0c14c823d111601e40f3837b05e60e3a028c00b0372220c53e4039804a0d240058759009601bc02886f3112e019c04587a107f6157c3538867009e11843b7837d04f6087418682b305d60ac418380d10d5200e43cc4051801600c41a486c90f2e1d64037800b112e022c012831b00a21e8417580610ede036c0ce406180960fdc2af869d0d5a22cc1698243154a05cc0c0806109ea15b415b85c080c3017c2b8802900c21262028c0510149022e25d84bd098e0ac414d879880fb06ac0da406f81ea0092034c2f3032a0c2414e8196809315442a98008807f06b41c64025807e))) (q (ReplayFast.packedGroup 6 0x20ac470849903ee07d41ac4009801600642c687a90002002c00c80050f3210241a484c7000e000c0dc800902de008c006888300d100361568759020605f4552876f051a0e6413d81290105002600081b90032012400287990d92001c00180730691001600c800100160014379800910ba0ac426d8295018e01c4179812f08ae128402e853705a20b6c111891b0ede1e0c1b8843904961e84525816e80130064005885d00320004004816f0046136c5a1857309da0c2c0388537025e1282004c00100320d2400180070d920d2c00286f30016102c00487590282136c0dc83bd0112003c006807d00221e84212802116de0b3458f8647073e01743328477058a0d8a008c0010032009c018400d8de602242a784bd0282102c3cb86c90019003e04486c9081600243ac854f097a05043cb81b9051200362af8887110a1dbc34d86a70d3a1a943518331066621042d888230cce035c0548081078a23a42a4800d0b2e11e40b881a1027500362da865d0066117403284768013153c25e817d059e157c0158246800b0ec400c800b10ba0004004800b000e0064006800502dd00360dc88830076026c0af841f08721e1448d800e800b002c000801900222b5c26981b91106012401d87970d92001c0018349001a1dbc00e8004801b12f42af869d104602041de869b0076136c1258013002a13f427b81f90652125c199800d0746010421481d5091d005625e855f0d4a199c34e88b30d36210441d803b018a147424c816b02e205fc19481d70b2e00340ca85c9073e12c413b80b307aa11da009c24b097a157c34e8823010222cc34d883b0076136c0a280130a3a05ac0b8817f03ae16640ca82ff04e5004e0a28139077a1a7434d84fd09ee07e41948497066600341d18041085211f424781a315f900460dc888300760fac1ff801102dd002600c800b10ba0ec400c8349097a001c0018759059e05f400081b900920d2c364800b002600241fa8a9f048e157a009c3490016000c00c8759000e12f439383ff0049004604d8785096e0012007c01502ad00361b5834306c9001e0068019000e006c3ac40078016004400c800d000600041a480130de605f40758799000e1dbc00782b1052a031c02b8086801f12f413740078de605f40758799011a102c0ef800713220ac400b87a1001e01c2008c00d0002006400882e715ad0046006832502de0d2400180190eb205f400680010372002c008876f00120a341e6801f0f320d142118357007d007e000828d003200ec445801d83522ba425b401187fe0ec4003c17d097a0ba44378aa48007002c2c9800d0002002c1a4812b01e21d64014804b097a000c379840b041a1a6c353884110ce16c4003876f0022013c231827b06fa028428d811b050d004637984bd0096083434e88b31046102c3cb86c902f6083c127878302de07f4109824508d600744748b9b13b20332003c00b06920004008800c800704ac3ac80f1112e06e4008876f00120f34001801f000e05ba00fc28d005212f402583ed0122190c14b88410f3200ec26d81af005a0762001c2130676000a008c0f1005204ac3ac889704d6004400f816f042a11245a182b3035e14e41cb881f0615007e25e804b07fe02442af882908a1007619981811119000600087290033164c0054001801a002c1a480010032164c0bb840b09921b243cb801d02de007c3ac801b0282008c15684d31686137c09e854f14f6055410684fd0d361a9c017816d0bc2021403d80f3066a04240f98116804709f42ba401f82c204d200ec7970d9205dc20584c9003a1d6400d8089129e221c33687990f420cc400f82ad09a6008c181802f056204f400b807105860de2017c1410a9e083434d86a702da1784022401f8aea13cc48d8a7b085a059a00ec08d01f10066000800d00160d242c984c902561d6409a817904de0ab418f40018016164c000401785620bb459a401182f6042a001c2b3061601c41628436800300341a4800b0de600440178191002e00040b7809b00060a2c09b800796860acc1858071058a1642001c16f013600340c8834909921b243b785530032297421c891b0aea134c5a1824b027a000c0cf88c7065206942af85950d36001c41d830104e500663b781d30cd620ec21c891b0aea0c2c5a184d305e628c409e4001801a0d2400586f3002200bc0c8801709921e5c36483ff003a1dbc01c84f309fa13dc2ba84d3004600f418e854f1466157c34d86a70d3a1a7c420816d0bea208c07980370102007c24780010b2e0ed4215868b0c52116400c403d85160ac41858071058a164405d83a71115008e459869d0abe150c2a782e3004500e600e876f07fe13243cb86c914f62a74158837d06161e0c17989b100470af433586711166185c426869d0abe14fc2a0829f05420f0c5d581e103c60ccc079401d87fe1bcc00b84c90f2e1b242a9855f0d361a7441188b31466020452e801d09e613f42ba84d30496057400f8313091d005e2648759059e005c425816f00461dbc01c84f30aea040c0de8b428073212c02584c9136229ec416866b07ea091442087a10f0602ec313827b04760a1a011c2cf004500be008800d02560d24264800b0eb205e400b8025945a05ba011c6cf06de000a00bc3ff012217340884011801a002c1a480110322006c00b401d8aa613241ff8b048037) (q (ReplayFast.packedGroup 1 0x64000800310ba0ac417d829500e204bc2508537085a246a001c0190692000c00380050f32002400584c70b1a1ea4379802515de0cb432686490bc2) (ReplayFast.packedGroup 0 0x48b000600042c280350001000e2c480018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h96 h110 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4161,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1123,Z2236,Z3563⟩,⟨Z447,(R (R Z1389 u89 89) u123 123),(R u110 Z2474 110),Z3813⟩,⟨(R (R Z647 u69 69) u73 73),Z1565,(R u120 Z2780 120),Z3954⟩,⟨Z884,(R u110 (R u101 Z1933 101) 110),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1171 71),Z2267,Z3616⟩,⟨Z493,Z1470,(R (R Z2566 u49 49) u58 58),Z3861⟩,⟨(R u71 Z736 71),(R Z1627 u28 28),(R u120 Z2834 120),Z3975⟩,⟨Z932,(R Z2035 u56 56),Z3325,(R Z4071 u96 96)⟩⟩,⟨⟨Z247,(R u120 Z1227 120),(R u110 Z2368 110),Z3691⟩,⟨(R Z541 u73 73),Z1510,Z2651,Z3904⟩,⟨Z771,Z1787,(R u57 Z2921 57),(R Z4002 u96 96)⟩,⟨(R Z995 u28 28),Z2132,Z3388,Z4108⟩⟩,⟨⟨(R u7 Z335 7),(R Z1335 u89 89),Z2408,Z3756⟩,⟨Z581,Z1536,(R u37 Z2703 37),Z3935⟩,⟨(R u65 Z843 65),Z1865,(R u57 Z3110 57),Z4026⟩,⟨Z1028,(R Z2218 u105 105),Z3458,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,(R u60 Z2240 60),Z3569⟩,⟨Z453,Z1422,(R u121 (R u113 Z2523 113) 121),Z3823⟩,⟨(R Z676 u46 46),Z1594,(R u120 Z2790 120),Z3960⟩,⟨Z894,(R u101 Z1938 101),(R u64 (R u60 Z3270 60) 64),Z4056⟩⟩,⟨⟨Z158,Z1182,Z2276,Z3644⟩,⟨Z499,(R (R Z1498 u89 89) u125 125),Z2594,Z3866⟩,⟨(R u71 Z746 71),Z1712,Z2843,(R Z3984 u96 96)⟩,⟨Z945,(R u120 Z2054 120),Z3333,(R Z4077 u96 96)⟩⟩,⟨⟨Z287,(R u57 Z1245 57),(R u110 Z2372 110),Z3712⟩,⟨Z548,Z1514,(R u60 Z2662 60),(R Z3909 u96 96)⟩,⟨Z777,(R Z1817 u97 97),(R u57 Z2928 57),Z4009⟩,⟨Z1004,(R (R Z2143 u46 46) u58 58),Z3424,Z4114⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1339 u89 89) u122 122),Z2415,Z3763⟩,⟨Z595,Z1546,(R u113 (R u101 Z2732 101) 113),Z3939⟩,⟨(R u113 (R u65 Z856 65) 113),Z1869,(R u57 Z3124 57),Z4032⟩,⟨Z1054,(R (R Z2222 u105 105) u123 123),Z3500,Z4141⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1139 7),Z2251,Z3577⟩,⟨Z459,(R (R Z1442 u96 96) u124 124),(R u113 (R Z2537 u97 97) 113),Z3833⟩,⟨(R u110 Z696 110),(R Z1600 u96 96),(R u120 Z2794 120),Z3964⟩,⟨Z908,(R u37 (R u7 Z1971 7) 37),(R u64 Z3280 64),Z4060⟩⟩,⟨⟨Z163,Z1194,(R u101 Z2317 101),Z3656⟩,⟨Z512,Z1502,(R Z2618 u49 49),Z3876⟩,⟨Z754,Z1729,(R u120 Z2889 120),Z3991⟩,⟨Z958,Z2059,Z3339,Z4087⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1253 57),(R u110 Z2378 110),Z3718⟩,⟨(R Z569 u28 28),Z1518,(R u120 Z2679 120),Z3920⟩,⟨Z799,Z1833,(R u60 (R u57 Z3002 57) 60),Z4015⟩,⟨Z1017,Z2179,Z3433,Z4121⟩⟩,⟨⟨Z386,(R Z1362 u28 28),Z2430,Z3782⟩,⟨Z602,(R Z1552 u96 96),(R u113 (R u101 Z2745 101) 113),Z3944⟩,⟨Z871,(R u101 Z1891 101),(R (R Z3183 u46 46) u58 58),Z4038⟩,⟨Z1089,(R u60 Z2226 60),Z3510,Z4147⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1149 7),Z2258,Z3591⟩,⟨Z479,Z1459,(R (R Z2562 u49 49) u58 58),Z3854⟩,⟨(R u7 Z720 7),(R u64 Z1610 64),Z2804,Z3971⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),Z3321,(R Z4067 u96 96)⟩⟩,⟨⟨Z186,(R u120 Z1215 120),(R u110 Z2361 110),Z3666⟩,⟨Z526,Z1506,(R Z2645 u123 123),Z3896⟩,⟨Z762,(R (R Z1761 u66 66) u97 97),(R (R u120 Z2909 120) u128 128),Z3997⟩,⟨Z970,(R u57 Z2076 57),Z3382,Z4103⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1312 u28 28) u58 58),Z2383,Z3737⟩,⟨Z573,Z1532,(R u120 Z2686 120),Z3924⟩,⟨(R Z810 u96 96),Z1843,(R u57 Z3015 57),(R Z4019 u96 96)⟩,⟨Z1021,Z2193,Z3443,Z4131⟩⟩,⟨⟨Z440,(R Z1366 u28 28),(R u110 Z2462 110),Z3789⟩,⟨(R Z620 u5 5),Z1556,Z2770,Z3949⟩,⟨Z879,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u64 Z3215 64),Z4043⟩,⟨Z1098,Z2232,Z3530,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1124,(R u60 Z2237 60),Z3564⟩,⟨Z450,(R (R Z1390 u89 89) u123 123),(R Z2486 u128 128),Z3818⟩,⟨Z652,Z1566,(R u120 Z2781 120),Z3955⟩,⟨Z887,(R u101 Z1934 101),(R (R Z3262 u123 123) u128 128),(R Z4050 u96 96)⟩⟩,⟨⟨Z141,(R u71 Z1172 71),(R Z2270 u124 124),Z3619⟩,⟨Z494,Z1472,(R Z2567 u58 58),Z3862⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2837 120),Z3978⟩,⟨Z935,(R u120 Z2049 120),Z3327,(R Z4072 u96 96)⟩⟩,⟨⟨Z261,(R u57 Z1239 57),(R u110 Z2369 110),Z3707⟩,⟨(R Z545 u73 73),Z1511,(R u60 Z2655 60),Z3905⟩,⟨Z772,Z1799,(R u57 Z2922 57),Z4005⟩,⟨(R Z996 u28 28),(R (R Z2138 u46 46) u58 58),Z3390,Z4109⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1336 u89 89) u122 122),Z2409,Z3757⟩,⟨Z587,Z1543,(R u37 Z2714 37),Z3936⟩,⟨(R u113 (R u65 Z847 65) 113),Z1866,(R u57 Z3111 57),Z4027⟩,⟨Z1032,(R (R Z2219 u105 105) u123 123),Z3477,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1132 7),(R u60 Z2242 60),Z3570⟩,⟨Z455,Z1423,(R u121 (R u113 Z2525 113) 121),Z3824⟩,⟨(R Z678 u46 46),Z1595,(R u120 Z2791 120),Z3961⟩,⟨Z895,(R u110 (R u101 Z1939 101) 110),(R u64 (R u60 Z3271 60) 64),Z4057⟩⟩,⟨⟨Z159,Z1183,(R Z2299 u46 46),Z3645⟩,⟨Z500,(R (R Z1499 u89 89) u125 125),Z2604,Z3868⟩,⟨(R u71 Z748 71),Z1724,Z2847,Z3987⟩,⟨Z948,Z2055,Z3335,(R Z4078 u96 96)⟩⟩,⟨⟨Z293,(R u57 Z1248 57),(R u110 Z2374 110),Z3713⟩,⟨Z550,Z1515,Z2663,(R Z3910 u96 96)⟩,⟨Z788,Z1818,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4010⟩,⟨Z1005,(R (R Z2167 u105 105) u122 122),Z3425,Z4115⟩⟩,⟨⟨(R u71 Z367 71),Z1341,Z2418,Z3775⟩,⟨Z596,(R Z1547 u96 96),(R u101 Z2736 101),Z3940⟩,⟨Z864,Z1870,Z3158,Z4033⟩,⟨(R Z1072 u69 69),Z2223,Z3505,Z4142⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1143 7),Z2253,Z3578⟩,⟨Z460,(R (R Z1445 u96 96) u124 124),Z2541,Z3835⟩,⟨Z705,(R Z1601 u96 96),(R u120 Z2795 120),(R Z3965 u96 96)⟩,⟨(R Z915 u66 66),(R u37 (R u7 Z1973 7) 37),(R u64 (R u60 Z3283 60) 64),Z4063⟩⟩,⟨⟨Z164,Z1196,(R u110 Z2356 110),Z3658⟩,⟨Z515,Z1503,Z2619,Z3877⟩,⟨Z758,Z1732,(R u120 Z2895 120),Z3992⟩,⟨Z964,(R u57 Z2067 57),Z3351,Z4089⟩⟩,⟨⟨(R u71 Z320 71),Z1288,(R u110 Z2380 110),Z3721⟩,⟨(R Z570 u28 28),Z1519,(R u120 Z2680 120),Z3921⟩,⟨Z802,Z1834,(R u60 (R u57 Z3003 57) 60),Z4016⟩,⟨Z1018,Z2183,Z3434,Z4128⟩⟩,⟨⟨(R u1 Z389 1),(R Z1363 u28 28),Z2434,Z3783⟩,⟨Z605,Z1553,Z2753,(R Z3945 u96 96)⟩,⟨Z873,(R u101 Z1892 101),(R u110 Z3204 110),Z4040⟩,⟨Z1092,Z2227,Z3512,Z4148⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1151,Z2260,Z3610⟩,⟨Z482,Z1463,(R (R Z2563 u49 49) u58 58),Z3858⟩,⟨(R u7 Z722 7),(R u64 Z1615 64),Z2806,Z3972⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),Z3322,(R Z4068 u96 96)⟩⟩,⟨⟨Z187,Z1220,(R u110 Z2365 110),Z3670⟩,⟨Z529,Z1507,Z2647,Z3898⟩,⟨Z764,(R (R Z1763 u66 66) u97 97),(R (R u120 Z2910 120) u128 128),Z3998⟩,⟨Z989,(R u57 Z2080 57),Z3384,Z4105⟩⟩,⟨⟨(R u71 Z330 71),(R Z1313 u58 58),Z2395,Z3739⟩,⟨Z574,Z1533,(R u120 Z2692 120),Z3925⟩,⟨(R u1 Z814 1),Z1844,(R u64 (R u60 Z3058 60) 64),Z4022⟩,⟨Z1022,Z2194,Z3446,Z4132⟩⟩,⟨⟨Z441,Z1372,(R u110 Z2463 110),Z3791⟩,⟨(R Z621 u5 5),Z1558,Z2771,Z3951⟩,⟨Z880,(R u37 Z1908 37),Z3257,Z4044⟩,⟨Z1102,(R u60 Z2233 60),Z3531,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1127,Z2238,Z3566⟩,⟨Z451,(R (R Z1391 u89 89) u123 123),(R u121 (R u113 Z2516 113) 121),Z3820⟩,⟨Z673,Z1579,(R u120 Z2783 120),Z3958⟩,⟨Z891,(R u110 (R u101 Z1936 101) 110),(R u64 (R u60 Z3265 60) 64),Z4053⟩⟩,⟨⟨Z155,(R u71 Z1174 71),(R Z2272 u124 124),Z3620⟩,⟨Z496,(R (R Z1495 u89 89) u125 125),(R u113 Z2573 113),Z3863⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),(R u120 Z2839 120),Z3979⟩,⟨Z938,(R u120 Z2051 120),Z3328,(R Z4073 u96 96)⟩⟩,⟨⟨Z264,(R u57 Z1242 57),(R u110 Z2370 110),Z3708⟩,⟨Z546,Z1512,(R u60 Z2656 60),Z3906⟩,⟨Z773,(R Z1813 u97 97),(R u57 Z2924 57),Z4007⟩,⟨Z1001,(R (R Z2140 u46 46) u58 58),Z3408,Z4112⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1337 u89 89) u122 122),Z2411,Z3760⟩,⟨Z593,Z1544,(R u37 Z2716 37),Z3937⟩,⟨(R u65 Z849 65),Z1867,(R u57 Z3112 57),Z4028⟩,⟨Z1038,(R (R Z2220 u105 105) u123 123),Z3483,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1135 7),(R u60 Z2243 60),Z3572⟩,⟨Z456,Z1428,(R u121 (R u113 Z2529 113) 121),Z3825⟩,⟨(R u110 Z685 110),Z1597,(R u120 Z2792 120),Z3962⟩,⟨Z901,(R u110 (R u101 Z1940 101) 110),(R u64 (R u60 Z3276 60) 64),Z4058⟩⟩,⟨⟨Z161,Z1184,(R u110 (R u101 Z2304 101) 110),Z3651⟩,⟨Z503,Z1500,(R Z2615 u49 49),Z3874⟩,⟨(R u71 Z749 71),Z1726,(R u120 Z2886 120),Z3988⟩,⟨Z952,(R u120 Z2056 120),Z3337,Z4079⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u57 Z1250 57),(R u110 Z2375 110),Z3715⟩,⟨Z551,Z1516,(R u60 Z2667 60),Z3915⟩,⟨Z791,Z1820,(R u60 (R u57 Z3000 57) 60),Z4011⟩,⟨Z1008,Z2170,Z3427,Z4116⟩⟩,⟨⟨(R u71 Z368 71),Z1355,Z2420,Z3776⟩,⟨Z597,(R Z1549 u96 96),(R u113 (R u101 Z2738 101) 113),Z3942⟩,⟨Z865,(R u37 (R Z1888 u5 5) 37),(R u64 Z3160 64),Z4034⟩,⟨Z1076,Z2224,Z3508,Z4145⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1146 7),Z2254,Z3579⟩,⟨Z465,(R (R Z1446 u96 96) u124 124),Z2553,Z3839⟩,⟨(R u7 Z713 7),(R Z1602 u96 96),Z2797,Z3968⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),Z3317,Z4064⟩⟩,⟨⟨Z184,Z1209,(R u110 Z2358 110),Z3663⟩,⟨Z519,Z1504,(R Z2620 u49 49),Z3881⟩,⟨Z759,Z1734,(R (R u120 Z2906 120) u128 128),Z3993⟩,⟨Z966,(R u57 Z2070 57),Z3352,Z4099⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1310 u28 28) u58 58),(R u110 Z2381 110),Z3722⟩,⟨(R Z571 u28 28),Z1520,Z2683,Z3922⟩,⟨(R Z807 u96 96),Z1839,(R u57 Z3013 57),Z4017⟩,⟨Z1019,Z2188,Z3437,Z4129⟩⟩,⟨⟨(R u1 Z398 1),(R Z1364 u28 28),Z2435,Z3784⟩,⟨Z606,Z1554,Z2758,Z3946⟩,⟨Z875,(R u101 Z1895 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4041⟩,⟨Z1094,(R u60 Z2229 60),Z3515,Z4151⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1163 71),Z2262,Z3614⟩,⟨Z485,Z1468,(R Z2564 u49 49),Z3859⟩,⟨(R u7 Z723 7),(R u64 Z1616 64),(R Z2830 u56 56),Z3973⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z3323,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z189 u66 66),(R u120 Z1221 120),(R u110 Z2366 110),Z3689⟩,⟨Z538,Z1508,(R u60 Z2649 60),Z3900⟩,⟨Z769,Z1765,(R (R u120 Z2911 120) u128 128),Z3999⟩,⟨(R Z992 u28 28),Z2117,Z3385,Z4106⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1314 u28 28) u58 58),Z2404,Z3752⟩,⟨Z576,Z1534,(R Z2697 u124 124),Z3926⟩,⟨(R Z833 u49 49),Z1849,(R u64 (R u60 Z3069 60) 64),Z4024⟩,⟨Z1023,Z2195,Z3452,Z4133⟩⟩,⟨⟨Z444,Z1384,(R u110 Z2465 110),Z3792⟩,⟨Z628,Z1559,Z2772,Z3952⟩,⟨Z882,(R u37 Z1911 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4045⟩,⟨Z1113,Z2234,Z3534,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1128,(R u60 Z2239 60),Z3568⟩,⟨Z452,(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2519 113) 121),Z3821⟩,⟨(R Z675 u46 46),Z1592,Z2788,Z3959⟩,⟨Z892,(R u101 Z1937 101),(R u64 Z3268 64),Z4055⟩⟩,⟨⟨Z156,(R u71 Z1175 71),(R Z2275 u124 124),Z3632⟩,⟨Z497,(R (R Z1496 u89 89) u125 125),(R Z2593 u122 122),Z3864⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),Z3983⟩,⟨Z940,(R u120 Z2053 120),Z3331,(R Z4074 u96 96)⟩⟩,⟨⟨Z267,(R u57 Z1244 57),(R u110 Z2371 110),Z3710⟩,⟨Z547,Z1513,(R u60 Z2661 60),Z3908⟩,⟨Z775,(R Z1814 u97 97),(R u57 Z2925 57),Z4008⟩,⟨Z1002,(R Z2141 u58 58),Z3417,Z4113⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1338 u89 89) u122 122),Z2414,Z3762⟩,⟨Z594,Z1545,(R u101 Z2729 101),Z3938⟩,⟨(R u113 (R u65 Z853 65) 113),Z1868,(R u57 Z3123 57),Z4029⟩,⟨Z1051,(R Z2221 u123 123),Z3488,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1137 7),Z2250,Z3574⟩,⟨Z458,Z1434,(R u121 (R u113 Z2532 113) 121),Z3830⟩,⟨(R u110 Z688 110),Z1598,(R u120 Z2793 120),Z3963⟩,⟨Z905,(R u37 (R u7 Z1962 7) 37),(R u64 (R u60 Z3277 60) 64),Z4059⟩⟩,⟨⟨Z162,Z1193,(R u110 (R u101 Z2311 101) 110),Z3653⟩,⟨Z509,Z1501,(R Z2616 u49 49),Z3875⟩,⟨(R u71 Z751 71),Z1728,(R u120 Z2888 120),Z3990⟩,⟨Z954,(R u120 Z2057 120),Z3338,Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1251 57),(R u110 Z2377 110),Z3716⟩,⟨Z555,Z1517,(R u120 Z2674 120),Z3916⟩,⟨Z797,Z1828,(R u60 (R u57 Z3001 57) 60),Z4012⟩,⟨Z1009,Z2174,Z3432,Z4118⟩⟩,⟨⟨(R u71 Z370 71),Z1358,Z2427,Z3780⟩,⟨Z598,(R Z1550 u96 96),(R u101 Z2742 101),Z3943⟩,⟨Z868,(R u101 Z1889 101),(R u64 Z3173 64),(R Z4035 u96 96)⟩,⟨Z1088,Z2225,Z3509,Z4146⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1148 7),Z2256,Z3589⟩,⟨Z478,Z1447,Z2560,Z3841⟩,⟨(R u7 Z716 7),(R Z1603 u96 96),Z2799,Z3970⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),Z3319,(R Z4065 u96 96)⟩⟩,⟨⟨Z185,(R u120 Z1212 120),(R u110 Z2359 110),Z3665⟩,⟨Z525,Z1505,Z2639,Z3895⟩,⟨Z761,Z1752,(R (R u120 Z2907 120) u128 128),Z3994⟩,⟨Z968,(R u57 Z2074 57),Z3353,Z4101⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1311 u28 28) u58 58),Z2382,Z3724⟩,⟨(R Z572 u28 28),Z1531,(R u120 Z2685 120),Z3923⟩,⟨(R Z808 u96 96),Z1842,(R u57 Z3014 57),Z4018⟩,⟨Z1020,Z2191,Z3439,Z4130⟩⟩,⟨⟨Z410,(R Z1365 u28 28),(R Z2457 u46 46),Z3786⟩,⟨Z609,Z1555,Z2760,Z3948⟩,⟨Z877,(R u101 Z1901 101),Z3211,Z4042⟩,⟨Z1095,(R u60 Z2231 60),Z3528,Z4152⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),Z2264,Z3615⟩,⟨(R (R Z487 u66 66) u73 73),Z1469,(R (R Z2565 u49 49) u58 58),Z3860⟩,⟨(R u7 Z725 7),(R u64 Z1622 64),(R u120 Z2833 120),Z3974⟩,⟨Z926,Z2011,Z3324,(R Z4070 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1224 120),(R u110 Z2367 110),Z3690⟩,⟨(R Z540 u73 73),Z1509,Z2650,Z3902⟩,⟨Z770,Z1773,(R u57 Z2919 57),Z4001⟩,⟨(R Z994 u28 28),Z2126,Z3386,Z4107⟩⟩,⟨⟨Z334,Z1326,Z2406,Z3754⟩,⟨Z578,Z1535,Z2700,Z3930⟩,⟨(R u65 Z840 65),Z1852,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4025⟩,⟨Z1025,(R (R Z2217 u105 105) u123 123),Z3456,Z4134⟩⟩,⟨⟨Z446,(R Z1388 u89 89),(R u110 Z2472 110),Z3810⟩,⟨Z635,Z1564,(R Z2777 u56 56),Z3953⟩,⟨Z883,(R u37 Z1912 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4048⟩,⟨Z1120,(R u60 Z2235 60),Z3536,Z4160⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
