import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2212780 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 11806208974138999439392) (lf 3326223) (lf 17314365444)) (node (lf 118757524684936) (lf 186923151294484) (lf 3391845) (lf 118757524684936)) (node (lf 8265006124671624773776) (lf 1585320401323032608) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12752183462) (lf 1657386792259289136) (lf 12752183462) (lf 12752183462))) (node (node (lf 148437157003280) (lf 56630687899719) (lf 3408183) (lf 148437157003280)) (node (lf 87971467575436) (lf 119311441666201) (lf 3482023) (lf 87971467575436)) (node (lf 1908903) (lf 195720049868868) (lf 1908903) (lf 1908903)) (node (lf 4094124061) (lf 1007707) (lf 4094124061) (lf 4094124061))) (node (node (lf 7674638256168252833928) (lf 8560262142083443753096) (lf 3342663) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 794717) (lf 3539325) (lf 14966579355)) (node (lf 7449468971) (lf 130857387475110) (lf 7449468971) (lf 7449468971)) (node (lf 34638576148527) (lf 141304358887615) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 14429708439) (lf 1712209) (lf 3539285) (lf 14429708439)) (node (lf 87046200935750735069642768) (lf 69825364451415) (lf 1835104) (lf 87046200935750735069642768)) (node (lf 132504104607919) (lf 1957999) (lf 132504104607919) (lf 132504104607919)) (node (lf 105015911309487) (lf 3195139) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 13745036271621) (lf 140750441922720) (lf 3195163) (lf 13745036271621)) (node (lf 50031738724379) (lf 1540278906820018198) (lf 3539301) (lf 50031738724379)) (node (lf 10699552943005631823907) (lf 123710025179345) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 1531963) (lf 9445818464107210014896) (lf 1531963) (lf 1531963))) (node (node (lf 11678236816) (lf 14362935495) (lf 3359035) (lf 11678236816)) (node (lf 2214846487) (lf 119311374549144) (lf 3506547) (lf 2214846487)) (node (lf 3959808043) (lf 23891607620) (lf 3959808043) (lf 3959808043)) (node (lf 532541) (lf 25502367836) (lf 532541) (lf 532541))) (node (node (lf 1677893637) (lf 1925325) (lf 3162443) (lf 1677893637)) (node (lf 18144022470681) (lf 6241755165) (lf 3441023) (lf 18144022470681)) (node (lf 12819226795) (lf 7584161865) (lf 12819226795) (lf 12819226795)) (node (lf 69823216672815) (lf 140754603065534) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1253401) (lf 12396716465226405969936) (lf 3490135) (lf 1253401)) (node (lf 123705863954585) (lf 12913288357382577635358) (lf 123705863954585) (lf 123705863954585)) (node (lf 132504104607889) (lf 69826438324327) (lf 132504104607889) (lf 132504104607889)) (node (lf 140200551866527) (lf 3350935) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 13490069641) (lf 1613893) (lf 3178785) (lf 13490069641)) (node (lf 102815008792731) (lf 122609976533143) (lf 3457387) (lf 102815008792731)) (node (lf 56628540203047) (lf 9445746397716005191840) (lf 56628540203047) (lf 56628540203047)) (node (lf 94905178124557991190806554) (lf 1007715) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 5436088337) (lf 44535120453701) (lf 3350935) (lf 5436088337)) (node (lf 6375596059) (lf 6376087579) (lf 3187075) (lf 6375596059)) (node (lf 15704899755) (lf 13208364209916567371814) (lf 15704899755) (lf 15704899755)) (node (lf 35738356244535) (lf 25502122044) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 47832447000599) (lf 6241787981) (lf 3178833) (lf 47832447000599)) (node (lf 35736342732825) (lf 123160135155916) (lf 100066027552796) (lf 35736342732825)) (node (lf 1450033) (lf 7449960547) (lf 1450033) (lf 1450033)) (node (lf 106115691405487) (lf 141304358904033) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 18143619751945) (lf 132506252353681) (lf 3318163) (lf 18143619751945)) (node (lf 123705863938201) (lf 140202833862815) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638441930775) (lf 140203907735787) (lf 34638441930775) (lf 34638441930775)) (node (lf 1581121) (lf 3522821) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1946296333) (lf 5167947781) (lf 3391789) (lf 1946296333)) (node (lf 1286173) (lf 999917878962077846) (lf 3342703) (lf 1286173)) (node (lf 15503646887) (lf 843875) (lf 15503646887) (lf 15503646887)) (node (lf 104466155389082) (lf 679987) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 14026940553) (lf 7969930299079227113608) (lf 3522881) (lf 14026940553)) (node (lf 10805829787) (lf 6510321755) (lf 3416479) (lf 10805829787)) (node (lf 3288719399) (lf 130857454854342) (lf 3288719399) (lf 3288719399)) (node (lf 35738356211759) (lf 1720444884832075838) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 14429659287) (lf 15906513101) (lf 3391829) (lf 14429659287)) (node (lf 53330676293661) (lf 69825498701915) (lf 1523770) (lf 53330676293661)) (node (lf 7583834161) (lf 16040960235) (lf 7583834161) (lf 7583834161)) (node (lf 106115691372703) (lf 141304291786976) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 10330428900450345598996) (lf 186923151409220) (lf 3440993) (lf 10330428900450345598996)) (node (lf 106113677861009) (lf 1843297) (lf 106113677861009) (lf 106113677861009)) (node (lf 11437260579666835849238) (lf 140203773452463) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 11806208975238779568176) (lf 3211535) (lf 11806208975238779568176) (lf 11806208975238779568176))))) (node (node (node (node (lf 4630618117) (lf 141300197744801) (lf 3375385) (lf 4630618117)) (node (lf 118757994471560) (lf 1761367) (lf 3424613) (lf 118757994471560)) (node (lf 6644097059) (lf 123710025212121) (lf 6644097059) (lf 6644097059)) (node (lf 12752183446) (lf 141303419363561) (lf 12752183446) (lf 12752183446))) (node (node (lf 1302673) (lf 179227241021511) (lf 3424567) (lf 1302673)) (node (lf 990879889489084556) (lf 123709622395033) (lf 3359091) (lf 990879889489084556)) (node (lf 1450121) (lf 23891607650) (lf 1450121) (lf 1450121)) (node (lf 499771) (lf 1007675) (lf 499771) (lf 499771))) (node (node (lf 1269911) (lf 876635) (lf 3375433) (lf 1269911)) (node (lf 12819095703) (lf 6510321693) (lf 3359103) (lf 12819095703)) (node (lf 7449600047) (lf 1908841) (lf 7449600047) (lf 7449600047)) (node (lf 69823216705591) (lf 141304358756543) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 14429905047) (lf 62128917192777) (lf 3359063) (lf 14429905047)) (node (lf 106113677910173) (lf 69825364418591) (lf 1884262) (lf 106113677910173)) (node (lf 12953460881) (lf 62129856929895) (lf 12953460881) (lf 12953460881)) (node (lf 105015911309471) (lf 3227907) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 40133852209157) (lf 1153027620231053472) (lf 3244315) (lf 40133852209157)) (node (lf 1270064574955225115) (lf 1540282755446259734) (lf 3359079) (lf 1270064574955225115)) (node (lf 1368103) (lf 123710025113761) (lf 1368103) (lf 1368103)) (node (lf 94905178124558541550665770) (lf 8892402629997261095088) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1187857) (lf 15436677319) (lf 3391803) (lf 1187857)) (node (lf 4228128799) (lf 123159866572952) (lf 3539315) (lf 4228128799)) (node (lf 3959775267) (lf 1892455) (lf 3959775267) (lf 3959775267)) (node (lf 4362575901) (lf 25502367804) (lf 4362575901) (lf 4362575901))) (node (node (lf 1946329093) (lf 1925339) (lf 3195211) (lf 1946329093)) (node (lf 35736342749213) (lf 761885) (lf 100065759117336) (lf 35736342749213)) (node (lf 16040452267) (lf 16175145191) (lf 16040452267) (lf 16040452267)) (node (lf 69823216672799) (lf 140754602934462) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 18143619768341) (lf 132506252353741) (lf 3539287) (lf 18143619768341)) (node (lf 123708011454623) (lf 140202833862875) (lf 123708011454623) (lf 123708011454623)) (node (lf 3959873587) (lf 69826438291503) (lf 3959873587) (lf 3959873587)) (node (lf 140200551833775) (lf 3416479) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 13490135177) (lf 598085) (lf 3359011) (lf 13490135177)) (node (lf 12550643867) (lf 122060287959238) (lf 3211631) (lf 12550643867)) (node (lf 1324114368627269666) (lf 9445746397716005126304) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12752216218) (lf 1007699) (lf 12752216218) (lf 12752216218))) (node (node (lf 9731940489) (lf 12101532530700077023300) (lf 3375425) (lf 9731940489)) (node (lf 4228112407) (lf 6107586587) (lf 3219847) (lf 4228112407)) (node (lf 128655344124075) (lf 13208337187768711561254) (lf 128655344124075) (lf 128655344124075)) (node (lf 35738356244527) (lf 2089087) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 47832447049751) (lf 6241755205) (lf 3244369) (lf 47832447049751)) (node (lf 53328528777241) (lf 121510666272924) (lf 1277980) (lf 53328528777241)) (node (lf 4362477615) (lf 7449960491) (lf 4362477615) (lf 4362477615)) (node (lf 106115691405471) (lf 141304358904001) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 31338296188949) (lf 712787) (lf 3342687) (lf 31338296188949)) (node (lf 106113677893777) (lf 140202699579551) (lf 106113677893777) (lf 106113677893777)) (node (lf 11437260579666835947558) (lf 140203907735783) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 35738356260921) (lf 3547567) (lf 35738356260921) (lf 35738356260921)))) (node (node (node (lf 1946263557) (lf 565253) (lf 3457325) (lf 1946263557)) (node (lf 85837127663781805736280084) (lf 122060220711062) (lf 3375473) (lf 85837127663781805736280084)) (node (lf 126456052433063) (lf 876643) (lf 126456052433063) (lf 126456052433063)) (node (lf 4362575931) (lf 1666398938913718322) (lf 4362575931) (lf 4362575931))) (node (node (lf 11879587985) (lf 8560226109437932765320) (lf 3547567) (lf 11879587985)) (node (lf 10805829783) (lf 53332555816989) (lf 3441021) (lf 10805829783)) (node (lf 4228259887) (lf 130857454854310) (lf 4228259887) (lf 4228259887)) (node (lf 69823350956087) (lf 1720444884831944766) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 100615985504407) (lf 15906480325) (lf 3424597) (lf 100615985504407)) (node (lf 35736342700049) (lf 69825498701911) (lf 1572928) (lf 35736342700049)) (node (lf 62126769446929) (lf 15906726059) (lf 62126769446929) (lf 62126769446929)) (node (lf 140200686117047) (lf 141304291655872) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 10330428900450345582600) (lf 186923151409172) (lf 3490145) (lf 10330428900450345582600)) (node (lf 123705863905425) (lf 1585320401457348688) (lf 123705863905425) (lf 123705863905425)) (node (lf 11437260579116744491030) (lf 1080995317913796782) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 11806208975238779568160) (lf 3244303) (lf 11806208975238779568160) (lf 11806208975238779568160))))) (node (node (node (node (lf 9592613174099549683717) (lf 106115624206496) (lf 3408153) (lf 9592613174099549683717)) (node (lf 1269787) (lf 1540282755446358086) (lf 3457381) (lf 1269787)) (node (lf 3422904355) (lf 123710025212113) (lf 3422904355) (lf 3422904355)) (node (lf 12282282134) (lf 141303419363537) (lf 12282282134) (lf 12282282134))) (node (node (lf 1433745) (lf 179227241136199) (lf 3506487) (lf 1433745)) (node (lf 120957017759898) (lf 123159866687688) (lf 3391859) (lf 120957017759898)) (node (lf 127555161342088) (lf 195720049868868) (lf 127555161342088) (lf 127555161342088)) (node (lf 4094124061) (lf 8523833403) (lf 4094124061) (lf 4094124061))) (node (node (lf 1261718) (lf 181426532859980) (lf 3408201) (lf 1261718)) (node (lf 14966841503) (lf 6510321693) (lf 3383707) (lf 14966841503)) (node (lf 16040468655) (lf 7584161895) (lf 16040468655) (lf 16040468655)) (node (lf 69823216705583) (lf 140203773386943) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 118209782210711) (lf 62128917192721) (lf 3408215) (lf 118209782210711)) (node (lf 123705863954589) (lf 12913153249393756520478) (lf 1966192) (lf 123705863954589)) (node (lf 16174817457) (lf 69826572574823) (lf 16174817457) (lf 16174817457)) (node (lf 140200551866551) (lf 3252619) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 40133852274697) (lf 1153027620231053472) (lf 3277083) (lf 40133852274697)) (node (lf 1270064576834289691) (lf 12617996332616565440534) (lf 3506535) (lf 1270064576834289691)) (node (lf 30239724199971) (lf 141302345490593) (lf 30239724199971) (lf 30239724199971)) (node (lf 94905178124558541550665754) (lf 9445818464106941382832) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 5435957261) (lf 15436792007) (lf 3440955) (lf 5435957261)) (node (lf 6375612447) (lf 6241869907) (lf 3252619) (lf 6375612447)) (node (lf 7181000739) (lf 61029808136231) (lf 7181000739) (lf 7181000739)) (node (lf 499741) (lf 208915397312572) (lf 499741) (lf 499741))) (node (node (lf 1237015) (lf 15705260236) (lf 3244363) (lf 1237015)) (node (lf 35736342749209) (lf 123709890977949) (lf 117657945423896) (lf 35736342749209)) (node (lf 12819226791) (lf 15638257865) (lf 12819226791) (lf 12819226791)) (node (lf 96114251522628260181950494) (lf 1153061708313116862) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 31337759301653) (lf 132506252353737) (lf 3211615) (lf 31337759301653)) (node (lf 88521223381137) (lf 140202833862871) (lf 88521223381137) (lf 88521223381137)) (node (lf 3691405347) (lf 13503521126143666995246) (lf 3691405347) (lf 3691405347)) (node (lf 140200551833759) (lf 3424517) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1155085) (lf 630853) (lf 3457315) (lf 1155085)) (node (lf 14698373275) (lf 122060287959190) (lf 3285391) (lf 14698373275)) (node (lf 12282355879) (lf 9445746397715736690848) (lf 12282355879) (lf 12282355879)) (node (lf 104466155389082) (lf 1007667) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 14026940557) (lf 12101532526851584983048) (lf 3408193) (lf 14026940557)) (node (lf 6375596055) (lf 14967070875) (lf 3375485) (lf 6375596055)) (node (lf 164930771091498) (lf 13208364209366475784230) (lf 164930771091498) (lf 164930771091498)) (node (lf 35738356244511) (lf 69826438225983) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 10671562903) (lf 5167947789) (lf 3342673) (lf 10671562903)) (node (lf 35736342732817) (lf 1826911) (lf 102266795671606) (lf 35736342732817)) (node (lf 62126769446959) (lf 7181459499) (lf 62126769446959) (lf 62126769446959)) (node (lf 140200686117051) (lf 141304358772929) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 31337759285257) (lf 745555) (lf 3375457) (lf 31337759285257)) (node (lf 123705863938193) (lf 1008928926708973726) (lf 123705863938193) (lf 123705863938193)) (node (lf 11437260579666835947542) (lf 132507192058031) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 35738356228145) (lf 3383707) (lf 35738356228145) (lf 35738356228145)))) (node (node (node (lf 5167620109) (lf 1671365) (lf 3522861) (lf 5167620109)) (node (lf 85837127663780156267462668) (lf 123709622509769) (lf 3408241) (lf 85837127663780156267462668)) (node (lf 1450151) (lf 811043) (lf 1450151) (lf 1450151)) (node (lf 35738222026781) (lf 1040507) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14027071633) (lf 8560262138234951729288) (lf 3211591) (lf 14027071633)) (node (lf 12819112095) (lf 761947) (lf 3473789) (lf 12819112095)) (node (lf 7449485359) (lf 1071984270166769830) (lf 7449485359) (lf 7449485359)) (node (lf 69823350956079) (lf 14093884496544365527102) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 118209782161559) (lf 15906611405) (lf 3473749) (lf 118209782161559)) (node (lf 53328528744465) (lf 53332690001951) (lf 1638472) (lf 53328528744465)) (node (lf 12953460911) (lf 16040943787) (lf 12953460911) (lf 12953460911)) (node (lf 140200686117039) (lf 141303352131776) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 87971199107208) (lf 186922480205844) (lf 3514795) (lf 87971199107208)) (node (lf 123708011454617) (lf 12986944728738600452128) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015642742935) (lf 1974385) (lf 105015642742935) (lf 105015642742935)) (node (lf 11806208975238779502624) (lf 3260687) (lf 11806208975238779502624) (lf 11806208975238779502624))))) (node (node (node (node (lf 1122313) (lf 140750441922736) (lf 3522841) (lf 1122313)) (node (lf 32437673631771) (lf 1540282755446358038) (lf 3506533) (lf 32437673631771)) (node (lf 6644129827) (lf 123710025212065) (lf 6644129827) (lf 6644129827)) (node (lf 35737953558553) (lf 141303419117745) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1433759) (lf 127008023060679) (lf 3522871) (lf 1433759)) (node (lf 2214846491) (lf 123159866687640) (lf 3424627) (lf 2214846491)) (node (lf 1400875) (lf 23891558468) (lf 1400875) (lf 1400875)) (node (lf 4362575901) (lf 8255266875) (lf 4362575901) (lf 4362575901))) (node (node (lf 1946361877) (lf 1794253) (lf 3490121) (lf 1946361877)) (node (lf 1318945) (lf 761933) (lf 3408255) (lf 1318945)) (node (lf 11745452199) (lf 7047274569) (lf 11745452199) (lf 11745452199)) (node (lf 69823216705567) (lf 140754603065566) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 963870386419859607) (lf 12396644407632368042000) (lf 3424599) (lf 963870386419859607)) (node (lf 106113677910169) (lf 12913288357932669026334) (lf 2080894) (lf 106113677910169)) (node (lf 16174686353) (lf 62129856897071) (lf 16174686353) (lf 16174686353)) (node (lf 140200551866543) (lf 3326211) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 10268844169) (lf 140750441808032) (lf 3522845) (lf 10268844169)) (node (lf 10671595675) (lf 122610110881943) (lf 3359083) (lf 10671595675)) (node (lf 56628540137507) (lf 9445746397716005191888) (lf 56628540137507) (lf 56628540137507)) (node (lf 94905178124558541550600218) (lf 9445818463007429755056) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 5435957257) (lf 1646665) (lf 3277119) (lf 5435957257)) (node (lf 4228112411) (lf 6241869851) (lf 3449251) (lf 4228112411)) (node (lf 7181131819) (lf 13208364209916567371846) (lf 7181131819) (lf 7181131819)) (node (lf 1564735) (lf 208915397312572) (lf 1564735) (lf 1564735))) (node (node (lf 30238650343447) (lf 5436448837) (lf 3342667) (lf 30238650343447)) (node (lf 18143888220177) (lf 123709890863261) (lf 1245208) (lf 18143888220177)) (node (lf 16040452263) (lf 16175145161) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405495) (lf 140203706269886) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 31338296188951) (lf 132505178546321) (lf 3277151) (lf 31338296188951)) (node (lf 106113677893785) (lf 123710025162911) (lf 106113677893785) (lf 106113677893785)) (node (lf 3959840803) (lf 132507192090855) (lf 3959840803) (lf 3959840803)) (node (lf 7084410014100092207262) (lf 3449251) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 1140957189) (lf 5167947781) (lf 3227943) (lf 1140957189)) (node (lf 981886983952629915) (lf 118761685827734) (lf 3309935) (lf 981886983952629915)) (node (lf 15503581351) (lf 9445746396616225063072) (lf 15503581351) (lf 15503581351)) (node (lf 12550750362) (lf 811091) (lf 12550750362) (lf 12550750362))) (node (node (lf 10805715081) (lf 8560262142083443769540) (lf 3506497) (lf 10805715081)) (node (lf 6375858207) (lf 1810525) (lf 3391869) (lf 6375858207)) (node (lf 164930771091468) (lf 131407143297191) (lf 164930771091468) (lf 164930771091468)) (node (lf 69823350956091) (lf 1720444884832075870) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 12282175639) (lf 14027432133) (lf 3375445) (lf 12282175639)) (node (lf 53328528777233) (lf 53332690034775) (lf 1490998) (lf 53328528777233)) (node (lf 4362477585) (lf 13355992209000575549482) (lf 4362477585) (lf 4362477585)) (node (lf 106115691372719) (lf 141303419248833) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 10330320810210796666888) (lf 6241804309) (lf 3408225) (lf 10330320810210796666888)) (node (lf 123708011454621) (lf 1144037465621479582) (lf 123708011454621) (lf 123708011454621)) (node (lf 11437233557518980268054) (lf 140203907735727) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 35738222010417) (lf 3162383) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 112710479126669) (lf 1630279) (lf 3359031) (lf 112710479126669)) (node (lf 85837127663781805736230924) (lf 123709622509721) (lf 3457393) (lf 85837127663781805736230924)) (node (lf 1368201) (lf 6913024035) (lf 1368201) (lf 1368201)) (node (lf 4362575931) (lf 1007723) (lf 4362575931) (lf 4362575931))) (node (node (lf 14027202705) (lf 8560262142083443769480) (lf 3227975) (lf 14027202705)) (node (lf 12819095707) (lf 6510321741) (lf 3506557) (lf 12819095707)) (node (lf 4228243499) (lf 127558852591782) (lf 4228243499) (lf 4228243499)) (node (lf 69823350956063) (lf 141304358887647) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 12282224791) (lf 15906480269) (lf 3490133) (lf 12282224791)) (node (lf 53330676293657) (lf 69825498701855) (lf 1753174) (lf 53330676293657)) (node (lf 16174686383) (lf 15906717900) (lf 16174686383) (lf 16174686383)) (node (lf 140200686117023) (lf 3187075) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 118757994471574) (lf 1531274456344330260) (lf 3375461) (lf 118757994471574)) (node (lf 123708011454609) (lf 1585320401457348640) (lf 123708011454609) (lf 123708011454609)) (node (lf 104465886920854) (lf 1657386792662138928) (lf 104465886920854) (lf 104465886920854)) (node (lf 11806208975238511067168) (lf 3293455) (lf 11806208975238511067168) (lf 11806208975238511067168))))))
set_option maxRecDepth 524288 in
private def p2212780 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdcc1a04425891a0a2a211c425084611a426485b48b7301442b78399050d16de1cb83268b6b0a1c1c9853c8b67058c10745b189e211922d7c0d104f6116403c448d88d212322d6c15903fa14041d54147828e04c22d5c0930325167e2b7859f0a3d057e0b3815e8b5309b412045a7872a0ee22d2c16d07c10fbe1f7851e8a3b14741d8449d8a6e12741bf45a389e612f41d543b785b60eda2d0c321072e09e22cdc275057a166c1d6459f88d2109229cc0630a71032604380c9013501ae160827305b615dc143806b05fd167624183288a070b0428145278a4e12ea2cdc4bb08b609e205ac0a9016a0bfa053c1b5014e07ea0d2c3a3034a142a053c0a70319153609e844a89eb0dc41e3444d889a0c741f244c583860ee225cc1db0305113e129844e8967076c0c0443184da0c4a06bc0d706010ae615c82fe84a3094412782808003113c000816f086110ee21d825384f6094c13e40ad819a06d40fd40ab815602b41dd41c7874a0b7c0e344b1835e08120e3c1c70775126e24d837e895f06f40df83ec87bf09a41ef8450895b000422a44ab88f21112254c3a5094f0d941dc44a587da10fc111431f86320cca084c12b063e04221a9c3530042125c1b644a189860ee2200c12909e908962008224893f09c41e88316892309c41e8838e88e70fa4239447d83ca0662238c0950325110618d844088630c74220400188620002010c4710041105e2568416887f12b421f443b896615321f0c4b307c10fc625883f0800b10ec002441d88761072209c4af08250f9e25783e687ff12e41ff442b897210aa234c47d08d1111e23e844687f712841fd43f789420fda247c4a1093d0d5e262835682131314084439b89520e6a20ac4ab0735104e253839a87ff12941cd4357891e0d5a1fdc49106ad0426209810887ef1054084402187fe00821f8c3f700410fb61fd8020800b0fc400243e787da0012000c3e7000113de0d084f68aaf067c2ab4585869e16122c3c34b0b0d16660a3811a8b13052c2c44597844e0ce228fc27300a20a1a1fec3fd00410916122851f08d90f861f0800088531314214449380c6060a220c4c50881102e026810b02ed0f8e045800107c6102a225c24506da112c259849280cb01940c1459585da0f3a2c9c01301050b8e17182e10a411046208802084630bec118828488230fdc258841089d713142754495873a0eb214cc22705310ff624a83fc85a702641694591844e0a4a2c7c05905291506139827a8a63060c0c0805b0a81075e0ec81d7005105760b1815c83db07ac0f6802888bf117c29883b08b1b0eb41c982788b1709cc144458986ba04c22c3c11706ea0cea2c2c1670b070044092458189760ea22bfc39d077512de009812488cf013414443ef85fe0fbc233425784ae12da297c2c50759113e2278244829b06140c1814d0a5d15f608a81808af7047c0bf45798aee15541d64577858209ea2bac39304f5013e02784f48ae7042c0c245638426158a2b8c3af0aaa09ea2b7c05102e915b611083328a67101c190448581a60c02203c53309090fce1f9840687f30fe4010456b84d215a6010845109620fda201c0d1008e100a2b3c2630601143e0318184889b113412244598a1e11622b2c27304f1158e18c832085fb0b5417e452d842614b22a3c05d030504ce0a381328a1303a428444638a8e0eaa217c4c508c5073601081cd07fa1254217436f86de0ce2286c1bb03f11126286842882bf057c0144161869e0e3a0a2c16902c200a201dc03b028a00a21efc3df089209122b0c1730222043c27a455f81820ad417b455d84e60a1a2adc3a5031515661ca83ba829f053c0a281248aaf0e8c0d883ad0a0207f22aac4bb08b712bc22d41e38122078c0c94553829a04922a8c275057a09fa2a7c2270535153622582448a97079c0f4802887eb0bb41e541d387ea10a40c641d183a2074a29ec2db077502e605c8193032e02f429e454983ca060a2a3c3bb0a8b130c25a454385820c022a0c115005114fe0af81248a7b0524014453b83da060a29cc227052d14de1ce83aa8a6b0e4c1d6441b826e106c1d54533894212f20e9c1d30051120608a84808a6311f425f452f817a00a2240c1d702fd103e1f9840e883712f4250841a82bb05740144479897212021f5c1d50325095e1f58477060108f611f823d04ae08721f7c3ef08f114b6139827c8a57089c19f44098966102220cc4b9083114a6136823e890712bc241452787de116c14045258542137a291c1650719107e2618474880705d403c841f098a100a290c021048a0fe428fc4b30895147628082008a3710dc23dc47d08f5146617f84b7097211da24ec4ff0939126e261849a884f0fcc21345178586036417f44c3898a130a28ac4c9084712bc211451382320cfa288c4c9095e119a287c4b90809128e1cd83ad0946143626284b48a170b2c1d6450981f600a2220c4a30735100622083e980420fa4200450782ce003c092450381be140a282c50103f5140e0fd83ad0a0310d427fc4b9096d13f6138831289f711fc245c4c5091513e6262841e89ef027c04d801b010e13d6000802107c212cc1fc43e580020f8e1f283e289e71284242443987e610e2278c4b908b113be000824507c612b422644ed84e2059c1c644eb883e05d2072c0f501ca00a2274c05105110aee15d82d705fd) (ReplayFast.packedGroup 6 0x84c257832b073a11d40d484b5098212ec23884c3083a120c0a883b9064e0b1c18d844b0a9a050409a44af873a0d240d48528888f03c4041406f803a133c271850109ba004c0a684af09ca0c641a78447042201bc23a453b82b20dfa18fc48b0ae60c7a268c4cf09a2176c27145298426168c19442c98592085413c450b834e03540ab81fc89a3133c0a6850109a113561a7852889a3137415180130c0d131e26483aa895f0e7425384c7093713fc23a41f5868a07d20fbc1ab0a1507d61ce849d03ee126a0dfc2730b5906f60d48537096a10bc261858b0bd60ee2082c2bd075900760f981f5037605341ce84cf0a76135429b84c10836107400a8135003a1344078855e803b0e740df81bd0596006c00e8019095e0f9418e812d020a148413a84a28a77133c0d785108a370acc046451180ae060a266c39d09fe0eaa0a6c14d09c1132e06d83f8895705ac26c414d876607c40a64455827204f4255441f8a221562127c063052905360a68455049e06bc0dd81f3083e135c22f84958926137a20fc4cb0062124c266424f8a36037c1ce82c10352107c059849505be130425f843908f607f40a98157049d146e0a684ce88ab053422a81af0376135c249853a88ab146c267424f87d21154160839d0602093c134852f8426074e0e983a8849f093c2c0451b873a06a42814127824e04d2275c39509d5093e12781508a0b0b2c282443d842a0a020a6c14d09cd088e2c5843d044505360a684e0842f085c025827e87b716942b041d389760546241845b0b6e09e20a6c14d07b6136c0a884d703a606ec1ce81ab0ba214bc16a84b5098614f42c784de8103004c02c808082a3159c26b84db0c0a06ec06c82c309ba0e740d5851b0a5e139425a84c10976084c26184390b3a095c1dc81fd068605422b3c4db03a7135c0e9853b8b82137a0e9c4d303760e740d4825900b211d426c8045096a05ac0e9451b82b2159c28d81fc8a0b06ac282849484b3016412c403f88ba0e4401f44d5837606dc26a414d8c12003c29d8057029a01fa304c53b0c0f015c0404333869e181a145c42f05160cca212c56d04421092303c26f047d00de02e808100fe00dc0a642b985b20ae229dc4e70a761382199c4c3066514ee26d85db0a76181629285c1835200c229dc22b0a760a92199c42f09160a141c98397077617041994603801e18022edc1190b35174606c85da82a30d840a885d08abf024c050453b80c601142af85f484b3024c022405b80b614ea0dcc2590499039e07c80e7005105560dc815503f11806076807c80cb00a40f680648a6307b429845eb843e17aa2ffc29d062917f61b985d28b230a742c842f383da0f2c1e482f30bf70ddc01445f984560a4a2e0c10b035e05fa2d7c0430325108e14e8538807f13cc1904039807200fc092426585b6108a06bc26501ad0d0608c83408b5b088414245a9842609e42aa83a885170134145459b80ae0612280c475099312ec2418148871305ac1c4446988d20784014443f8352132428085368823139c27083d109c90e260e1817284b30e3412c8388876f0b04140436582ca08120e9c08503a50c9610985a081c3104407042fb801e01f2118c047064902ce0d485ac80630b041ce83ad096a130c1db842f04e60b6c14284bb08b609e425f847b046214f40a1855d01660bfc17d803107da10fc111824f07e211441b282688ac7056c2e04487868e158a12bc1ab04ad06460b7819088e30e842cd410982de042205cc023017106461d1812b0321111e15185a8882b15bc2138414864b0b2c2d74323844209cc18c834704260c9423f8487085e111c1448235009a001c04040678186019a0a4c319068e0c8a04ac095049611c40a481968bef073c0c0452b82320d34295454583ae019401441e1822a07840c044a98a8a12a218fc347063d176e0d585da8beb018c14d456d868e0c642b64469830a030c0c0439b88d20e6a2f9c3a3034617ba2f8c2730596011c2b845bd88d2121a131c2630be116861d784bb08b6120c2d04563858216f42b14257858a036412b458d89e213fc2c645f181a60b1412b447d808611f20f5c11503d606022f7c5a30bc517b608c81848bd306f41b583b888bf0b6c0364073808e0b2c22f827a80df12ec241832680db09cc036807300de17a42bb4475835214da036c2c105fe11d423b842f09e21574036854084b708ec10ec25b043917ae1b0833c8b9317242f145e98b621572203c4070bc505260a481308bcf09cc02382cb035a15c22f2c3770791178e18c83450645177e0eb85df005117860b581c302f50cc618c83450661177e02f818289430bac1e5449d873a0d9429b849d096a07d425045dd859615022edc2c50a3114be1ce852e8bb306840c6427d84fa0e5c190444d863611322ebc395075502ee04180bb0101175608c81808ba70bb41e883c68ba309841c645cf869e0e322e6c0110475095e12b83b08b97054409245c9880e14da29ac4ff09e20b0429a85768b8f037c2e2c2c105fd14561cc8288883f0eec20f82fe89570ee428a817887c301241f0449b894e0d9424d4233864212ac11945c3818e081216bc2dd05ae1482147c3cb051e060a2e0c1550a420e7e1cf83aa8af309cc16085788a3314641d645bf886a13fc1d845bd880e0ec22ddc537037614122dac211064113260d481f8891b)) (q (ReplayFast.packedGroup 6 0x4273401f849a060c014804d008608c426980e5059e007c051402d805e13640d881b5036606bc26c83a3033e000426b80db09a6034402381a50596130425d84bf081e116c23d809f0136150404480b709c202b418082e9005a11ca05bc0b709bd036e26b84d90746067c0f8806901b6138406f82c10a320eb416a84b509760f2c1e7842f08b60f741c2838306e6138c249818309be0a9c116804d04e60a2413c8221042208dc26e40db89ae02be26c83a3033e000403480b709be036c0ac83ab096a12f4217848f030601342ae82d5079e0d8405740db85f2104427283cb079212841bb837105e20394126802904d60b3c00f8317055200860af8020816f0be4141813902260d840ac83ab097a123c057c37f0baa0d14271409d8746067c1d584bb08b6130420e80db037a04d41d1812f02560f8404e402f835206bc01780d1021d00be0c481af000202bc0c380cb021e011c16581110a6a02b42028477016e0c040c1804d00ee00bc0e68143027e0b2c023853508ee0c04056813b00020b2c02383b100e612ec25e8393072e09d422d83fb05d209441224111800206bc05780cb021e044409dc27300e504460d784e70a92060409c811100860662088c35d028d032e0c384d6815f044416580470196055c08882cb03120ec409d82cb008e1304207809b015e0fe4204851b00e504e6270859509bd044e20883f509bd04460d7810f8b56134a081c10302ed041620883c88197080421a84f109fe15d40fb40ad8a6a11dc2e240a9809e0e7c0538520813b02741298520814f0b1c1d8404f87420412020c16f0256156a010c011008100760b981750222043c0274003853a100c02884de800305340548283015a000426b8003030e112c1ce81a9014e14dc21f8153019a036c0de84b5098212ec1f484c30872116c24c83b90196090c15e827506da0c64251816d0b4a0f840894001815a008414e828308961394001853909c60c64000801d09a6064426c819f00020e740018537087e054c260843903f6032c0de82bd04ea04e2089c21b0aa102b60d781bb0926135a054c4df000202b426b800300a206ec0d48537022612d427c846901520cb40bc40ad8002112c27280210006063c00e84d3032213640cf80010006007426f839d0a6e10fc0a984b5098212ec0ab8429098610e422d857f03f602b417081bd07d204f4204808a832307840f180290b0a024c2d5817d0089063e0d781b7030616bc26c413d84e6063c0c8812f07c2113a09cc571094605bc1f040d580a20b6c132856f083e16e2065c39d0a0607ec0fc80cd01b6054c1fe846f05ca118a04ec2bd04ea15c2010c0030042138406f809d09ae061c053402189ba027426b82f90376000c0c3839d035211d40538447087e12d406680db02a6130c01083fd0afe0ee424b846f0a02044c1b6824305c9027626e809d01aa032a070c3190b69035622681f481970e7426e822908ea12d425d84c309060ee41b081490682138a04ec4dd035e12540d785d509c60d1c18c822108ea12d4245809d051502a602884f9085e14542b740a7835216ea04ec3b5065d000e00184d9033e134426b816b073a053417c8001082e0274054843f08ea16ec0ab8153099a12d407084350852029a054c19f02d60e74000844b0a0a07dc06580d5096a130427c8429098610e41c4855b0772143409c8352813b134426b84cf029a105c10b84d303fe0b8a001c4d109ae105c001408d859a0932001c189029a0be400082590656000c0d4843f08ea16ec0ab8153096a038427c84c30151000e1ce814d05f2000422581ab0a0a0b2c0fb80cb01aa12d426084bb098610e4207845b07720eec286813d07fa00841fc846f081a125c1b6824306a20b9413984a30b4a0234025827f0006027212cc4cf089613940a684e3042e134c12c822d0a02137400982a309a9085e1ce84cf029a000428282cb03ee032c06a84b5097613e4261845b07720eec2f4836905aa085c26f829f0b1d0b8e28084dc842f0fe413983db042e0b8a201c187080511a627c84c30b4e15ba233c29d045511562d482c703e5113608c850e815302a4055839502e90cce008833285f703e417d44238b4a05d203cc0d1008e01e20ffc2a30845056e06d815b03fd112e0008447037606bc26b85d509c606a42e4444782b210fa211c013088d105e0dd81af099e144426b431f84e614b412784568227044c06685ba849f08842178467063d07ce109834904fa0c84024844c837b0334265411380a206ec1ce843f08ea11540ab84b507da13e420b856f02f205b4089401d81a21412000c01d03e613941ce818709ae00041a58119030206140d7804d0a1e06f426f400183ea0074271814d03e6139426e826d069e0c641ce818709ae11d425a84bb0986120c2f48327042a086c000408f80be023c02240018422130c26e84e3073a108c0d783b907760da416a8001053a093a000c21109ba0e7426f822d04e60b84171823b000200ac08f846909b1108e0c08493023e08b411d41f58a02138a0f9c01d095e13740c384d7029a07cc2718119069a108c0c2851309be013410f858b093611920f9c34503ea07cc24e431b869214a2037c213075612ec22d848304f9007600e806f099e05341ce831b09ba0a8c1a68013088e134c0fb81ab098210e404180c70a1207f408b85ca8637) (ReplayFast.packedGroup 6 0x138a081c34d09c503e6195859881eb0cac08d40e5867a138a06fc33b09c5037619f84e281ab0ce427140cf86e6138a066c32b0459032e195822a8187084c16085a9007f00fc13c40b788fe178a059c2bd016d02b61d180ac816313e40bd40af8412083c0b481d0815b068c1d540a9819e027a053c0870319028e1618484813b083c10481d902b9026e241807a811b063422483aa80f70d24190405980b20a5a027c2c5009d01e6107820701f2074203ac3a5031a156c043840080e315b427d814880df04dc12a832880cb0e94262406385820e7416d827301aa01441f7851f0396072406e846b08ca0fe421384f10aee012405140538a660ea2027c1ad076100e6137838c805f06042c281ec805b07140c5814107710086123801f84960d7a00ec05500f90036143828500a61292005c1190919000e0d4800109ce00b400584e50006138406f82c10762130421c815903f9000e001800b09ca032c016800d04e6056400e81e509b20e8c1d580b30982033420e809c803b000c00680cb04e601cc269810f015d003617c80030016139406581eb005a000426f80650056003424a81e509b20e8c1d5801d097612f426e8483091e14ac2718319068a0c840818215016614ec1c08267019a0d9c2b4400d85da000c065800b09ca0fd41e381e509b20e8c1d584bd091e0034271859109ba00761a48213075612ec241845b00de11c42d0827708a900361b084e5068a14ea005c003005a0df400584e101be0b0400684df04e60ec426084bb097e10e422d847b03fa09e42e3830102a6055c10a821305ba15aa006c0030016138416080df06fa032c0f5806900ca113401584e3001a124c0f283c309b2007c1d1822f0b0a0eb408584b5097612fc23d810902a20c0410a821b095a09a2006c003019607ac22684e30632019400584e10582037c034801d03ca13641d18519075a0b5425a84bf078e122c23d83610602098400f8585001a042c10f8334803f0aac2fc401d8006032c0f5806500161384160818307960a3c14882d50666171c26e847704261632005c0cb07a200bc0118271001600742718119007100761398283065608b400684dd04420d1c109831f049e01d42218234801b059c00880bd069e096a005c4df05da17f4031800a8007003401684e5003a000c2ea81e509b20e8c1d584c1087205640fc40038006137c016814309ad007600684e5003a178c271400d818600341a5804f09ae0f44006837309da00ba006c04f09ae00bc01283d100e2011c269801f09ea003200fc071008e134c001804f09ae00bc1e8806905d6007c1e281e509b20e8c08380f5004a0f44010813f056e0c9426e401f805e008c01284df04e60be41be8001020a0dc400f40718006013c26b802f004a137c13983d100e213d41e5800d03ca134c26c82cb074615c2038c003009e135c0178023004a137c13982eb00e20dc41e2801e80e3000c26f84e305aa02b426e804f09ae00bc1e8813e809f000c26f802d026a134c00082f90162136403882d50b3e147c23284ff07a20bc402780f5004a0e540348021056e0eba038c3d109ea0f1c1e58377001a152a027c0290a961792001c0c305da000c272801d009e138c2c884dd04260d24238832107220e5c1d5855508a9013e00184e50bc600760168489090610e425d813a80070074001802d09c2140c1d184d903ca124a00ec00307a20bb427a85d306ee0bcc00684d3059617f41fa801d053a01ea00ec0470456137414d8213009a01e4140400d81ca026c04684fc800704e427082ed00060a0c006832b0b22135c27284dd005a084c1a48471003a10d422281fb02aa056c0668225015208d425d84bd00e213cc22d827c803b13c423c84ff014e07ca006c00305da00b426b84e309ca0d1418c800d053a0a54026801d03f607e40aa80cd037a013c25a84bb09f2120c211821b06410076219843509f213fc2eb8174801b138c11584dd05360524263804d09d611fa001c0c30bfa00341e8837d0506135c00e8002818704e4270400d87a2174c1fa83770186003407284d281870ddc17683d104560a6c06180290222134a068c0470bb900e61b9834b02be00e41c640bd84de058203cc45900f100be0f6802e80f70a540be858480170a6c23382948007137c26b84d902d60b2c27282f9008e0344016800103e2044c2e985fd06ee138c00181ef04f602f422b8461001a13e41f984dd001601ea00ec01d09be04d613980510461007616584e5008e034401683f50bfa152c271800304f61184207809f0596011c13d845709f200ac2b8839500360072001c2ed005a0e6409a8403045601340018294826b00b41cc829b009a100a04ec09d025204d2010c13d05d60bc4014815f04e2127c154813f069e00841b8849104be09320a3c2bf087900361e8826d05da17fa005c00d00160072058c3a304e601440b581750b3e1054210842b09e2062c058818c828705640fc8433086a13e427f85d70add041e1a184ec81630ac40588355020e0b9c23683e1087504fe1a784ec827b10c41548310827707ec0fc80cd009d04e601680df058216fc0fd411181ca13f4166809b06e20932027c0a7009e158a081c1590821036e1ae814b06f502de13a827a815b14b42d881be81470f842d2810307fd026e07282cf09f900be1e883cb07920bc42fd402d805a))) (q (q (ReplayFast.packedGroup 6 0x46c2c28028834303bc107412785420332047c273024e0c74047405f8386017a0a1c15f0b9d04060a181848133026408040a18142134a052c0a509a5038e07184d281e703cc26940ed81da134a077c0ef09a5024604884d28127024c269419d876607ba0cdc3cf09cd06361e384e6830f0f2c27341858792139a0c1c3cd09cd06060c384e682e705cc273417d83ce139a0bcc1e909cd05b60ef84e682cf077427341118222139a0b0c1d509cd050e1bb84e6819f033c27341418782139a09bc3bf09cd04d61e984e680bb068402e41078346041a007c3a1001d00860d08020814f0674053409f8586027a03dc1bb00f500e60b38038822f041408b4133820612da053c1b5014d04a60be84e6813f011c069809e811705e4273402d805a022c0c6403582ca00d2054c16b004202a40f8405980b2137a093c16b0825048e0d184d882430df40ba81090821043626f84dd0442043208ac12b025e13ba02ec18b0bb204a402e410d86320d1c10982328213000426d4107874612ec1d740fb85820ec207bc2c10a5d03c607884d281eb010c0cb40db883a049a057c0f709a500e61a78038804705d40578022819706a41d840c1874e110205fc10d07ed022e045840907f102be0e880ff015d02f607a8124813b149c1d7409b87360a1203dc1a500f5023e02883e1044502260e183bc80e706b4039407b81d2072a03ac2c1075101c6109839d0b520ea41cb809b097501be139821304f201ec2d4405b8016135a02bc2b501820732006c2d7001900de0ae8123003900d60ba802b81fa083a011c1750412081c07581448043006c00c816b00e9003e007818d055e0acc251400f885a10a420984b5055a0eba005c00b006a016c08a800f0402008401a805b022a003c1008037034601ba010c0570139003e02d800b001e008426f80cd0216047c090807109ba07ac11e40218042139c01184d9074a00d40fa802b0016016c0858493034614dc18c81af096a12ec26181090906071c2bf83b9064e0b641b5836907da148410c83e4804700d40e78492804300d40ed8493019602fc16a8023006a12e4026803700b604540ed80890016042c26f8043039a0fac1258133011e13941e98021084a02f426e40cb806a016c08a85de817f00d40ed81f7006a002c0ed84e501b6023e005808f012f17cc26c408f88fa1522044c17304020832037c205039e136202fc4a90159015e0b9817500ae139a02dc0350a1e137c00584b309ce17dc0c0818509b2075c02681a302aa13742c280578b921392017c02f099d00de01a815d023a017a01ac4db001e000e00184ce8017003c267800b005f000c26d400b805e002c26e402f820e040c0c081d903ae05742c1400b801600d426c814103b6139c1d281a30635002e27281070a1e00dc26d800109ce002c0178228806f04140b082290269003e00784e5006e041c0828088806f003c272806f09ba0d3c0448115006e0a0c066816909b60004273805b02be00a4137814d00ae08740fd818280df003c0378037050608bc0f6832280df139401b8283019a021c26e806f030a01340aa408982d2136c00084e70a0e14c2043c34f010d01be0858071006d003e044816909b6136400084e7006e14c400780570b36060c08381af00ae1804269859b0216066c0ac834500fa031c07d81fd086610d421b848b0212106423c847b066204dc03782bb06c6006c277408982d2136c000816d09cd021e00981bb03fd012e1f2804b09ed017604480870a4100de26f805d006e0a8404780cb0285023e26f80970a1e04540474037806e137a04bc54709bd023e01b81bf00ba023c02285f5017e0ad40f08549012d036e06d83ce8457149426e40e981f603a4014422782ae054c1f6417f8376164a073c0e700f900d608385f6806700d4019823a822f045c29f416980ae05a2047c0570c06023c014405f83b2017c0bf422581d6063c0e54217840e082405c815c842b081c10480eb02b9080607580ff005107fe0d2823e83e70d3c0f941fb871e0f041c541f982be0e320f0c2b503c107de1e98165040d07d62a281d70af907ce0d2838e83e3068403a406388be018a046c3a3011900b61d2802c80b30a8402c41ef85f20f620f6c2f9054907ae17c82a682030be408041e585f20b420f1c2f907b9078617c82f6839b0be417a41cb862a13820e4c31309c1071618784e081f703ec27040ff81fe1382074c0e909c103ae07584e081fb03f427041bf853e13820dec29d09c106ee15184e0836f0c2427041b3861613820d2c26d09c1067e18384e083230c14270418f85de13820c4c30d09c1061e17884e082fb0bac270417985da1382078c0f109c105de18184e082eb0f5c270417387aa138207bc0f709c105be08c80dc80f711741c884f300f505b602b854880f3059403c416989020bec07381d70af601f20b0c1070b0a075c0a0405982320162072c10501c901d6020807482b707440c941558442162c2de814880eb068403a40ab85be02ac17f414d869e09bc2e640c3872a0e642b8405385820d2410980c307260e5c02940db8656036a005c00b09c5052e1b784e2828717b427141418baa138a09fc29909c504f62a784e28277165c27141398b0e138a09ac51309c5045e08b84e282370cdc2714119844e138a089c37509c504461bc84e2820f046427141058696) (ReplayFast.packedGroup 6 0xe74009803100b203dc26e4013800600c424384df0456020426e400d8006000426d80ef00060e740b4816506ca12c403a80f7096a1374261834f002614f4017805880070054015802509ca007400184cf035a013c13184c1097612fc26e83f308b611ec081800784c6137406982c5008e150c06885c50502098426f82d50422046409e80070475000e00e802509ca016c0158003002a014c00684dd09b20164009816103260a0c021805703360444073400d8056013c25f847b0976116c25a842f085205ac1d182c5002a014c26e805904e6035c16480c1001a070402e401d804a139400180150056016c02984dd0206009c2678033003a04ec06a84df043e09cc03684e905aa11940cd84ff02c202b426c401d803a139402984dd00b604440a08137021e136409183a3015a12d425d842f0076040c014403389ca016c160805309ba00cc081803903360b5409d80df09be04742e183ee8073139400e805b0582014c26e8033026e043c01c402982320a6c06e8061023a067c014403980a6137402d84d902460e8c056816b096a12ec27c842f007200ee26f808f0af100e6081805b02320a6c20580dc8067040c00e81af02c2059c10184d902460e8c056816b011a074c25a8085042213e4050803300de046426f402780060094272802b00a6137402d801501de01ec009807d09b200dc02680ad02d604cc10284b5021606bc05840258006005409a80cf020a05941c680c5007a083a00ac0030056005427280250be613640b0810e803b00740b1815d02ce038c1044015800604d400a84d902c2085a00ac02b00060c6400a84cf00b604d40b2801d035a0b1406983a3075e130420784bf08f612ec22d84b5008e020c05983b7013e051c06484dd04360064013811500fe0d841ab81c10a41009e0b28135069e00e41c6816704c20bf40c1401d840e083c0798166802b00ac0018015003a139402984dc803b04d403b807909ba06b416284d9074613241d74015803a13940158003002a0096203804e803b000c009816902ca04d41a7802f040d00560b4801301de0054272807b012d00560b28135069e00bc10640038006136a003c04d000d000e00a802b0006137401d84bb058a084c0a84003800600740ac802b06fa00540d380d903c600ec26084bf087211ec0fe81af030e0b5428b401d8056005401d84bf08f612ec22d84c1081e10e425a842f08520b1402d84e5045e069c06c804b09b2007401280cf00b209cc28b8257007e0b2416a819b035e07f428581530ad50096272834f002600940af83870176015429282110ac9009600584e5069e004c09280bd005e03e4012802703320264021807c803b005401580d900b60b1401d84b508521304207804b09b2004c272834f0016022c08080bd02be02e400e408b819e03d408b80390345012e0d383a30aae05ac0d8818b014e054c0ab812b0096089a02ac241024e08ea017c55301790056017802b002a136c16080cb096a13e402d81a909ca01ec26c81b102d60e8c04680f7010a13740228013069e013402a815f024a042c0bd407b812a024c0c9819702f205f40988029049203b40f28086802b016c26d81a902b200ac03d84d9036205ac16083a3011a155c20d8085018e0054050407b81f6024c26080db032d00fe05a82dd0ab900ee16281ab076100ae01f8173005601ec01d81828107011c1658213013900ee104820701d600ea03fc16b0746011c1658107075e116c25a8429031604bc21e805c805700fc015807b011601fc1d184df0bce00fc0c0815d02e602bc105407f82e6085c26c407b807e05cc07f8166805700fc0c08173099e0574015406f835e0584255856e807f136c001803f011606fc2c7403f8016136c0d4806f09ca104426b807f059600fc03d84dc807f137c117803f013608a41a18347030204a4067814b02be06e203fc4df04e603c40bf84dd045201fc041809b056e0724130810d0309026e01f83470309020e16a8181036e05dc0af808709b205ac1d180830632088404d4083819e04141c6407f810601fc0268155019e047c072406f89b606a40ac84df09ae09cc05282cb019601bc25a84c10976137421784390906004c066817f018e03a40fe81af01c20d0c0a7819a81c3032c25e848f0a760d840cd40cd802606ec16a817f018e06cc28e81fd02e20a3410f823f04720d0c0708102814b0df40d480f102fe1374090803f056e021c26c83a30635021e04980a4803f069400f81f280f7069404380cd00f6044c0a141b581e205fa01fc273042600fc192407b804e01ea0d1c179005104060be8100803f007c0e2407b830201ea048c09102b905b60b281b480ef04d40778209041e05b40a24007800e01da0cfc0f3040906360ad8091005103fe07f85b2818b059c0624185819e0632090c4e50692137207ac0cf0309031606781350309007e12e8121034609341ac835b038e007c062818d033e05dc01780f500fd031626c80c5034a068c00f81c704ba09341ac81210286009c0c0807b005d031615b81a3003e136c0d483a3075e12ec24181c704ba09341ac812109ba052406241c7803e04220d1c24b0345007e0ba825d02ca06d400f82d2836b02bc107416782da059c0144191869e06940ba8522818b04140c68185032203140fc41a384ba0d7a08dc4df099e0e742f841138226)) (q (ReplayFast.packedGroup 4 0x136400a8093008a019c0c94015820606f408c816f023e08f2009c003073a02b40e184b509f2130c1dc836101be04ec08584df00a21782008c0030002136c002839d00be136400884c3094e06bc25880910325004605b8004801f000c00084db000a0e7403a84bf08f612ec22d84b5098610bc1be819d00b600340818011099e01ac26f811901ba04ec08e8361001e019426c40118006000426d80ef006e0682006c4bb0906178c002c4e5000a13740088003073a004c0d68082800b00140d2800d02ea00440348003073a004c0d682cb02360ebc0de8225096a0514261805b003e064416a802306c2022426c4013800a00340ba816c802300342678005006900360848002800b139402d8003000a06b429b84bf08f612ec22d84c1081e12d426184bd058a003426780d3073a011c0398083013e028c15c80ab0186051c1cb801b003209a41ef845308a20f941f8812d017d0016001800109b60e7400684cf00b60b0403a8063096a130425d84bf09be10a4261848308f602ac002810503a603dc09c821109ba04ec08c8361029a01940c684d8800b0594005805b0632052426e834f000a024c0c9815b002200ba007c20f040e03cc0e8400580060e7426c812302d6070c046800f008200b41f1821b0092002400b8004801b1394001800d035a) (q (ReplayFast.packedGroup 3 0xc1ce8001035a0c6a000c005000e1374001805304260df4090800109b602bc038859d056e12ec29b80870245001e0058003073a06b41d584b50986000426d805b000e0034081800f099e179c26f81bd0232002426c8011035e004c0ae818f027e04ec02185890329004e00084db035e08542588189052500461ce83b906c204ea004c0470596000c1ce81ad0756130420784b5085212ec0e180a900fe008410d800907cd003e07e817e801b000c1ce85ef0009001e001839d000a002c0d683ab097e11ec25d845b09820fcc018800d0206001c02c84ce8017000c00084db001e02bc02d800b036a133c00881030026) (ReplayFast.packedGroup 0 0x2800709ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2212780 : (runProg 5 (evenMask 217) (s2212780,get4 s2212780 0) p2212780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h60 h64 h82 h84 h90 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u22 := (R (R (R Z4014 u60 60) u86 86) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z387 73)
  have u54 := (R u62 (R u50 (R u22 Z2771 22) 50) 62)
  have good : Claims4 f s2212780 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R Z1632 u64 64),Z3390,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3776,(R (R Z596 u74 74) u92 92)⟩,⟨Z808,(R (R Z2461 u44 44) u64 64),Z808,Z808⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2885 u54 54) u64 64),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1773,Z3574,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z699 u74 74) u94 94),Z2258,Z3830,(R (R Z699 u74 74) u94 94)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R u50 Z2562 50) u54 54) u58 58),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u22 Z1508 22),(R u62 (R u57 Z3111 57) 62),(R u22 Z1508 22),(R u22 Z1508 22)⟩⟩,⟨⟨Z386,Z1870,Z3651,Z386⟩,⟨(R u71 Z746 71),(R u62 (R u42 Z2341 42) 62),Z3879,(R u71 Z746 71)⟩,⟨(R u7 Z1145 7),(R (R Z2646 u113 113) u123 123),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1564,Z3246,Z1564,Z1564⟩⟩,⟨⟨(R u73 Z532 73),Z2011,Z3715,(R u73 Z532 73)⟩,⟨Z780,Z2394,(R (R Z4150 u60 60) u124 124),Z780⟩,⟨Z1217,Z2806,Z1217,Z1217⟩,⟨Z1590,Z3319,Z1590,Z1590⟩⟩⟩,⟨⟨⟨Z152,(R (R Z1655 u92 92) u94 94),Z3443,Z152⟩,⟨Z609,(R (R Z2194 u44 44) u59 59),Z3783,Z609⟩,⟨(R Z833 u18 18),Z2466,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1447,Z2907,Z1447,Z1447⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3589,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z710 7),(R (R Z2273 u106 106) u124 124),Z3840,(R u7 Z710 7)⟩,⟨(R u22 Z1025 22),(R (R (R u50 (R Z2567 u18 18) 50) u54 54) u58 58),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩⟩,⟨⟨(R u42 Z455 42),(R u101 Z1892 101),Z3661,(R u42 Z455 42)⟩,⟨Z759,(R u42 Z2347 42),Z3883,Z759⟩,⟨(R u71 Z1169 71),(R u50 Z2659 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1571,(R (R Z3259 u123 123) u125 125),Z1571,Z1571⟩⟩,⟨⟨Z546,(R Z2034 u39 39),Z3722,Z546⟩,⟨Z791,(R Z2408 u39 39),Z791,Z791⟩,⟨Z1228,Z2817,Z1228,Z1228⟩,⟨Z1595,Z3328,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1712,Z3469,(R u84 Z186 84)⟩,⟨Z628,Z2214,Z3806,Z628⟩,⟨Z935,Z2484,Z935,Z935⟩,⟨Z1473,(R u57 Z2923 57),Z1473,Z1473⟩⟩,⟨⟨(R u7 Z343 7),Z1819,Z3613,(R u7 Z343 7)⟩,⟨(R u7 Z720 7),(R u37 Z2291 37),Z3866,(R u7 Z720 7)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z2616 u59 59),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1554,(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),Z1554,Z1554⟩⟩,⟨⟨Z503,(R u37 Z1907 37),Z3689,Z503⟩,⟨Z770,(R (R Z2376 u106 106) u126 126),Z3963,Z770⟩,⟨Z1182,(R u37 Z2712 37),Z1182,Z1182⟩,⟨Z1581,Z3298,Z1581,Z1581⟩⟩,⟨⟨Z557,Z2057,Z3756,Z557⟩,⟨Z797,Z2418,Z797,Z797⟩,⟨Z1347,Z2834,Z1347,Z1347⟩,⟨Z1606,Z3338,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),(R u50 Z1731 50),Z3528,(R u22 Z261 22)⟩,⟨Z652,(R Z2221 u123 123),Z3825,Z652⟩,⟨(R u84 Z952 84),(R u57 (R u50 Z2490 50) 57),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1499 u89 89) u125 125),(R u57 Z2928 57),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z1866,Z3619,(R u71 Z367 71)⟩,⟨(R u71 Z733 71),(R u42 Z2330 42),Z3875,(R u71 Z733 71)⟩,⟨(R u7 Z1135 7),(R (R Z2641 u113 113) u123 123),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1558,(R (R Z3233 u59 59) u64 64),Z1558,Z1558⟩⟩,⟨⟨(R u73 Z523 73),(R u101 Z1934 101),Z3708,(R u73 Z523 73)⟩,⟨Z774,Z2385,(R (R Z4062 u60 60) u124 124),Z774⟩,⟨(R u22 Z1197 22),(R u101 Z2729 101),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z1585,(R (R Z3311 u124 124) u126 126),Z1585,Z1585⟩⟩,⟨⟨(R Z569 u44 44),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3760,(R Z569 u44 44)⟩,⟨Z801,Z2435,Z801,Z801⟩,⟨(R Z1366 u59 59),Z2850,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R Z1628 u64 64),Z3384,(R Z1628 u64 64),(R Z1628 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z1642,Z3432,(R u1 Z42 1)⟩,⟨(R (R Z598 u74 74) u92 92),Z2170,Z3778,(R (R Z598 u74 74) u92 92)⟩,⟨(R u1 Z827 1),Z2462,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2890,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3575,(R u71 Z320 71)⟩,⟨(R Z700 u74 74),Z2267,Z3833,(R Z700 u74 74)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R (R u50 (R Z2563 u18 18) 50) u54 54) u58 58),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R u62 (R u57 Z3112 57) 62),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1885 37),Z3652,(R u73 (R u65 Z424 65) 73)⟩,⟨(R u71 Z748 71),(R u42 Z2342 42),Z3880,(R u71 Z748 71)⟩,⟨(R u7 Z1149 7),Z2647,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1566,Z3247,Z1566,Z1566⟩⟩,⟨⟨(R u73 Z535 73),Z2028,Z3716,(R u73 Z535 73)⟩,⟨Z787,Z2401,(R (R Z4159 u60 60) u124 124),Z787⟩,⟨(R u84 Z1225 84),Z2807,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1591,Z3321,Z1591,Z1591⟩⟩⟩,⟨⟨⟨Z156,(R Z1656 u94 94),Z3445,Z156⟩,⟨(R (R Z621 u5 5) u9 9),(R (R Z2195 u44 44) u59 59),Z3784,(R (R Z621 u5 5) u9 9)⟩,⟨Z917,Z2470,Z917,Z917⟩,⟨Z1469,Z2908,Z1469,Z1469⟩⟩,⟨⟨Z334,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3591,Z334⟩,⟨(R u7 Z713 7),(R (R Z2275 u106 106) u124 124),Z3841,(R u7 Z713 7)⟩,⟨(R u22 Z1028 22),Z2594,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u62 Z1516 62),(R (R u62 (R (R Z3180 u54 54) u58 58) 62) u64 64),(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩,⟨⟨(R u42 Z458 42),(R u101 Z1901 101),Z3663,(R u42 Z458 42)⟩,⟨Z761,(R u62 (R u42 Z2348 42) 62),Z3943,Z761⟩,⟨(R u71 Z1171 71),(R u84 Z2680 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1572,(R (R Z3260 u123 123) u125 125),Z1572,Z1572⟩⟩,⟨⟨Z547,Z2051,Z3724,Z547⟩,⟨Z794,Z2411,Z794,Z794⟩,⟨(R u57 Z1248 57),Z2824,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1597,Z3331,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u50 (R u42 Z1726 42) 50),Z3477,(R u84 Z187 84)⟩,⟨(R u73 Z631 73),(R (R Z2217 u105 105) u123 123),Z3820,(R u73 Z631 73)⟩,⟨(R (R Z940 u3 3) u20 20),Z2485,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2924 57),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1839 u44 44),Z3614,(R u71 Z361 71)⟩,⟨(R u7 Z722 7),(R u37 Z2294 37),Z3868,(R u7 Z722 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2618 u59 59),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1555,Z3211,Z1555,Z1555⟩⟩,⟨⟨Z512,(R u37 Z1910 37),Z3691,Z512⟩,⟨Z771,(R (R Z2380 u106 106) u126 126),(R (R Z3977 u60 60) u124 124),Z771⟩,⟨(R u22 Z1184 22),(R u37 Z2716 37),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z1582,Z3299,Z1582,Z1582⟩⟩,⟨⟨Z558,(R u57 (R u42 Z2067 42) 57),Z3757,Z558⟩,⟨Z798,Z2427,Z798,Z798⟩,⟨(R Z1363 u59 59),Z2837,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1607,Z3339,Z1607,Z1607⟩⟩⟩,⟨⟨⟨(R u22 Z264 22),(R u50 (R u42 Z1732 42) 50),Z3531,(R u22 Z264 22)⟩,⟨Z675,(R (R Z2222 u105 105) u123 123),Z3826,Z675⟩,⟨(R (R Z969 u67 67) u81 81),(R u57 (R u50 Z2493 50) 57),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u22 Z1502 22),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u22 Z1502 22),(R u22 Z1502 22)⟩⟩,⟨⟨(R u71 Z368 71),Z1867,Z3620,(R u71 Z368 71)⟩,⟨(R u71 Z736 71),Z2333,Z3876,(R u71 Z736 71)⟩,⟨(R u7 Z1137 7),(R (R Z2642 u113 113) u123 123),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1560,(R (R Z3234 u59 59) u64 64),Z1560,Z1560⟩⟩,⟨⟨Z525,(R u101 Z1937 101),Z3710,Z525⟩,⟨Z775,Z2388,(R (R Z4076 u60 60) u124 124),Z775⟩,⟨Z1202,(R u101 Z2736 101),Z1202,Z1202⟩,⟨Z1586,(R (R Z3313 u124 124) u126 126),Z1586,Z1586⟩⟩,⟨⟨(R Z572 u44 44),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3762,(R Z572 u44 44)⟩,⟨Z802,(R (R Z2456 u44 44) u64 64),Z802,Z802⟩,⟨(R Z1367 u59 59),(R Z2855 u103 103),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R Z1629 u64 64),Z3385,(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),(R (R Z1653 u92 92) u94 94),Z3433,(R Z61 u18 18)⟩,⟨Z599,(R (R Z2191 u44 44) u59 59),Z3780,Z599⟩,⟨(R u1 Z828 1),Z2463,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2893,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3578,(R u71 Z321 71)⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z2270 u106 106) u124 124),Z3835,(R (R Z701 u74 74) u94 94)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R u50 (R Z2565 u18 18) 50) u58 58),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u62 Z1510 62),(R u57 Z3118 57),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R (R (R (R u73 Z436 73) u74 74) u89 89) u105 105),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3653,(R (R (R (R u73 Z436 73) u74 74) u89 89) u105 105)⟩,⟨(R u71 Z751 71),(R u62 Z2345 62),Z3881,(R u71 Z751 71)⟩,⟨(R u71 Z1165 71),(R u50 Z2648 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1568,Z3257,Z1568,Z1568⟩⟩,⟨⟨Z538,Z2031,Z3718,Z538⟩,⟨Z788,(R Z2404 u39 39),(R (R Z4162 u60 60) u124 124),Z788⟩,⟨(R u84 Z1226 84),Z2811,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1592,Z3322,Z1592,Z1592⟩⟩⟩,⟨⟨⟨Z159,(R Z1657 u92 92),Z3446,Z159⟩,⟨(R (R Z625 u5 5) u9 9),(R Z2196 u59 59),Z3791,(R (R Z625 u5 5) u9 9)⟩,⟨Z928,Z2471,Z928,Z928⟩,⟨Z1470,Z2910,Z1470,Z1470⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3593,(R u7 Z338 7)⟩,⟨(R u7 Z714 7),(R u37 Z2281 37),Z3854,(R u7 Z714 7)⟩,⟨(R u22 Z1030 22),Z2613,(R u22 Z1030 22),(R u22 Z1030 22)⟩,⟨(R u62 (R u22 Z1520 22) 62),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩⟩,⟨⟨Z493,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3665,Z493⟩,⟨Z764,Z2359,Z3952,Z764⟩,⟨(R u71 Z1172 71),(R u84 Z2683 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1579,(R Z3262 u123 123),Z1579,Z1579⟩⟩,⟨⟨Z549,Z2054,Z3752,Z549⟩,⟨Z795,Z2414,Z795,Z795⟩,⟨(R u57 Z1250 57),(R Z2829 u39 39),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1598,Z3332,Z1598,Z1598⟩⟩⟩,⟨⟨⟨Z247,(R u50 (R u42 Z1729 42) 50),Z3483,Z247⟩,⟨(R u73 Z644 73),(R (R Z2219 u105 105) u123 123),Z3823,(R u73 Z644 73)⟩,⟨(R u84 Z948 84),Z2486,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u57 Z2925 57),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1842 u44 44),Z3615,(R u71 Z364 71)⟩,⟨(R u7 Z723 7),(R u101 Z2317 101),Z3873,(R u7 Z723 7)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u54 54),(R Z2620 u59 59),(R (R u22 (R Z1098 u18 18) 22) u54 54),(R (R u22 (R Z1098 u18 18) 22) u54 54)⟩,⟨Z1556,Z3231,Z1556,Z1556⟩⟩,⟨⟨(R u73 Z520 73),(R u37 Z1912 37),Z3696,(R u73 Z520 73)⟩,⟨Z772,Z2382,Z4034,Z772⟩,⟨Z1191,(R u37 Z2719 37),Z1191,Z1191⟩,⟨Z1583,Z3300,Z1583,Z1583⟩⟩,⟨⟨Z560,(R u57 (R u42 Z2070 42) 57),Z3758,Z560⟩,⟨Z799,(R Z2430 u103 103),Z799,Z799⟩,⟨(R Z1364 u59 59),Z2839,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1611,Z3341,Z1611,Z1611⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z3534,(R u22 Z267 22)⟩,⟨Z677,Z2254,Z3827,Z677⟩,⟨(R u84 (R u82 Z997 82) 84),(R u57 (R u50 Z2497 50) 57),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1503,(R u62 (R u57 Z3106 57) 62),Z1503,Z1503⟩⟩,⟨⟨(R u71 Z369 71),Z1868,Z3644,(R u71 Z369 71)⟩,⟨(R u71 Z739 71),(R u62 (R u42 Z2335 42) 62),Z3877,(R u71 Z739 71)⟩,⟨(R u7 Z1139 7),(R Z2643 u113 113),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1562,(R Z3237 u59 59),Z1562,Z1562⟩⟩,⟨⟨Z529,(R u101 Z1939 101),Z3712,Z529⟩,⟨Z776,Z2389,(R (R Z4111 u60 60) u124 124),Z776⟩,⟨(R u84 Z1213 84),(R u101 Z2742 101),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1588,(R (R Z3316 u124 124) u126 126),Z1588,Z1588⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3763,(R (R Z593 u74 74) u92 92)⟩,⟨Z803,(R Z2457 u44 44),Z803,Z803⟩,⟨Z1384,Z2859,Z1384,Z1384⟩,⟨(R Z1630 u64 64),Z3386,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z1654 u92 92) u94 94),Z3439,Z141⟩,⟨Z602,(R (R Z2193 u44 44) u59 59),Z3782,Z602⟩,⟨(R u1 Z830 1),Z2465,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1400,Z2905,Z1400,Z1400⟩⟩,⟨⟨(R u71 Z330 71),Z1799,Z3579,(R u71 Z330 71)⟩,⟨(R u7 Z707 7),(R (R Z2272 u106 106) u124 124),Z3837,(R u7 Z707 7)⟩,⟨Z1023,(R (R (R u50 (R Z2566 u18 18) 50) u54 54) u58 58),Z1023,Z1023⟩,⟨(R u22 Z1514 22),(R u57 Z3123 57),(R u22 Z1514 22),(R u22 Z1514 22)⟩⟩,⟨⟨(R u42 Z453 42),(R u101 Z1891 101),Z3658,(R u42 Z453 42)⟩,⟨Z758,(R u62 (R u42 Z2346 42) 62),Z3882,Z758⟩,⟨(R u71 Z1167 71),(R u50 Z2650 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1569,(R (R Z3258 u123 123) u125 125),Z1569,Z1569⟩⟩,⟨⟨(R Z544 u67 67),(R Z2033 u39 39),Z3719,(R Z544 u67 67)⟩,⟨Z790,(R Z2406 u39 39),(R (R Z4166 u60 60) u124 124),Z790⟩,⟨(R u84 Z1227 84),Z2813,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1594,Z3327,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z1658 u92 92) u94 94),Z3458,(R u84 Z184 84)⟩,⟨(R u73 Z626 73),Z2203,Z3801,(R u73 Z626 73)⟩,⟨Z932,Z2482,Z932,Z932⟩,⟨Z1471,Z2911,Z1471,Z1471⟩⟩,⟨⟨(R u7 Z341 7),Z1818,Z3610,(R u7 Z341 7)⟩,⟨(R u7 Z719 7),(R u37 Z2285 37),Z3861,(R u7 Z719 7)⟩,⟨(R u22 Z1032 22),(R Z2615 u59 59),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1553,(R u62 (R (R Z3183 u54 54) u58 58) 62),Z1553,Z1553⟩⟩,⟨⟨Z499,(R u37 Z1906 37),Z3670,Z499⟩,⟨Z769,Z2370,(R (R Z3957 u60 60) u124 124),Z769⟩,⟨(R u71 Z1174 71),(R u84 Z2692 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1580,(R (R Z3263 u123 123) u125 125),Z1580,Z1580⟩⟩,⟨⟨Z552,Z2056,Z3754,Z552⟩,⟨Z796,Z2415,Z796,Z796⟩,⟨(R u57 Z1253 57),Z2833,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1600,Z3333,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u22 Z259 22),(R u42 Z1730 42),Z3501,(R u22 Z259 22)⟩,⟨(R Z649 u69 69),(R (R Z2220 u105 105) u123 123),Z3824,(R Z649 u69 69)⟩,⟨(R u84 Z950 84),Z2487,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2926 57),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z1865,Z3618,(R u71 Z365 71)⟩,⟨(R u7 Z725 7),Z2329,Z3874,(R u7 Z725 7)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u54 54),Z2639,(R (R u22 (R Z1102 u18 18) 22) u54 54),(R (R u22 (R Z1102 u18 18) 22) u54 54)⟩,⟨Z1557,(R (R Z3232 u59 59) u64 64),Z1557,Z1557⟩⟩,⟨⟨(R u73 Z522 73),(R u101 Z1932 101),Z3707,(R u73 Z522 73)⟩,⟨Z773,Z2383,(R (R Z4047 u60 60) u124 124),Z773⟩,⟨(R u22 Z1196 22),(R Z2722 u54 54),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z1584,Z3310,Z1584,Z1584⟩⟩,⟨⟨(R Z568 u44 44),(R u42 Z2124 42),Z3759,(R Z568 u44 44)⟩,⟨Z800,(R Z2432 u103 103),Z800,Z800⟩,⟨(R Z1365 u59 59),Z2841,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z1617,Z3382,Z1617,Z1617⟩⟩⟩,⟨⟨⟨Z288,Z1765,Z3572,Z288⟩,⟨Z678,Z2256,Z3829,Z678⟩,⟨(R u84 (R u82 Z999 82) 84),(R u57 Z2503 57),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u62 Z1504 62),(R u62 (R u57 Z3110 57) 62),(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨(R u71 Z370 71),Z1869,Z3645,(R u71 Z370 71)⟩,⟨(R u71 Z745 71),(R u42 Z2340 42),Z3878,(R u71 Z745 71)⟩,⟨(R u7 Z1143 7),(R (R Z2644 u113 113) u123 123),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1563,Z3245,Z1563,Z1563⟩⟩,⟨⟨(R u73 Z531 73),(R u101 Z1941 101),Z3713,(R u73 Z531 73)⟩,⟨Z777,Z2392,(R (R Z4144 u60 60) u124 124),Z777⟩,⟨(R u84 Z1215 84),(R (R (R Z2804 u86 86) u114 114) u126 126),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1589,Z3318,Z1589,Z1589⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R (R u42 Z2142 42) u58 58),Z3775,(R (R Z595 u74 74) u92 92)⟩,⟨Z804,(R (R Z2458 u44 44) u64 64),Z804,Z804⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z2881 u54 54) u64 64),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z1631 u64 64),Z3388,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2212780 ok2212780)
