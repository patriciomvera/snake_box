import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391523) (lf 140200551866551) (lf 127558852591782)) (node (node (lf 647199) (lf 100065759117336) (lf 647199) (lf 647199)) (lf 128105521225897) (lf 1925315) (lf 892977)) (node (node (lf 30238247673875) (lf 12885426228) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 103367511432038939215151126) (lf 3416479)) (node (node (lf 103914654638229) (lf 14227767375) (lf 103914654638229) (lf 103914654638229)) (lf 1531963) (lf 123709890928797) (lf 3473719))) (node (node (node (lf 78582687194285503361908741) (lf 3416479) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130211) (lf 869298094524989600) (lf 15638241449)) (node (node (lf 82209907429036952849055752) (lf 10469408796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816082665643) (lf 13758931085) (lf 15638143161)) (node (node (lf 7895918115861830975622) (lf 12214460470) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93089501971846011145191444) (lf 5973401625) (lf 3440913)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 105785658228184424664121374) (lf 3375433))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 97926681115943859833552900) (lf 7315693613)) (node (node (lf 10403111059) (lf 11274715176) (lf 10403111059) (lf 10403111059)) (lf 8707655931444491223180) (lf 794705) (lf 2072701)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730989123407757334) (lf 1794139) (lf 3490077)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 103916399599773) (lf 1013431976714764496) (lf 3490133))) (node (node (node (lf 756683911430455428) (lf 14362001415) (lf 756683911430455428) (lf 756683911430455428)) (lf 57727649128487) (lf 5973254153) (lf 7449960551)) (node (node (lf 46732801122309) (lf 100067101294636) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 12544200349672429731908) (lf 1040449)) (node (node (lf 50031738740763) (lf 647235) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 68725987057749) (lf 3195179)) (node (lf 106113677861009) (lf 34638576148511) (lf 13134568226422339960868) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (lf 55528357404707) (lf 1581121) (lf 7047274597)) (node (node (lf 1433745) (lf 13087473688) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 6241787981) (lf 974931)) (node (node (lf 47832447000599) (lf 1695796) (lf 47832447000599) (lf 47832447000599)) (lf 797232803100295312) (lf 122610110881943) (lf 3490053)) (node (node (lf 8117414157133615939724) (lf 15033172047) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11584825526706189451290) (lf 139103053717709) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 811075) (lf 7181459499)) (node (node (lf 11879456905) (lf 10469531676) (lf 11879456905) (lf 11879456905)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 15571026104)) (node (node (lf 18143619768341) (lf 123157516910646) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 6510288921) (lf 3178773)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 123710025162911) (lf 3539273))) (node (node (node (lf 1140924421) (lf 12214919222) (lf 1140924421) (lf 1140924421)) (lf 88859811120685952352403462) (lf 125908377182341) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 11274838056) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 123159329751244) (lf 16980484285)) (node (node (lf 6789122479188201341064) (lf 139650460008506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 12765570287955625000986) (lf 3277089)) (node (lf 87046201075363972919820304) (lf 139101174472861) (lf 1013430876934635680) (lf 3424599))) (node (node (node (lf 24740957921293) (lf 15301640199) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678582308) (lf 12101532535097922191368) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (lf 3288719401) (lf 12544200349672429617172) (lf 8389402689)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 68725718556701) (lf 3457325)) (node (lf 7084274890716363292816) (lf 69823216672815) (lf 127558718357668) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 106115691389105) (lf 7047274537)) (node (node (lf 1695903) (lf 117657945423896) (lf 1695903) (lf 1695903)) (lf 32438747504683) (lf 7315628109) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 15301640244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187619) (lf 999917878962077846) (lf 3178765)) (node (node (lf 2214846487) (lf 15435874383) (lf 2214846487) (lf 2214846487)) (lf 12819325083) (lf 9298167940976811344076) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 1026913085091496068) (lf 5704884293) (lf 1941613)) (node (node (lf 14027202705) (lf 116558702215196) (lf 14027202705) (lf 14027202705)) (lf 90673421238059478307602444) (lf 778319) (lf 2072811)) (node (node (lf 31337759285257) (lf 139650191573046) (lf 31337759285257) (lf 31337759285257)) (lf 31339772698647) (lf 15101272279) (lf 3375385)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 9371954918371161129118) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 12886007872) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 1630279) (lf 130307900350637)) (node (node (lf 15944596496389) (lf 116559507521576) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 5704933395) (lf 2089087)) (node (node (lf 7969822190145161576584) (lf 13893107776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 14967070875) (lf 3227943)) (node (lf 106113677910169) (lf 1135011022429847708) (lf 7181492323) (lf 3359067))) (node (node (node (lf 9887797112474236461060) (lf 16912449543) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678565896) (lf 12175328519692063703106) (lf 1144045712696787118)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (lf 4362477613) (lf 120960776315028) (lf 3195139)) (node (node (lf 1286173) (lf 15301640259) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 123709890978005) (lf 3391797)) (node (lf 2617548835) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3359079)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (lf 29140078338053) (lf 869299194305118384) (lf 860201)) (node (node (lf 1140957193) (lf 138548666662936) (lf 1140957193) (lf 1140957193)) (lf 58827831861283) (lf 15906513101) (lf 8523800631)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 5973401685) (lf 3244303)) (node (node (lf 6375596059) (lf 17046683727) (lf 6375596059) (lf 6375596059)) (lf 35738222026805) (lf 53332690001951) (lf 3440961))) (node (node (node (lf 188423) (lf 10470088732) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 6778560517) (lf 68726792478821)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 130304007577765) (lf 1827023) (lf 2089179)) (node (node (lf 84628054252200188107210760) (lf 12482895930) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93694038668630720082395158) (lf 123709622493337) (lf 3490073)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 95509714830349899919622172) (lf 53332690051105) (lf 3375445))) (node (node (node (lf 92918464454789) (lf 1105999) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 1035941177349128326) (lf 130307497500845)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 51132995625029) (lf 1040509)) (node (node (lf 32437539397651) (lf 125357211287616) (lf 32437539397651) (lf 32437539397651)) (lf 31339772813353) (lf 68725718605909) (lf 3424553)) (node (lf 123705863938201) (lf 35738356244511) (lf 13134568226422340206660) (lf 3342687))) (node (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824393) (lf 1925325) (lf 909393)) (node (node (lf 954848892909928580) (lf 138550008840236) (lf 954848892909928580) (lf 954848892909928580)) (lf 3288670225) (lf 1761367) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 16912449603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12953526441) (lf 121510733455517) (lf 3522869)) (node (lf 11208532131) (lf 106115691372703) (lf 131407277777095) (lf 3539303))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 140200551833775) (lf 130857387475110)) (node (node (lf 9961593105864873607174) (lf 102264782405656) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128105521160329) (lf 1053962173398220994) (lf 663601)) (node (node (lf 47830433718291) (lf 548916) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 103367511405016791359471638) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 14228774996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11584834534455804051498) (lf 139103322218701) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 565315) (lf 128108541542568)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (lf 102815948431523) (lf 15906611405) (lf 1900760)) (node (node (lf 7896026205551489900678) (lf 13893025846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363464596172608782372) (lf 6510288981) (lf 3358995)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 33539064438813) (lf 123710025195735) (lf 3408201))) (node (node (node (lf 1368199) (lf 425991) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 125908377247941) (lf 8389501005)) (node (node (lf 84672462880915) (lf 100066832859176) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488486540) (lf 6510223377) (lf 8389501021)) (node (node (lf 119307817394327) (lf 125356808634426) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730988573316399126) (lf 6376104027) (lf 3522845)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021021) (lf 1013431976714764448) (lf 3539285))) (node (node (node (lf 756688309476966532) (lf 14362402902) (lf 756688309476966532) (lf 756688309476966532)) (lf 31338833174537) (lf 12101532535098593296452) (lf 7449960495)) (node (node (lf 83418980732527781374738436) (lf 102266124582956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 12544200349672429731860) (lf 8523620417)) (node (node (lf 50031738707987) (lf 1695811) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 53332555767837) (lf 3309867)) (node (lf 123705863905425) (lf 69823216705591) (lf 128108474179749) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 55528894275619) (lf 4362592289) (lf 57731273498665)) (node (node (lf 1302663) (lf 10201194520) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 7315529805) (lf 974899)) (node (node (lf 47832446984211) (lf 14227767348) (lf 47832446984211) (lf 47832446984211)) (lf 864788446912512144) (lf 122060287959238) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 15034081376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105016045559963) (lf 121510330736797) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 1614019) (lf 13355938164705535475754)) (node (node (lf 14026940553) (lf 13087506460) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 1695823) (lf 15571026104)) (node (node (lf 13745439023113) (lf 125356540198966) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608667668) (lf 123709622509781) (lf 3211543)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 140202833862815) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 12482723847) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 954875284410613892) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 13087604776) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 114912791199888) (lf 16980353213)) (node (node (lf 7969714099905612644488) (lf 12885450816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954168998) (lf 14967087323) (lf 3359011)) (node (lf 88521357631641) (lf 139100905906333) (lf 6913040483) (lf 3473751))) (node (node (node (lf 24740957888517) (lf 15301927012) (lf 24740957888517) (lf 24740957888517)) (lf 89464347790445215167578120) (lf 12101532535098593296392) (lf 140203773485287)) (node (node (lf 86321931657349) (lf 11543371820) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 121510599237829) (lf 794689)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 68725718491165) (lf 3522861)) (node (lf 8264866511433774596240) (lf 69823216672799) (lf 129757741613220) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 106115691389089) (lf 860261)) (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 100344827939109294114897932) (lf 1666396739890462770)) (node (node (lf 100615582834835) (lf 15435874356) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 122060220711062) (lf 3244301)) (node (node (lf 4228128799) (lf 15436734566) (lf 4228128799) (lf 4228128799)) (lf 12550758555) (lf 1826911) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 10200743943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284316102788) (lf 6778626117) (lf 7315742821)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292645) (lf 909391) (lf 2072795)) (node (node (lf 84626873552489231146975240) (lf 105565599039546) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 30239992635415) (lf 123709622509721) (lf 3408153)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 33538661785629) (lf 9371950412022486253726) (lf 3293515))) (node (node (node (lf 1677860873) (lf 1597575) (lf 1677860873) (lf 1677860873)) (lf 127005875298467) (lf 6912925767) (lf 139104127639725)) (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 6107619411) (lf 14093884494345342271550)) (node (node (lf 7969822190145161560200) (lf 116561118134336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465886920854) (lf 1810525) (lf 3309863)) (node (lf 123708011454623) (lf 1135012671898615964) (lf 6913024035) (lf 3277149))) (node (node (node (lf 9887797121270329483268) (lf 16912539772) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716168335525) (lf 1695949) (lf 909421)) (node (node (lf 702645114753925252) (lf 123156845821996) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288702993) (lf 118761551593620) (lf 3227907)) (node (node (lf 51129505521691) (lf 15302418532) (lf 51129505521691) (lf 51129505521691)) (lf 12416639145) (lf 139103322218715) (lf 3424565)) (node (lf 2886000675) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3408231)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 869299194305118368) (lf 15638257893)) (node (node (lf 2214731785) (lf 139648178307096) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 14027432077) (lf 7986798679)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 48934106603545) (lf 3260687)) (node (node (lf 4228112407) (lf 17047347326) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 69825364451415) (lf 3547567))) (node (node (node (lf 319495) (lf 11274616839) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 55531042086981) (lf 59930565189677)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915460010125) (lf 1958095) (lf 2089147)) (node (node (lf 84628054252200188107194376) (lf 13893058618) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855654) (lf 14564368537) (lf 3522841)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 6510321697) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 1695879) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 4765294601) (lf 139104127393965)) (node (node (lf 46732801155093) (lf 138549740404776) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 51132995624981) (lf 8523849825)) (node (node (lf 50029725442067) (lf 126456722931776) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813337) (lf 51133398294557) (lf 3457321)) (node (lf 106113677893777) (lf 35738356211743) (lf 13134568226422340206628) (lf 3375457))) (node (node (node (lf 918820095555379332) (lf 92369177608216) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289447) (lf 1794255) (lf 909361)) (node (node (lf 954848893111279748) (lf 139649520484396) (lf 954848893111279748) (lf 954848893111279748)) (lf 97318524526761) (lf 48934106587159) (lf 3293443)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 12953526425) (lf 139103053766813) (lf 3359031)) (node (lf 11476983971) (lf 140200686117047) (lf 131407277777063) (lf 3391851))))) (node (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 140200551833759) (lf 1908841)) (node (node (lf 1187975) (lf 105563317338136) (lf 1187975) (lf 1187975)) (lf 6789194545579406164104) (lf 1679437) (lf 13577299093589848621104)) (node (node (lf 30238650343447) (lf 1597492) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 103367511432038939215052822) (lf 3457285)) (node (node (lf 8117288054694580748428) (lf 14362001487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11584834534455804051482) (lf 123709890863261) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 581699) (lf 1925227)) (node (node (lf 14026940557) (lf 102265050841116) (lf 14026940557) (lf 14026940557)) (lf 129204227498147) (lf 14832738445) (lf 1900728)) (node (node (lf 7896026205551422750854) (lf 116560447045686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464596172608782356) (lf 53332287332377) (lf 3490067)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 140202833862875) (lf 3457353))) (node (node (node (lf 1630343) (lf 1105972) (lf 1630343) (lf 1630343)) (lf 88858040197222780681601030) (lf 117111747289221) (lf 8389500973)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 663569) (lf 1711436585126035516)) (node (node (lf 101715631349909) (lf 126456320278586) (lf 101715631349909) (lf 101715631349909)) (lf 101717107859607) (lf 6376087579) (lf 3178785)) (node (node (lf 87045020344130017658339344) (lf 139654889193596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557073053) (lf 1013431976714698912) (lf 3359063))) (node (node (node (lf 756688309946753158) (lf 15033171975) (lf 756688309946753158) (lf 756688309946753158)) (lf 31338833158153) (lf 12101460473105837752328) (lf 8523735143)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 12544182333624451366932) (lf 1024097)) (node (node (lf 10404368998033204142098) (lf 14227767363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 53332555702301) (lf 3391789)) (node (lf 123708011454617) (lf 69823216705583) (lf 129757943210180) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 96716463925156082222497824) (lf 860263)) (node (node (lf 1433735) (lf 13892780056) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 6241755205) (lf 811091)) (node (node (lf 47832447049751) (lf 14362001460) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 122060287959190) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 15301640271) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015911211163) (lf 139103053717661) (lf 3244349))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 774711505958748292) (lf 1630403) (lf 16040960235)) (node (node (lf 11879587985) (lf 10469629980) (lf 11879587985) (lf 11879587985)) (lf 59926672416811) (lf 663631) (lf 15571026104)) (node (node (lf 31337759301653) (lf 126456051843126) (lf 31337759301653) (lf 31337759301653)) (lf 1499191) (lf 14564384981) (lf 3277079)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 140202699612375) (lf 3195211))) (node (node (node (lf 1677795333) (lf 12483354682) (lf 1677795333) (lf 1677795333)) (lf 127004935774371) (lf 1026932878448541828) (lf 59930162339885)) (node (node (lf 29139004465171) (lf 11274936360) (lf 29139004465171) (lf 29139004465171)) (lf 3154468903) (lf 5839167571) (lf 139104127525053)) (node (node (lf 7969822190145161576596) (lf 13087801408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168982) (lf 14832853147) (lf 3391779)) (node (lf 106113677910173) (lf 864795044787617948) (lf 7181475939) (lf 3490135))) (node (node (node (lf 42333143932933) (lf 15435874311) (lf 42333143932933) (lf 42333143932933)) (lf 89464347826474012186542088) (lf 12101532535098593280008) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 13892943916) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 119311307415701) (lf 3162371)) (node (node (lf 981871590655615122) (lf 15033172035) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 105180088500219139439820828) (lf 3522863)) (node (lf 8265006124671624741008) (lf 96114251527134608856825886) (lf 1062977070777794724) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 106115557171361) (lf 7047258153)) (node (node (lf 927837191354318982) (lf 125354526933016) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 14027432133) (lf 8523800679)) (node (node (lf 100615985504407) (lf 16912449588) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 1777753) (lf 3162383)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 53332690034775) (lf 3375425))) (node (node (node (lf 1105927) (lf 10201653272) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 6778691653) (lf 8389501035)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 97318390292621) (lf 1712335) (lf 2072763)) (node (node (lf 84628054252200188107210772) (lf 12482797626) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638307581975) (lf 14564384921) (lf 3424537)) (node (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810925) (lf 1843297) (lf 3342667))) (node (node (node (lf 2751602697) (lf 647175) (lf 2751602697) (lf 2751602697)) (lf 127005875364007) (lf 98531217821735768159698950) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 91277957943850287122169894) (lf 5839151123) (lf 17114587327)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 53332555817045) (lf 3375401)) (node (lf 88521223381137) (lf 1564735) (lf 1876069) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 17046683655) (lf 95118293082253) (lf 95118293082253)) (lf 92919941079177) (lf 1679555) (lf 7449976913)) (node (node (lf 954848893111279762) (lf 125355869110316) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416572945) (lf 120960574849172) (lf 3252619)) (node (node (lf 51129237069845) (lf 15435874371) (lf 51129237069845) (lf 51129237069845)) (lf 12416639129) (lf 123709890977949) (lf 3473717)) (node (lf 6644129827) (lf 140200686117051) (lf 108203214755541699262988326) (lf 3457383)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 869299194305052832) (lf 128108608659625)) (node (node (lf 3288604689) (lf 92369446043676) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318601250) (lf 14832738501) (lf 7986798647)) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (lf 31339638579221) (lf 6510288983) (lf 3293455)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 52232909938719) (lf 3342661))) (node (node (node (lf 581639) (lf 11275395112) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 55530505150469) (lf 8389501029)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 1712209) (lf 1925307)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407855638) (lf 15101272217) (lf 3244315)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 106389051217826615441096736) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 14227767303) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 5973270537) (lf 1067481769849749676)) (node (node (lf 29139004465157) (lf 139649252048936) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 51133264076821) (lf 8523849793)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 68725718605853) (lf 3506473)) (node (lf 123705863938193) (lf 69823350956087) (lf 13134550210374361710628) (lf 3408225))) (node (node (node (lf 139271) (lf 94568200896536) (lf 139271) (lf 139271)) (lf 128104984289445) (lf 1925327) (lf 893033)) (node (node (lf 1237015) (lf 12214255668) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 48934106488855) (lf 3326211)) (node (node (lf 88521223397517) (lf 17046683715) (lf 88521223397517) (lf 88521223397517)) (lf 12416524441) (lf 123709890928845) (lf 3408183)) (node (lf 93469629776035) (lf 140200686117039) (lf 128108608413863) (lf 3441003))))) (node (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 29140078338083) (lf 9371810785588751483038) (lf 7047274597)) (node (node (lf 1302673) (lf 10201096216) (lf 1302673) (lf 1302673)) (lf 8560118009301034123428) (lf 5436448837) (lf 974947)) (node (node (lf 47830836387863) (lf 647220) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 103367511432038389123694614) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 14362992726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455803985946) (lf 139103322218653) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 680003) (lf 7449960491)) (node (node (lf 10805715081) (lf 105563585773596) (lf 10805715081) (lf 10805715081)) (lf 129205167038635) (lf 15906480269) (lf 1769656)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 5973385241) (lf 3522835)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 140202833862871) (lf 3490121))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 125907840311429) (lf 7315497005)) (node (node (lf 15944596496403) (lf 105564391079976) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 123709085556881) (lf 16980484317)) (node (node (lf 119309428007061) (lf 138550948364346) (lf 119309428007061) (lf 119309428007061)) (lf 105015642742935) (lf 6107586587) (lf 3244321)) (node (lf 87046200935750735069642768) (lf 139101174472877) (lf 1013431976446263456) (lf 3408215))) (node (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (lf 31339370061833) (lf 12101532530699875680264) (lf 7449927727)) (node (node (lf 117108257235091) (lf 11543273516) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 12544200348022960848916) (lf 1024065)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 68725718556749) (lf 3440941)) (node (lf 123708011454609) (lf 69823216705567) (lf 129757943210148) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 106115691421873) (lf 7047274537)) (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 5167947789) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 15033172020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 118761685827734) (lf 3383707)) (node (node (lf 2214846491) (lf 15302516836) (lf 2214846491) (lf 2214846491)) (lf 12819325099) (lf 139103053652125) (lf 3211583))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 1026915284316102818) (lf 1613893) (lf 1958123)) (node (node (lf 14027071633) (lf 13892812828) (lf 14027071633) (lf 14027071633)) (lf 90673421238059478307651620) (lf 647239) (lf 2089213)) (node (node (lf 31337759301641) (lf 138550679928886) (lf 31337759301641) (lf 31337759301641)) (lf 34638441930775) (lf 119311441764505) (lf 3326231)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 8265145767599913156766) (lf 3244363))) (node (node (node (lf 2751537157) (lf 12885426183) (lf 2751537157) (lf 2751537157)) (lf 100617059377319) (lf 1026937276495052932) (lf 139104127639781)) (node (node (lf 46732801122323) (lf 13892911144) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 6107603027) (lf 139104060407996)) (node (node (lf 7969822186296669536392) (lf 12885549120) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352037526) (lf 1827035) (lf 3211559)) (node (lf 123705863954589) (lf 1135012671898730652) (lf 6778806307) (lf 3539287))) (node (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678582280) (lf 647245) (lf 1076488969238724782)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (lf 3288703017) (lf 120960776315076) (lf 3187075)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526455) (lf 105181121531399715726917660) (lf 3375413)) (node (lf 1335331) (lf 106115691405495) (lf 1892455) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 7121298999747529801888) (lf 7047258153)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 14832771277) (lf 8523800663)) (node (node (lf 118208171548823) (lf 17046683700) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 53332287348821) (lf 3211535)) (node (node (lf 4228112411) (lf 16913129596) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 69825498701911) (lf 3408193))) (node (node (node (lf 73735) (lf 10469212167) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 5704818693) (lf 7315742765)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 130304007577771) (lf 1695943) (lf 2089195)) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 65424633159703) (lf 15101272277) (lf 3473689)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 53332690051153) (lf 3539277))) (node (node (node (lf 2751668233) (lf 1695751) (lf 2751668233) (lf 2751668233)) (lf 6715398561535624495238) (lf 963883583311200390) (lf 139104127590573)) (node (node (lf 29138736029701) (lf 125355600674856) (lf 29138736029701) (lf 29138736029701)) (lf 11879702699) (lf 1744981) (lf 140203706269886)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 53332555816989) (lf 3408169)) (node (lf 106113677893785) (lf 35738356244535) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 17046757502) (lf 95118293049477) (lf 95118293049477)) (lf 128104447402149) (lf 1794253) (lf 7449976881)) (node (node (lf 954846693886673028) (lf 126455380754476) (lf 954846693886673028) (lf 954846693886673028)) (lf 4362477609) (lf 990910679573102740) (lf 3260675)) (node (node (lf 85837127663780156267462668) (lf 15436636262) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115288604825) (lf 139103053766869) (lf 3506485)) (node (lf 87650737709102135901454371) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3506535)))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 869299194036617376) (lf 15638257833)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (lf 96218878664867) (lf 15906480325) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638464533) (lf 53332287348761) (lf 3326223)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 69825364418591) (lf 3342663))) (node (node (node (lf 1122439) (lf 11543085063) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 55531042021381) (lf 7315693645)) (node (node (lf 10403094675) (lf 94569274638376) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 663629) (lf 1794235)) (node (node (lf 101715094462613) (lf 117660227125306) (lf 101715094462613) (lf 101715094462613)) (lf 93696104703966975552176150) (lf 1008925627905638552) (lf 3326235)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 123710025179297) (lf 3473749))) (node (node (node (lf 684626317392527492) (lf 14228185172) (lf 684626317392527492) (lf 684626317392527492)) (lf 22542605918217) (lf 5436383241) (lf 1957999)) (node (node (lf 46732801187861) (lf 11543150636) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 51132995510293) (lf 1040481)) (node (node (lf 32437673615379) (lf 139650862661696) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558553) (lf 53332555767885) (lf 3522857)) (node (lf 123708011454621) (lf 34638576148527) (lf 13134568224772871192612) (lf 3440993))) (node (node (node (lf 647185) (lf 10200973336) (lf 647185) (lf 647185)) (lf 128105521160357) (lf 1794243) (lf 893009)) (node (node (lf 17044108140563) (lf 12482723892) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783081) (lf 103367511432038939215151174) (lf 3350935)) (node (node (lf 86322065875085) (lf 17047249022) (lf 86322065875085) (lf 86322065875085)) (lf 864792845495894168) (lf 139103322218709) (lf 3424567)) (node (lf 1351717) (lf 140200686117023) (lf 130857454854342) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d430282150bba1a34272852711360dd417b8a5d12612b962b189d58a46275256ec6af0d621ad44a4897f133629cc48b8ab9061626fc187877b117a037c19287770fc21f0456e889b15ca154c2c189b90a4a2752572c6af0d621ad44a4897f133629cc48b8ab9061626fc3bd88bd01be0c3c19287770fc21f0456e889b0eea1c1c3f587710e021ccc5628aa706f2237457189b90a4a2b5a571c8fb15861a8c21a8aa38c822a8a561c6a115852a9e3538515154e26e4570c53113622b7e21a8a3c954f14545534add86f61a9c28a853d13722a9e2b189d5886a13a23bdc9c907921b3a185c30b0d5e245c35a8949061e25fc4cd8a730d620c8c3b7870f0ef6275445e89c9154e031406d889b157e257c37589b90a7a2b2c51786a71262270c1be83d7154a237256ac37d0d492b4e1ba834a95a304641a64aa78d5e2a9c4dc897f0d62266c4ea88bd13921b3c1e48acd8dd6257a563c7770e161f043b887010e66148c55d84e5099a26c429a889b03862b32553c6af13aa22f448b86b512920c3c1858323133625fc5538ad10792257a4eac6af122e1ad44a4830f06160c8c3bb870b0f821dc43808757133625fc35880df15aa257c56989b913aa2b1447d8ac30c0a186c31089c311ba0bbc5634ad38eee1c2c3e087710e021ccc2b18ad30c42237429184e3099a26c456b889b15b70dec56cc5350d4d2b5e0de8acc95ab1abc48b86b512920c3c185832301be2b4437589b895a71a8c2f28515085e13a2568c7770e161f043b887010eae2b0c302861b0c42270c46e82f7158f09c41348057047e226c565893095871a8c55d85150a62139426689b086171abc48b86b512920c3c4bf899b14e607fc2f385eb0c42128424a849d11ba083447d8ac512be0e6417b830b064a1dc438087330f2e2b0c45e8ac714ba1bac49889b91596226c567c527159b015c09d4acb86ea2b2629e86a6958f06cc0dd81bf113626e429e85c88617031406f80db117a226c1e582c5058e063416b81d506152b161e386ce93fb1ad43578949061e25fc4cd8a730d6227f2561c3cb0d9d27f632a865b157226fc4fe88fa957710bc21a8aba83170f2c0c54ac181b613920c5c07903160b140aa828f07112afe1e481d70d9e2af6253818c828305041424abb8bca26fa55cc99b12fe0e5c1cf839d117a23ec4e4865b0d9d2ade32a85e6956b092c1a54ab3888617aa107c20f04e11ec63e986f988e21be43d84ab180f20b1a557c23b07be0cea3b9c7e10e711c0e3b9870310461b12556c535145d2aae1ce830f14012aa630c84c108d52a9e36786b113a92a9634e823f06752a8e30285d90bc2172c10d821511ee187c45f4aa1807200ec19f41a78c1608fc134416d872a1afc0d3816c953f08fc308826c8f8b036c195423390521f12117c22f000e08ca54ec3b506451e460f0830706ee107a394c71b0ffe1e42376c1a5015a0252071c00101c61bb440d8728953708ac11180149533045404a4a9781de13ca3d5c0ad05ba0252377c6ef0f5611c254ac30f07320c8a549c33d0676042c121824113c92a4640e86f0951f036c29383250d221392546c5dd1517277c1914a8983ae07644ab4a8790461ef640c87bc94ff0c0453f4a858d320f8c19e47ad8f5a11c23a0c70b0e812a0e38087bb09c929761cc8a5c950324641ce88e094ff087c1424a7d81da29ee2c684f094f31ad435d89c487e70fc41f94a7785f6025253ac401069929ce35886b3090529c61fc841694df106c536c3fd07fe0252535c3ef069929a6127809494cf282c2724a6587520eb447c4a6394160ca2530c37b0d4d07a62e085c9034a07a252fc405069929761eb840c94b727ac2fa4825900e209252cc24b069d295e0f2853d02a129561938a5393be1772528c70b0eed0fce1f98094949f1fac40387be949b093c525c3f706a10d26125834894930b6c0d18094948f0bfc127828a948b1c1c3ba47438e1a1d0a3b4c8070ed1290e17f8094948320843f34a3f8d9e1ac44ec4a3d899a139251dc3b7147315a4362476590421d923eec7dd0f751d8640e876092cf259c00a4a378c421ab251ac85f130602523f4c8190fd128ce49b884d002928c64ac81e5136528be30d86a2945b19542f5849d0d9d28ae19f8a2993ce1d52513c52d0d4d289609a8a238ef620a43984a21810611c438b881d0f59287e1a5834f035a048250ec58109e1286e29b8a198afe13c250bc61b0d4920ae29d86a88fbb20843ee47858e1a1e123bfc82b10321dfa3e4c82b10321f2250ac4430bc9284e11f85f28ef31c343bc4a11826e283e3b88a0d90421cca505c9f30eed282607384f0940f0dec3524a0590161a4a501c69d0be61a3c19f471f8f3e1bfe04186ff0e3d2806106832293ff0ed44fec21b0645096e0fd825a93f7074c0f3809493f3085419149f7899a1a4a4fac30f0d8a0c944e8882293e71c2c3e049f1861e0c9240fc821103d27be1ba89ed8a761a9a4f5c7e513d320a43f849e790521dea4f2c00101061bc440e871693c7000437ac6f50de527862ed89df8eea277640387ea93b70c3419249d98aee162424149d790421eea4eac5730b06120a4e9c00108e21bcc40b87ae93a31c0c3b949cf90421dc24e6c6b70d72120a0e7c1dd039e02524e5c3c503be1072240c481002927262bd858f0905271e12186670be50d7e1ab835f10fd) (q (ReplayFast.packedGroup 6 0x114c23187a30e021f9c0c5880b06ca257a39cc4ed16061a9a387c6af12fe266c15689a7160e06ec46e8b050c4226fc30f89c30b961ac435a894914e62ae41908a3f061e276427784f50a5a03144d8870f043623ec1e38acc8e1f114c34d85cb0e0f0ca43b787750e1e1c1c3f887eb0be219cc2ed47178e2e020a190c6b50d5e2524187899b0d6225fc15689a713b229cc318865b093e23ec27a821b018a06fc2ed41bb8d5e1dc444d81bb13361ac44bf82ad134e276453986b512920c8432a849f137e13bc27a8515018a015c48b8ab916110c8658386af0ee2226c0dd82ad134e25fc4cd8a730d6a252451f8321088626fc29480571616245c06286af12fe266c15689a7147e0e5c3b8889b0d62276453986b5129208541b380d3031622f4380877b07961d5c4af8ae311f50c86357897f13360ab44d38a3f072e1dc444d81bb0d62276435a894909de13d428a852d018a26c402b87390d422c2c4df8a170bd6270c0ff8453122e2aa4187836706422c364e787a29617015c1cb891716130c3c10a836706422946507813a8e7303141cb86a506aa04ec48b8739061e29441924b078d5e0ab44d3897f133629cc3028b0511ba185c4df865514292c1635786a516070de456647718d5e0ab44d387711536257a57ec45315f7172c2f84a9b86f627b23b8c6b50d5e252448b81bb055a269c2048afb11ba0d8c54d89bf042a2a543b889ed06ea1c04498879705ee297254dc6af13361ac44bf82ad134e276453988770d6a19542218a3f09ea17ac07680e715360f3257dc6af055a269c57bc37d13d906fe4ef832883771abc15689a7037e226c0dd89ec837f1abc35886b30d6a25fc4cd8a73055a269c4ec81bb037e26e40d98afa837f06cc4cd897f037a070c45e895f0ef60f2420d84a7031206a40c680bf02dd06ee0d986af13361ac44bf82ad134e276453981bb11ba0df41bc81be83170c3c3b88789064a0c8c06981ff0436062a0ddc6af037624c41b786af12fe266c53982ad134e1ac44ec81b3037624c41ba81bf9136257c0e18afc837709740d986af13361ac44bf82ad134e2764539832d0376226c57b89b9160622f40df837b12bd2c0e357897f13360ab44d386b113b203b4580c53b09e12bfe277814709e92bde29c8af8837706cc357899b0d6225fc15689a713b229cc09381bb0d922bdc45e81bd15fb26e457dc53715f3172424a84ee95ef1dec1bf41bb824e06cc357899b0d6225fc15689a713b229cc35a86b3147e2bac253865b093e13bc27a81bb117a03a40c4837f02de021c04781a915ed06ee0d9899b037606f44af89b90a5617142d98087011e06c457bc309083906ae0d5816e95eb01e41624af38e0e1d6a578c25106952bbe14989d295db1a342ed4aeb8932125c367475990321d62574c4a10bd52b8e175827095c3035456b4add862a0f5c11f8aa5145209ba3d7c7af08e12b1e0448406954f070c506c2f706d2015c13889fd827627de3ad88070e6d1eee50687ba8f8329043ab470b8b961762156c6af12fe266c53986b512921ac448b830f15720ab41aa8ac70a2a1c2c44d836706ca036c46e895f0d4a187c31089c3137e10d43e089b10a6226e440587eb0e0e1dd43df832913aa086c2a988fb0cb62b12405c61f138618844df85cb0c0a2a9c2ee865b078e0c040ff8ac5094a0b1a3e0c5cb099a1a6c27289f713fa1ee2385cac70a2a1abc48b82ad06aa1ac435a894912fe266c5398ab9061e14d44d884cd1016270c352861b0c3e26fc46e843506c608544af8add0f7e1f04383870b0fd61ddc55383290cb6037c3bd88bc95bb139427080c501be154c55f88bc90170ab41aa86a50d5e245c1568ac70a6a26c422984cd0a7a26e428a86b10d6a25244bf899b14e62ae41878605101626fc32a862111ba0d8c260895f0ef622f406f856309c61eec3e087010e161e8c3bb846b04ca0ca2405c69b08a6133421a85cb13ee202c406870f0e021e843dc87c708c613842db84fe958f0ab4561c3550d4d27f6414880a855b1abc48b897f133629cc15686310caa196c4fe89bf11f61dd410d87070fd62aea2dcc5b902692aee21a86130bc1062e47d818b1179272629a86a88617037c57242ad8d5e2b744af86b10d6a25244bf899b14e6245c55c830b137e0c3c15680df01b622f444d89c90d9e0f2c47d821b06461dc43ba87770e021c1c38587970fd61f0421a8aa70d461a9428a85350a7a0df41ba89b11372237449884cd05d629742dd84e0954f2a8c47d42ad8d5e2b744af86b10d6a25244bf899b14e6245c55c830b137e2a9c45e89c90d9e0f2c47d82ad0d461814353821b061e0c943bb870b0f821dd438387eb086a2b842918ae313710ab610d830f064a1ddc38587c10eea1c1c3f587710e021e5c3b7870f0f0e145456189b915d21a9455d8ac709ca2374346837d06e6177c44d893103860f5c52e82ad07052ba628a860515cf10d4570c5dd0d1a1392561c51515c12a9e35786b10d6a25244bf899b14e6245c55c830f064a1ddc38587c115ba0c2c4df8aa712be0c3c19287770e161f0457289b90eea1c1c3f5876f0e1e1e1c56186a30c0a10d457381bb11360df41ba88dd126208541eb85dd070a1a340b984e695cf10d4302830f064a1ddc38587c10eea1c1c3f587710e021e5c57388dd0c3e0dcc4e189310b96297434085d895cf) (ReplayFast.packedGroup 6 0x112a184c08706112226108827090cf1a6419d485f8cd617fa42dc6bd0025214e1868815064a21064e7877c90730c4418989e2905320845b682c3094213d2410c4a3093e13d202cc059016520661dd82fd060a206240ec5cd1409206e31e88d690330fcc04a81670729205e44e8215116d2056186833c90270c3419d48118022201a407c0110fe9203634f8a90802b219c00a47ff90e61ffa3fec8350ff91fee42487fa8feb21443fa47e1908a1f82403c85f12cd1f5e43187d68fa321bc3e847cd90721f323dbc86b0f6d1ece43b87b28f5b20f43d6479390821e4a241c85b090510b6022842c84b7010c12d4457896e115a22cc4b708b11156257842508a9120e42984828027004c24140098012120a008c011090500564b780148fff25ec00a47fd911200523fdc91f00291fd64a680148fc3241400a47d792d600523e8c97700291f3645580148f6f25cc00a47b392fe00523d6c8cb00291e4e474801488ff11fc00a442d885a005223ac475002910ae21580148dfb1e4c37e473f8f261cfa397c7930e5d11c63eb847081071f5c04140018fae000237bc7ff0ded1d4640b87508f3720743d646f1903a1bc2384c81b0e110b563cd82d481771e6c05d475f8f361d7a3b5c79b0ed51c9640c87248e472084391472190421c8238ec8210e391e2641087888e2b1f8438a46fb8fc21bea3d3c7e10f991e963f087a68043201c010476d900e1fd23a6c8070f491526414854883ef20a40fb471990521c62349c8110d251d2e40986928e4f20543494725901e1a4a391c80d0d2518ae3fe862a8e431fec31545498fa21522249c7b7092511c63d9847085ab1db416a41f78e9607da38ec74d03ed02ee39380ba8e331c8c05d47158e4a02ea050c7210141020e38e80828e131c5404147058e32020a010c70500411bee384802080031bec00046f78dee000237ec6fd00012a4e34d8a9296b70bdc5ad4a6986e229a2553c619154d2a1e01c8a86941b18645064ae388522b8a570c52315c12b761ae8adc9523146c5484a7f86ee29fa57cc57d15f12afe2c78abe94bb0d5c52e49c78d3a271a542c3151509291e1b58a4694af0dec52b424980760922122c03b0489043e01c810e848f00ec12345a189621682220c4230881115601e8454822300e408847ab89761eaa376c4b90dd9112e215844a80c300fc030405f807e017a032c03f00c9132e25a84ca899312d4264412180820482092c0410249047e020811e82470104091425b85be096a12cc04304b119be25d866e84af010c12b45b1897216c2226c42b0899113e215844e8ce312ec33845b3897216ca2d7c4b90b5d115e216845688b310b422c4063807e018a5c2c6651707172c2f94b8187f6107a5bfc5a70b852a4626681090a011c6e38d80828e570004548872a8de31bc40004b7d80b20a125bdc43508d129fe02e8a7e96f308fc13642a5854a0afa5bbc9dd0bc11e1e4148786949302b45244b758d1e176a5b9c68f064d28164148a048e7b038437ac16500021bd439e4b71871a0af25b7c11d0699202e405832496db128c25282c296d72d045b4c24f0695273649d89cc96cf21ec10a889496cb0edc1d088a496c70fd436b4b618b3e166c510474581061c5440d874496bf12e425a85c696bb08fc33285f696b70ba417c872987da1ca4041471b8ffe1c6a5acc21511e92d5e1868aa496ab0c9c5a9c75b04d12d4626684e294d30d341a5811514d12d3e0d680948a97152c2854b4d87f20fdc04a4b4b897612e449188cf13261b5c1ea8aa496932c1c3818322968f086c10688d6968b0c345004b43860e290a5a0c6d7097618bc1a582510cdd2cfe201840501292cf61838094967713342814b398d161a2458d49cd909a025249bc6bb126e273259bc691063a139259ac21f05460af2599c30f07420ca2598c4d30b2a13fa597c109026d2cb63728956965703f42814b29820204da593c46309fe08cc3d04a4d86d62932592c9b10d3e24c2591c30108312c863b88a2302712c7e298850c963b27a43aa4b1b864a282c2714b19875a257a3dac7b508e12c5e1928a0f02652c5610a861504e1069e2e5860b034e1f042ed4b1382762c465078324961f0c3c1cc832496170de43564b09861a0cfa261c4c308d52c1e34786c50e1e176a582c4cd0a3210d42728b03949e1762571c5d10ba6274a56bc56109c52ae61868a9c8de7020c38c8715102e206c37987450002031c0e44a87820a04044f24a73842a29161868326947f0e844f84a1b846a0d3a4ecc36506551c2e21a870a904b0c9c405c69109c51fc63e2875b948a1d6a3f5c6c5150e138a3f3c5310d4d1cee310873a8ef7092c50f477182121a7c19e473b8c7a26fa39cc4530be91cd618282fd01291c3e41287ea8e1b14dc35347018a522b5a190c8190e690696357818b831626e415689a714361abc4bf899b055a269c1908a3f031626e43b886b113b229cc43b86b50d661c042778af9088a12540c080f30b8202f40d285b30a1e116435386a3082a187c2fe81e906fe2b1c1a947018d5e062c4dc82ad0a6e269a190c6af0d6225fc4cd8a73031626e415689a713b2127c29b84ee83771c3439d418b8d5e245c35781bb11ba2c1431089bf0c3e270c2e584c10ee2226c2948b0713361ac44bf82ad134e276453986b512922ae4190870f085e1ce4278852d1362))) (q (q (ReplayFast.packedGroup 6 0x2b0c3ee8bd311b51f76561852510e6187c22c84c113aa1f0c3de81bb0fbe04d42de80fd0212164c28889ae8c5f26dc317892f178a236c31089bd0fba31de1ad8914978b035430283610fba26f430d89c10fc71a7411f80570e021cc4399873713d2275c579826f0cf617cc3468bc48fbb158c06a8c7713a918be4db86a10ac606f429280d50fba236c63d87e3098218ba3eec6a10a4a18844de84c113aa1f743174c7b86ce24523f1c7e303762b3a317c5bd0b261bac36f895d138a0fec36b862f069617ec63cc2e30cdd31de29287c3037606f409d81350f7e27743dc89e90c0a26544bc8701086a014c02688db0c3e27042e5869d0bb2271c2ee8673150e07c42f94c758342047a639c23f154a17dc638c76d0f0131be27784f118db00bc2264c6b8ae216942e14c6989e612742784a9986da2d341a5834d04aa2a625e6c63b1799319e26984d513a51676281850509aa278c3d7859d0e093196083810313c9069e10882ef0c82069a631c5a70a1531862ed821511fd317e266852701b61e6c3da87d518be1f3c59d84ff020e168262fc0570ebe06ec5d58c21026e084c08186fc8cc7114c29380570f521f3c3fc846908d62cec2fa85f1086e10c42628103020e08e43314c5d875a23fa62dc3c50839095e30085ff05c6095a62cc5310d451eee27287bb026d315e2ec868d09c122ae30d88aa920b1a7429384cd08a60424482833e98ab1e9c3c148ab8c0217fc3368257000e07e45e188ab0bd1314e1b787e698a323cc1e288b4989f26d43f389ac989b23c43f388f2947b146c51e4c4b8e9a1efa624c51b16a1306e3e18c1b09c1311e1828420988b0dbc1fd841a98870dbc5a6841a9883149456b43e187c20f7c3824c3f89a213925e6c5cd179930f60c88136987717342ec4aaf862a2aba60fc315020a307a61cc68d0be930de1c48197070530d63d785cf13c530ce14d838298631c5c617c2030de130b61cd83a1120130ae18a8aa49853133c27047b1836e041409c456d8f6215b2613c3fb0699309619a8384980f2a844234c038b9e301a107cbe118062882025c04b041d308e19d89670679308613881f104dd307e1f0833c88772fb421d863f0f3530764cb8013001200443ff481193062042519c6b30d6222340048a32983710bc2f54c198d621acc5ce42ed85da09c260bc26d182b03f450d4c1380a206e409d4c118d621acc5cf480f901e2392607c30f1725303617782f711c9302e1f583e90e2d30261cb83c70f8a08344714c07840a176a519c88d0d621acc51946638de2278c38b86630f5d30165fe83151239007e025801f04e11f4e3cd86f989c61234272456f8df21f4c2b74c018de21d3a2a4c4cf02ba156c60085489807109c21184e49803133c2a184e297ff036c5874745899a1344395811083931d140e44bfd884e10a4502443b97da178421d879a97eb233c5fa4bfb905a1db42f84bf98a2a139427484cd11a614c42b188d497ef18fc3d74bf58012004c00887ac8e2b0f1c38a4ae7842a2b9a5f9c30f06ce21cc4cb8b9315560e5c38a88f897e31d441244bef817e03da5f6c6330b9a176a408c00910212fae2ee87ef0fda1de44f983270d222b02377c2b1055e01c414a86ef0e212fa61b787158842106c1fc873481ff036c187829305220a543d787b513c61bfc268815901fe1c525f3c36f0d492e764a88b9c97cb180c4c94ae78a4e2b9a5f1c7c5141e2b3a4bbc00912ed2d661068b5897c300e401b813697bf08345d5411d823a143a5eec76d0ee927f61b389fd16292f6e4868531121d2f662e5860b0bb52f4e06a856317a62b825ebca410f452f564ee85dc97a71ccc4eb89d497a327742ed4bcf8caa193c5cfc909173d2f3610885da97970d2c1a781ad017a04823fdc9230026002400887fa979314045e3c2330e61047608e85b10a152f1629280d50ac6138a5e1c61b0bcd2f062ff860105c619c25dfc0e113a51f263e484fe85bb0b743374bbd8b962eee21a85dc977315542af87b4976f164c25e85c48b73042426685250ede1ddc119877313e616e25dac5cb0be92ece11a826c9763036c1b083270eea2bcc02b8a9f01b60d8419387770eea1dcc3d28af306c214945d680570c322b3c1368aa9036e08ec38f45b9901a16e42714ae78c2e2b9a4bdc00912f525fe1e3897e975f18c43674bad80a2070409d4bab80ae18641384ba98526174c0fb4ba7809609b25d2c4d102021c625d1c53116fd25be4c183c7171625ba3c9c0090f252e8626884e2961b0c9c586846c973f004c00880090fc12e76009801100121fd25cdc75f0f512e6648483c7158a2e2c329865b0d66004c00887e0901f1acc367865b0ca625445c58013101d2e5e5c7813a952322341e38a9092ff24ec4bf4b9581a60c925c9c0db06492e463208aba971f1d3439b497f971625fa548cb8b15212dee30b8b7a8c4f189c5c6c0010ec60a6a5c5c6cf0d621acc32d80088f270044009879297132a945148268970f0f8c34c831506c22a144b3833a95231b3c35886b30cb628ce00980110ff925fe36786b10d66196c4bdc013002228ca4bbc01300221f324b9c0570a522aa24b7c6cf0d621acc32d8811802620424b3c23b12cd25ae14889e492cf08dc543494d826e288c542491f886e13a2482c7830f4e140a38fc4af0e3e1152474c61b119717a42f388ab893e) (ReplayFast.packedGroup 6 0x24ca66bc6d91291335630f812b82562512669c0fb0dca251a668c615042a09a2667ca6706550a2601380310511333611a85f69897312c23647f18fe23172087c0b7021d332e306845308d52bee30386950cca2bea5c2c60717092bf634b866515f9332631e8942991b1a9c3ee837906f62464462888311fe036c35383550d4624d449c852700ae332466382f905d2332c4a2861b1919332e02b830d0d3a08fc54f8a230426080c5434cc980ae149c06d884d0eae1d744e7877314e604dc4a180fd0212186c49f84590a1d331e58a826f128608fc30d8944998b31f42824cc386de31141fd81cd19831cd420c4a25944a205265fc50f0a1606bc05e811e997b08341384cbb88a617da653cbc30e23329c2f247098e121c440384cb9899a13fa65bc4630be227a43d04bf78c662fda65ac4ff19671a342f84cb18aee13c2657c30d11fd32b634685de97c7036c5f14cab81a61c025ecc21517b132a630081f904ad329e018844a96232c4409a4ca58c3e1a923cec6fd0f39328e18689f898871b7c0d242f186b623fa07dc2f112821b7c357894881eb03d400280fa94870de46508c43169a073452184189943076c64ec3070841326e36f82ac9933181449a89390c36250c53982150982015c29487770eea1dcc3d28af3026e2eb4236826d0872259a647c30d144608d43004c8b8a5a1a8a511c33f144604da642c4cd09c613fc4eb87c698f70de43524c098f4e1dda4bfc61b18b10bc6642893d05e225fc63d894318120dec1bc8883118a111447f4c0992761acc358897b0b0625fc3678c7b128618c4642893d0d4a1f9c3538605127e14f444184350256251430f8c9b118925fe49d86b30d6225ec2c18c85127a0bc41e488ff114a037c64786a50fce1a9c49f853d11063024462836712fd302630286210c3e322c4a1497f8c0a321449e82f111fe25fc471820d00ae3024648c77515e60bbc1384c8f990a24f417888ff0b0625fc471835506f60de444188c5181208346474c8585e224ec29b857f0e1a1acc3588c9112f6321420a8af8991f1dd45798c8385de2eaa178cc8305e224f4559c5370d450bc664186a30d4a14f44418ab312320dcc46288ff05e232364a184458c2e323a178cc831566246447f86a506e62314351853d11060d54222893318f6195c1cb88e305e232341068c96991f10d46474ab399061a8c29e88830d4a0d5428a8c59127e1334499869f02122acc4a184350d5e25241ee88ff102a2b044f98782825718240954c9581b6214a641c4450c62181464187e7127e325449e8c9918f6250c64e89450257172c2668519025610d42a985d9193f293c2704c9d98f6250c302861f193a1a9a64ccc83192a24f43028c99128a186c30f86a712863276462853d086a220c64dcc8f11fd326622286cd192a24f464187e7127e181431889330256250c32b862111c6231464c8ac911053266178839706d223fc10687c5192f1d6c5d5412b8a32114c34d84cd0b9610d458285d90fca1fb411987a50a0613fc23184690b2612f409585c10a7a220a64acc830e1932361068355191a2802649c9df157532363e28c8c9907320c35084450afe324649d86b30d6213bc24f897a96ef2ddc3ba4c818bc21fbc3af8baa888b24ec5598c85190224f429b857f0d661ac427884ef0d461a9c4bd84450942125457c8145030207a407983cd011202b400782a9058209fc1184c8f8a4e1f7e06d87de991b220c18683751231322e33a8944991328143b74c8789ce1a342ee4c8592761b3c35986b10b0625ea559cab31907320449e4ab38a6e15fc55984ef0bc61a8a640c93318ab1b841564ab392761acc3588c55156625ea63fc1bd026931f63d387f698f724ec35986b118aa25ec2c186ce98bb0da417b8baa98ab24ec327865512f530c62928c3087370e6c62e4c31861a036c1ad8ad7185b282c1924c0b985a24ca5f9c52d0a152fae21a861713aa293c2f0480d843a0c9a331c77118aa2032317c60510e60354317866311b6187c31089c108b226f433a89af178a27143f383790dc225725e2c53118c519d621a85cb0a4e1a6c2298b05147a1ee43df89e90e9a17c433a8462951f273c4eb8a8e976f0eac48a46638c5e18144398bc5137a186c4e084590cc61dcc3d289f30f4e245402b852701aa0d9c5678137036603f458789af0a62143a587c5270d3613342298c4908d613fc2a98bb68cc72f144de80570a4e186c4398459138218bc06a86050f061d743bb891506ce2c3c4ae8663159e304c09b81b301fa2fac4d78109125e0dbc5f98a6b128d2fae07e836700ae26544bc88710a62314c288892f0b4e0c345528a9f0202271410982030de2302a331c36700ae26544bc887117d60be41748663135e314c497869d047e0c3419f8a9f020a04041098c308cc71ccc4eb8731046606ec29380d50d3613342298c49147a1be459d855b086e040c571866297d71cdc3a6873104660d9c02b8527132a25e44388bab04de3084109823f047a24bc62989af0d36114c59d846b098a3192587c36701aa2c3c4a38bd38dc229e25e2c0d50c0a149c21a89150fbf0d9c10a87df0d1e1a3453383268fc717bc31147df842a2faa3eec36f0d4d18be3ee892f0c5e26dc37586a706de25723eec62f136e03543028ac30fba26f430d862113821f8c46d47dd81aa26dc0de85630c5e)) (q (ReplayFast.packedGroup 6 0x106462f87aa813f04ac48c8ceb05e2027a07dc52d0d51027e07d89470db2027c46280fb128e24ec4268949036e0e5c1cd893306f21bb420c8a6d194233d20dbc94911fe06dc499893f0fbe24f249fc12b12320c340db8933013e23141bc8ceb17261dd44ee86a5013e284446247df813e23141bc80fb128e1a9c29b87de909714b427841b781f6251c374894117ae06dc04f88c519d604ac48c884d18c224fc34f81090a36133447f830d17261dbc3bb823313e62cec22d8ac0836f027c46280fb128e21340db893310962f2449f86dd129231862988bc50d46187c22c4bc9909603ec4a381b712660e6c675812b123223fc33d8bd6909703ec4a381b719de24ca0dbc0fb128e1f7c04f88c506f203ec4a3884d036e187c3108cc908b2250c36c8949178a24fc66a870d127906de0db8397013e2314675812b12322c2c2988537127e212c49e41b7813e231407d8947127621340db8cd70ddb0c1c17f837914da106c37686d70d6e329433741b781f6251c0db87de9423188450841b79792027c462837919d603ec4a38b21084222940d981b7127a03542b4813b0e66275c5208c49127e14c451b8b0b142328444a14bc999d62f244a0852717af06dc49e4bc9813e23141bc8ceb0a4a147c49e8a27127d2c860ef84209423027c46286050c3e33243858944909723fc33dc51b02120c3406d8a11172517ce06b80c90de106de29b809f118a03ec4a386a706f233620cfcb8f199503460db8599179204e204fcceb0256246407d894706c217cc4a2867b17ae1a7c0848c8f0c0a186c4a180570a4218f468c87cf0fde027c47f82150bb61a342808195033e2c8204fc0fb128e323c36c8ceb00ae18145eb867b025624641b0884b1272027c398873713ce2bcc67e409f8be62514647861b1286181407d89470c7a34643f78c0310121f3c36c894919c6334c6758bd70a42015c095891902121a7c33d8361109624d449c81370272318434685010b26027c3c08af3198e0be417480d0998f33ac64780570c0a04ac48c8361198d027e084869f06c21dc419f83d516b608ec36b87290cbe027c3424d1981f6251c64786d919d62f5c29080570c0a04ac48c867b06c2212c49c87850ebe338467ec77116b6331a672c7d50b41338608481bb0f0a04e40c987708de7284453940d18de603440e44c8f991e23fa657c23b046e2792647cc8f127a2acc6724c8f825624646758bd702121a7c27c85f3128a0d84426851b01b6115c02b8c8e993306bc08f4bd799c624cc65788ff0be62514675812b12320d8407d894700ae338430286a10c36250c222863d042a24f467e8b651a2a25042948c9909820314279842f08da2f5c2f04cfd842a33ac095891906c203ec4a38ca30eea1c0c4ee8553191a33f268ac581143a077c27785c901e212542264ce1927e334c62c8940995f24fc3f38ce4991b10bc277493783fe17a22f9c12b123233ac1b0823f0c22344c49f80fb128e33842f9467b825632bc48c45f3825624646758361047e1844689893f0bde213422c8d17195e33ac095891906c2184402b823f191a1d5413789370d3a0cfc3c0876d0cf617ca646c12b123233ac1b0823f0c22344c49f85ef109a116434e89e70a1e23fc07e8b08926f03ec4a3812b123233ac2f7884d08b218441b0823f1a2624fc68a85cb1286049c49d8c8d127a32fc2798443126e335a646cd150c22338c64689329a2f03f42874d15825624646758361047e1844689893f01f633844a34d138d3a042429084531a1e140c348868d067e344663885f49a1f1a743e787cb0f0a1db419f868f0be9081631c820513a5343634e810908a62cea685c0cb01b21bc2663ccc711fd342607684f69a0f0df44e44d0584662cea681c5d917ae118a664c0fb128e18846644d018c3e1aaa679c37d19cd33ae679888306f633aa67fc9d709c133f607d894719f718f42f04cf399e6220a356c61b0d5933e621b843115c533de21a8b2699eb2d9447f4cf38d4e14f467245958b3216545104cf18eda1efa095c12b11fd33be374894099db18f410a8b150eae273c5208b7596ea0c8a095c12b19d724cc671c0fb0dce251a095c12b127a1f7429b8ce499b71b5c35c85ae99831adc35c834b0b5e1b5c2fd866e98bf06841a64b0f83b607345a68cc0825703ec4a38cdb19c203ec4a3893b109a3394095839707362d941da893303be338a095ccdb19ca14f4441812b128633a4462805701b624fc266851501f6251c373893306de285c4a28ceb161e12fc62f86f899d7036c26685590fd6312433f8c5f8f7e1d346654b0f81f6251c66d85150256250c67488c50c3224fc672853d1106036c02b8939126a1b9c499836f142e251458784530d3616d43cd87d518be312464287b90db2168411981071675317e07d894719b61454095894319d2231430c893f19ca14f444180db00ae24e449a884b0dce24cc1b78a17128a2c3c229869b06ce16d42b488a503be1b644a48c5f05ce2e02587c4530d36133431a86610ba21fac2f885690fe61fdc45289d70f4a1e9c0ef8b0e99d30dcc673c6210d49339607d87df128d338e5f488e2825703ec4a38cdb0256338629887df8dca2502095c61301f6251c31e8cdb0a2a24fc37289410a7a220c3ef88c50256337e1b98ca48fbf10d43ef4cdd8a120d3266dc6a701f6251c1b78cd98dce) (ReplayFast.packedGroup 6 0x88c50687ff036633540b4858500f206220e7c3c110e6265c66a8ae90b0a196457a8ab105ae0e4c0e781888f83084444486410f822aea6cfc6bb013d222630b88889b3b142c65f81af1ac2001408f4d9b888a24526c9c56301be133428b8b1a99db18546764c4b8a46312a64ac35b19291d16213874499470d646514bff86ca2ffa5d2c0cb1749363e35d86b70d7225ea611c36118452ec61868bb09b0718446c94c398d3e30e26b1c60d1ac533fe34d8cfe9a67108c6994b418a422d02625c61318951fc61b287f0961f0f145874a2586b628922cac4b10b2932be01d8cae98cb00e46324c738d3a31ca5b0c4b116c134361ab8d8e99671a6c6594cc58c0e33125f1c36717c5330e1e28cc298cf109c63346758c1a19d23a2c0390e8933261b38cc88ef700343bd402586d6009257ec60715f919ee1ad867a98bf14646864405880a317a539c35914e52ea618c8ba8974b0c5c5d242a58ca20a92605c3611b050a1e18182868e17182438548ed8736302a38fc03d0e3d1e4e476879292f724ec4bd4d2b808634aa66ac6bd19a911660228458854b088c1524d99878206340c3807702d21eca6c0c99b001236020fdc1fb04b1365e30782f704d11c9e3b887850e4d36563ad83229b272a7c5cd846a9b23172c26684530a3210d42fa8cf199e2139267fc51908a613342e58609086a17743f287ed04661e944f9850308d2139407e8047018a053a508ca050fc9049667f87a2814f28440924061814e01826c7c39907ae214a6c6c621161531fe084851f18fd343e260860d08c530e619f8d0f0f02140c3b68c38985f0c9419180dd185d360e11f8d8293cb015402789e49b17021c02e812502a136262b8857d0025361e21c821d0bb936160278a9e9b0718446894b118a422c426c0c99b002600443d94d7f892a132a6bec60d08a632ce11989e91966140a5bec43509c9291e1f7834a850f08945be405f8c3a1802012ca47049e0bfc02f8025050d287e6af8a1e994f17fc5e084790c5a329a22bc04508ad017e044805f148d2dbe5a68b6f012935ee1e4858f0d9d35d610d86411a79290e1e48a4296470f1c5914c6d909631b42774d738832106c17f81b69acb353447e8361118135361ad83671185351646b891106b224aa5dac60917691dee007877a977b18245de47398c12172c39c4d33886610e44e94c779136221436e889886bf34cc1af41eb83d62262572c9d715c907ae1ad892e825b35941aa8ce703d635340f58c7706aa1a9c09685311a0904b663b81eb06aa1a9c09685371a0b1b9438ec6e712ad04b66b281eb18ee351469c863d06aa1a9c28a86a50c0a32940968d4e83d731dc1aa86a70a2a1a943028ca51aca07ac6ba863d1ae614dc3f38d491a6a04b4489835b125904b6385869b0cea114c3f2812d1a09082618a85cb0d3a090414982090bea1c743f9474b8a061e9c3a5462b8cc20a543154d79884210641fe81b69aeb0d546738d749aef13342b480d50fd535d6495835b122131de3578c76989710d42608c4b13a93446013828498ef31dc69d8d6499bb1e9c3f643438d3a34441a141bf8c82086c0df8d3c998b035433a4c7786aa07ac3578c771ac9330631789a496831a742298109198a17c20f5c3fb03d62cf6020804306a107ae1fd8d5d168212e43528b3d03d606dc66e841e967b1a9c6ae83fb168212e42df85ab167a2e020f5c3fb03d62d0425c8cc083d7022404782ff03d533061fd86a51682330466ec30704f602540d7835099830fec5a086a70d4a107c62f8cdd198135ce3728d4698af1b1441187bd0fd2315a6b8c3b504360ca26b7c8b3078a23c218fc613086a1ef43f4831f198d35b63738898863f0c7c55d4d6b91261b946b44d659aca35a635788989acf0f1c43e4d63886a172c6b1870a9acb0d546738895194a225c2e586a70a2a1a94302863d0dca224c29b87e7111e224421a870b0d36114c6b1c7e51a0627a433c85f086bf0d7c4404d6189e613c424e844c9a7734ec48a4d5f8082010c1a74d5d849e100c1a54d5b9872140a6acc6e5125d355e37289149aab0d543524d539aa224541ce88f89aa30e841d288de9a8b35144854d4f92260d944ad4d4d92220d944ac4d4b948234f26a4c92506b6242a6a3c90f06b624a26a2c36512a5350e18a809e98ef31dc4974d418dca224a69fc63d1a7b172c30385da86bf0d7c4424b858d2a2e1269dc36512b934e64aa8365121934d6493835b121934ce69a83651a6534d669a891a83d707ac20f4d378ac2138269ac90106b62212699c35f11f934c60e1836919ad34be06b804d027534b62958a189a5717f422c4d299a4e231c1b2887a9a4f0d8c1b388849a4b348c46383571185348e1b18359123534862b48c489a3f267c68ec8d51a3711144d94d1993721b644db4b2d965a257267ec6df12bd33d6002800f046133be06f80d3111d33ae1db83ab12b9338e40f86c492ef22bc4bb4cd98a5615fc6374cd780ae14a409d4cd58d6a1afc60e4ae9894e2ba2669c3a30709332610a831301920c9a663c4e50d1a176261ac5cd1869323e1bb830705fe2d3404a8bd7822a0d425b9c4ef09e210bc0628b730bb92f260d785ae9423054c0d0814e927f15fc462c4f109de03142178a530655213606683248fbf0c8c34785dc8f57082c4f142f1842a17820dbc1db039a0252095c3fb0836)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c4c58dbd115e33143868982919f29046ba4857803a20e61bc8ce68d87151c00e83790fce36e213dc3bf0e560fbc352827b0831151e23989970d5e266a25bc4531a1d11ce00e86e712a20de423986e513161f9c4c385470e1a339c4c1898f0c7a2bf44f5870a88e712dc23983a11211151e00e86e712a20de42a344b7803a1b9c4a88379096e151e6528992896f242400e86e712a20de436c899b096e37241ea89230d4e1a74372898b0fce14f429b8987111a260c25dc109192912de25c84bb0dad11ce239899a803b007446744ab88a613fa239c4731b1d11f61b681d7082d024641c832a803b24246ec8951003a02441b3847c812300746ec8951012211f644680b996be36e2048c01d08fa024449186df131614c429b89871306302c22289931bae263a048c01d1bb22544048898718a636e2048cdd912a20dbc23e80b907aa024400e40938366106a048c25d024e13e40498091069a0d2c090800f04b2375c4c78445130614dc6dc447d9bb225443ee801d12461a6418684b70972142c4c381091816264c6eb8dc7131e181410a805717ca0cfc514826c8173007436c899701720c3c23dc6b5013d02e6239847b08fa37644a8801d0db2265c25c84b50dbe262c6de897716be223406980b91246314c3ee8d9b0d6a261c28a8983127613341cf805716362c4c2a98dd2817311cc23d847d1bb2254400e86d9132e12e425a86df131636f44bb8b5f111a034c34c80b90efa1e0c4e7877314e6263c6eb84ab13263734298823f130624144c344ab88e611ec23e8dd912a2007436c8997097212d436f898b1b7a25dc5af888d01a6171c2e081b30afe2b3c4c140b99ba21dc44c3401d9bb2254425c84bb13361b5c6e483d512461abc5f28359061a265c372898b003a1df419d83390d3e03f458f8986803b266c35789970dca262c6ec895116c624ec1d08dc912460c341ac8be5097212ec36b83d504ba258c42b847b08fa12d423989cf0f12207c65189db06460e144c7801d017207fc1018dd715d2264c5a587810f0a2bcc25586c50aa605d46e044ab8c1e02e44b18857095618c432186350d0219cc36187af04de31cc0ae854700ae117460d80e29bb31b844cd86af0dce265a6ebc61b1b8d2d7e29e8b5e9b9b12dc25c8bf31b9a261a6eac20d0655374e0d985c497cb12dc25d8235047e2f92433c31510cd374625b84b9067a03f42894dcf95d209c26e4c4b9097637225afc1e516bd373629d8c0b1119372e10a835904d9296e2e5845314b61c2a5abc35916ad37261fd86d69b8f12dc25d85fe9b8b07c46994dc385d608341574b4586b22d126e0c97703be17125b1c4b909762d8a18bc31702020cfa6dfc21515162f626dec1df0b0e17126ddc6df12ad36e636f898a9ae735d410d8a8a99430ef465083f31ae536ce18683570645352e29884569a470f744604cd5833604d259ac9a101b62252590c6d913850d064f38b570db224c219cc3410d160ce20f6c6bb01120ae40f64089854636e41e0800d000e022440c8cd5166a003c59089cb06f603dc1c8818299ab07b435d8af4966b1aec0f681df15e9283e507813495eb1b043728d1887bb348c480835d11f90ae637386d912bd07b604483c10d7e0a8c6dc81ed15ea32044d289bd05722cd446d891507ba29dc1bd81d7084129de22288988e570dbc52343dd8d7e2bd4640872a85730f0400686bf054636e40f68af5190218c440c82b907ba236c53b8167072a292466a84a303110f764ae82e7137a0f7448a4b738d1e1a1c19d43dd8c2a0a8c10a836307ba2dcc134823503f92dce10a87550eae279c5208bd90bb6270434381fd046a094c409892e87bb0d8c10a82a314f207f41ee8235125e334412987571a962702596c6bd0d7619c257ac6b5078236e4151800d05862064395cbd312b9043e07080cf0e56043a53bc00d166a0c0c53b485b8db626ba414c6e511b50226044853715e907b611181ed05890226044853b15e902261e0800d0d7e022442d82a3072a059c5968735105205ec20e4089801a02241518819165b1ad459686eb1b65283630c861311ad07b63288b7283470c343b840899b721ad4151800d000e1afc1e08dbb00c60b0c35e80130b16068c24c8089016606dc6828a0c83470fcc1c88189034607b26dcc6bf1b7136ee35f83c1166a36e603c885a9b6f015c6764d3b99fa255a640c65b0ca6004a5b9c65900252bd635f8af516e6110c42d4b73844613bc2f5858b0ca2004a57acaf50d7e2dcc277858b10b52dce15183c1001a001c226849f093a12841618a490722062257ac2a3001a1afc1e0885b072a1ad4634858b00f2059c07684ef085e127c2218af5058607fc10f82e70e6a320437388db113224544de86191a7631743ab89cf14822dca6dac9df06553206442890112ba25644638d290c2e18f46404db38e3a26da6d8c53508ad36be02a84c28be7368c09b85f30e2d219e1f188669073037441c4dad81b6138a1f8c3f1072936ae24a84f69b5311642894da78d661fea6d2c30f1ae1368e0e08051027136863258b4f886a315a412c9d710491cb63818b3285b7111446140a9807e108420d82db01522d3a38dc71b0e5a04426cdc5370fb92ba6109820313c52ac61b6834c941b076c0ee895d05af1bac4db41cf839e366c4de41cf87821bac4db8527122a036c0e781ff0456) (ReplayFast.packedGroup 6 0x326428549e1823627844dc8d8906e624c434e869f138626c46e3c61f18b1370619b8dbd8c3209b2491c0db12452786031811b0d12306c4e289e111ba0dcc498869d0d3e30c44e189b1134e322e30f8c8a93c3046c60d89c513c224c41b786e912bd362646e8d8906de24c40d289e182361a7c4d8869d1386018c34389c515ea3164302861b137e0854651863d13c12bd608d8af51389362608d81a51b11328665089c49b130ae44e24ca18dd226e200ec01d194107b600e81ec815300740544b43803a2d0a640c01d190135e600e8d78998700746c44c8f803a323a521c01d14852dbe00e8b6e961f007458746ed803a1bb25f4c01d198506de00e81b6971700745f44a99803a2a6238ac01d0e29002600e8008802300740084b4d803a2e2a39ac01d0e69206600e8818802700740094b3f803a2d32524c01d149129be00e8b3e94db00745364a69803a29a24fdc01d13f50fce00e8a6e872700741f94095803a0252031c06306f20e4c6cfc6af0d7623b266cc9c1075a256a4e5c91b0d3a256a2f6c91b0d3e25521c9c06306f2046c4af8b19056f0e6423d40638236306c03182b3056e0e3e1d08d9e856f046c15988f9073a367a159c8fb02df0ed44e2406399b2306c1aa811b00c6027c1d0839f125e236c43889c51b1e1a7434f89c10d6e1ae460e816f0d4614b448489a5131619642f688e903fe2ec20b7c6050c3626f410a8445134a215c2a34089830606342a6816e80c700740938cd906fe0e5c1aa811b0d7629e435e86bf10ee24c41db8d81117a022403c82b3082610441c783f316da018a159c01d0d76046c34f869d13861afc35e8d8100f2022443b887511ba29e4159839302d2206415e82c313961eca159c01d10ee0e5415081b7083a060c15b82b3018a2f0c4cb89be80c711d403181690166125c0c44db9842a18f42ed4dad918624ac4928d9581b6265a4e5c9cb03fe00b44dc8bb11042269a5b6c079057a2db4016818c9b1f24bc34f89ae99b3306c1b78cd911d9343e532895d076a2392476c09f11da0e644ae4cd998360dbc08d86bb1631073e1d688db039e26922f6c22b088e17b2653cceb11760eb44534b199632271260dc11b0349305e453839f013d2ebe1cc8a79013d2d8e21784f69697149c5a58b9296bf0e741944b4b941612e259ac4ef127f00bc278411b966a1a6434a892d0236230c6528699166a24fc34b89270a6224a408d88c306f21b8c48d4b358d2a2cd449f8697135a14c436f89b4966b24fc08d8697166a14c466f88d2966b337c5af493f8d3224fc34a892d02362cd249fc11b0d2a24fc46c8b0386e61a9a514c52714512a0634485271b592836344868711a2236c46b8527141a206c514c4b9086a2c0a49fc1270d2a1a6434b811b127e2d8c54086890d16223462988d11a52231c06d852714522d2c2a9858716360eac44e4a298236223434a86990d2e24fc5b18c5314512d2e29386890d0e1a2c51788d7141a12e421a87c30f7e1de44ee8b930bb20e5c5d74a818d2a1a6408d8b4b0d2a1a6434b811b127e2a0408d888d16c6366c5f2c6e1118d2d8e4468b5f82361b7c46a4b4b925a2cd64618ac78c3e1a8a540c8d914ab0dcc5134a29918e1b7446d49938c3e186c46b493f91a626b4493888d8c3e02e20f4c6870d1613bc0f484f08a8f14b4343868b109613bc0f4c0c5085e295208dc6d90d2a1a6434b86e10a8e264c51483670da2049c02b86df023607a4446852d0fba24bc2bf8928911b249c6cd89a883d31b4434c86970d2a264c12e811b141a1a1c446884b0a5a13bc017844d093e1f74495892f12520854562893f0d6a2a0208dc91b12aa25744ab852d0afe13bc08d81e8911b1a5c34c8687124e26bc4d5836f042a1ad404f8ac7111a24143ba82ef13ba23c42ed863115892b1e00e8397073e0e7436788b311e2194c32d86b309062c3c38a4993925a256c1b7899294531b8434a8a2912b6151c34b8ac712a928a62a386970d321a54514836f125a249c563c61b191528a650b8993944e26b22a3c6970d321a542a38993125a0dbc36f8c4e9327151c34b86991326267449286df18a6267a4cdc21506ce1a2c3bc875f064e0c8c58a80d3072e0b9c45884210832076c0e683f71469264e36f89930c361b44653845718b21a642a389930c362f9c49449938dbe264a4cbc6870d16085430a863d13c20c9a4c9c4450d2e25442a386991256314c4d9498f8db226f24c5c4451379151e37086970d2a1b444ad895512a6151c4c3c44512b1151e30d854718b2255a2a3c61b12a6036c1b386890d161494653805708a22aa43d487a30ef2275c2a3498394162e4a4b1c3670d160c9c3bb87750ee62bcc60b813692a3267422289aa927711144dd49378c2a176a491c3670d160c9c2fec75b18b9113e30d8ca683d334b466c802f093e2be407981810d9d046e08d850f0a1a00142d48c59145e17f4227844d06a634b424a86b501d22b1c0f44909936e14c44d749058d163654138488d8d160c8c1928215111922be4d6884b134522360628b35109626aa42bc9a51176162c2bc8c1c8d8716342bb858912ed1aa64d7884b1349151e5608327085e24da25cc435158112d630f847386fa20aa05cc3730d5100762a3801d0dc2254200ec01d0d86261a00ec547017211cc4cb801d06f232944c98547096a12e44468857131e)) (q (ReplayFast.packedGroup 6 0x1a94302861f142e1abc482c365023623744df805705ee085448249e182360eb45d7499793661c2c4da4923933e161c45848ab9372161c45e471d934a262c46d464f888a269a2f9c4091b3d16ee0d789c2866f089c2f441af8d3626c2031c6890d160d54031833706e606bc5c9877713e617cc19b8373035e1a2406d868b00c60d545c9877713e616ec62083790d461454560842f0c9e316438e45bb8d16018c1aa81af17261ddc4f9833706e61a242f9833706e616ec345806306aa06bc5c9877713e6278434486a30a2a2b04217864f09f21abc484464f8d12115c6eb84b91bba379c02f82730bd117ce310861f097237ba2ddc33713c20de43758dfc835f06bc19b837912a60dcc704861f124a1a7c4ce8c590dd6267a19bc1af13c2018c1aa81270d121a2c4cb85150d42193c1bf8409066e37a44688c5901b62c6c46a85611be90cde4cb851500c60d54344868b066e036c5c9877713e616ec56b85f28b770cdc2dd81270c9e0dfc20489970d42248c2228dec8be70cdc2dd8df113c10cde2dd864f132e1a8428a81af00c60d54492898110ba25944d0869f042a328c4ce87770eea31643b98af3133e015c30b87b104da08ec19b82370be516ee093864f06fe10244cb86a10a2a06bc4f0806306aa1a2434585bb1c1237ec06d8b1b18b21abc7068561136a1a7449445bb8c9e265c3508515035e278403183550d121a2c5a580db17262c6c3bb87750ee627cc5798ac1085e17a40ff85bb0ac222ac6a5892900ae370409b45bb932e1a843448b4b0a2a1a2c031835517261ddc4f98ac1085e17a40ff80db1636193c0d789e11156115c27c86af121216ec5f14b4b8c9e265c35081af13c2249434f899d18b2267c35789878dca2692491cc591a35193e32781af00c60d54344868b124623445a588d69247193c1b78923130e1b9c32789e100c60d5430c8d9c92470dbc0d789530dce018c1aa864f035e26841b7895313c218546ce464f86de265c350864f1246231c6f28c591c09248e327836f132e1a8428a81af00c60d54344868b12462e8c4a98dfb01b62c6c62c856112ad2e8e4cb836f0c9e1b9c4914a8193461a6c4ce492393c237f428a89e1124614c46ec49238dd62e8c6f1464f932e1a8428a81af13c2018c1aa86890d16248c4688b930eee27cc560842f0bca0dbc4638e0b0c9e195435c8bf492470dbc4cb86a10a2a018c1aa86890d162a0406d8b930eee1dd44f98af3158210bc2f481ff12462b5c37389571a96180402b82351b79248e35086890a2a1a2c031835517261ddc4f98ac1085e17942f481ff0eea2bcc1b7892312ba195c6068baa92471a8434485150d16018c1aa8b930eee27cc560842f0bd207fc4914b7f97e21c4a540c1af06de254c37381af1bfe27824cbc1af00c60d54344868b0d46374c4cb88d111862e4c34e877711b227cc25c8992932f374c093837f1c221a8c30281af13c2018c1aa86890d16384c6d6869f12a2385406d8b931862265c3bb89b30ee627cc5678a810366154c5bf4e159bee2682709cdff1be311146f84e11881206bc03183550d1628bc22c8dfb00ae382406d8b930a4e383e3bb87731a2e04da706c9c10d3a24ba704c9250d3a268a6e9c1af06de374c4a988c7130e1a2c0318355035e0dbc4a98b930eee27cc3b980db065a278451784591bf6318c5678a810b7637aa6e9c1af13c2018c1aa86890d16374c4688b930eee27cc70484b911ad382e37388da8973149c25c4e09945e11646f28c631c0b1bac46a4dd38dce1a8c6e981af13c237645d185271bfd2e8e02b81af13c2018c1aa86890d1637fc06d86eb16362c4c2a981b317461abc4db4dff8d5e26926eccdd90d361abc4d74dd98d5e27026e9c60513c2018c1aa861b0dce367602b8d9d05ee24126cec2151be106be0938dd9035e0dcc1bc891b0d3a1a7c4aa852d1b3906be4f08dd9035e14dc6ff8e050dca374a702c32d0dca37aa6ffc52d1bfe1abc6c74e0388b232fa6f7c9bb0d3a24aa0d7c6a31bde188c6ec8dfb13c2049c22c850f0a1606bc2d385ad1c06381465f811f09e6110c703c6b7002138161b78d049c07142c2d68dff197e13cc22186af1c031adc60e4dff86de37f6357895c9bf737cc1b78df99bae37726f9c9550d36256a6f7c6a31bb227846f986e51bde231c6f488d518c6169c2fc86d70d72104c35b8af917e937be09389e11bb21a8c3728def0c0a018c1aa8df780ae2f426f7c61b12b237b44d9836f18c6169c2fc8b1f0dae06b435c84130d6e37ba6f9c9e11be637d635788da9be71a8c30d860513c2018c1aa805717a237c635789bc97a31a1c3458215064624143ba868117a137be08f8af9002137b64ac836f1bcd37ae4ab836f125137a646388d306de1a7c4614dd98dce37626efc521135937664f081271bbe0dcc3758dd89bcf24ac34f89aa9bbf1bac6f385371bbe26da6f3c6eb13c2018c1aa86a30c0a377c46d89b705ee379c4de821500ae24126f3ca2f08b2270434d8c63135d379646c869b11a5378e4da869b135137864d5869b1375377e35789e09baf1a746eb4ddd925a1a7c4d64ddb9b9a26ba6eccdd30d46187c22c8dd90d3a1a7c6ce4dd9925224b46318dd78d36249a6e9c52d0a6e37464d4869f1251373634d89c09b93085462e4d9d8d46188430f8459135a36266ce850e96b32d1c5ac88be9933) (ReplayFast.packedGroup 6 0x8546d6c6e71379151e2f98d250c3207a46c786e7183626dc4de85470afa15c47004d9f8012004400987b69b3b367c0f44d8f8bda1abc3738d8e9ad3230c34f88d29987018c442888106fe1a7c66188909a1316346844d1b8d72110a592c2530c0117ce0f485f3164a2a34592837300c62214661c7e711261ba46b44b2586e6018c66f8d951592337c6ce4a699abe29bc53445f383d22c942f94c798a6211646314b2580c61abc5468cc3110917ce2f98063164a2b2c6ca4b258be6018c5928acb11092c960f486af164a367c63c83631c1531e61ba8a1713de1b9c68d4b2580c61abc6b645f380c617cc6ce8b2518f136ae1ba86a6964b2c946cecdf30dd6378a6cac8910d36225a63cca8d11092c965928a8d86ea2b622f9c1e90be6255c3578b6e8be731e430d860503d22c944f785f30dd623544d9899f06c6085421a86870d162a32592c063164931e663c8063110a0dd43524d4b8a4614744ce4d1f9abe29bc1a5834d04aa045404a4d1b9836236a661c0631ad931e603186a506ea2c96375889283d307a45924bbb8d1210d429184e0964b2c945dd8c31834a1b9c4e24bbb8dc22c964af86991235223659286990d2e249a371c89b0d3222020f4c1e900c61b8c442895f0d2a1a5c4ad89550a6a2232371c6e3177614f45814bbb8dc6018c5f88dc717a91b8e1b98bbb0dc614d408c850f0d56305e30f84588dc7018c44986e311352eee1b98ca50b751b763438617177507a636e81e9182e2b246184c7781ca1fd2620c6e7135d30c60318c76982f07a4031837518ed07a636e806303d21f9c353853d17ab226c34b889083d31b7403186870d160d541ba889b110a2fc434b8c3111223164302861b112a2d9c0f48323111e1dd421a8bd48dbb305c6208c7915b21b746614ca195b216ea36ecad919421a5c36e89ae982f31043538c790a6a305c661c95f0d2e255260bcc1718821a943538c790a6a16ec50b89ef0c0a1a1c3458d1b11ba26fc4d38363042a330a68dc6970dc626a260bcc410d4e31e429a8c170d2e0adc4af4c4180c60dd46204cc3886a2a3263cc0631883226c44286e3112530c61cc86b51105306e343868b134a26f410a84350c2e2a3260bc2b712a916ee2dd86950d2e26b25f8c89b0d2a225a540c57115012f4660b83ab073222925e4ccbf09e52ebe4ef85de969716245064b39891a118a42bc40106a51b0e26b86c310ad2bd6127809495af1ae422185e8950315f42958cc300120044216850a945336ac2e441e98afe14ac0f44a0d8022002400980149337002411644438892110c2418011002610aa4b1c011002600243e849058d0e36e239dc0bd01e5193e02080450a1d06be22288f482371bac37389b68127267434f892480c7046c03186a7120a024c32781af0e761f9c4ab89b50d3a1424494473b8c9e046c093873b06ce2bd239dc0630d4e046c049864f035e378c4828df31bf204ac1cb8b4b1502036c1fd85150d121a2c5c987770ee627cc25c8de119ce379402b813701fa0d32327c09300c61a9430f8a170c9e1cec3f38a271a3d193e08d806301261a9430f8a170c9e1a9c09383671a9a34a44c988d502561c345068a29078e190445f473b8236018c04986a50c3e285c32789050d4e1454302812718361cec29f8a0d12a21a7c02b899b15ae04ac1cb8ba31c2a036c59c84450ad222dc1e28b5912c52e8e4de844513492b5e6d68d8e82570fec62285bf02561b5a4cdc95d12a636544ac473b8236018c04986a50c3e285c32786050e1a23544d989b700ae0e3c5e8464f93721c343274093920a018c353811b024e024c56b836715ea1cec09688c70a12353239dc063024e046c0498ad706ce2bd451386a51836271446e873b13352bd62dd812d1bc92b5e60d8ad70126241403186a70a2a2e8c5138baf17922bd4284c3fb0d6e0d341a5850918f21b5a57ace0d15ea38225e4c95d15ea254a5d7c11b138a2bd44d34ba38126306c587c6e51bb52bd606d856116712b5e049890500c6046c60d8ad7161e2bd25b7c6e512b92c3e08d8063120a2b5c1cb8d9f161e018c482811b15ae0e3c7064b0f87f6311420c80ad1abe0d2c16c8b6e95eb0e3c6ed4ad7872e21dc4af89c513860acc1db869d117a24c44f0cb0f1715266e031811b0d12237467389c3137e269c4c5c70b149e12e2049c90500c61a9c28a86a50c0a1a24345861f142e024c4f08c1b141a0d9c02b899b01b62c6c2b0898a93c3018c352861f183627841b3882893c3018c35286a7120a187c50b80930a5a306c2da860513c22b5c6fb882895af25646f383fb0d720d341a585fb17921b5a049c0630d4a285c30f89050d4e1454302811b15ae193c60d8a0d06ce0e5c34480571336036c222898b188225641d087c3013e06ec1fa809319ad266e4d089a50c7a266a514c61f0c0a1a243438993145223424cdc6870d16254c4c08965134208542ed87ef0ef206ec3af899b064e3324138826d124a035c17c87b1195d193e46e864f137d2b5e03189050b6a1a9c2968c1b072e27841c784048257357c095440590e625746c783fb188a04ac2028cda93c316d457a490580c61a9c3758ad7120a1b9c6e68908920b018c352860513c22b5c30f8a17120a1b9c1b28d9d11b52b5e03186a70dd62b5c08d86af035d2d2e296870d1bc506be4dc89c30a6206ba56bc9e100c6))) (q (q (ReplayFast.packedGroup 6 0x14b46c44d6b8a5214844d445438a86134c27f4d69846a18726a0c02b089a127c16040ef889203bc27b4d0d8cca18342f84031806210aa678c6bd0d7e328622184ee94cf013c5334b63818a2d8a602c53d0be52a4e24f84ee807b00f401d85f486d30da41b288c0926b301449a4a5b862a33c443346e38c121b8a068c51f01a1006601b80188d131a6c52d462b8c6e18aa305c69d0c15145e28b868886730ce454947278d3e1c9a4e5c51913950a2e1b5828a81a3041c0684c1b8d36306a00cc099003130d62148c3484cf0db41334a5b8c12296a64ac69b1af92fc60f68d98944b018c512485380c6214a5eac3c119412bd61898bf086bb0d745ea488d80062232305c60b15e90bee00682fa94d30dc45344a298afa28a225dc69f097531de0318d0c987f1a6c61f472d87421cb2566c06319291ce634d8c768c3b1a6c39c43378c3a0cda40ac0631029204e0318812894315fc566402b894200aa69bc05d05092cae067831306490e6e204839a9197179c46586590ca2002256fc51913b6282c56f4a1b88a608cc5958a1a9a470c345c94d1f818a341e28c8ade8ff7196c3fd497f92fe2cf25b9cb730be933c61c18ccf83e6091a211c42308521762650c1691942061a661c05704dd213601e8037007621341374ca18aea161435e8010993f04bc2344bb58cea26f250dc9e914362ed2541ca830f4531f64ee8b9098ef133428c84aa987f18246c84c2d8c7a1c2a60dc51908a62cec63e85f68e3700e438d470996762f1c09b429985321c8200cc0190e112c3e6ba895a82cb133c2688164904b273c412449186262c3a246c48d092217825f8c0cf185a2eea14ec7630539093630f824c97ab08fc6cb4a6780aa32ba0f8c1f1048d2036070843f14ce2032587c0cf161d2036070880c9777033c61f424d849a18025d0c49f0cb904963098435024a118a5a5c0cf17412cf622b81e8961f134458d4af5847e2e0a577c23f10cd2b362bb8b4a952f037c4ed4339807200ec19c402b8056113253ecd251a4507a630d81e88a9b03ac63b41e984ae180400381f911d1060e03b818d030600cc2a681e894cb10d447a45959b5e1652525c03f029d112e004844a909b2c742fb409181220c4c42649f192662f444f840b789aa02dc28142fb843e0a1417d83030129272e266843519e22bf24e4c62115fa26ca482c0eb01ca0052446c05b01d607540a481cb0129075602e81d50291202e0e58cc28fbf2cf457a83508dc7172c21a8c9f0bb91b764e789d710150b7e29d899c83f70b7c0fd46978b1e3602345c039007a14120d4c3a91b85022604481a903051a262b180df16a1024657480908d0f00e401e8b3b10c102460488322875f299448a83af11bd0e6e1cd88ed1229191e10a8435199d17ce2f68acd137117b636f86e112ad164652087de8b17039407587d68af30eac19545618af2162c5cf455f843623ca2aac5890012004c6ce45098d6e1ae4009440586da04ac12a8a4a871f112454b406f8c8e01bc158428b84a2323c145426783c207440a1809504aa0d420f4c49d0b2104ae0f081d10129018e0f4826700c6024e1bd8ac880c707a41338093071e14d46f18b0f0126018c357812a871f2984133c063012636542f6836f0256142403180930fba17b2095c5f319422fc2049c12b06f62b6434b812b15361b8c344838f0c0a187c44685150a7a099c2028de7012635a421a89050fda27cc27085611ba1101629e837b07f61ae468f834b010e17ec2d786d684cf04ac446853d0a2a0e3c30f86050d0e0dec34b8a9b0dc61024344868b134a25e44ca89bd080a26dc46d8397098210d410a86dd18361fbc3f687790ed61e944f9832908da138418580e100aa099c2aa855f11760ef41e2809f11f21904377488d94c204aa1c7ca0702571b8c34b8063112a04ac1c78a27111e1a9430f887b16ce1b7421a87ed13e61abc44c8a27111e1a2435387e70a2a34dc449438f80c61b8c44a869706f20dbc43d88810d0e22644468605120a1fbc3bc838f19452236031868711321b8c1bc8b6710f604ac44a86a318b214b4449888f0ac22eec36e46878d5e1a5a095c0630dc62254419888711161a5c3448687139622441fd836f0d5e22643ee8515111a181430f887b16ce18f448287ef0fda1dac4f989c9111e14fc21a8b050256138467780e1019e0e5c2b3855910f2077c1de83c5083e027c43e82e7055e0a5457749c980c6366c6a0488d80c62f9c4e546e38d2e018c30d8a1717ce0dec4e58c591ad51b6e37288988d2f018c34b86db0a6a226c29886df11251b6e03185f30d4d1a5e03185f3142e1a1c4468bd513de27243718a7d0a7a1a5c66f86db137e269c46e84350ac2085430b85dd1777293c5dd4a7d8fba22324e4c06317aa17cc353853d18861a5e4dc869713511b8e4e28697135d17ce1bd836f0dc5151e2978a7c83d317cc031854703d237e42f6837d15b117b6440869d112d07a62a385f300c6187c0f4888506fa27242f641e98a8e187c2f981e91b1e341c6c7861f00c61abc44c86e918b2224a6cec0110ff9363e03189cb06fa3292661c1d50129272e440869f1121151e2f981e90a8e272c35786e71c19151e0f485f30a8e3674463891b0d5e257430c8cc312b224144ef8ca29987330c5568d8e8a8f07a43578e0b03d217cc6ce86af1b1e330c55686eb0a8e) (ReplayFast.packedGroup 6 0xae44ae40b981f609fc38680b884931b644ae40b981f609fc4ab89ed19fa04b407d8901017208844ac821f11ca051c1cb80c503fe0cac3ba89dd0c3e2c3a07dc0b9001e00b4480814708e603cc062839703fe07e407d832b0eea2774110824d12b103ee1aa80fb10560d5450f835e817300b43fa80bd01ce09241aa835f025a0d3c4af82770dbe02e429b8956849300b43fa8147072e24040ff8249018a051c1cb890103fe0cac3bb877301d2229c073888504ee09fc353852d0a6e25545e586228493031419587770ee603a445380e7110a1a8c352852d0a6e0dcc124462392ae31fc48d424992ae246c63f8954828f36ec1aa8901005a03140ff8147049225746e8832b0eee1dd43d28af30c46231c30c8bd11bca186c350895b08b22f643fa80bd01ce143c442895500ae2eac290868319952f661aa802d03fe003c11180f3181a0dd4134823f12352f4601681ff01da03a444287f51756088c606462384fe3792124cdb5028f36ec480802d018a07fc4ac86131916231c117823119ea07e40a386230d4217bc12480f3028a0dd448d8a7317a219ac4ae8b250b1215dc3588b9c8cd71dd44ee88510c7a1c0c67d8553085e0ae468285c91a3619b433585c318d616ac5ce84c7012909260f782ab118e184c4808355018a213c4a780ed03da22141bf893300ae0cb418783270ede1dd43c38af313ba2eac1368bed05f20ba4124874f0ea61d84041829b17b223b461b4bd98b1a2c9636786b31901051e463861312020d54062814701da07b4442837f12660c3c193877515e627745d58de70b1a1a045ec85e112b610bc66d8b249bcf37944ae414781e6051c3514bd1994e1ad45e84c8b92b224046dd8355018a07fc1be827f06e6246c522877513ba09346f388a6849b240401680e90fea087c4728d7512b6093464584569bcf2404062891b148a1ddc3b9891b110a2acc4ab8c7f0faa25526f2cab31a0936ee69086a7034a14dc6dd4de193d62bf26ecc52d08ad3746480802d194e343c07482230fe936d635886b3173a162432a86ce9b672b246b4c6af0be534864ae870d1a09346e3018cdb88ae32d629684ee98f314ac2774c77949e341a5d4c2ef1751318e29b857f09dd280e4f489e70cca183c11f8a0298c303c407487f485f7092c17d40a7814e053a525c041149530ae1eb8c2a98b313d4620c6b71a352ed650b8259011e0b8c66d4427842a09c2212c425084e140a08dc6af0236382a039c48f00e528765e28a2f08b10da63e787f91969046e1b48a1d06e61c3408d4a258ede03f44f48d6906a1287608d8dd90d76027c51283690a6e0ebc5da8a1d01a62ffe37388ba943b2ed40628a1c976b31dc0848c40944b0da409387d4941f283c4ed4919939e034c4ed47f19aea086c6da47d58a5a1a8c3108c171af91f4e4cf852d13511eae0ba86c48f07086c6d94687843634f21d8c52b18c50ebe373892e87371b9c47c436982521b9c4d242d79ba2276a0e1c21d0f5504a637081c30252245c20482ad1631070e1b48c550385073e0848a24838704a41cd83af07621b9c48a88bb038604a426b81ce8387070c16b891501b6018c4398c610d0e26bc49784cd0a36042440a877d0f06275c3b987a7158204dc22d8b3a825304a43708de08f2f3084137823d18c907d60fa89ac8eb30354690412986d204a2393c045178918a647989b304362aea190c30d061e2462094c6af0dce0b5c48a86290a4e036c34388db09ae2e8c3f881ff041a23e4094861b0d72232a094c1c301b61a1c46d82f70c32015c190840d138231e44d787270ede1ddc11987a513e604a2393cbff18b10c8606d87970f32273c190875917fe04dc137809f01fa08d442b468790e631845da89ae8c53245443981c30812049c49784bb0c5226ba331c5930e7118a63f38c6106fd07d648984bb125904a60d984cd0d36114c39c850308d6164c09484bd1892154c2e241998d3e146c26684f902120c5419e86630e4e1df43c184b108521e244eb87a707060e143438545033218a40fa85a10faa342c3e94de3861e2c6a0e1c6e1038637863738ddd855a27125f0c77713e6341a58fc21b041a26cc67488d4838731540e1440b84362e420e1cddd0dce31641eb8bff125e1ddc3b981c3135e102c28d86e701b60d941ea813501fa0d341b98de083871b9c1ea8be10386149458f4be197c226da58fc6e71bba0d9406d8c5917fe1ddc3b9813501fa1bac4db85a7163d378656788da976b337c6748bb51381377637082ad1bb1376e26784e29753185410882688403080411c8ba89bb31b9c48a4dd7917616144db4c598d5e1aec4a34369824e0da25f0c5a718b22f1436b85f908b12f1e28d84f90d0e2f1c5f04d5d86e6357266ac19319a90da609683689ba7036c691851b1ba30424507495192a2234a6d4c5a71b5137362578cb91309371e1198738995b32b42734dc386320a4c1c14bb78d660042102cc29186a177410285d887630ec45db47118e22179a644c30f191228fa6e0c0e104320caa614c559185115e606f85789b7b002c00187fc86770cec19e824304822a1a6dcc68f0bbd328635886b3194136be10a8a949b3b22cc4518c0b117136660698a5194a20caa2a7c731026d04765f9854f0239365e4d48929181626d26cac5d10be1363e6c784f09b2303c40c64d8f89de2cd4074842a9afb)) (q (ReplayFast.packedGroup 6 0x12e4126c68d0ea506de293891301b633544da84e9189210d44d689bb0a6228da0b9c91310de0edc1d088b9003a251207bc0ff1382225c66a89b5122621bc0b983970fa20edc1d083b519b2268c45c894511ee077c0db80f70b0a15d44b1824d0ca224ea07bc18d01ee30220b9ca1912ea21b448989fb112e33544da80571322268c6cd892d13b61ddc3b9898309f205ca4c8c89700ae116407f89c11386264459049c3912e25d4293886d01fe27044e1856911722c8466a89b503be0dbc48989fb112e21bc6228be917020ef447b82e7128a083464b8aaa938733544da8c53135a133407f89c113f6244c6f186d9128a1aec4e14a1981fe270466a89b5143216142ba89630db21adc4e14a199432268c4fd891301fe27044368cd5136a25d46cd892d13b61ddc3b98537112e116402b89831b122874590498393f6260c44b4a198aa625d443680ff138227ec44b891310de116429380570dba1b6439989c3159e04dc0d980fd13220dbc6228a5f170229d439a83d09323225c66a89b5122624b45e2867b1359260e4d68ddf165d25d64ad80ff115f1b9c4e0486d912e244c06d89a3018a33544da80d31172160429b84f081ff03fc4ad81f58dc2336a07fccdb19aa26d407f89a30a6e1a9c1bc88d9112e015c6cd857f02e613e46ef892d02121ad44a289fb129a031450c417399aa26d44d18537135a380c45740ff855a225c293891301b633544da89fb132225d4437886d03ea2364222805713762a8c4c1892d18a60dbc35a89ad128a13341878de3181e2c4c2a9876f0eee06cc63f878713e61c5445c8a3d0df223dc2ad81b902e610dc07f8c8a930733544da8913112e07d446c8aa300ae149c22c80db13f6260c4d685311c1e276a551ccd5136a31dc6354983912e244c06d89fb132221b4041867b1892154c63541f5912e149c48980db19aa26d44fd899110da0de43f38c4f130624b40418c490aa61ad4635894507c607d24c1ccd506f2313c44b891301b627ec4378a4319d21ad445c89bb128a341c187839f130527ee44b8cd5136a244c43783551a9e0d6c1b3892d11b21c34674812d134626ec4e180db086a1b644e086a5189e341c3df89dd15461c544fd8b229547244c55188f695db2bb42804d1b8f5e274c5748c210eb6330a0bfc70502fe28825b8c12b028629320bfc1c317d903de07a817b017e059c0bf80f70e6a00b45b8841c82f705ec0c04cf58842106c182839293c30dbc4f04c6b92260e5c35a86cf18d6251432d839d11ed336e35789c299ab1b9436f81a5138131fe1e48c7e99870c3c1d0832297f70ddc5e8447d877a0fbc23e41b780f22fea0bec1b703020a840be82c28a5f14bc2784c8b861e0e22640c52900ae36622bbc5770eed012e177804a98ff1b3c32a8c6a98ef160c6354ba582b22e9209ac105036a04d263acc77172131ae35986b112c527ee1fb89fa98c7108420d83f9168530de1b8824b1a6e29a25eac3710226075453447d193820e5c1da83b70742336447b88b9128a077c2c081ed186e1f440748bd4986f01dc6c84c09878206040c44bfb8d7e1af44b14bdf8dc2046c4e147538c7a184c2ec471f96de0bbc12e8d29110a083464b825d1a522aac35a89328aa306f46cc454d8e3e08fc38d41f191da343c0f6854d078207b40c6818700ee05a43fa41ab8aa206aa041c10901b60c3403187b90f86279c11987790376068c19f8b3b064e04dc09a8cd505a2026c04184530ea607c25ecc063061e28125e8c421083207841c947c997a21b4c34687c892d70e141c1815702b225aa5e8cbfb0da52a062d384ef0d6e2a0209ec13d017a31d25e5c3210645193648a83a71141120e24180130012004421584ee891f1934158848f0bc107c612f81f0977f0e5c191832b061e034c49983c3114d2d4e3ea895e961f199c11e85f695f301544f8c2f904dd08c611889f11a752a9621784648cb319643288b9c94ab08341344a5388a630e24f8c6b70d7227962218b9d09e613bc05c84a30bd525fe266863d00c610d455d85190fca1fbc3f68c57140a1de44f985670ab217342e7832917762efa48fcd2713e120ae02981c102711f560968d288cd7036448f43eb8c22330a1f4c4530c2208fc186806306461dbc3ba89e713d22bcc552833f0bea2a7c1f583e90216174c4f246239812317a2f6ca53065115de4f9830a8aab0be41748a2088e708341868359047e2d4c54e43f18c3628bc5f3853712fd0f4e2bb8554854f29543ea427f8cc2365213bc30f04360e74191424d854e20641614181878206dc15083f0828f23946068bde81f71b844d38129113502e605c88c7028e0e5c48080c503fe03ec4ac818112be09344428d2906561ddc3ba877315e62f44453870112ae2acc2f18c6304ed09360c080fb12b2051c01680e701da1fd411181a507a5060612480fb12b202e44638147072e240406281ff03022214694832b0eee1dd43b98af317a2229c38089570a6e08c62bf8ca0830309342f640fb8172051c01685d5045e33d407d81a51bce02e401685d5046207e40a3822f19ea24041cb80c503fe181407d81a512ba09fc69480f3065606043ba863d13ba34f4690895b0d4219aa13fc14701721754117802d19ea03ec4af81a501da09de35d83ce81f71b4407d85f30492093629b8db30d621acc0a28af9173903ee36880f30796) (ReplayFast.packedGroup 6 0xc4054031800600c2412c00317a120660018d8e8257000c095440580061012133c00304cd0a2e001828a803b000c00e480780062d0a3ffc0031af11fae0018c8e8fc3000c52146ed80061bb23ebc00317d11f360018b8a8e4f000c393471580061c5239ac0030e6910ae001842a8f6f000c40c4475800611d23d6c003167d1bce0018a488dd3000c53745b3800629b21f9c00307e50e4e0018392812b000c04a4481874625aa23fc37b0fcd11de1ac89da8553186c2f440f98afe31e2079c3b31ba9010607987ff0dc20102079c129100e03cc29b86e881e7000c0948807024e11d4215847f090213cc24180f30b021ba2046c0d301170edc4ed40859932143a021c56901be0edc00680358e060ca2006c6910fd5002e36f87b28007000c006800b006a21da020c6af0f6500fe54f88250ead00d6046808b010a0034001800b007e14c429b853d0fae28d43fe80350f5a21bc02087b6806b00340058003007e14f43fe8085011a022c29b8a350a621f5c23b84cd0a2a0aa442c80350fc20d6c04184b919ce1eda01fc00d0006002c01f825d00861fd445c80f915ee1ff2021c5b3007d010622287e0807f00340058003008200fc3798a570ffa1eb402188f7012501161778472808700340058003008200fc3798a570ffa1eb402b82a9065a010c046808b010a01143db844d0fc2111451a8d7d0fae04242908479018a034c27b85810f991bce006800b00061bca2f7c6e70ffd0b762f782dc87e317bc6d4409387e2024a457c5ef1b2d21ce2f78d9c90db2b1c049486b95e2024a431cd010125217e654809290af2cf4049444f889e024a0f4c1e9012521462f789968b7717bc2dd4405880a024a133c26701250cde19b809285170a2c04944b5896a024a424c993012507ee2f781fa80bf017c049484591d2024a41ecbc1012520d665280928fa3337c04946ad8d5a024a12bc25701251c9e54c80928ce32f0c049466f90be024a336caad0125193e517809284ab0954049425384a6024a2fdc5fb0125191e336809284a3094404945f98bf2024a30dc61b0125187e30f809284b717bc12d42598bde0962301c5ef0cdd180630180928bff180404944a38bfe024a22cc5ef08b10eae50b8092808722bc1548859006a0034001800b0086145429e85370a6236f4403886308ee0eac42b883c87570034457853d1b7a002c0018537100e14c41d5886288ef00340058003100e04a44288379107a0eae422886f10d9010e45780430932128c0068003001611dc3fa85c90d4e0d54323880701f20eac41e46478086127c25184ee875722bc006800300161b843d9872710c6010c15481290a32133441a81d9108a1f3442483ab01be15a432388730caa21aa23bc8af08ee20f42d9c3790fce218c49687d088ef022c23b88af00861264251800d008200fc52b8dbd0b8219c432785b290df0aa4196804504ba302c0f4886e91730034001800b0dc2046c3d94043808622be0068003001621de00a88d9115d010e021883d11721c9c43b86e110a20de43f348b9808620f400680030016218c45c892d0fea1b843d98af7023636f2496c53712270de435348b98552216401a800d0006002c40387d10a2a14f46de812910a20de442bc84506b6036c0418d0719ce21aa3e8c00d0016000c403803f008203e44288a57161636f430f8621012621ac33a80db108903e6006800b0006201c01f8041025220d41be81511496076407c4043801a000c00580430de71fd4006800300161b843d986af10ad010e02186f3106a0034001800b008200fc52b80151536201c36882ad0fa11bce496886b001a000c00588b90de6010c0068003001614dc489492d84ba0aa4196892d10c6302c4378b3d0c362852496c043008a0034001800b178a244e00a88d98d5e1f4637288728de70aa402280410de628bc0498c0b0a1e218a379c00d0006002c0218671002a14a44228057024e0aa4196808d01160214022886b088a28d46be8863021211e40628c688ce3211402b82a9011a022c042800d0006002c393886318161484084886f145e21ac2228a3508f203140698a2903be1f3223cc3610de5010e23c808d008a010c33887d10c0621ba45cc8b9100d1f4643b803f001a000c020800b0fa2236441a47d190ee0aa400680030016302c43188f70a621f4247bc2a91816193c43148d994ae1f4245cc4451089225e1ea841890930c341d580df1635126e1cf8a96880f126c265435380ae2de2154c89705520e04424808d0116010c02086af06a6357c1b78406915f1b7c43b4897909221cc42b8851008601041b7835107f61b6443b486d888a21aa42bc6e710e51ba637480148fa31b7c00a42a99092023404580850086003400180410016273442b887706a60fbc37087f4836f09fc5b040f780260aa205fc0bf0355024e66a89b501ee06dc049895a8dbb0ddc1df8bd108360c1c1c946518c961c0c5838a0083eb10d464341b783ea22ba0b9c6e1034903fe1db85690db903de4fd8897122603fc4e080f711b22f7c4ad837902e6194445c87d1134615a40db87c30f7a1de44118d23125a1b14674863d13751f461bc8cd50e1a26d2328c0f711b2225c5ef895b06f233544da886f003a2514328870d1345194607f89c101ee236444b89fb17be256c1bc81731226303c3bb877513e6277467389bb086a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5401086ab0c3e18844d984350b9618f43a9870f14750e9e437895706f20e9c3ffc5150d4d0e9e4378957107226cc4878379132225043ff88b500420e9c4d48a27133e15a406f843509d2282c51f43a793222504487830f00c600844378957107226cc3ff88b5074e262443288f3133e2a6c44987f101a6181c2e58453147e32243b7877509a613544f489dd0c3a09fc69f8dc50ea525fe4bf802093230084437895701ee0eec18086c106f210641fa8d188fff21bc4ab80f7078a0c0401083790ffe25fe36c89b8928b0de42104089800a03ac03b808891e71334349486f8dce008207bc0f7121d096612c834a8d0f197c30044738eb60caa07bc0210db226e407b89b3004223cc322868708e624a41ba83b500c626244328a8d135234144f78b1f07561a9c4cf8515099a010c45a81d7188a0ef44a0830f10a21f3c3e38779103e1c8c59986c5019e03842ac856715c5214622983fb167603f455840f791e611cc494868710a2184c10d85d506ea00841da898912da21944f7899f01ee10d43f689f30d4e2b6428a89a9166e25fa428c8f30baa0084322868708e624a41da86c11a3234144f7899f01ee1fbc3f48779104609dc4378a3b128231141de88b48d0f23cc239892910a22c7c01088930d0e26cc31088d506ce0bbc36c8bab13721d5c4e78aab10b11a1e34380210db226e44a2827710b31aec4a046878436008432288930d821dd457989dd1a321a1c3e8894510b12146239892900422f9c682469381be15a458d4473861a0084479864508e6224c1ad86931366086c4ff877515e6277469e86d91372320c46a811b13211a4e449835b00420c344288a9d0eea2bcc349885999062352428c893041a2354349c85110b111ce01088f3076a1a4c46a8b4505de1dd44ee89930dce00844ab837b0d4a0eac3028472932700846828a9b01ee267a349c0210dce0df4479869312ad113e1be84b50d5a36c42274693907226cc10d80210c8a255c18683b500c6264c2e58d3f0fde1fa44ee877910462a6c6b8899f0d26136c362499380420c341da861f096a267c3558021131225b443285351352184c4bf49918fe2255a4b5c8391365216641c89568f6f1edc39a82b502ce21624b1c5150a6a2d444d4486f80421b143738569151222d2428c6e10d9a26e23e9c6b90d6e2832010c021121d1b3612e811a8c5308445c8427b86d609ea2afc0311a21091e4338a85048e040460044a5877e21ba250c7ad083d0d761778a5481ef26cc47986410c5100864db8021081235a201fc20d07522d143ad835c804312844db81a512ae267c010803f1126036c4d98957086a149c68e83790fe2172c304855f0aa613a43df89dd10a2177431881ff04361ad447983c706022c8c16382bf0d661ac425282e101ed157e30485cb086a1ad404f830f0abe1b3c31886b10e16264c3f788f30ef2086c5af455f872e0f1c2af85ec807f26cc01f837b15b226a435986b1141a264c479821b18ea031406f8abf116900fe4d98553007e23cc1bd83c7104a027c1878ad91352133421a851909c21ee43e18bd90ef2172c3f888d5042a1acc3588a0d0b1e22d406f86c7873e0ca201fc37b15b226a4266821b086a14642708c7d0f7d008623d899f0fa6154c4ab830f1322258c44980db0a4e00fc1e383c90d9a23cc45a86c706521ddc4f984e908620082363c1ff12d619c201fc6b312ae264429380db061e1f4c2a986b10d8e20e450688d5090a163c24e836700ae22d42f285eb1626008430d81ff036623cc01f87cd125126461ce839f11e622d432b8d7b0d66268a4b1c99f135a0dec56c89a907560c3c2a988651312264419481ff12c623cc32b85eb0d661ac424e8a0c935b031406f88b5157e15ec4d1c6b11419264628c84cd061e018c3b78777046628144f9873909c22d2c2cd8cf892c7083441c88d48fa7255c35a809f0d661ac45068993090a19546bd88f3116a0086187839d12ae20e446a820d01be0ca43bb87a50ede27a4119806310ca25b4010889306f62b641d586a71352184422985150e7209fc5878b6100aa13146654021861e0e744ab883911aa083406f83290eee1dcc3b789e70eea25b44c483670a4e015c4b58c130756186c6f585e5170e10bc0358020894326dc26b89630dc2255c35884a1132623cc4c88a9b11261acc50684430caa35ec2f288b50fa6186a4c8c6e112ae26cc54d86e112ae264446a87f10d6212844c988f30d6a027c26b889312ea351c3f087d3116925d64ba8276932f0d9c44989ef06b224a24c8c6e112ae1ac4250899311e61ad404f8a9b1322224a4c9c3c7164a2d3456280150cb62eda4c8c05706ce260e13b877515e60bbc44448cf86b2069a3f8c37910691f4e06983b30dc225ac4d987f106aa0d9c35286a711aa1f4c4e488cf0fe525d63ba89dd1ae925ae0698957107223541b3820d01e6015c3088c9092c706944db495b962e2c4c07e85150a1e35aa4a2c89306ce04b446a493b841a0bbc64b80f2925b2eec0708c3491ef040c09b47c98fce243a334c4530d362cec66e870a87cb0f9433487c88987014c26148e9846627a46ad40ad88360b640d080ad0129209645c882503a21cd2001c00318c51b7600186dc91b3000c5b8417b800605ea45cc00319e921de00189e090df000c5fd417d800605f242cc0031811060600181809017) (q (ReplayFast.packedGroup 6 0x12bc03180150a4614744c08985144e27bc287837d12421a8c07e88cd061a08fc30285f718e20cfa03fc9950266260403f88cd00c607144c6811d111604a441c894e838b12cc25784ad0b96182421a8cb6823b2654099898100fe020667988cc80ff2584040807f10aa12c425984af095a018c0f089851b9a13343e787cb04661de43a6876d0fb618440c98b2708d617dc08e888b086e08fc11c825f0d1e2484193837501be033c26f8ac90dee00543a485bd0dd607120f0c4b3095e12b4031861103aa2b6c44580db00ae11ac3d087a913d21de40dd85f7023a2b3c34781b3064e08fc5c9820d12420e5c3e688ea83ab31544a741cb8dd60052099c995034a265409986df0029064e25884af095a015c308846b0f4208cc4f484ff0d1a0472099c4b10966018c29b813b0dc2253c35a8d9b127224841f186d310621e145ab813282771abc4cc41339226233208ec4af096617c207bc9bd128e36bc46d409d9bb21a8a02dc1ed103101661dd8824804304ec09b81910e35005600a80f7013a0084682805b153611640e5852d197d005604e80211a0a016c00a80591366193c276852d0552115c0f040598042341402d8a9b1126005446a80570c32243c07b8929061a027406280630db201644c4896d10ca18f410a8a730ede1ddc3ba89e70ee62bcc4ee8dcb17560bc4601823b05f210bc21c8c23150e11e40998515032613bc5ad85530e5903de04e80c5004234143608d1900b62a6c449890f00b2005446a80f706de1f743eb8be7144e145445a81cb076e015c30d89b3042a075204ec0210d82346402d809d0a5a212c279849d0fa502760108d050d82346402d8a9b1126005446a8057121e04744d982150dce016407b8d6b013a24a46f587d7116a0edc06981d599da294417381b3170102760108d050d82346402d8a9b112635ac4d4801511aa0164487811d1366085430a863d0db22624432826705e210bc0ea809c84cf0c3402b87e50fde279c3bc875f19c2068c6618b5b1755047608e80210d82346402d82670552193c2758c5884cf00843608d1900b611640e5852d1096152c12bc4f30d6e110a0e5c459004234143608d1900b62a6c449801511aa015c30c890f00b203dc4c4896d135235ac457845306de1f5c1fd86bb116a2d944a080d3061e28fc4ad87770eea06cc0dc87730f4a2bcc20f813708d20b9c00f8796823b008468286c11a32016c54d8893002a235407b811d1366088c0e584f30a5a115c0f088af06de0fec5da834a83c3186c5f3885e839703dc11180211a0a016c54d8015112623542f186a317ce14b422b88af04ad047600a802111aa185431e81ff121e1b0468c8059023a10bc17881cb0fdd04760ff811d03ab008448786c11a32016441381cb8ef2330c42c411d80421b0468c809d90b2008431e890f00b60e84362855309e902262908cca80b7016c4a080890d7626e2044c6d90041016e4bf899f121e00841d0805900b6224c607876f13ce018c68280f7023a22d43eb8929183e005446a8aaf0eee1dcc06d86e7131225b443280890ab22b3c0e4809d0c32303c3b789e700c6307c3ba8af30eee1dcc3c380db061e2eac10980570a4e04dc610826f02021bd46124089933e243c01083a100b2016c4498c0f13a2208c3bb89f301b6005446a898912da219404486c4823b267c48780210742016402d8893181e2744411877713e6036c00a88d5131225b443285691476022632186350d0219f429380570cd6376c2488d1a80b700843738d05121e267c02c837b00b615a406f8a3f0eee27cc4b186a680b722d407b82ab12ae2a2402d8c5106f6311a02dc8b501ee0aac4ab8a8918a20dec1f94059802a23544878059132e267a02cc021121e005446a836711260d8c02c8a89116a0edc2b480df00b626cc10a863d0c2a00d6583803480b7005446a890f06b224a41b1895706ce224c02c81e10f5a0d5402d82670d59016e00a88d5121e0d64494836711260d8c02c8a89116a037c010856912ae018c3608a8d1352146426684e31a321ee4119885080b3016400a88d5121e0d64494836312ae0d5401086c11702346202cc01511aa243c1ac892906c6255c1b3889301ee1cd408a83f915610056387811d116a0e9c1aa80f70556243c181801512520d5c4ab8a8918a2108200ac303023a22d407b83a706aa072c0ea8089156a0054482822500b601dc0198285049e202c04a8059092a1322044c11d116a03dc04485f3074e0d540e581d508061ba402e82fb002a22341a3828681130e9c1aa811d116a03dc0e581d506060aac62881d708fa105c04487ad002a092c53f41d5822603940ea8bd5012a1f7c1fb85f283970c0c08e88b501ee0e9c1aa82ab011e072c08a888d069200544828bd50be631445384349822a087c1a48c3707f217ca181c0f7121e0e9c181830112ae17cc1ab8a691251047647989b310de1c3c08e89ef133d23ce674886e828304ac1278141149921be43788f2823b243c0108569076e047431e84350c26315a479c61f1aaa0e9a437c3a71252243c1ab895712d60e9c487835712ae1c3c08e80210b962a6c4cf856901be10d443784e88e1f0e9c01086c1025a346208ec90f0e1e267c28a83a706aa218c22c88f3112604b46b5811d1a8d23ce3878af7133d1c3e28a870e90df293c3a9424d886a0934273470f874e) (ReplayFast.packedGroup 6 0x160c35384778b560d5423b85af90822bba2d5cdab0d4e0dec48d4021805e037c1b3852700ae28f46098af50041169e41c85a68b5300bc18789cf13ae0ca45dd8ac10432081c34684cf13a60a5431b87208b4f069437086b30d62169a23ac1a50dc2169423a45a7973a188455b45a59072240223ac6b5013e069437085510d661ac42d2890b179e2e7c48088c11af617ac2f38671114210bc24e84470c0a2b1436788df072e0bbc2d3837b08ea1a9a2d3c8fd118208fc18a887f01ea35941f580c30ea916960d286e10aa21acc358890b179e2e7c48088c11af617ac2f3861b06de1f74450842f0c0a11d636f851501f21f2443f890d00ae03542668453150611a20fec6b30d621ad40088013001225ec215839d0bd6195c3c940c38f0e279c54283e310ce03f41c28383046a055414781fd018611d2184c08f0611168e3708b9c8aa3310c08e808119410f4e1e981270d661ac435a8811127a234432a83671af622c402b8cef073e161c4778ac5093a077c2f5852903fe15422c3c36712750f4e1e9888f034a16161bd86a70b071b7c07c43d3834a1ac454d83d319421b7c04045818026266a1fcc41b08420fe439a40af88de02bc233457f81261a9a2bec1df0d9d12b665884f1095a0472017c02f120d0fa61ac83e88aeb1a6c50d433b8d3a0cea2b9c3e314b5020e1ad808287cb1a6c1f24571841a19422a6c367190112be257854c828f0d9c0a342d786b60b5a2a5c35b141d14fe1db869286a718441a943698d360da229ec063191105061bb8140898714a426144ab8d3612aa29cc367195514de3078b0e8a67186457c45318a5220aa295c35b1ba513d634a8d0c89db0dbc5c0400386d6000a0d1c35b034513ae1d4878289930d8c6d744c786b6348a259c11d124512c62da853e895b16d42d8447f8b6a16ba00ac5c7002911f62e2801488df170c00a44678b820052232c5c90029078e0f1801483cf079c00a41d383a60052220c5a30029105e2ba8014880715cc00a43f78ae200520f2c1e500290fce2df801487e314ac00a43b18a6600521d3c4c700290d262d48014860716ac00a42fb8b4a0052143c5a70029099e2be801483c3161400a41df8b0600520eec581002907660ec80148397077400a41838b0e0052099c539002904762bf801481f314f400a40938a620052040c537002901fe0ef8014805f01fc04088cd023a222c017894f0252260402b80f9018a186409987a90ebe024c08e888b005e253c09489811566072a099c4af095a11ac2338515085e13ca07cc11d11160204466807f005e253c094898100ae1b844cc84af095a03e43d481330306263430b846b08ce14542908529085e26145408014830704a44c0861b0c9e2acc28a8aa7002904ce08e888b0102233403f8057095e12b40ff8215131a193c1548515154903e603f811d111600bc4a781291302020446681bb0ebe34c400a8ab30127186c6e4898c805f04cc04088cd023a222c1b3807f06de248418680f91302036c222898d0c36024c00a81e10f521de40dd83271a461c0466b81ff041a0e5c45681b30ce217a442288eb005e009c32b818283c301fc04088cd023a222c07c8981088a26340498015095e25ca07cc13306de07844c2811d11160204466805712420c341b3807f095e12b429686a30c9e18144c6821504ce25cc2338015085e345407c8cb509e622b44ca8553018a18f41db8703064d099e04088cd00fe07844c2852d0c9e263410a86a30c0a248408e888b0f521e8c3bc8a4114e6031406984f3115a10bc53d8cfb1329078608e888b0102233402b8921061a0d9c4b0846f10aa12c425784ad00c6148408485050f9e1f2c0dd87850e9a04dc19f846508d6036c06480d7046e185c3ce844082670204466807f0756263410a811d11160d9c25884af00c611144c0870d144e00544c28d6b0dd625cc4a787a10f5208cc3bc81bb0ebe13fc2828cab17561a4408488ad05de0c8c49088eb072e21da08ec07f096212bc256806302661a94302861b0d4e26344f68ad90a2a260408e898482772b2c09d41938bf60d2a099c37b129e04cc3738994823b133467b408180fe187c352837d111609741bc894f0dc2046c4cc407f80fe064c040898d06aa018c56489ed15b2047400a41c5959200520c9c081131a01fc031888b06ce0d941ad88cd129e248409689990dbe00546cd81931301020603f808111160d9c1ad88cd19d22482040c07f038a253c1b18080838b01fc67988cd06b224840e2899503c21f720e2c07f06aa33cc466835912422b2400a89ef1936260208ecd4b038a260203fc07f023a1b9c4a7411d823a01fc1bd825f8d4e078629e813a83ab328c5ee860a823b047403f813b8dca005208ec88b027604720c9c527038904ee03f84b1095e018c28a85310a6e26144c0812901b61ce40c9894f190a1f3c46685690ef20de44568a3f003a027a08ec88b00fe018c08e87dd12420c3436c87dd124212cc25789990d461a9c3028379119a08fc2fb87f90f0a0cfc07e810907e2261208ec88b00c6253c09486e11302266408d811d130a14840c9411d88b20ec203fc99500fe145422c811d111614a42938521002a26044c287e70d5e34b44cc8cbf0dc20dbc4a7411d823a01fc4ca813b130214644c2847f03a904ee4f6813386f6253c370813a823b116403f85150966))) (q (q (ReplayFast.packedGroup 6 0x254c4a588e50bca1a941878485073a10bc24e835506e60df435186cf0646246c4428515079a1dbc3bb83e3159a036c0b8878713e604141c18385158213a414a84cf02ca15bc39f86568063114c4f48c95182a17da010c1a50dc2154401083d31215008635a809f034a1b8422381fd03fe1abc35986b1006207bc2d188c712020c3c04285e50d461a94217849d180a0d541bf86cf110a2efc19683970b62112c547877705d21ccc4f98020810b07f411581a50dc2088c3fa80b50c321ad404f830f0d621acc2d1844703fe186c2f180850d9e0e5c15d83cb0952229c25e80df08ee247c69388850eee1dd402b852708962f8c3b987a515e604dc13682cb05f2064404484af08d5021635886b3010a168a0f7c031088e069435986b1158a07bc0428bf483df00c42238ac50aa207bc2f2849d0e2107be0f78031088e2b140fe81ff034a181430d81f90dbe08b60ef8a33041f0dec0e241f98d6a027c187855301b60d9c193876f0eee1dd44f3877313e62bcc57780570a4e2b3c09b826d09c619ac0c882390e8907be0188447158a069460880858dbe077a018c6b5013e0694370844703fa07fc35986b1045a1604018890111be23046bd88a1010a1a943518be706aa0dec28a88fd10fe015c06a894d02121b7c5ed40858dc22404302861b05de02142c2887e810b199434a86e11202049c02b847511fa0dbc04286df0f9102164868a1f08a608d42fb8b1d04d500c635886b303fa160411686b5013e0694370844703de00c42f28085118e23941ce85ae810b186c22c86050aa2069435a809f088e07f40ff8d7b03f21bbc1bd836f0d4202141078833110e21e44408891073e0fa2377c30f0d4e083c2c1839f01be0ca43b786ef0e01160e2c188788ddf1a9c187806317fa27a41ce86650dbe018c07c8093106622441f48453199a1c3a107c0db061e0d9c193877515e61ddc3b9876f13ce015c136823504721bd437741f98c361164302830f00c622fc44e839d0cca161406f83290dbe1dbc4f3823313d207e4353871b012608d465d88d283f321ec1b786a1118602141f181a311a507be0d286e10d6a027c18780630d621acc0fe8581090a08b422381ff03de07e438288c7117e20ec4648d7b073a227406f83290ede1ddc4f3878704661dcc4f9870d0e360dec1b7887b1186149c1f18c1f174a15241c18291052a1ab410781b91a5d1c6e37088c707561a9c2c2887b0dbe024c4698a1f18be230a386c6e1118e0d54353858510f61c346b2470583fa07e42a881a50dc21ad404f830f0d621acc2c0844703fe1c144728d7b113e0e7c06f83290ede1ddc4f387730dde0d541b386a70e03160c43e46ef913e037c37088e50dde21f402b85270e0204dc07e871b06de0d3a38dc8e115de1c5e327809310ad1c160fe86b5013e1ac43598581045a0e7438285ae8ddf0dec1d58aef0ddd1c160d281fd03f21c141aa836706b21a9c2c1870f91021c3637f8a1e8e0b111c2a881a51af607f40fc81ef0d6a027c0ff86f50756193c1b788570dff1b7c04946f595561dd4579830f00c61dbc5fe878713ce2bbc37786f48def024c3ee46f58c220c3c03182ef17561994426827110f2220402a804f06de0d2c1ea84808ddf1b842c185aa8b5f069437086b5013e0c3c0fe81ff0d5e30342258885180a36cc3278dab0b560d542d78bca805f00bc496417f805e05fa1f4c02f07d1020e01780828dd300bc5fb4555805e1552240c02f090115be017856e8d9700bc3cb4205805e0812356c02f13a50cee017833a8d3b00bc5334019805e0062349c02f186919f60178d328caf00bc5dc4655805e32ba328c02f18cd1676017859c8c6f00bc3944617805e31921f0c02f07c1072601781c88bf700bc510456d805e15b221dc02f087517ce01786ee841f00bc1074471805e11c22f5c02f0f35172601787b48b8f00bc37f45c5805e1c5a2e1c02f12cd170601787ae8b7f00bc38245bd805e2d6a2d4c02f15c5169e0178a86867300bc19c422d800a003c11644e583ce1eb223ac31507c608fc1b08b88888f07f435986b10caa00440048013034a1b843fa8657107208b20fec1a50d661ac435a86e1013e11d418785a709ca111c32a8657173a07f45fa8793041a0bbc22585851465112e06d8367192e0ca2223c551088e1acc35885eb0d9e127422544e5888e154435986b1145a2042223c5a708ea06943708551088e0f4e1e98952888f11d436485e70c0a17ac21786710d960e5c2d386b5013e0c3c0d286e10d661ac42238bf5118e20ec4648485092a0f241e38665113a22fc06f858510f6149c36f85a90f46139435385b5882a1192272c52701be2fe404987b90f86234c3bc84531966327c192444788ea1b242f385eb085e19c436583970d6a027c18781a50dc21abc35986b109ca16c42c28b9d180a36cc4538477088e16ac1aa83cb018a2394061876f168911de3578c0508ee36ca2d8c3970b62349c44288a7151e0f2c3ab81468b630e5c1e483c710f2227c1b38a8f041a0bbc3ab8baa89cb10bc1cb830f02e2037c2d885b50d4213943e18779064a0ca448f8367041a359a272c51501be13a42728563099a024c4aa8891078e161c62645b581be0e5c18786a706aa0c943b7877713ce1dcc57785b5078e1f744708587110116d606f8b9d110a125429c8acf036611922d8c0df072e) (ReplayFast.packedGroup 6 0x6bc47c839b05ea1ad44718279010223bc1b882ad00421ac435988f514ca1e4c2e586090afa35ec1cb889f11be034c1a78b59061e17b217ac279012623c4229808111de06bc47c8631055a008447a870b13d62bea13cc39b035e23e43ee88e10d461a9c3028279004223d213cc39b06f222fc11f835506e2175422c8d130b0106be0d786a7035e0e6c1b885150126020447888ef04f20eac229860d05ea22fc02b8c0b11c2237c34d84cd0d82239c41f836701b61c2407e8107020629ac4718d53061e14f451f8b1b0ba21dd42b385590aaa17045798dce85eb0e6c41c8279812623c404088ef099a14541b8883f11ea18f413c88bf05ea238446f857b810612e217ac09311e2020447784cd06e21f444c588de84f323d404088ef0b160dc20d7c39b06e20de41b788bf11c2237c13c8093010223c447784ff035d09e6351839b06de238446f830d00c60de445f835506e2015c13c861b09fe116411f88f105ea23bc06d8527144603f428882870af5072607581c885eb0dc41cd836f06f222fc47086a304f213fc478861b08b20bd42bd4279917e015c46f88f5088a23bc13c88f10212148423c80c501a6227c2c8c1dd09e109e647a863d11be049c2c8889f01a60edc36c8a730e0623ec2a9828704f214322c8c07f03ba13bc6368587892a11922c0c8f511e20e6c1b88587144e16022c5c44511bd161e47a8371024e0dbc6be858191be111447744ff84ba13e4605864f0102215a240c0810fb90e6e240839b11c912be29084530a86140c25585eb020e33921b8c37111de12bc15686df095e0dc447782ad10fa03e437084fe8af71b6447d454b81f21f72257c87d095e03e41cd84ff94c22392171c3fb0dae1adc30182e3069512be37288f889331a7c11989e911d22cc42fa810b0b510dc643e837111f22a6c240c17311c90dc643e86e7153623921a8c51908a6018c31e8d62869f034c1bc86a70dfe23c436f89cb010223ba145c8350fe20df4472887d0dc21b3447d406b8a763422034c06b00d20c54240427d88a61994369882f105a1e9c3b684ff0d1a13d213ccb350e7613c213ac7770eea27cc4ee8cc6849f145c06f8a62845317ac672422181f204aa0f1c15d02ae17ea0dfc68f070904ae02e81e302a1049607c8daa822b0c3c0df40e589a61d2a005c30f0d8d000e1b8800302322934092812b0931000e072824f11b204544038113000603e4276827504520884005427581ca045412788d90516201c27685bb01f214ec28a80fd000607fc13c82750496114c59d8cdd177909e612788d901ca045440384ed01f2000c0ff828b05be26c44d584350b96182448685dd0fda27cc18588b30fc2216a13ac6df137d093e1b886a681cb0dc4526812b024a054428a81250a76039407c412580060dc413a805d0f5a0d42072ca4d02560dc40a48003149a04ac0928371069e08d4072824b8dbe269a092c4ed04fa2f9a072c0c506e2296414580e5136230fc67989be81cb0a2c07281410ac616ec062812508a6165c64240e58dbe03920a0c6df1179049636f89b080070a2c1b8854b0282000c11a824b049e09e40a88149018a04942bd858b05be22cc07c8ce9095e26ac57287f28af70dc4127814104f2126629a8150824b0504127837104f2054409280f88903370c240440f8e4a18aa127c003049e15ea001c14100060dc424c8807081e2f5a2bdc115068e1e4404a412589f2152c1458a9b19d2352c36f89a7137e13043728125138a158c3f088bc82830acc0a0454b94d20fec3c844af93622e144d542ff922e25244df88fb037f0e740df427985fe09e43f542ff86e20bfa145c28b00ba1c9a250c0df18e90a2e30f828a89330dc414282ff8282017425042f587e211da168cae90b7d0b1e26a810b0a010ace17f812a83db015417a842683030dac00184af03a6201c20c417d872e108420d85b307ea0c146a8809e82f706944e24125899a114c0924135939e164204dc33505a2034c4ed87770ee604d409b854b013618da0b5c6c107420edc1598949004622f20b4c21301ae2912071c7b10ca902ce3818ca280471af41dd80e30f6e05ac0bd80230d7e3602011c1ed00f206240b481670f6600b45b68023058e0a8424c80b3012905ae07187b707762fc40c0807f02fa05ac6c0865b0dca2712071c0e3138a15ec6c086e5082d15ee37281e0842f085c5d3456f80c62c22075c05113e1038e2bd8696816f02dc07140e581d603943d945519856210454a454d850e14be049850a8a57100c0ef881089c7074c1a480148993201c20f44af8f5a079c00144a982b205743564477850e142a23ac1d303ce0252223c0930d450fa61d983d9837a15321e9c30d00c628ac6e54161878a21da04cc0f90d55006e10a836309920c3c3b787750f0e2bcc3b489dd084e0abc15882f1091e006c148801901320f642f9816107090f361db82d68597034c48542bb877622e420c81e7072509ae0498456845708341b382ef03f9088e069858683fb2eac5cd897283f3194c3fd40a78a5e282405341ef8dd602020c8c0810d45013622984c10f4a1e9c66585030a0a013426a859913c616fa0b2c063061e0c943b789e7183e16e43b8852b0cf60f7c04d81c8816b19b442b4085899a146427140218d821ad435886b3034a15440fe81ff088e1b8404f8021044e20e431085a50b46)) (q (ReplayFast.packedGroup 6 0x23fc36286790ab2137c2f885fb0d1e16a4083815f0175036626c812d11fa0fec1b7854701262434040890b0a2a210c48884d1067e1f1c3d181951182015c5bd845301b21b5c0c986a481b3136409688fd06de151c049890d10861454040890b1222134419f87a307f61f1c0ca88c100ae10d4309846d097e131431e890307e60c0c276817d05ce1cd40d78629042231d435d87ef0fda036406a88ff0ed627cc61485f2832b1f443318b6a825b151c049890d0102242c28a84d9024e210c19682051222134419f877d032a04b46b2433f886a13344eb8a411a0e1384614875301b2032c2b38692840b0cb441c84ff118106562a38093121a020448584d9032a302c62f88c10f8e20e45208c2d1221065626c8547012624341968081121609ac28a87f1118207a44888139886a184c34f8109099a240c42180570f76036406580d5114201fc10287b90f861efc11981bb0e9a2774280813908da1d4c0ca84c50d1e0cfa102c435099a13842a98567040a1f943f682330f4a14042368593097a11f22cbc6af1229151e3578d5689b32404094890b03de2404094890b09b21bac35b86b9173e110c2cb44d992021bac48089110dce134648a84d102e62402269c0f90905134648a84d309a202044858093121a133407c887f0a2a245426c8b7d0cea1efc3f889dd118218a45cc81ae89b3031406a88a1079201fc0c686cf094e3042268c91509061f7443f88fd09a2151c26c855f922623022a3c11d173113661b08057023a184c0d7864105de08444448757148232342f044d1890621fc3ee8915121613642af86af0d9e245c60884d10cb623046b28547035d157e48a890b090621fc3ee83c7035e244c4608d650a8f015c17787c089b32454269c1df182110562378467015e10541ddcaeb09950cd61dd81ae842f0cd407582170b4d13463708913120112d62a9846e890712d448a81a50dc2120a25ac6e70907298448044778d821aec35b84ef11fe154c2b0864d0d890d4636c8914864f22dc19388bb06a2069222fc397078e35cc0d74371878e06ba1a8c8a10fe20c3c1bc835106e20e062bf88b286e3172c0318afd0fe61c8c266845e86a31b440a0432791420e04360832707a20aac18086d90c2622f41b888a30fe20c9c1d083790b96120c372837908b2112445884c710f203e41a884771add120e1d0863d061e018c3b7877513a228144ee88230bb21b1437284d908bf22c4224c0810d4d0dc645e84ed0dca357423a432786f21b9436c88bd0dda0c9c20c81e70b650c9e20d842107fe201a144c3bb078e251a128c4d31409092e4f1810d0b7d06c622984ab0a0a134c08385fa829f1ac435985a3034902de1f8850a80d7134426786ac80c30534030814e803b08cc5208aec800f02dc00381af003a2344035895306f60084485888f16b20bbc5d58757139e092a05bc007035e0074468806b00421ffc0d782ef0c32242c106806310ba25940b889a10c8206c44008809100608cc3bc875f14822eac58a89370b5e300c447804f0d1e116c56c8327016e26720d8c1af1342242c0d8877504972aac23d41b18c820bbc30c820d15e627741ae8bab162a35d42d78235111e117c56c868508ae1a1a00ec06b12a61f841bc801d0fe22494485893d061a0e746b98021134101ae4a983c906aa01ac0c1807f0842106c12588d10302201c6a481b1111e03e4237424b92160d9c1ac888f0a962492035c6af0495001e00383c91886120a003c9010b321634003806b06aa34a41af87d5196a257c3bd86df18c2020427b40078b1a029c00380e909e209443ea8cfd01010946074858d1601029e69289ef1a51001e1aa81af000e1fd4053835f144e1dea053c35513d9001e217844912b2184c2f187e513d2001c11a80a70a8e255430e84b4814f018c1af837104a219945a940078892256401380f106aa16340038289014e22143ea884b0c3e257c57e8d38814f163429d80a702a61bcc1a54007800e157a2ccc1af0b320f0c1e48933120216e42dd8885026616c22f1c6130c8216ba2ddc1af0b3216e41e48901078624cc1878397010208c44ac8d7304ee21b43ba88c715e6051a2dcc3c912020f0c49983970b1a16e448085bb0b8300844ac45bb910a0c3c309821b0c8235cc13b871f0ede1dd446389e713ba187c2f086a5085e0dcc65a891b12aa115c08485ff046a15ba2dcc53b0b633424118842f12b2184c10d864116ee09da2cccc430b3116be10d85e08b33163401080810735120e2c6807f0d6a1ac435985990102120a2ccc58d0d9e2bac41084a708fa03a40d58188867f195419f42b385661b722cbc26709dd162e1f884f0867b0f6c19e45818ea216fa1cdc6cf0d622e8427740ad815a10621b8c23517060942169c3f109dd09162f885f505a60912136c60f16b907f61ad89730f521de40b4875f00ae18640fe8a4504da0be4064865484f3128c41e885f0c5a19c20d7c27911f21b940d7434f8caa03242e1847885eb08fc2b7428b944e14b41b78bc884f3310c0d7c39b04f20a2c0d7826b01020bd41d5836f03d10bd60d7808111de09e414588bf06e2162c47a41af85ea06bc47c8279051622fc1b8864f11ea237c22288ef023a1acc3588a9309050bd61cd81af11f209e414588bf06e2008435886b311ea1e4c0ef857d11be1114477808109de1a9c24a85b484f3) (ReplayFast.packedGroup 6 0x1c5a25cc623098d12b605b84ab8c9610d406d821b095612e4348868d175e35c2255c21b0c961f0c3df877913ba36e46b8416581b60d6c0b244a581b6172c21a821b0c9617b4348898a836f06dc44c4497888a02da241c89910e224bc4d7847784b202da1f4c20d07d10cf6086833c88d70e8405b44318c96010a216c14508c910560328898879b2ef43f687a50fca08cc21a845319fe1464266873901f2118c2db86e284b31484266857a8083037c035401381a60f32007c00f04b10026009801100120102113c92f044e22621cdc87310f1010602087fc8667114c26684350b9613843dc823313d215d45028b3b0c3a0ccc4404227981626ba07dc4490d4e03e407d41af844e06ba013c027035d0aae155839a800f0aac0034289851206ba011c023035d07e60fc81ae85ff0aac17f42bb857606ba0b0c161035d0c26155830880b301640d743f987f206ba1f3c8b9035d0f9632c81ae828f0aac0a343d19a8206ba1e5c8cb035d0f1e1558d0e854b0a940d743c58f9a06ba1e0c735035d0da64b781ae86a32b140d7407580ea06ba14fc29f035d0ad615a81ae85fb0bf40d7433f8ca606ba19bc2ab0cb901de03b81ae85470a8c0d7431b879606ba180c301035d0b1616281ae85830b040d742c3858606ba03cc079035d0c1632d81ae857f0afc0d742ed85560f42112c225035d087e10f81ae85c70c140d742d5878a06ba15ec3c1035d0ace02882ec8197032c594406b8ad213a43e187bd0ef2208c035800a81770c6c0ac80c709aa02ec3e785028543034c1ad88528533033c39e427d81f200542378497099501ae03585d7147501ae3de88230f72082c10e8063061e28ec50286390c9201aa13cc2a1035d08f615984a484730af40d7416b8d8205ac58c405b80b606ba117c879021222ca116c72f0b91089e39a8c5a840b116428840bd82a202f40a9405b83ba016a00dc641003506de0db86af113506de36f806481eb1eb420c406580ca05cc44240c38816277c13b406580ca008444a4065845a019454881ae80cb08b40328081111e024c4488a3310fe086c63a80c501be21e46bd807f07922af2032c22d0fba220410281b7004221b443f830d0d4e0d5444a86b50d5e1b3c441889b14662bac253849f0cb6119427781af045e01fc0f3839d04ee03d4032876f0066030a102c1b7004222543ee8881045a1ad4367888314660c54353865b06aa06bc43f839d1ae506de35383c7035e21fc3ee83bf11060e5c440835506f221ec0db864f0c32225432082770eea277420585af111e10bc08e84ee836f08fc307835d0eae273c5a24195937a188446d4139882e04e2083c09d020d064e0098009002210b2071cda301c5058e187839f1b25057e11381ae827304e40ef8dd6827330740c18976825b174431540d9862a0f8c1c140b781b2245c3708901025a02dc3f881390756193c1b7826b010207a209cc0d9122e04b409c40b7825a036448b80b70273244436c84d0816f04e443f845901b2245c3708901025a057c48580810fba23f46c688c11816243405b8349197e12b41a8415f81b2245c1a8813910fe149c30680d9122e199434a812d0dc22404481884302be024c4868453099a064c4608057181623f41b786b511fe0654255836904fa0f943e583e70e9a1db404484690bee13d413f8487098a10dc11c8c150d1e17ec2e286f11a16058c05d4195827221fc096815f012624340c988c1181623f406c89170dc224041b786b511fe015c22985270c1a199434a89031086166c2cf8195182a17dc3fc87f30fee1e940448469090e131421b81b701fa036448b86e112020dbc1ea834c836f040c2d486650cfe1a0c0db82c905aa11d41488715035d06de2fd82990c2d065602b84530a4e1834332869519662cec60d87a10f9608f404484690eda121c26281b68327036448b86e10b49057e06c89170dc224046c680d9122e1b8448087dd11fa04e443f86650d2a23046b2815f0b261ad447f817d87c62bbc3bf86d282bf04b406c89170dc204e443f89010fba23f44608c0b121a1f2402b8d650a4e116420a8511030603f44508a0301aa153a09cc4d3025b036436f8916820f186c13c40278c420de41808337044e0a340138844816b33cc1d583750169036608380d9090621fa083c0d910fe151c07c40d98a8e041c486828701b2136435b86b90d461a9c2a68b9f08b217e436b85b308260e9c00a410781b21364290810712161f7435186a711fa18141aa83790212230402b8c0b0c9e24442cb863d0dca04e40ee807f08ca11bc25e82fb025a207c35b8477092a2e7a09cc0570212148409c8137018a1adc35c8c69173d04e631e80570d3e148439887330e6e279c520881f0e9a04e4236842f08ed04e6450863d0d82240c42184c5097e1aec23b88ff085e193460f8aaf18761b142ae85fa825b1ccc3d1813708da1adc062842f0ac213da083c0d909b2041c47e812d0c9e24440af835506f223042cb852110861b9419f813882bf036435341398efa04e2096c10711fa036426c8c0b0abd041e06c87dd09b1036626c85150a8e0204049890b121a04b447e836f01b220e41d588c10c1a114c34d82e300ae164c1f983030e7213b462287cf0f8e1f2c39a89d7103e1d343b681af08d211ac29b8431086e13142cb869b04fe0e5c266890310861d6432288a1077a)))) (q (q (q (ReplayFast.packedGroup 6 0x1661bd8058817b076406840a994e6328c062839702a602a40a6405d80ba02f46c540fb823a053c2788aff092a10b203fc30106e2108202dc8ed00b6329a011c917004601fc1ab835b12be226c07d8a9b134d058607680d081f737743728917004601fc1ad889b01470d540e2407f80fe028c306807e8147028c30989be814703ec4d380a302c2113c44d40fb8316271403f86050dca0642051c07f0c32237203fc0a300fe269c0bd844901f623741bc82b881f701fc4d3817b01f62a6c15c40fb84ba01fc4d3817b004603ec11f889b122e05ec0b5808100460cb426c84591362143c65f80fd0b1615bc0ee877d1232034207dc91702d60204011864f137e18f410a8ca30e061dd42a989dd191a33ea03fcddd00fe226c07d80f90dce29844af420585aa03420d7c37b013101fe03f80fb8dca377203fcddd0252257c48b80db004605ac263807f107226fc31e8527086a09d203fc023122e05ac263877513ba2bcc3bb89f30ede03ec068812912be036c26b88dd00fe2b9c4df407f91ba279c03f8023065a245c38b8341047e0bd41ea835d01fa04240d789b10692024c10240fb922e135c011832d01f626fc0b088dd045e05ac2b486e5098e1dd44e8871715e6208c11f83eb0d021b12117c02113890586094883912bd03ee48b80db01f62744411816082df0de42af41619bba245c0b5863d147103ee48b802313b605ac1cf89c50d6a2522060c3a90766001e00380d0804706944e286e5004501ae0ee80d08047008c46e8931122e25f443a80c1129203ec4e2816b19d20dcc22482b9137e269c3e880030c0e10d444d84a501b6149c0b0806b01a103ee498802311ba03ec4af80031136245c3f080d101a606041b880c112920c3c67482ff0fa103ee01188dd01f624c2060c02311ba24c4060827b12be03ee1b980fa8183271415c89c500462374498891706d6000c44d8ce90abe11244df84ab134d008e49880a30046245c0d289c502d61b9c15c816106de034422489a701be15a411780c112921cac1f78335015a29aa060c9170a2a03e4049889b13620d9c2668de28047008c051c6e502f5008e618895f06de245c12f889b18620304068834f134e036c4af807f00460f24455841b08420fbc3d680a3016206340c480bf817e11f2011c2ef122e0d9c10689c502de325c011434f8902257a12fcc31069d0306618895f04be226c1b68917076605c4106825d0702152c4f78ad9134e26c406f8c75049e26fc18783ab12920efc0604381938a1b941a7c0f9045d0c9e06980d0855b2ba4661425f8446245a117c7dd12bd07f61db856901be00d20fdc51d096d01be177820d00dd05b603f80d082d30f0420e40c187de291c53581fb072a03040b641418a8615b42448b3882770f6c2fd40d181a204ec45d8141064e1a9401087e2828304ec45d814111620ab405b80d1075622dc0a088b10d4e0c9c44e84450b0505060688449028212cc09dc0b70a021aec193889d03fa22dc40b813b10f20d9c31e861501a2027c66187750dca277422485e1086a22c209dc6c103fa22dc0b4863d064e205c068889d153613a4458813b1146324c65141fd83fa034412f41fd83fa1b9c45341fd90f207f406885010d4e1b94193889d00ae14541b3806301a2112404988b1116621cc06d84530e1203f461341fd87560346068837b114e2ffc068837b114e1b8435788bc820f277420540d181a20dbc45381070dce12ca0b4cbff114d0346193889d10f20e6c24b88b100ae153445b86151146041c1aa88a9106e02dc1bf8817070203441e9822f020a134422881fc81a30d3c66481690a52015c11b86fd0f3e034439b87b103fa195422a81090a6103461a78169199208dc37e879f0a52130403180570c2a2bcc3a689dd162a2aa42368bed05f2115421986550ca203421a7c5290982015c30a87770eea1dcc3d28af30f6211b46e58b1508720be41a74381864e227402b88b70c2a151c04088bb0c7a153c3ba8af313ba372c58a82f105f20e0413383f70d6e25da2a7cca30d762d9224bc327113a153445b849710f115361cd8107064e153438b80210a9d153630d809d10be19bc56b439b820e0c9c44e839b08b21abc2a6854f8dca22ea259c6af1175041e43c8355064e227445e86e1114e0dbc05b88a300c60c34083823f0736116402b8141012612cc06d852709eb345c51144b3812622c465f84f1096613d2268c879064e227445b8d7d088a22c2083c8bd0dc2229c1b780b710f2041c45888bd064e227422288b70c361b7c2684107917a1b84453836f016e21e41aa8327113a015c08386d911761b7c2a3c8b7064e227408e86b30d6a027c4c18351067e0c144bb438180ae22a4217843905a613dc2e188b3018a148423c4107864e186c0834327864e0df41bc8879114e1b3437088bc864f0c9c45386eb0701140e0e185be87030c9c45386e1117a1b340e28878864f20d428188b7064e22942a7855f0a8e190422488b10e161f944f48afd0701157e18082ba8a8f140c19385471149153e2818327114a1b7c2a3c6bb1179140e3108839114e1b8445e86cd15aa21e2280c6d9117913d636c88ba89db184c2ed44e9876a01645b240c7818e23da011c32b147e0834011894889c3034c084805708f1137e06d8569076e13a450584c689b324c460588dc89a7089c46d44d18322) (ReplayFast.packedGroup 6 0x1a9c0af888500be231c0a6890106aa0dd448d830d0c2a257431e821503fa02f455d87ef0ef20c8c47681f103c20f9c35e8b9c829b057c442805f118e24040e2812506aa246c0c4814d0349062618682150c2a069c11f814f072e0c6c0ea8dbf01be19dc5aa415f80be231c222890080bf240402f8959086a184c0af818906aa0df444280db0a4e0f2c427825912aa0c344a58273012609d431e895d0d6a053c4368933072e0c6c2e584c715ea17b43b78777038627cc13d86e884eb2404427815f00be25640c4837d110a09644aa84350c260d5406d8527079609cc13a84c7072e111c0a78c17049109ce480805f12b21b944ae815f03120df444280db06aa09cc407855313aa1f0c3bc86b51266306424d83d68797190410d8275148906260c483618dca310c4ae4273872e0c6c2bb84c6831315fc0c4424984920fd20c4c15f00be2564480894b109e255412c888503122574372863d01f2218c0eec51906c2114c152868903ba042c0868243098a140a0c4c901109e057c02f895904b236cc442415f92360dcc0af8885031236cc4ae415f86e6017c4ac890101b6057c4aa86751069057e1b9815f0dfe1a9a0afc15f0dca06944ae415f86e615fa02fc05f02be18844808021078e0f2a02fc3fd04e6221402f8621120233a4223891b097225521fec02116dd0f2e26b83fd079509ce010818912b9057e0af8901004225741e38189110a1884480802112ba017c67486a3123612e44aa86e50125062637280e680bf18840108ce707fe09cc0c4805e87ff188401085e70552127c1fe8b9d0c5a128c0c4c18908ad0ff64ae83fb8db20e221fac2870a5d0fbe229823313d209fc1b242ed8b260a1c39c895483132dbc223404d8a3e01320b8c17105d901ee0b8807a81a306240684185830a034218dc31b01a1072e0e580d08307060c06841e183c203421f3c41701a107360e680d080eb01d4068407780ee0342078c0f101a1076e0ed80d083af075c06843db8b1a03421e1c3c301a10ef61de80d087930f2406840e981d2034203cc07901a10f5e2c780d082cf059c06840238dae008a181c30300450f4e1ff8022879f0ff401143cd8b5a008a1d7c64700450eb61fa802287530fec01143a38daa008a1c7c40100450e2635c8022870f1adc01143698d76008a199c69b066506c634581b0865f10942ce41e38746078a10bc32f042d0d9634d84ae80631a6c0184069874601a21b0c6090799059609481648533037c14c42ab80420aaa128c69b04a1043e19684fe807300e4087406182362efa002c00500c1044e34d811280b70f1c02d417d8d2a05f21a9c52109c102ee08180ba867b0e844fa41ed86c607b217dc35907a50bd61da8570859f146c6bb40838a36020a0a3c11b028d07c60f88ca6811b0d6c04642c78d3e0cf2037c3b300dd0a861db82a084db1a5413642a58a3219a2130c36106a503fe06f80fe84af0da407641ef86ce09820e3c35905e9065634f82c6831f0cd41f341458a4e19aa012c003004903be1668cce814b029420340ed8712254a073c37d038902d622480810b6900fe375803e80c3039c03040b1816a14ec327403f8dc2008c35d81ef01f21a8c0b985d5007e1b9c0ca403f83de03e409281730c9e02c401f83ae816305cc370802303de03e409281c506fa0d5432786a30c0a063c05881450266095a058c4090dc2008c0f780f9024a07141be817306aa193c3518605031e03b41e780b107ee099c284838f1c0e17ba058ca0901de11bc23282fb09de110c6bf842b01620a92076c0ed0b21063e04f811b056e018c1c486e710e225e449788db05ee00fc2a883d718562b7410982030efa1e044f38055139e1e243b6879516562a5c52e8ae90e8e071c0c781bf070e284c167862683df05cc09acd6d02371b8401186af0dce1b84011811b02520e2415b81ef137a1bac10a8081026a0d9406285fd13b10d9609484f3071104d637082b706ca008c08d81ef137a185410a842f026a31720f7c6e102520e240f78c41004507be0f7812907121b8401186eb04ce0fdc70041ef82520e240f784ee87370bec01142b7856e0eb42048bd311d90e6606e80cd0d5900ee01c803b0ade211a15ec2bd01a10e2637080230dce37fa18cc48709161782149c063061e2ff2143c2870045001e06980db000d098606980f280370bdc1cc8615003507de10885cf05260c6460181f704c20aba099c13307ee13c21c0c315037e0e241ef8b8c831b0634068435780c60c3c39242d590ce210424d418781a20b540c34139827203421a7c3b516890d0606280d300d6162a193c925124e1d6444042ff86f21322165c87b0e2e223c44a861503f905ae1c18385053605740b541a18ace1924362413d81aa0b2a091c1a1027a162c09142b98b9a18ec2ed427b81aa152212fc11d0a55078e1c18cd30522078a117c39707920c9c4ed4135826a1d5a0eec5cb0c1210d4681400d81b6146c266800d163504e60b8813883b3245465e88da8227114c4744061822601820c5c21b086105ee21a83290bda1ddc34689f316f9053637080f90d4e1a8c2d5886d016e0d541bd86050d320c34463894b042a10d40a686b5013e0f8c0a7839706360c8c068876f0eea037c4f3878713ba17b455780d9070a2aec5f685cf0536057431f816b88e21d8a0a7c80f03be30620a6c0c308f5)) (q (ReplayFast.packedGroup 6 0x10120f1c1d512560dec0e2841b0dbe0ea20eac8d7035a0bbc54d89a115b626ac1bd81c512222d1c0da8971061a2d141ac824f0ede1dd41e481d713ce2bcc20d83d51026205430c810b021a1a7413841cb815e10720dac1ad0d6a01da041c083189106b602486b1060a1acc6cf4035830600d2024c6b112221acc6cf805b009226842c486cf06e2069454d88950446235c1bc86df089101263598d9f0092069435a89431256244402d839f061e037c242806312e221a41b787dd17ce145430286df0afa04942bf8371112a26ac266822310921994229803101761dbc3dc83291892081c10c855b0d5a16a420740498d66367c0d280490dbe15f2024c3710d6a250c1f1891100b60e7c18780df090a25c443486df034e2a5c3b787770f0e0e0c66980691b860a5425481e30432012421b86fa834f24441aa835b038a22520c9c3f909ca057a07ac3f9039a076c1e080f482bf106420d82fd08e9053e0f38c9c82970c1c057411f823a053a03dc38f069900a616182bf005201ea07dc11b016d03c654d89a481cb0ea420f401193a21fa45ba40098022064c143850b0a260ec401181ad00120ea408f40b98efa1fcc5b94041886a0102057c3d3079e0252004c009173902b61c483871b3d01de04f839d016d01861a383450159017e1bb81d70841016e1e483d70d9d00d61e486ce80670fc4143850c80570a1c237401780ea0342006c0d1056a0e52002c00d01da018400280170aa613ba00bc005002e0034076802b01720aa44ac861300be257431e80c5006624040308035042a03c2015c00d01da001403084f2800b01dc02f895d001a03b4002849d00b62e72002c061001a03b449f80fb005610bc226849f000a2404030805f001a03b41cb8ceb11da0f1c05782a3058a02e4634400592b2184c00b8061029624cc00280f100be257431e890100c200340768215028e1a3c4624005802e2404030805f12ba0034076835501ca218c69486d9000a0e3c3fa82530695052e0308ac312020c3c4ac861300be257431e801700c203c40a3c21515160bc207dc01700c2193a078c86d118d03961aa886314f902ae229852108d1005e02f895d07f6005c03bc05f12ba1b641c34017801a03b400b895900c2279202dc6e507ed005e02f895d0baa003407680170fc6379200bc45900be257431e85cb0c0e17544808063001a03b44a5884f0156246c1868af7110a0d7c6be895508a604242908d13048600cc36c801705420234069801301361dd419e81b5037202ec07289dd0ad605fa019c90100c2017c4ae800d01da1b9402d40178156246c00680ed15ee0d7c2ea8901061a017c4ae8061002e02bc6b9821f0db21a8c35382810dca01ac019844d092a0f442338465053e0c0c0e580948067018400684ef01d9005e00680ed15ee003407680f1002e2404055891b061a116402f895d0c7a172c30385d500c60184427888506be35f46b98955044a01dc22981090a42344c351824104861a9c1418033085e1d4c68187e5097e131411989e904fe0cba057c061001a03b43fa80e91ac102ae0308b02814f14845974061801a03b41b0808080bf069436f800d01da240402f8081046225640a388c715ee22142e58607029604740d2866508921a8c1b98c1712363624186895515fa2d043fc85930ef2119c05780ab0775017e00680ed00be310c0c8405f9202069400680ed0c3e231c05380fb13de221403082230dbe017c1ed814f81020aaa030c00d01da03ec4f78885120200844ac861f118e085405386051886020408e814f00c213bc3ba842f15e627745d5868105e10536296884b09de03142178b0c81f70034076861f1886020422480fb06fd02ae1cb8b950155052e00680ed06aa310c22441478b96181c00680ed04ba0854053814b0a7636ac48d81a71886051a0a5c88518860034076825d014e08542e58607010204740a38d7505561fbc3bc8060828f0034076811d0102053c1cb88c481570c6c1e182771265017e10681470eb60182006c00d029a1702006c95d0dca017c463800d07ba246c4ae815f08b202ac124895481571b64480830d0a32133429f805f118e057c6058885017a183c11f84531872043408580fd03aa275c4e780631296213c05582ed0f9e1f2c3c2875f0eda2d5c29985370b7e0ab431b40ab81f2005413e846f0156154c0a580c5010907560af805f118e08fc22c860f1202018c3be87f30f8e2d5c0e383d501fa07544aa84530e7209b42fb82558b26197c01141d58126144436c8286801b25740af845900be231c307890116de04944428d2901b6015c29386d904aa1fcc3e387330f460bb409b80fd001a024c288400d92ba1b64031894b12aa07542668453011209fc33f84bf06ca003212ac125110a240406d805f1a52273c51f8369126507c6229860f0fe61e8c13f85370b2907561b488ec8313149c02b8c3d159d057e0af814d07fa25620afc14d12b22404010815f11da017c26b861b088e1c5c22b84a30bfe0954596415f829a256430d89010042257402f88c702be07fc10685e707f60f920afc14d12b20eac0af877515e605344ac861b0042257402f88c706aa062444286e50c9e18641358057176617fa0c4c14d016225620afc90102be0d543e28323110a0c341ba891a82bf05341d58958829b0534372895d188605360af888501f2) (ReplayFast.packedGroup 6 0x46e07d80b70e3a00040b6832d06d2027c6b280b7000e18f408d82870742001c09488d1012612d4059412981b60cf42a9809308dd046e05b800102da08141968369013e35941d0800712a2046c1ea841d05ce04a46db88d08253018c06d8bc702c9046e0d184bb0efa23444e78ca281f7000407d807901ea220207dc007016e0c3407d887b1132223c1ac86150c7a0da404f846b023310d40a340fb80f2000605b8001000a046c07d400181ce000203dc07b013d03b61be8098812b086c2504049854a0cc43444043886a13340318b050bb20c7450840018002231c3738142806f0cfc5fa4001800a000437380428003001404a8005006e012400080ed034a27bc49740ed800e02dc30a8119034a0cb415b8ca30ede279c01d877515e60c3430a82f712f2112409f803303da03b44d7411985ee04cc0d282b719461dd4579832d0ede279c01d830d09ae25e41c381ed183a099c35480ed858e08cc186821500c6109c134823b0d3a171c06684d502161f6438c815b0b42065422e8506806f00140768037025203ee3738414817b14646d04037800a02540768005000202f409a80050002001c30c83b1050e00dc08c850c806f02dc07d877515e60bdc213803719a2277410a8bed13a21e643bb89f301be0adc1d88287086a2aec0f685dd0c7e1a3421484e70aa6156c0d2846f125e06cc11d813b081904d60768569000e02dc10a80df01f61ddc3ba89f313ba001c30c81f4817b001407686e7017903ee10a8578817b00140008007016e08542bc877713e6037c68381a5135d000600080b71a52049453e409586c602da021c0fb082900060008005008603ec0324043800a04d405b401b818a0632000c0490286001402480950c32010c00380b7017a000415b82eb0422190400887670562019c00d87ef0815006e15b82110ef21d7c275832b152a2ea4062809f046a06340c283c307162b4c4974001856e08440c1813910e225e4312801b0c82102c21a80110fde051c3b387790ebe0c4418981a91b822ea400082cd0539025602480950287069446d40958092001404a8043808603b207bc125125d025617b80070c2a02dc10a80bd02860af418d80f701f21dd457989dd04d22ef411a8387027211942378303050e0e6c22b8c1d0c020e9c1d78094828702f405b82b7028618c40a2877713e60e1c09c86cf01f2119423780a5050e063468f89ae828b085454a812a8287185421a8147061e04ae1b4809e8227184c00340498dce0012021c0f900d60584278400782e6069c003402b87520dac5b48474800f0124021802b1222001c4de806306e611244d087d10ad2037c306816900060ea437b88951356149c624845301971ee464285930046197c01840499256010c0158911000e26f40318869028625640f08379134215a406f857f1356020c0428519112a1ee451880f9013208cc30f873908a6164c59d827d01fa04aa021c04911ae24440218367024a2252021c169009200ac48884811342001c4de8113168e19140658042822701240b4848113421bdc4d584cd0056244406f8007137a15a41b783b703260cd44a18de3019714543ee4049819601244d040cb82d22a6c0c888951222001c495802b137a02343bb877301a6351446b87e300ae029c4d583f500660a1c2fc80fd00460f541504049922224ac0158007137a0edc6a28a9713a2208c3ba8af30eee27cc3b980df0ad205a446b89710c3202144d58adb112a015c2938189028a032c60986c50caa1a04137402b82e6069c02481ad005500e60ce8038809305cc46b804912220d9c44a8125005501260d3804880f70e3c03d834b01fa08d4089404982e600ac02481ad82d206060b683a906d6107c403830300460e1c16e886a809300ac0b4804912222d1c46b836f03aa0bbc4a18aab0eea2bcc0c08bab112906062048180805700ac0d3c007131d00ae4958007137a00ac37281a6805724ac0d681731222225408d8959009200ac0da81e186f211220dac911000e26f446b834f0eea2bcc5a38c82805722544888007137a01241da830d13422e4c4e88823023625640b688690c8a06d41bc86c50aa607544a181651356024c01541d582da0eb41de841a836b001c4de804912220ed446b8b4705de07520d6c14302e60606107895881eb08141b780f482e7001c37289bc82cf149402b81891762032c1684049800e26f4372804880f308140eb837b0842106c1e983c0801b059c006404980f201240b4c14312b101264a18007137a08140b68049010201ac2378169083a0f0436c830282d3250c024808102da01ac2328007137a02b436c80ae815b01ac1d38c6e809308140b683c51256001c4de8911074221a44d08049000e26f436c816d015a02bc1d181e1074e11f2024c15f083a0dec17183c1112a059402489aa80f301e40a1c0071b5901e64ac816d057a1afc35e8d9f00f20784068839102ce05a2024c16d01260d24271846f03c2132a003c00702e62562003cc43036a050c44a800706f220d402489110afe26ac22489a1097224ac36481808107036c0414143800e310c073400791ae24440a1889506ce06b45a381b508120bbc5d5800708e50756488830d11ae225422589a0828724440d68b47036a0dec56d8a9b038a26ac4d081d512561f745f387e30286078c1e483bf049e0c3c4a141438286))) (q (q (ReplayFast.packedGroup 6 0x2da02ec1e701f20ddc02e4041875200ac17f4033800e000431e80b70606201c143809706aa00cc01780a705fe07941f986ab03c2181430f888f19de172c5824033816e0c0c40382bb013e18f414380af03ce053c01982050132026c443883303c20104447409b81f2017204cc1e70a2a01740564097800e000404b86070fe1025e05b80010606201c14380070132025c01780a705fe079444081e1061a223c266853e812f001c31e80b7050e00041ea83ad015e027c19081e7006601443be809b012e02dc1908001000e205407e810d0fe202cc44381e10672223c266880c81670ddc1104099850e0c0c04c80a705fe0794056c1e10a32223a053c89103ca0bfa04cc63d016e018c14383d5075a02bc04f8321012e079c01980510efa1fcc60387f10b96026404dc88103c201e405680b281330e840318813102a271c120810d09fa13ec2e2827f06ae1d843c58c3280a30e844e78789103e28fc1c286c5018a05540ba8553030d00ce05b889100f22bdc056899c805f05b4102841c803b0f541d68d430ee10026017801d00022a6c05b805111b61054111802f000211241aa848100a224bc05b8063000e236c00e8a9b082a034c539876f13ce0da404f8c1f013218fc0c88605042a1dd44ee8bed15e625e443880810fc60d4c5d589af0aaa0fd401985410bf2099c1c38008813302dc0c88605042a2a6c20a80d3090224bc539877513ba2fb4579876f0f0e279c186897910e2018c2248355126e0bc4601868d06d2027c02b8433175610e41cf8c1f155e372c17c84a902d6085c38c865480a3000401780b70902007404c80511186206c04689d11046031c0038001005e02dc00e809909020144461808d0eea27743bb87730ede20ec46483b703221814224835501022a6c20485530aba15ac01988d313ce04242b781a301a61484053809a80670a1c019812308dd029e03189e7183e0c340d180a707be014c2fd817f09aa2072063c0b7076e1b12028c00108920d5424080b70132034c1db8007042a0cac3b789e700761dd44ee81910c0a014431e8cfb126e2fb43818c03085e1a3c34683690aa6157404f82d30cfa249c08181590e31014600380b700a2026600080b7076e001c0c8860508920d540408481153610244408887106621ec5b3830d194618f45a481470ede1dd42a9855d0ad610bc4f389dd09da32d427b8bed08721a343498891018a17ac08587190f1e214c2b78159032e08ec1f6402f816e00bc46d80991746105204cc20f000100be01780b7003a00040038099019e031c46888c303161bdc28d88d2818f031c0f740cf803a02dc0178099000e192c10d80cf01650266003864b0436026411188d1019f044c0fe4099800e192c10d8001019e234443d81fd06f6181404c40cf861a0cb4003864b04360ecc00083591b7e083c165402f816e00740008007005e236c4d2821501be033c49783a90dee0dbc0af89af05122f8400540cf91b6001c222801d01be000444c8059013e0e7c46d83590002001c56d8adf135d00be05b8001000e00bc06780b7076e085407d8367027a0cac063c7770eea1dcc4ee8367042a0edc30a863d01ee33ec5a48bed180624942ae86f7133a21742908057018e19f207dc0b301ef085430a863d03f900be05b8007005e033e468881b015b037c2b48a3b10461ef43f4824c805f02dc003802f00a30d6419683b719461dbc4f3803b0eea277410a80630c2a18f45a4842317da12341b4855d013e17ac5578c1f0b8a15540288cec805f02dc1ac832d000e0edc651876f13ce00ec3ba89dd042a0c3400086150c7a34fc49b8b49028e108c5f68c03091a07f41b482cb0d1a157404f8adb073210e433e899d0952042c38c401d816e001c056802f0002120400e88c3125e033c05ec36906410076000816d005e01ac040846f050e164c0c8860508920d540568a9b000e086c03180bd003a236c40d88d3157204243b78775046627742908aec803b0c340b6806b010211bc14385930322181422483550436018c06789af0c820bbc0848bab0a421d5400e8756819f01ac04081910c0a11241aa83b50c9632340a340bd861a086c03184d710f6226444388910c820bbc1da834f05ea33b40a3876f0eee1dd4230845b04661e944ee82b9028100be05b80ad000e00bc05e88db0956234205ec02f016e02b40038367017a26941da82ef1b6d02f605b802f00871114003402f816e010c056807d016600bc43d8125118502ce4478125124901f607b8414805f000400380b306aa075404f830f05de192c1da821b00c610d431487e50fde1fb43f482930ef21dac4f988231b4a068436280e109b613742ac85f3140a01f401740b3818604aa021c0b700861c7405b804306b60c340568007043627fc3ba8af30956320c4684043816e02b400080070086236c4d2841506b20dec0ea80c3013d010e003864b016e0ed418680630002044c08c837b15b6075404f804312ca23444ce8359168a02cc17781470ede1ddc3ba8ced04661e944ee846108b62f340a040438c960ed410d80fb1076234c63a80bd0186038406785590ace1a4c02140fb8c960ed418680fa82330c3443d888f01f70d6408c40ad81f600040b6820500d60204237846506060f0405681ca823703d449740fb800e000407d811b026604a405b413381ea2492094c0f505b5) (ReplayFast.packedGroup 6 0x1062005c20507a60f040204001811e0002001c37b06f221ea000c0070006069448a803d0056000454d8899001608541b3804d037a034c294853900ae0f644fe8733072e0e7c17389cf013e29141d6892f06de106201bca9b11320d9c12e8007006e24bc3f18be6809b000c0d2891500562a6c44c8007000200f400583670c2a08544bc88710812046c07a830d0a52015c02680c901ae017c4d7810905f608dc4f1878d01c61cc4399873713ce273c57981a313f22eac1dc82f907c1017e0008003034a24540158a9b000e00f4005811b1132015c29484c1061a0d9c30a8215029a0e1c361404d9132015c294800714e611e43bb81090f4a26bc4b984511af900de11f85cb061a185410a8a7316aa1dbc3ba89e913ba182c33b893680172a6c44c806312f221c402588db037a034c18083790fe20a9c35385cb0c0e26bc28a84530982017c49783a908320e5c144830f017601c403985570aca021c3fc87f30fee1de452087a50016361c66584c3041600dc09786ad009a198414b8720810f0ea430e8235069501ce18784530c0e172c06981bd00c6021c10e820b03861bc4389874f048a1fe43f987f70e86290401b87a502f217642618072810f181c2e580630e0d01c65888a250649017e16b81cf072e225a001c03d00560004003805f034a24544d28003134a2264015871d113218bc63d4003922a037c02c809f0006236c10a85770015000e1cf830f06f6158c06f897910e20c0400186130616148c625817b0f861efc02381ff043a082c3a189dd051a0a1430f825b0e1618c431f8633058212a4033817680bf00f40158007016e017c0d289a500f229da02fc02b007a0694025c20511b60c041bc804080930ea4024403d800202dc02f803d034a012c37283e91131012e003821b0056000454d8641130e158c06f8bea807b04ac0038001007a02dc02f81a5010e1b9400cc61505de19041ce825d0436018c44c836704ee00443b787750ece279c57989dd03ee0ac4157848f03b22ea402582b3052200640388c1f16fd021e0d2805f000e02dc01e802b00020dec54d83690226027c37282ef0c8226940618523063e13041ac88050d0a24bc32f83a90e4e008c043838915a211fa02fc1a50002017c414408f8dca000202fc03d0fe200aa00ec30f0766086c19180110ede1e2c4f3801d1025014618a83e10675010620c842103b602ba01ec03d0056000400380b7008206946ba88cf0fde1d7c36d836712ea2ea404f82350e563562020c001008206944144041800e00f400081a5016e35d43f687a506d2027c4ba86e5022a226409880db098202244d282a7135d00f601e825d011e00aa01ec0b7005600040038d750fda27cc02086e5007a0c2c078403d8056023c01580b70082001c6ba87e90fda1e943f28063000608f404f8321022a04b406f80cd00a200ac1bb80070c0e172c4f4803d00021a9c29a82df08a607ec12882090cf90106003802b0002010441480031ab2017c54d898680bf0c341bb81d70c0e018c2e58d750fca27a401e87ed0f4a190410d86e512f2130421a852303ba11b44d780470a6a054c0a880c5022e17b4403839700bd01060158041011f1f8c503405d871211fa028ca9b124901261e4841a8083075c1bb83c90836052c02f40378c6618fc2eb86510e4500ce18280368057000437580048027060c0c680bf01a1002600b8bef031900060d280070002002400981e106f226942bf89af0056060400187d1198a2262015c02b06f215fc4d781e1134a24bc0198041012a02da020c3790afe26bc0f089a510e205b40ea82ff0836027c0438303072e09f405b8165113100ce1bc8301083e0794241402b86f215fc4d781e1134a21c41d480af125e017423b88988027002400080070066004a00ec383070a0a4407781570b01004e1bc8013075200ac3e88023083e0e1c16e401386f215fc31e81e1003a008c1b483870fe2039c353809f05ba181c301851508d6107c04781b302da010402482cf124a004c4854049933a15a45a74041814e223c2b48332803b0de41d680af013e053c235801d00820de42bf863d03c234d46a480c7059e0812020c3790afe017431e8048803b0eb41bc80af029e00740b88041015e0de42bf8051013202ca00ec04106f202bc0a7857f03c2081400e80b709562672020c3ad013e11ac1bc80af029e079c2bf81e1008202dc04d8cef1122223c56f88808083081405b89750c3e03b4061888e806700240008303100e00cc1b5802b01c900ce019800900020c0c0204033806600240008007015a025c063c1e1095a352204bc001075a027c05680070066002404b801d875a027c1ea81e1018e2494485801d0436210455c40c7874a066406188fc812f0a1c0f08097133902b600080af00660a1c0048007015a0d540a78397040a02dc69a835b03c2249431e82ce815b00040578033050e002400380ad016601461d6809f015e079c1ea81e106f211ac31e814f016e08141908051059e1df43b889248167249c0f08379133a053c05b843509be0812056c00100660a1c004852101330784293899c80670c0c00480010066010617f83f3122500ce003800900020c0c02080330c960a1c057809906aa0174024c891110207844478049106902660008009050e0c0c02080af075a027c019800700ba078444780978186)) (q (ReplayFast.packedGroup 6 0x8cc4f48a05197209fc2e9800d07010076150876f07aa08cc64a82550a09006e0028453041a0c3c3068359047e360c00c835d14a6013c02a87550402017a00cc00507be199c639401386da075c024400983a2004a001c0b71186234c001883b11a2020c2a98009013e0e840b240058042000400e8be7000a006c05b8033004a0064372889904461fc446d40258066001405b8019003a009c015802508a2111c020803503d6226446d8973171e2b8201ac01d000a009c01286e5088d006600c801d17ce000200cc005000200cc00c801b8fe200d200cc001016e00143f8802b08a2006437288990456236a00cc0010dbe0074351800509621fc40158369013e114427c86a506aa02dc03180410dca21c44bc892f1132006406d861912e6006c3d087a913ce06ec5578166808300144c3400d8a8a0a62003c3b3152d00160008005003a2f9a002c001003a001404e87f110be128c003800d0c5a0e240084005803a1b7c0c84001800a000405b403f841a320a01ec3870021000601f8000804f009c00040358e2e0002019c0b1000100be087800080430084000402d90720002015c1e90001009642b8000803b186c000401799e20002008c443000100362f48000800f179c000c03d002200740008035134a095c358825e8003000437080050022001c0068355016e005c01a841506ce036c012802b005a01043e883710c5e1aac33a8908805b02dc20a80db06aa15fc3f886751a6900ae05b836711b635941b88040804b08140b680f50052359443d40178146003600086e1000a083c012400982da063c102800d08220e4c03a8017001206341c6802d047100360b6800d005d009600086d900490036102800d0781009620a801100021b8400280b7004a05b410280070052111400cc01911b500a61808944804b000436c8007082a02dc012844500021b84002801102de1ad446d4025800e027c012802901ee02da014c09f004a105402180b6804b001c0128569016e037c31e833c804b000400386e1000a004420a80d5016e018c1cf830f181e1dbc3bb877513ce1e1c5fe89f313ba009401480330aa600ac16a80d915420b340f98053009a091c10e843f1959014e003863f0c66014a015c37100560f1403f88c280a70c3c1cf800100220f8c16a80d9059a016a019c01100021b840028371073e303c3ba89dd00c60c3c003876f17fa1e1c4f386cf00ca18c416a80d91542013416681f30ae6091c3a7821d087e1d842ef85cd053500a606a88db06f218bc3558d071211009600880010dc2001405b839f181e1dd44ee87770e821dbc3c380d5000e06cc0e9847503ce0f04012837100a6154c20181df02f2019c0348029047218c401981ff1a7a1fc2034c0010dc200140088371051e0b8406c802b02bd014e00380010dc2001400880b7004a0dc416486cf0c620194089805280cb0dc4367833f060a00ac0c98da680a70e7c607877513ba018c1878001000e1dbc5fe878713ce0f8c16a80d915420e140f9815d009a15cc123874f043a10ea026c70b000d009646d83790c5e0134012892e803b00040298a9b0039016e0f9816a80830dbc0c9401d806a02dc2408081003a01ac0b6805a803b105406980410c320d9c0038063002200dc539830d0ede1dd43bc89e70f0e277401d801d013e24d40324037925e047401b4065800e08545f6839f00020d9c031801107c62a1443380d9155e040411b8b8d02d618fc21e848d063201b42494037925e0d4435981f8803b1054069804106ce001c10a80110d6a24bc040803706a629cc4d78775032211246be8af30bf234ac5d582e7003a016c1fb82670d7a307200ec4750826007202fc10b0495016e277858718dd0106000804117ca0104008805b006a236a02dc371023a1acc01986ce80a71b84002404180021b840f08004806b1b64000401d84f20b9200dc52900a607045cb84c280331ac4359803300b62fd2009c309083d004600086d9016e006400086e1000a00f400880810fba004c4974011803200f40088013174601f200cc0010dc2001401e801105de001c10880b706b2233c00e8a9b010210540098223175605b403580190eae119404f89cf014a0ef400d8a72803b00043708005007a004400380131746269420a862903ca03e41bd87ef0ef202a2009c03d0022000437080050026088c10784148023000436c80b700021b840028007022600d454d803d010210543ee801d023e004c1df80d3013e04543f888c31aca004200ec0070436000437080050c82236c1bc886d144e34f46f089ae80230c3400086e1000a135c003821b00c6190408f811d002603041df845f045e004404f87f10ede1e2c5fe83e3016a20ec00e8069097a06e41798053014100d605b8007006a00f402f89a511b624bc20587d10fca27a4020405f80021b84002802b000e004c2bf81c500ca33bc02f87f111a202544a8405f800e045423d4035800e02dc00086e1000a00f401a89a511b6102c1bc87e513d20134020861e809b21c40d786ab082a0964484404180021b840028379000e2bf448486a6806b001c00086e1000a086c1868013076600d46b983230fe21dd408388d0806b0d541ad81c50829004e00086e1000a05b41e480350d6a1ac419b8aeb094e004a015c36f005500f636f800080570de4461400b840a002c20d81cd0782) (ReplayFast.packedGroup 6 0x8003000e083c004848117ce001420a802119810016002801100121f7428a8be70c0a000c05b8007041e120467783a906de018c00684530016223c2b480cb0109002e002800d016e000c1db800b002200243ee851517ce1814003820f090233bc1b7836700ae003c4b28369013e0c3c51f8b130eee1dd40d981b90ee61e9457980e5026e02ac173801f0d95003e00283b7099a15a43ac8de300f61ee2006c0b700060edc005801100121f7428a8007041e120467786f7065a22444b4899d06ce015c2b480ff06d21244399809f031204dc6f1833d0222133c31a86430459002e016800b000a02dc008802d000e002424088d10dee234c229820f10f61f7428a8be70c0a000c67783a906de018c2b480cb0eb10026002802d0012001c107800f000a00440168007041e00243068003016e018c006801308a60054443883311020d6411f802b013e005c3b78775139e279c4f48af30172071c2fa85330216174c1f089e315d2361200bc00508a60c341ac8019047e00941db80630116330c04880dd019a080c61780170a661d543ab878713d2207c13f85f70bea19cc3d58380802f00142e283e100be055c05c83430f1206fa00ac005016e000c003820f00120044016800d0c1a004c22983b700c60d9c06980571816148448e802b013e0c8451f8b130ede1ddc0dc823313d21e944f9853704fe022425f8327036202042c98005016e00440018007041e0024016860d001a004c290805701a60d9c1db8369013e0c8451f8b130eee06cc3d28015097a0222009c00500c622444b48861124e0d9c046823f0ede1dd44f38af316ae071c18b826107d603ac0cd8ae907c216f2006c00500c6234c461887b08a614840468109003900260028033000f000c00886e5000e0dbc1d480130012008453c834b156205c40304009800a02dc00180131536002400680070fba1454372802100b226944d7809f0a2e114c187839f02c61efc127874d04ca2aa2009c009001a001c3ee85150dca000c05b8021000a22644d784c100ae067c29c400d800e2f9c1b786e500062b6c513802119822262003c0050006004405b800d001218440098a9b06f6352c3538017076608340038927124a02f41274007800a0d6411f835d0eaa1d5c4f38765139e00ec037800701e60b7c06e84530931005e00680131536352c00486e5000602dc0108059125e26944d7809f06b2037c2b184cd073e378a009c005001a00ba007c02109a500363728adb036e0014372801115b600a40048003016e0d9c29c87310e661cdc01089e7139e2bcc438892f134a2d5c0e3823f0936066c2de83ea80131b940064003800a00b40018009004205b4009820f001e005c269400f800a0024107801302da000c008802d06de0ea4072830906960b6400781210699005e00280b7076a19143068063002e0834012891d124e2204229852106ce00fc3aa87570eba08cc4f489cf19c61e9413f87c50281005e00280b700c621ec46988c31aca114c084852109722344040806b08ca11bc25e85930a0a1f3c3e587790e9a276c5b18462802700140198009800a000c008802d0c1a02dc372800d041a130400b812715360dec56d81d71a960da404f8077061e006c19683a9002600244388979134a26bc0188aab0652031401387a11996011c131814901fa306c32f805d004500c600284cd00c61dbc3bb89cf0466009c4f987390df207c200dc011002e0da404f8adb1536352c37284c1001a000c05b802110e225e4497801b135d00be372800d0042089a00bc6e5036e1b94001800d002202dc1b3803f0eae273c1b48003016e2aac04f400d805a002e01088da80070014008802d004201e407a8031006a134c0028017002201e407a8031006a02dc1b48321013e002c1aa802d0c1a10242358003005e221c41988811122223c11f8519099a00345298de30a7a28fc08685590ace17443b782291b8d00be002846b00c600bc492891d124e149c06d84cd1726378c3b7856707dd00be002805700c600bc11f899d10c2149c06d8b9314462c4c3b78775020a279c5798aaf0391005e0188081002d00d60028033802211641fa4031800a0044005835501ea01e4010802d0c1a02dc03184090dca012c44c811b10e225e4269852900ae0c3411f8c0b0052269406d8bb11446084c101810502021bc44f1878d0062171417483eb0eaa1d5c4f389cf00a20ee45c94031975a27dc075402b80220da2014c005002211645f9828b079a00f2008c5850dbe00ac00280110dbe199436c8021000a183405b802906ce00fc10687550eae273c019836f0fba14540188908806700141b3825d125e134c52280db06822692014c02d11b5004636f802b000a1b7c01680290022008436c89a50c5e236c2238be7044d00a636f802b000a1b7c102816d005203d40088021016e018c22c8d4d0db2046c4d284d311b60c3411f852701b6024c02b84f480231b7c008802b8db21052008c0050dbe020448984810042199405b84591a9a1b6401b84d311b62fcc14584410b2600440be86bd013d005e0b6820500d611bc23280a5031a034407480170355009e002851908a6018c1198201167600e439c4025808a0012006c0050c1a0c342298019047e1464529810b021a0e84070800d0eaa1dbc2998cc30406017a006c00501c2133418680630f0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h36 h56 h58 h64 h90 h100 h122 h123 h124 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z865,Z1592,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z315 7),Z3943,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1014,(R u101 Z1899 101),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z496,(R Z4019 u90 90),Z496,Z496⟩,Z1219,Z2193,Z3331⟩,⟨⟨Z690,Z4114,Z690,Z690⟩,Z1447,Z2368,Z3577⟩⟩,⟨⟨⟨Z61,Z3875,Z61,Z61⟩,Z894,(R Z1658 u128 128),(R u124 Z2688 124)⟩,⟨⟨Z360,(R Z3962 u90 90),Z360,Z360⟩,Z1051,(R u101 Z1938 101),(R u124 Z3098 124)⟩,⟨⟨Z541,Z4039,Z541,Z541⟩,Z1309,(R u36 Z2232 36),Z3394⟩,⟨⟨(R u71 Z736 71),Z4134,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1507,Z2406,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,Z1737,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z424 65),(R Z3981 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1125,(R u56 (R u36 Z2028 36) 56),Z3158⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,Z1366,Z2276,Z3456⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1534,(R Z2482 u128 128),Z3713⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3923,(R Z190 u100 100),(R Z190 u100 100)⟩,Z977,(R u36 Z1833 36),(R u56 Z2807 56)⟩,⟨⟨Z460,Z4000,Z460,Z460⟩,(R u71 Z1169 71),(R Z2138 u58 58),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z615,Z4081,Z615,Z615⟩,Z1402,Z2341,Z3519⟩,⟨Z801,Z1565,(R Z2567 u58 58),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,Z871,Z1606,(R u36 Z2650 36)⟩,⟨⟨(R u71 Z321 71),Z3947,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨⟨Z503,(R Z4024 u90 90),Z503,Z503⟩,(R Z1231 u120 120),Z2203,Z3336⟩,⟨⟨Z702,Z4118,Z702,Z702⟩,(R Z1472 u61 61),Z2372,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,(R u37 (R u1 Z1678 1) 37),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z366 71),Z3966,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1075 u69 69),Z1957,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z547,Z4043,Z547,Z547⟩,(R Z1313 u58 58),(R u36 Z2241 36),Z3412⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1511,Z2415,Z3660⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3906,(R u36 Z154 36),(R u36 Z154 36)⟩,Z943,Z1758,Z2770⟩,⟨⟨Z443,Z3985,Z443,Z443⟩,Z1129,(R (R Z2058 u100 100) u120 120),(R u125 Z3193 125)⟩,⟨⟨Z593,Z4064,Z593,Z593⟩,(R Z1388 u89 89),(R Z2299 u61 61),Z3472⟩,⟨Z782,Z1542,(R Z2487 u128 128),Z3719⟩⟩,⟨⟨⟨Z261,Z3927,Z261,Z261⟩,Z992,(R u36 Z1842 36),Z2824⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R u56 Z1189 56),(R Z2143 u58 58),(R u64 Z3280 64)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,Z1411,Z2348,Z3531⟩,⟨Z805,Z1571,(R (R Z2591 u113 113) u122 122),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,Z1637,(R u36 Z2657 36)⟩,⟨⟨(R u71 Z331 71),Z3952,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1025,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z519,(R Z4028 u90 90),Z519,Z519⟩,(R u57 Z1244 57),(R Z2221 u123 123),Z3372⟩,⟨⟨(R u7 Z710 7),Z4122,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u125 Z1489 125),Z2376,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z914 u90 90),(R u36 Z1723 36),Z2753⟩,⟨⟨(R u71 Z370 71),Z3971,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1102,(R u37 (R u7 Z1973 7) 37),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z560,Z4049,Z560,Z560⟩,Z1349,(R u124 Z2255 124),Z3432⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1516,Z2432,Z3666⟩⟩,⟨⟨⟨Z158,Z3910,Z158,Z158⟩,Z952,Z1765,Z2786⟩,⟨⟨Z451,Z3990,Z451,Z451⟩,(R u7 Z1146 7),(R u57 Z2074 57),Z3211⟩,⟨⟨Z597,Z4069,Z597,Z597⟩,(R Z1392 u123 123),(R u101 Z2317 101),Z3501⟩,⟨Z790,(R Z1551 u90 90),(R u57 Z2499 57),Z3733⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3935,(R Z269 u5 5),(R Z269 u5 5)⟩,Z996,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120)⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,(R u56 Z1197 56),(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨⟨Z652,Z4091,Z652,Z652⟩,Z1428,Z2356,Z3564⟩,⟨(R u1 Z814 1),Z1581,Z2615,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,Z881,(R Z1654 u128 128),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u7 Z335 7),Z3958,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1041,(R u101 Z1934 101),(R u57 Z3012 57)⟩,⟨⟨Z529,Z4034,Z529,Z529⟩,(R u57 Z1253 57),(R u36 Z2225 36),Z3385⟩,⟨⟨(R u7 Z720 7),Z4130,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1501,Z2389,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,(R u36 Z1728 36),Z2758⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1115,(R u101 (R u71 Z1999 71) 101),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z571,Z4054,Z571,Z571⟩,Z1362,Z2262,Z3437⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,Z1524,Z2439,Z3707⟩⟩,⟨⟨⟨Z179,Z3919,Z179,Z179⟩,Z966,(R Z1814 u100 100),Z2798⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,(R u71 Z1161 71),Z2122,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,Z1396,Z2335,Z3510⟩,⟨Z797,Z1556,(R Z2562 u58 58),Z3757⟩⟩,⟨⟨⟨Z293,Z3939,Z293,Z293⟩,Z1002,(R u101 Z1892 101),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R Z491 u90 90),Z4015,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u56 Z1201 56),Z2170,Z3324⟩,⟨⟨Z678,Z4099,Z678,Z678⟩,(R u124 Z1438 124),Z2362,Z3570⟩,⟨(R u65 Z840 65),Z1585,Z2626,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,Z1597,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3944,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z497,(R Z4020 u90 90),Z497,Z497⟩,Z1220,Z2194,Z3333⟩,⟨⟨Z699,Z4115,Z699,Z699⟩,(R Z1469 u61 61),Z2369,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R u37 (R u1 Z1666 1) 37),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u71 Z363 71),Z3963,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1054,(R u101 Z1939 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z544,Z4040,Z544,Z544⟩,(R Z1310 u58 58),(R u36 Z2234 36),Z3401⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1508,Z2409,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,Z1755,(R u56 Z2767 56)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3982,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1126,(R u36 Z2029 36),(R u64 Z3172 64)⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,Z1367,(R u37 Z2278 37),Z3458⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1536,(R Z2484 u128 128),Z3715⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3924,(R Z191 u100 100),(R Z191 u100 100)⟩,Z978,(R u36 Z1839 36),(R u56 Z2810 56)⟩,⟨⟨Z462,Z4001,Z462,Z462⟩,(R u71 Z1174 71),(R Z2140 u58 58),(R u64 Z3274 64)⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,Z1405,Z2342,Z3524⟩,⟨Z802,Z1566,Z2583,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,Z873,(R u64 Z1616 64),Z2651⟩,⟨⟨(R u71 Z327 71),Z3949,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1021,(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨⟨Z509,(R Z4025 u90 90),Z509,Z509⟩,(R Z1233 u120 120),(R (R Z2217 u105 105) u123 123),Z3337⟩,⟨⟨Z703,Z4119,Z703,Z703⟩,Z1476,Z2373,Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,(R u101 (R u65 Z1692 65) 101),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z367 71),Z3967,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,Z1958,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z548,Z4044,Z548,Z548⟩,(R Z1314 u58 58),Z2250,Z3424⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1512,Z2418,Z3661⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,Z945,(R Z1760 u100 100),Z2771⟩,⟨⟨Z444,Z3986,Z444,Z444⟩,(R u7 Z1135 7),(R (R Z2060 u100 100) u120 120),(R u125 Z3194 125)⟩,⟨⟨Z594,Z4065,Z594,Z594⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z2304 101),Z3477⟩,⟨Z785,Z1546,(R u57 Z2490 57),Z3721⟩⟩,⟨⟨⟨Z264,Z3928,Z264,Z264⟩,Z993,(R u36 Z1843 36),Z2843⟩,⟨⟨Z477,Z4006,Z477,Z477⟩,Z1193,Z2154,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,Z1425,Z2349,Z3534⟩,⟨Z806,Z1572,(R (R Z2592 u113 113) u122 122),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,Z1638,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R u71 Z332 71),Z3953,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,Z1931,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z522,(R Z4029 u90 90),Z522,Z522⟩,(R u57 Z1245 57),(R (R Z2222 u105 105) u123 123),Z3375⟩,⟨⟨(R u7 Z713 7),Z4123,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u125 Z1493 125),Z2382,Z3613⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,(R Z916 u90 90),(R u36 Z1724 36),(R u56 Z2754 56)⟩,⟨⟨Z386,Z3972,Z386,Z386⟩,Z1103,(R u37 (R u7 Z1974 7) 37),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,Z1355,Z2256,Z3433⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1517,Z2434,Z3668⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3914,(R u36 Z159 36),(R u36 Z159 36)⟩,Z958,(R u36 Z1773 36),Z2788⟩,⟨⟨Z452,Z3991,Z452,Z452⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R Z3237 u61 61)⟩,⟨⟨Z598,Z4070,Z598,Z598⟩,(R (R Z1393 u89 89) u123 123),Z2329,Z3505⟩,⟨Z794,(R Z1552 u90 90),(R u57 Z2503 57),Z3746⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3936,(R Z270 u5 5),(R Z270 u5 5)⟩,Z998,(R u101 Z1889 101),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R Z487 u90 90),Z4010,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u56 Z1198 56),(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,(R u124 Z1429 124),Z2358,Z3566⟩,⟨(R u1 Z823 1),Z1582,Z2616,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,(R Z1655 u128 128),(R u124 Z2675 124)⟩,⟨⟨(R u7 Z339 7),Z3959,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),(R u101 Z1935 101),(R u57 Z3013 57)⟩,⟨⟨Z535,Z4035,Z535,Z535⟩,(R u57 Z1254 57),Z2227,Z3386⟩,⟨⟨(R u7 Z722 7),Z4131,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1504,Z2394,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,Z1729,Z2760⟩,⟨⟨Z410,Z3978,Z410,Z410⟩,Z1119,(R u101 (R u71 Z2000 71) 101),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z572,Z4055,Z572,Z572⟩,Z1363,(R u124 Z2265 124),Z3439⟩,⟨⟨Z770,Z4153,Z770,Z770⟩,Z1528,(R u64 Z2451 64),Z3708⟩⟩,⟨⟨⟨Z181,Z3920,Z181,Z181⟩,Z969,(R u36 Z1822 36),Z2799⟩,⟨⟨Z456,Z3997,Z456,Z456⟩,(R u71 Z1163 71),Z2124,(R u64 Z3267 64)⟩,⟨⟨Z606,Z4074,Z606,Z606⟩,Z1397,Z2336,Z3512⟩,⟨Z798,Z1559,(R Z2563 u58 58),Z3758⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3940,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1003,(R u101 Z1895 101),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R Z492 u90 90),Z4016,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1209,Z2174,Z3325⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,(R u124 Z1439 124),Z2365,Z3572⟩,⟨(R u65 Z849 65),Z1586,Z2627,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,Z1598,Z2647⟩,⟨⟨(R u71 Z319 71),Z3945,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1017,Z1905,(R u56 Z2882 56)⟩,⟨⟨Z499,(R Z4021 u90 90),Z499,Z499⟩,Z1222,Z2195,Z3334⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,(R Z1470 u61 61),Z2370,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,(R u37 (R u1 Z1672 1) 37),Z2700⟩,⟨⟨(R u71 Z364 71),Z3964,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1056,(R u101 Z1940 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z545,Z4041,Z545,Z545⟩,(R Z1311 u58 58),Z2236,Z3408⟩,⟨⟨(R u71 Z740 71),Z4138,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1509,Z2411,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3904 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z938,Z1756,(R u56 Z2768 56)⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,Z1127,(R u56 (R u36 Z2030 36) 56),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z584,Z4060,Z584,Z584⟩,Z1375,(R u37 Z2291 37),Z3469⟩,⟨⟨Z779,Z4167,Z779,Z779⟩,Z1540,(R Z2485 u128 128),Z3716⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3925,(R Z192 u100 100),(R Z192 u100 100)⟩,Z984,(R u36 Z1840 36),(R u56 Z2811 56)⟩,⟨⟨Z467,Z4002,Z467,Z467⟩,Z1177,(R Z2141 u58 58),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R Z621 u5 5),Z4085,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1406,Z2344,Z3528⟩,⟨Z803,Z1568,(R (R Z2588 u113 113) u122 122),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,Z875,Z1627,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u71 Z328 71),Z3950,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1022,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨Z512,(R Z4026 u90 90),Z512,Z512⟩,(R u57 Z1239 57),(R (R Z2219 u105 105) u123 123),Z3339⟩,⟨⟨Z704,Z4120,Z704,Z704⟩,Z1487,Z2374,Z3601⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z911 u90 90),(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z3969,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1080,(R u37 (R u7 Z1962 7) 37),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z549,Z4045,Z549,Z549⟩,Z1341,(R u124 Z2252 124),Z3427⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1513,Z2420,Z3663⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3908,(R u36 Z156 36),(R u36 Z156 36)⟩,Z947,(R Z1761 u100 100),Z2772⟩,⟨⟨Z446,Z3988,Z446,Z446⟩,(R u7 Z1141 7),(R u57 Z2067 57),Z3204⟩,⟨⟨Z595,Z4066,Z595,Z595⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2311 101),Z3479⟩,⟨Z787,(R Z1547 u90 90),(R u57 Z2493 57),Z3722⟩⟩,⟨⟨⟨Z265,Z3929,Z265,Z265⟩,Z994,(R u36 Z1844 36),Z2850⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,Z1194,Z2158,Z3317⟩,⟨⟨(R Z647 u69 69),Z4089,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1426,Z2351,Z3543⟩,⟨Z809,Z1577,(R Z2593 u122 122),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,Z1644,(R u56 Z2660 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3954,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u101 Z1932 101),(R u57 Z3010 57)⟩,⟨⟨Z525,(R Z4032 u90 90),Z525,Z525⟩,(R u57 Z1248 57),Z2223,Z3382⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1494 u89 89),Z2383,Z3614⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z917,(R u36 Z1726 36),(R u56 Z2755 56)⟩,⟨⟨Z387,Z3973,Z387,Z387⟩,Z1105,(R u101 (R u71 Z1988 71) 101),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z569,Z4051,Z569,Z569⟩,Z1358,(R u124 Z2259 124),Z3434⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,Z1518,Z2435,Z3670⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3917,(R u36 Z160 36),(R u36 Z160 36)⟩,Z961,Z1791,Z2796⟩,⟨⟨Z453,Z3992,Z453,Z453⟩,Z1151,(R u57 Z2080 57),(R u125 Z3253 125)⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,Z1394,Z2330,Z3508⟩,⟨Z795,Z1553,Z2541,Z3752⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,Z999,(R u101 Z1890 101),(R u56 Z2862 56)⟩,⟨⟨(R Z489 u90 90),Z4011,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1199,(R (R Z2168 u105 105) u122 122),Z3322⟩,⟨⟨Z659,Z4093,Z659,Z659⟩,(R u124 Z1430 124),Z2359,Z3568⟩,⟨(R u1 Z830 1),Z1583,Z2618,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z884,(R Z1656 u128 128),Z2677⟩,⟨⟨(R u7 Z342 7),Z3960,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1049 u5 5),(R u101 Z1936 101),(R u57 Z3014 57)⟩,⟨⟨Z538,Z4036,Z538,Z538⟩,Z1291,(R u36 Z2228 36),Z3388⟩,⟨⟨(R u7 Z723 7),Z4132,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1505,Z2395,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,Z1731,(R u56 Z2764 56)⟩,⟨⟨(R u65 Z415 65),Z3979,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,Z2011,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z573,Z4056,Z573,Z573⟩,Z1364,(R u124 Z2268 124),Z3445⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,Z1529,Z2457,Z3710⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,Z970,(R u36 Z1827 36),(R Z2802 u120 120)⟩,⟨⟨Z457,Z3998,Z457,Z457⟩,(R u71 Z1165 71),Z2130,(R u64 Z3268 64)⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,Z1399,Z2339,Z3514⟩,⟨Z799,Z1560,(R Z2565 u58 58),Z3759⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3941,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1009,(R u101 Z1896 101),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z493,(R Z4017 u90 90),Z493,Z493⟩,Z1210,Z2179,Z3327⟩,⟨⟨Z680,Z4101,Z680,Z680⟩,(R u124 Z1440 124),Z2366,Z3574⟩,⟨(R (R Z859 u89 89) u113 113),Z1588,Z2630,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,Z869,Z1603,(R u56 Z2648 56)⟩,⟨⟨(R u71 Z320 71),Z3946,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1018,(R u37 Z1906 37),(R u57 Z2920 57)⟩,⟨⟨Z500,(R Z4023 u90 90),Z500,Z500⟩,Z1225,Z2196,Z3335⟩,⟨⟨Z701,Z4117,Z701,Z701⟩,(R Z1471 u61 61),Z2371,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z365 71),Z3965,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1058,(R u101 Z1941 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z546,Z4042,Z546,Z546⟩,(R Z1312 u58 58),(R u36 Z2238 36),Z3410⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1510,Z2414,Z3658⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z940,Z1757,(R u56 Z2769 56)⟩,⟨⟨Z441,Z3984,Z441,Z441⟩,Z1128,Z2052,(R u125 Z3192 125)⟩,⟨⟨Z588,Z4063,Z588,Z588⟩,Z1384,(R u37 Z2294 37),Z3471⟩,⟨Z780,Z1541,(R Z2486 u128 128),Z3718⟩⟩,⟨⟨⟨Z247,Z3926,Z247,Z247⟩,Z987,(R u36 Z1841 36),(R u56 Z2813 56)⟩,⟨⟨Z470,Z4003,Z470,Z470⟩,Z1182,(R Z2142 u58 58),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,Z1408,Z2346,Z3530⟩,⟨Z804,Z1569,(R (R Z2589 u113 113) u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,Z1634,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z330 71),Z3951,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨Z514,(R Z4027 u90 90),Z514,Z514⟩,(R u57 Z1242 57),(R (R Z2220 u105 105) u123 123),Z3341⟩,⟨⟨(R u7 Z707 7),Z4121,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u125 Z1488 125),Z2375,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z912 u90 90),Z1712,(R u125 (R u101 Z2740 101) 125)⟩,⟨⟨(R u71 Z369 71),Z3970,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1098,(R u37 (R u7 Z1971 7) 37),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,Z1347,Z2253,Z3430⟩,⟨⟨(R u71 Z749 71),Z4145,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1515,Z2430,Z3665⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3909,(R u36 Z157 36),(R u36 Z157 36)⟩,Z948,(R Z1762 u100 100),Z2784⟩,⟨⟨Z450,Z3989,Z450,Z450⟩,(R u7 Z1145 7),(R u57 Z2070 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z596,Z4068,Z596,Z596⟩,(R (R Z1391 u89 89) u123 123),(R u125 (R u101 Z2316 101) 125),Z3500⟩,⟨Z788,(R Z1549 u90 90),(R u57 Z2497 57),Z3724⟩⟩,⟨⟨⟨Z267,Z3930,Z267,Z267⟩,Z995,(R u37 Z1873 37),(R Z2855 u120 120)⟩,⟨⟨Z481,Z4008,Z481,Z481⟩,(R u56 Z1195 56),(R (R Z2164 u105 105) u122 122),Z3318⟩,⟨⟨(R Z651 u69 69),Z4090,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u124 Z1427 124),Z2353,Z3563⟩,⟨Z811,Z1580,Z2594,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z880,Z1653,(R u36 Z2663 36)⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,Z1038,(R u101 Z1933 101),(R u57 Z3011 57)⟩,⟨⟨Z526,(R Z4033 u90 90),Z526,Z526⟩,(R u57 Z1251 57),Z2224,Z3384⟩,⟨⟨(R u7 Z719 7),Z4129,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1500,Z2388,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,(R u36 Z1727 36),(R u56 Z2757 56)⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1106,(R u101 (R u71 Z1997 71) 101),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z570,Z4052,Z570,Z570⟩,Z1361,(R u124 Z2261 124),Z3436⟩,⟨⟨Z765,Z4151,Z765,Z765⟩,Z1519,Z2437,Z3679⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3918,(R u36 Z161 36),(R u36 Z161 36)⟩,Z964,(R Z1813 u100 100),Z2797⟩,⟨⟨Z454,Z3993,Z454,Z454⟩,(R u71 Z1158 71),Z2117,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,Z1395,Z2333,Z3509⟩,⟨Z796,Z1554,Z2548,Z3756⟩⟩,⟨⟨⟨Z290,Z3938,Z290,Z290⟩,Z1000,(R u101 Z1891 101),(R u56 Z2863 56)⟩,⟨⟨(R Z490 u90 90),Z4012,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u56 Z1200 56),(R Z2169 u122 122),Z3323⟩,⟨⟨Z677,Z4094,Z677,Z677⟩,Z1437,Z2361,Z3569⟩,⟨Z833,Z1584,Z2619,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,(R Z1657 u128 128),(R u124 Z2682 124)⟩,⟨⟨(R u7 Z343 7),Z3961,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1050,(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨⟨Z540,Z4037,Z540,Z540⟩,Z1302,Z2230,Z3390⟩,⟨⟨(R u7 Z725 7),Z4133,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1506,Z2401,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1732,(R u56 Z2765 56)⟩,⟨⟨(R u65 Z418 65),Z3980,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,(R u56 (R u36 Z2023 36) 56),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,Z1365,(R Z2271 u100 100),Z3449⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,Z1530,Z2468,Z3712⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3922,(R Z189 u100 100),(R Z189 u100 100)⟩,Z973,(R u36 Z1831 36),Z2806⟩,⟨⟨Z459,(R Z3999 u90 90),Z459,Z459⟩,(R u71 Z1167 71),Z2135,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z611,Z4078,Z611,Z611⟩,Z1400,Z2340,Z3515⟩,⟨Z800,Z1564,(R Z2566 u58 58),Z3760⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3942 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1011,(R u101 Z1898 101),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z494,(R Z4018 u90 90),Z494,Z494⟩,Z1213,Z2191,Z3328⟩,⟨⟨Z683,Z4102,Z683,Z683⟩,(R Z1441 u90 90),Z2367,Z3575⟩,⟨Z864,Z1589,(R (R Z2641 u113 113) u123 123),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
