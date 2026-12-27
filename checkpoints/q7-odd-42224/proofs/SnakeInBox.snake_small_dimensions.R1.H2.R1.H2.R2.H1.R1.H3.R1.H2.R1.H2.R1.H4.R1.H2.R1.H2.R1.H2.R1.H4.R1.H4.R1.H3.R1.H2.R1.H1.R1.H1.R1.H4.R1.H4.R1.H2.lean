import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2425680 : Store4 := (node (node (node (node (node (lf 57349) (lf 1613893) (lf 2056315) (lf 15033172047)) (node (lf 117108525670533) (lf 14430150867) (lf 3522857) (lf 117108525670533)) (node (lf 15100813465) (lf 139103053652125) (lf 1695879) (lf 15100813465)) (node (lf 34638307680279) (lf 16846266603) (lf 15301640236) (lf 34638307680279))) (node (node (lf 1409359877) (lf 98530627489893313900199942) (lf 8389500989) (lf 125358687682646)) (node (lf 1677910037) (lf 1761367) (lf 3359035) (lf 1677910037)) (node (lf 55528894341157) (lf 9371950412022486253726) (lf 13087473688) (lf 55528894341157)) (node (lf 94905178124558541550665754) (lf 16980484301) (lf 17046683700) (lf 94905178124558541550665754))) (node (node (lf 1122313) (lf 876635) (lf 1148553160883421374) (lf 1122313)) (node (lf 102815008792731) (lf 5704851481) (lf 3391845) (lf 102815008792731)) (node (lf 1333088032240467976) (lf 15772475619) (lf 109961632350236) (lf 1333088032240467976)) (node (lf 68723570810909) (lf 130857723298000) (lf 13893058618) (lf 68723570810909))) (node (node (lf 13825720454) (lf 15906480325) (lf 3383707) (lf 13825720454)) (node (lf 8117414157133615890572) (lf 1810525) (lf 3391869) (lf 8117414157133615890572)) (node (lf 3959873587) (lf 1612345298024710182) (lf 14227767336) (lf 3959873587)) (node (lf 140200551833759) (lf 2056419) (lf 15436636262) (lf 140200551833759)))) (node (node (node (lf 9518817198302440767492) (lf 97926090784102505085681668) (lf 17114833147) (lf 15436734566)) (node (lf 1237015) (lf 14430134419) (lf 3457325) (lf 1237015)) (node (lf 12013838499) (lf 9298167940976408625308) (lf 15033491552) (lf 12013838499)) (node (lf 1396146124410372118) (lf 9224444023324234498218) (lf 12214255668) (lf 1396146124410372118))) (node (node (lf 11074084997) (lf 8486466157489704943750) (lf 1139548161054703836) (lf 125359358771296)) (node (lf 720660063086346376) (lf 999917328870719638) (lf 3178821) (lf 720660063086346376)) (node (lf 1368103) (lf 123710025212113) (lf 116558433779736) (lf 1368103)) (node (lf 9224227824150619963546) (lf 16040943847) (lf 12214460470) (lf 9224227824150619963546))) (node (node (lf 40134926082057) (lf 1925325) (lf 1024097) (lf 40134926082057)) (node (lf 837756402579759250) (lf 598041) (lf 3359079) (lf 837756402579759250)) (node (lf 32438613270563) (lf 1603340847750594596) (lf 117658213859356) (lf 32438613270563)) (node (lf 16980091037) (lf 811091) (lf 125356808634426) (lf 16980091037))) (node (node (lf 1812127763) (lf 647239) (lf 3277079) (lf 1812127763)) (node (lf 12819095707) (lf 123709890977949) (lf 3383707) (lf 12819095707)) (node (lf 12550856883) (lf 8781695141208057757862) (lf 16912449576) (lf 12550856883)) (node (lf 1564857) (lf 1859763) (lf 13422420040) (lf 1564857)))) (node (node (node (lf 1204359) (lf 117111478853765) (lf 17114816747) (lf 17047347326)) (node (lf 87421443301523) (lf 5704818709) (lf 3473717) (lf 87421443301523)) (node (lf 12013887651) (lf 123710025195679) (lf 16912539772) (lf 12013887651)) (node (lf 9076653869361651925142) (lf 59930162339885) (lf 647220) (lf 9076653869361651925142))) (node (node (lf 13221666949) (lf 114912455614661) (lf 1139544861982818492) (lf 126459138850916)) (node (lf 828750302635262088) (lf 6510272597) (lf 3162443) (lf 828750302635262088)) (node (lf 56628540153895) (lf 123709957996704) (lf 126454038577176) (lf 56628540153895)) (node (lf 33539064504365) (lf 1144045712696983758) (lf 123157516910646) (lf 33539064504365))) (node (node (lf 24740957921293) (lf 1053962173398220994) (lf 3219847) (lf 24740957921293)) (node (lf 85835946946058649289785356) (lf 104576584825608357357961242) (lf 3178861) (lf 85835946946058649289785356)) (node (lf 12483649698) (lf 9003074085041039229092) (lf 360488) (lf 12483649698)) (node (lf 69823216705591) (lf 2056437) (lf 13423370312) (lf 69823216705591))) (node (node (lf 29139004497941) (lf 1827023) (lf 3277083) (lf 29139004497941)) (node (lf 14966841503) (lf 139103322218709) (lf 1105960) (lf 14966841503)) (node (lf 12550824083) (lf 15638257893) (lf 12482723884) (lf 12550824083)) (node (lf 1548449) (lf 16980549845) (lf 123158724870216) (lf 1548449)))) (node (node (node (lf 1597603) (lf 8412634141899923931268) (lf 16846119099) (lf 126458065109076)) (node (lf 118209782161559) (lf 1098999269653364884) (lf 3408183) (lf 118209782161559)) (node (lf 29140078370853) (lf 140202699612375) (lf 10200907800) (lf 29140078370853)) (node (lf 12416639129) (lf 16980484331) (lf 15033172020) (lf 12416639129))) (node (node (lf 1122439) (lf 1044945627757707400) (lf 1148555360443678942) (lf 139653412798566)) (node (lf 50031738724379) (lf 712777) (lf 3490133) (lf 50031738724379)) (node (lf 100066766635142) (lf 6778806307) (lf 10469343260) (lf 100066766635142)) (node (lf 68723570860077) (lf 1958121) (lf 139650191573046) (lf 68723570860077))) (node (node (lf 385041) (lf 14832771277) (lf 3449251) (lf 385041)) (node (lf 6936696433977169445004) (lf 14832853147) (lf 3252619) (lf 6936696433977169445004)) (node (lf 11068532865973856010252) (lf 9003074085041038983332) (lf 1597480) (lf 11068532865973856010252)) (node (lf 12819292319) (lf 2056439) (lf 14362894422) (lf 12819292319))) (node (node (lf 117108525670547) (lf 15101206733) (lf 3260711) (lf 117108525670547)) (node (lf 15100813471) (lf 139103322218653) (lf 12483354682) (lf 15100813471)) (node (lf 1387137825643986964) (lf 128108541542600) (lf 1695788) (lf 1387137825643986964)) (node (lf 1614019) (lf 17114783927) (lf 139651399532616) (lf 1614019))))) (node (node (node (node (lf 155653) (lf 55530505183301) (lf 8389615675) (lf 15034081376)) (node (lf 702645114753925252) (lf 14698586323) (lf 3195179) (lf 702645114753925252)) (node (lf 1335331) (lf 8265136760400524181660) (lf 14228185172) (lf 1335331)) (node (lf 30239992635415) (lf 15906726059) (lf 15435874348) (lf 30239992635415))) (node (node (lf 2483101701) (lf 127008023060679) (lf 14020088513050138345532) (lf 126458199326806)) (node (lf 1677910025) (lf 5839151127) (lf 3440955) (lf 1677910025)) (node (lf 11074289796) (lf 1843297) (lf 109961363914776) (lf 11074289796)) (node (lf 7010609527555859234970) (lf 139104127590605) (lf 102266795671606) (lf 7010609527555859234970))) (node (node (lf 13745036271621) (lf 12175328519692063703106) (lf 1040509) (lf 13745036271621)) (node (lf 120407194837147) (lf 696345) (lf 3424613) (lf 120407194837147)) (node (lf 162730472669192) (lf 15504007331) (lf 10469629980) (lf 162730472669192)) (node (lf 12685107357) (lf 1007715) (lf 116560715481146) (lf 12685107357))) (node (node (lf 2214731785) (lf 13758931085) (lf 3211535) (lf 2214731785)) (node (lf 2080595991) (lf 68725718605909) (lf 3416479) (lf 2080595991)) (node (lf 3691405347) (lf 1612349146650951718) (lf 14362001448) (lf 3691405347)) (node (lf 12819341497) (lf 2056403) (lf 16912449603) (lf 12819341497)))) (node (node (node (lf 1106053) (lf 117111747322053) (lf 16980599019) (lf 16912449615)) (node (lf 30238247673875) (lf 1744981) (lf 3375413) (lf 30238247673875)) (node (lf 15235063971) (lf 1826911) (lf 15301927012) (lf 15235063971)) (node (lf 1396149973036613654) (lf 1941613) (lf 12482723892) (lf 1396149973036613654))) (node (node (lf 13221568645) (lf 1646665) (lf 1139548161054703804) (lf 126458870415456)) (node (lf 828750302635278484) (lf 1108007568553951382) (lf 3211591) (lf 828750302635278484)) (node (lf 30239321546787) (lf 123709958095056) (lf 117657945423896) (lf 30239321546787)) (node (lf 9224218816401005428890) (lf 17114718443) (lf 13893025846) (lf 9224218816401005428890))) (node (node (lf 110511187370117) (lf 1794255) (lf 3162371) (lf 110511187370117)) (node (lf 981871590655615122) (lf 12691792315561036808216) (lf 3408231) (lf 981871590655615122)) (node (lf 58827831877675) (lf 1603336999258325028) (lf 123155772080156) (lf 58827831877675)) (node (lf 138551150198940) (lf 811059) (lf 126456320278586) (lf 138551150198940))) (node (node (lf 10134659219) (lf 909391) (lf 3326231) (lf 10134659219)) (node (lf 14966579355) (lf 139103053766869) (lf 3441023) (lf 14966579355)) (node (lf 12282388643) (lf 9076843046387410583718) (lf 17046683688) (lf 12282388643)) (node (lf 1564833) (lf 1728691) (lf 13893173320) (lf 1564833)))) (node (node (node (lf 1335431) (lf 125908377247941) (lf 17114816731) (lf 117661971955796)) (node (lf 118207768879251) (lf 12544200348022960848916) (lf 3506485) (lf 118207768879251)) (node (lf 8338730055520019054755) (lf 140202833862871) (lf 17046757502) (lf 8338730055520019054755)) (node (lf 9076626847213796245654) (lf 68726792233005) (lf 1695796) (lf 9076626847213796245654))) (node (node (lf 13221798021) (lf 114912455598217) (lf 2089087) (lf 138553766936676)) (node (lf 1269787) (lf 5839167561) (lf 3195211) (lf 1269787)) (node (lf 88858040197222780681601030) (lf 123709823778976) (lf 138548666662936) (lf 88858040197222780681601030)) (node (lf 33539064504349) (lf 16040960233) (lf 125356540198966) (lf 33539064504349))) (node (node (lf 24740957888517) (lf 1679437) (lf 3227907) (lf 24740957888517)) (node (lf 85837127663781805736280084) (lf 14967087323) (lf 3285391) (lf 85837127663781805736280084)) (node (lf 15704875170) (lf 8707908163813707907236) (lf 426024) (lf 15704875170)) (node (lf 12819325111) (lf 2007267) (lf 1597519) (lf 12819325111))) (node (node (lf 46732801187861) (lf 1958095) (lf 3440925) (lf 46732801187861)) (node (lf 10805829789) (lf 123709890928797) (lf 1105964) (lf 10805829789)) (node (lf 11363464594523139899412) (lf 128108608659657) (lf 1597484) (lf 11363464594523139899412)) (node (lf 104466222612640) (lf 16443547861) (lf 125357748158536) (lf 104466222612640)))) (node (node (node (lf 873787397950718084) (lf 8412670172895966150788) (lf 2072701) (lf 138552693194836)) (node (lf 118209782210711) (lf 1098995421161226388) (lf 3424567) (lf 118209782210711)) (node (lf 55528357437477) (lf 140202699579551) (lf 10200973336) (lf 55528357437477)) (node (lf 12416630936) (lf 139104127639781) (lf 15301640244) (lf 12416630936))) (node (node (lf 1237127) (lf 1044949476249747592) (lf 1148555360443678910) (lf 139654889193596)) (node (lf 10404224882845128286226) (lf 712729) (lf 3277145) (lf 10404224882845128286226)) (node (lf 126455045701766) (lf 15504023779) (lf 100066027552796) (lf 126455045701766)) (node (lf 68723570860061) (lf 1958097) (lf 13087752250) (lf 68723570860061))) (node (node (lf 647185) (lf 15906513101) (lf 3482023) (lf 647185)) (node (lf 8117288054694580748428) (lf 14967070931) (lf 3449251) (lf 8117288054694580748428)) (node (lf 1466419) (lf 1892455) (lf 13422362664) (lf 1466419)) (node (lf 17114325175) (lf 2023651) (lf 15033172035) (lf 17114325175))) (node (node (lf 86321931657349) (lf 15101206729) (lf 3375401) (lf 86321931657349)) (node (lf 10805813401) (lf 139103053717709) (lf 1597575) (lf 10805813401)) (node (lf 11363464594523139899412) (lf 1925227) (lf 14227767340) (lf 11363464594523139899412)) (node (lf 1630403) (lf 16577781975) (lf 14227767375) (lf 1630403))))) (node (node (node (node (lf 286725) (lf 55530236715013) (lf 8523833403) (lf 15301640271)) (node (lf 954846693886673028) (lf 14295916691) (lf 3260715) (lf 954846693886673028)) (node (lf 11208532131) (lf 9298167940976811344028) (lf 14362402902) (lf 11208532131)) (node (lf 1396149973036711974) (lf 16040943843) (lf 16912449580) (lf 1396149973036711974))) (node (node (lf 4630585349) (lf 7896134315035445444742) (lf 139105067180221) (lf 138552827412566)) (node (lf 88520954929301) (lf 122609976533143) (lf 3350935) (lf 88520954929301)) (node (lf 15302172834) (lf 794717) (lf 10201194520) (lf 15302172834)) (node (lf 9224227824150620029098) (lf 1135037413930598604) (lf 13087719478) (lf 9224227824150620029098))) (node (node (lf 22541129293829) (lf 1695949) (lf 8523849825) (lf 22541129293829)) (node (lf 120409073885339) (lf 794697) (lf 3457381) (lf 120409073885339)) (node (lf 1400875) (lf 15772442787) (lf 13892812828) (lf 1400875)) (node (lf 16980091067) (lf 1007699) (lf 117660227125306) (lf 16980091067))) (node (node (lf 1204243) (lf 15906611405) (lf 3211543) (lf 1204243)) (node (lf 4228112407) (lf 123709890978005) (lf 3441021) (lf 4228112407)) (node (lf 3691405331) (lf 9076870068535266394310) (lf 15033172008) (lf 3691405331)) (node (lf 1564861) (lf 2056371) (lf 16913031292) (lf 1564861)))) (node (node (node (lf 1335429) (lf 125907840344261) (lf 16980599003) (lf 16913129596)) (node (lf 84022336846697872777953286) (lf 5704933445) (lf 3391797) (lf 84022336846697872777953286)) (node (lf 11476983971) (lf 123710025195735) (lf 15436144742) (lf 11476983971)) (node (lf 7010591510958326464662) (lf 68726792478765) (lf 1597492) (lf 7010591510958326464662))) (node (node (lf 10000375941) (lf 40136939708425) (lf 1139548161054572732) (lf 138553498501216)) (node (lf 828746454143238280) (lf 1108003719927611542) (lf 3260743) (lf 828746454143238280)) (node (lf 56627600613411) (lf 123709958095008) (lf 123155503644696) (lf 56627600613411)) (node (lf 9224227823600260169882) (lf 17114718439) (lf 116560447045686) (lf 9224227823600260169882))) (node (node (lf 83572078723204) (lf 1925327) (lf 3187075) (lf 83572078723204)) (node (lf 981886983952621714) (lf 6241869851) (lf 3457383) (lf 981886983952621714)) (node (lf 10994736881380318601250) (lf 1603340847750348836) (lf 138548935098396) (lf 10994736881380318601250)) (node (lf 1564735) (lf 1666398938913718322) (lf 138550948364346) (lf 1564735))) (node (node (lf 7748434236364146507923) (lf 1712335) (lf 3195163) (lf 7748434236364146507923)) (node (lf 12819095703) (lf 139103053766813) (lf 10201653272) (lf 12819095703)) (node (lf 12282388627) (lf 9076870068535266164902) (lf 426028) (lf 12282388627)) (node (lf 1548473) (lf 9224480056518695862450) (lf 116561655005256) (lf 1548473)))) (node (node (node (lf 1335443) (lf 125908377182341) (lf 17114816699) (lf 123159530176596)) (node (lf 100615985504407) (lf 1098999269653364932) (lf 3522869) (lf 100615985504407)) (node (lf 1351717) (lf 123710025162911) (lf 85772107743256) (lf 1351717)) (node (lf 9076653869361651826838) (lf 13429788191944845590604) (lf 14227767348) (lf 9076653869361651826838))) (node (node (lf 188423) (lf 1044949476249747652) (lf 8523735103) (lf 139653278580836)) (node (lf 32437673631771) (lf 712789) (lf 3244363) (lf 32437673631771)) (node (lf 88859811084653856798556166) (lf 1859683) (lf 139648178307096) (lf 88859811084653856798556166)) (node (lf 68723570860085) (lf 16040960209) (lf 126456051843126) (lf 68723570860085))) (node (node (lf 13691363460) (lf 7315628109) (lf 3252619) (lf 13691363460)) (node (lf 85837127663781805736230924) (lf 14832853203) (lf 3482023) (lf 85837127663781805736230924)) (node (lf 11068316684945203691532) (lf 9003056068993060733092) (lf 12214255656) (lf 11068316684945203691532)) (node (lf 12819325087) (lf 2007251) (lf 14227767363) (lf 12819325087))) (node (node (lf 86321931657363) (lf 123709085556937) (lf 3490077) (lf 86321931657363)) (node (lf 10805829785) (lf 139103322218701) (lf 1105972) (lf 10805829785)) (node (lf 1387141674136125476) (lf 15638257865) (lf 13422362668) (lf 1387141674136125476)) (node (lf 565315) (lf 17114783975) (lf 126457259802696) (lf 565315)))) (node (node (node (lf 1089541) (lf 1630279) (lf 8389615725) (lf 139652204838996)) (node (lf 6715326495144419672198) (lf 9003002017000365523092) (lf 3473719) (lf 6715326495144419672198)) (node (lf 55528894308389) (lf 8265145767599913156766) (lf 100065759117336) (lf 55528894308389)) (node (lf 34638576050203) (lf 16980484325) (lf 15435874356) (lf 34638576050203))) (node (node (lf 1368199) (lf 745549) (lf 1148555360443547838) (lf 1368199)) (node (lf 10404368998033204142098) (lf 794709) (lf 3539291) (lf 10404368998033204142098)) (node (lf 1333088032240467976) (lf 15772459235) (lf 102265050841116) (lf 1333088032240467976)) (node (lf 33538661785629) (lf 15906709713) (lf 109963645616186) (lf 33538661785629))) (node (node (lf 9961593105864873607174) (lf 14027432077) (lf 3514795) (lf 9961593105864873607174)) (node (lf 8117414157133615939732) (lf 14967070875) (lf 3187075) (lf 8117414157133615939732)) (node (lf 3691421747) (lf 1612349146651181126) (lf 647208) (lf 3691421747)) (node (lf 17114325151) (lf 2023635) (lf 15033983072) (lf 17114325151))) (node (node (lf 117108525703317) (lf 1008921229322191048) (lf 3408169) (lf 117108525703317)) (node (lf 123705863938201) (lf 121510330736797) (lf 13422878792) (lf 123705863938201)) (node (lf 1387141674136010772) (lf 7315742763) (lf 14362001452) (lf 1387141674136010772)) (node (lf 1728707) (lf 16577781943) (lf 14228774996) (lf 1728707))))) (node (node (node (node (lf 548869) (lf 55530505150469) (lf 8255135803) (lf 15302516836)) (node (lf 954848892909928580) (lf 14698602707) (lf 3440941) (lf 954848892909928580)) (node (lf 11476967587) (lf 9298154428528259072156) (lf 15033171975) (lf 11476967587)) (node (lf 1396149973036711958) (lf 16040943787) (lf 17046683692) (lf 1396149973036711958))) (node (node (lf 10000343173) (lf 8486430125394151096454) (lf 139105067049149) (lf 139652339056726)) (node (lf 6789122479188201341064) (lf 1108007568553951430) (lf 3547567) (lf 6789122479188201341064)) (node (lf 15302172804) (lf 794657) (lf 13892780056) (lf 15302172804)) (node (lf 9224227824150620029082) (lf 1957999) (lf 109963377180726) (lf 9224227824150620029082))) (node (node (lf 22541666164741) (lf 1794253) (lf 1040481) (lf 22541666164741)) (node (lf 102815008776339) (lf 794649) (lf 3539301) (lf 102815008776339)) (node (lf 32438747504683) (lf 1876069) (lf 116558702215196) (lf 32438747504683)) (node (lf 139100906021021) (lf 1007667) (lf 123157785346106) (lf 139100906021021))) (node (node (lf 1543675923) (lf 15906480269) (lf 3227927) (lf 1543675923)) (node (lf 12819112095) (lf 139103322218715) (lf 3473789) (lf 12819112095)) (node (lf 3959840803) (lf 9076870068535266394278) (lf 15301640232) (lf 3959840803)) (node (lf 12819341473) (lf 1859795) (lf 17047249022) (lf 12819341473)))) (node (node (node (lf 1597573) (lf 125908377215173) (lf 16980598971) (lf 17046683727)) (node (lf 84023517438318590189256710) (lf 6241820741) (lf 3424565) (lf 84023517438318590189256710)) (node (lf 12013854883) (lf 140202833862875) (lf 16912449543) (lf 12013854883)) (node (lf 9076653869361651925158) (lf 68726792429613) (lf 13422362676) (lf 9076653869361651925158))) (node (node (lf 11074183301) (lf 4899512329) (lf 1139548160517701820) (lf 139653010145376)) (node (lf 828750302635278472) (lf 1108007568553853078) (lf 3342663) (lf 828750302635278472)) (node (lf 30239724216359) (lf 1013431976714698912) (lf 125354526933016) (lf 30239724216359)) (node (lf 1548349) (lf 140203773485287) (lf 117659958689846) (lf 1548349))) (node (node (lf 109960357789828) (lf 1925339) (lf 3195139) (lf 109960357789828)) (node (lf 1286173) (lf 6107586587) (lf 3539303) (lf 1286173)) (node (lf 129205167022243) (lf 9003074085041039229124) (lf 139648446742556) (lf 129205167022243)) (node (lf 34638576148527) (lf 2023669) (lf 139650460008506) (lf 34638576148527))) (node (node (lf 1220629) (lf 1695943) (lf 3244315) (lf 1220629)) (node (lf 14966579351) (lf 123709890928845) (lf 10470088732) (lf 14966579351)) (node (lf 12550824099) (lf 9076870067985174806694) (lf 12214255660) (lf 12550824099)) (node (lf 12685090977) (lf 16980549861) (lf 117661166649416) (lf 12685090977)))) (node (node (node (lf 1597587) (lf 7822338331541218279556) (lf 16846250171) (lf 125358553464916)) (node (lf 118208171548823) (lf 990909030104334484) (lf 3359031) (lf 118208171548823)) (node (lf 55528088969251) (lf 140202833862815) (lf 10200875032) (lf 55528088969251)) (node (lf 9076653868811560468630) (lf 15906726117) (lf 14362001460) (lf 9076653868811560468630))) (node (node (lf 581639) (lf 936859236700815496) (lf 14093884496544365527102) (lf 138553901154406)) (node (lf 32437539397651) (lf 794711) (lf 3260747) (lf 32437539397651)) (node (lf 127005875298467) (lf 6913040483) (lf 10469310492) (lf 127005875298467)) (node (lf 33539064438813) (lf 1958125) (lf 138550679928886) (lf 33539064438813))) (node (node (lf 253969) (lf 14027432133) (lf 3285391) (lf 253969)) (node (lf 121508719730837) (lf 16846135515) (lf 3359091) (lf 121508719730837)) (node (lf 11068532865973856059428) (lf 9003074083391570215076) (lf 12482723880) (lf 11068532865973856059428)) (node (lf 17114325179) (lf 2007219) (lf 14228676692) (lf 17114325179))) (node (node (lf 117108257235091) (lf 14027432137) (lf 3211559) (lf 117108257235091)) (node (lf 123705863954585) (lf 123709890863261) (lf 12214919222) (lf 123705863954585)) (node (lf 1387141674136125460) (lf 15638241481) (lf 647212) (lf 1387141674136125460)) (node (lf 581699) (lf 17114783959) (lf 138551887888456) (lf 581699)))) (node (node (node (lf 872488965) (lf 56630687899719) (lf 8389501021) (lf 123159664394326)) (node (lf 1253401) (lf 1098999269653250196) (lf 3522871) (lf 1253401)) (node (lf 55528088969221) (lf 9371954918371161129118) (lf 102264782405656) (lf 55528088969221)) (node (lf 94905178124558541550665770) (lf 15906676941) (lf 16912449588) (lf 94905178124558541550665770))) (node (node (lf 1630343) (lf 876621) (lf 1148555359906676926) (lf 1630343)) (node (lf 10404369013426501148690) (lf 696393) (lf 3375461) (lf 10404369013426501148690)) (node (lf 162730472685604) (lf 15369789603) (lf 13087506460) (lf 162730472685604)) (node (lf 68723570810925) (lf 1908945) (lf 12482895930) (lf 68723570810925))) (node (node (lf 1302663) (lf 14832738501) (lf 3547567) (lf 1302663)) (node (lf 8117414157133615939724) (lf 9224371956933029675162) (lf 3219847) (lf 8117414157133615939724)) (node (lf 3959857203) (lf 1612349146651181094) (lf 1695784) (lf 3959857203)) (node (lf 140200551866551) (lf 2023603) (lf 15302418532) (lf 140200551866551))) (node (node (lf 117108257235077) (lf 6107603027) (lf 3457321) (lf 117108257235077)) (node (lf 15100813469) (lf 139103053717661) (lf 1105999) (lf 15100813469)) (node (lf 1499191) (lf 16040960235) (lf 15033172012) (lf 1499191)) (node (lf 1859779) (lf 16577650871) (lf 14362001487) (lf 1859779))))))
set_option maxRecDepth 524288 in
private def p2425680 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14fc022854f088e110c2a5854d01a2090c2a0827f0a2a0b0c15d85470a920fc41788281061a0a54046820b047d09fe121854104f603442a284ef02020ccc1788547056a09042a44255802a021a121c0d10a8a14fc15f82b90592151c2a4851507e20bc4140830d02020a54046833304ae08fe205825081a303442a382f1065a0cac080827b0a2a0b242a040d185860afc28a823f0a8101160228549056e0aec15c854b0a2a1504068823f84f60404198415584160a52068c0450a920adc2a583170a8a13bc030408d87e20bc4214839901a101162a2853f07ee02342a582bd08920b1c2a3854d0a2a0fc41408409008a0c640aa8399075619ec0c3c1e5087505561f884d904a2134c14a404588120a041f883f70a8a14fc1558439087a024c1d581d7008a136416f842901a30e84128408d87ee0c4c2a2853f09de0234064c6470cc9023613c83310656040417785150586151a031c1db080d016e04c82230559015e19b8348808b03a40644043800610b41cc83a108cd008e111848907ce0daa010c0eb05ba0c7a00fc405033d001e32a8174800b07440c34003885e0f442184001808a154c0688569000206fc2a84001804a0084022855301a215a40208089003e008c03180050086145c0aa808d0a6e03ec342856103321554238849308ba12e413f80010006015c15a808f08ca1144259848f08b2121c02d80070aa205641c68393048502360e0808d033205ce0ae855482ab112411f40d1808a154c021851709e2157c2ac80050112018c0118021003e010400e817301a214dc0e4868b0332155c2aa815f08e2122c247849308c2116422e84a1090e12e40aa81b10aa1055602180010006015c0128021008a0104044851701f61a142b082b5011e119422884b30ac600742ac84f10abe07243458557000a016c011801f000e15440ac815507160df412a81a103a215ac33d83f707aa0aac18d806084830c5403040d189e2157c2ac80d10aae06642eb819d081e07142aa81a502ba0514120855082e713c42af81728527083c1a7427f84fe0b8c149468b8bae067420781a70182018223ac45d08e9101e204843c878b168c0d8856e84ab0f14203829304aa090a344c3e305551a1e03e82ff07e211ce140829882e702bc07a806081a3057c0d9808c817b077c0c8408d81a205cc3268472800b01142a980450086145c00285370112010407d86850ac202f425c845d09260232342c07d015111be13a833288db102c233c40d04a1115620482cf87e20bfc05dc1c908590236002804300ae008c0108003000211c40bc808d02be119c05d845508dd0b3617c80fd0d0102f6002804300ae0084012800300020ad4047846508a211b405e82cf059a0a4a341c64b03e519fe0e981908baf05c40b7801a8b770c4c15744e788560f5c0d34005808a154c002855089a7098412f842889a3102421444b7873a12da260c3ad087512de20483ef085112b626984ac896310540d6448984460fec156448389aa139a23cc3f3041e0d52238c15d02f1115e0ed83f90875113632a834a83ab05740c2419d83aa01820c1c3df0329039e0738060826b116c248413384da09bc11d40d589aa122205fc4e309810166224859e800b0164031804300b6015c0118021003e001c0018001037a05f4245848f08c2116424b8473090e03540ac8155059a09541be8243000a12dc228845708ca11c404680bf02c206740c24059826a0114021805700b204cc0c180230042007c226855088ef0404054446987e60f9c19f867f053511361208552872b0fdc1554241837a05cc0aa848f09b6121a09ac135008a154209ac135037a16ea002c059000a120c1208478829b175c00d413580ae016402180450266060c000814d00c6016c0118021004a007c00380050b7605cc234848f092212c4259845908b611342288473090e1314268847701aa056409a837d072a107e19b834a872b107c1ca468184f60cca33fc077003516ee02285528987136c26144858b7613e400d423f8cfe02ba11ec1010c510536031804500b2015c0118021003e0014001823d047e1a040db80bf029a11c426984848d03154c0b9848f08b211cc24380d504aa056233fc1010ac9090612080b9029911e6259846d00b6015c0038003017e052c1214469837a05cc247845908e6121c06a815904aa0b341be8242826700140018001011a04cc23484d308f1118e07580ca80bb0174121846309be12ca33ec2ff085919ee204842a8cf30bc414c449f85020ab222fc45f093d13ae19d8366893713ac26d849a8cef04c41af42e985ee0ba41284675857617ba24ac45f092919ce14082a689af01dc1428298879b135c1e6467187720edc09f811506a119be06081a68cdb0d7c1e581888cd704640ba4669824205d2333c0f900c11996325843c8cc704740ba46618c9a1392270c4e309c1197e19b811b02620d241af865d897e132627484c88cb713a424b405381aa034c02980b7016a1966004805d089e137c2314657866e0d2432ac4910ca71354262465182ba05da26cc2eb05f6094225ac2e705ea0942229c0090486114c26c84b48c9f0bc4214464d88b2123a325c1dd00c11926271848c8c8f104420982508c8b04c41af83cb0309190e32182b7058a17ba321c61f057217c2320c2b7058e14aa31fc613056e185231ec20f0529) (q (ReplayFast.packedGroup 6 0x11a60ff84688c7f0bbc347402387f6008a237c30108dd08860808680800b0584002420983ea0822047c037044100d601a808e88cb0fcc232421783f2085a027c039009d013601c804c84fb09b413e409d8076027209dc03d027504e601e8138891b123431f431f84e20c7a10cc1f904310c861388320863b09c418e422983f608a2112c1fb04490ec613983b0844f07ec113402184e200821afc33706bd13a6189832c889f0fec11183648013113c00444a189d2128235cc3cb06911ade13d832a8d6b0c5c19783bb06a50f3627483cc8d67105c0d246b1856a0b0c29546af87fe026c0c842d785ae0b4c21e46ad87ca0642355c0110076002c01c80a7810e029a354c4430a251a9e1e883568d4b0afc2ba469b882e0dfc1c1869b08751a8e22185868d370f7c0d2468983ae0d4a323c41503ae070c03080c10346069c1ef816f070e10ea28ec2bf057a17c2275c3af08750abe138826d06610aa615483dd055d138e1fd8223055d06a6094813106e6160a0d1c1a907ca068a26dc2bd058614b225ac11d0b01125e0ae8514891b0af4353421b85ae0b640d3417383f2086a064c443089205cc2c3857309e615e42bf86670192117615a857c8883033c183430987ee0c4c344843c85ab04d409f4173858605cc16a844309690b5622484430c5e14d4080827b0662144c3088061062a0ad4313423d85aa0b4c153419584be096411a417783b20182064c3f7062603241984173832a0c24161817304f608f40bb815d0a3a16ac27b8101024e0cc21acc1c30a7508f613d8119091e157c28b837706b105de20d819505860c240b9817704f606fc19182e102ea122c24684e909c6125c23e844106ee136c297823d06620c4c15a8620888310fc13d83590a2e14742608530887f09cc13885ab0abe18241a981cd0a2905de1fa83ad06ea10fc220845d067609bc34d4173837e0b840b98177091e13ac2d9838f0b77120c22c817489d706fc23f82bf0be6136e1c78458891f048408c856688830eb41fa843f08ba0914136824d074a0f0221fc03d007e0db20bbc3ad07ea0dc419d83670d3600f4137845c82e705cc0bb42e982ba19aa0bbc2bf0bd613f42e88227056a17bc1fb8313054e0f8c21c417384e60eac0b9848b09d2125c0bb82bf09fa169c2fa85d102ba04c41138189056a02242f783f70b7505de15f855a82e706fc174807302fa05dc08c817285d306fc17481190a8219ac23f85a302b6169429d81d7082a070c0d380c505ee0942174c55905d214da1acc10106620c5c0308039007e08ea184c195087e0fe4080819903b607cc1ac83e503220254184827304e20d4a184c41b061213ec030435983b6066408083f9087a0ca41ac443f87f2065416181bf05c2148428b852703b610fc1a9843d07c20f4420084150c8e147c12f82650a82123c26d84e508460e3c29783b9069d10fe29384ed024d07860f0806087b302640574359866209c418b8061007600e4057435388820f6421f4309882a191c17b81ca832b11240ca430586b20f4c1a94195858614b42b28119032a06642d8847f091e136c24384e505c213ac20d828b060a06fc351838f061218a2351c6030a12108c20084030b8e070c0308157018205140d443098aca06540cc85b1023211fc24684e308fa1a9409f8129026218ac1fa8308832b0b842b284eb0232106c145830501f6180c28481f30386035c2e38541091a138c23e80610d4616c40ca80950252029c020813c8d47180c28480610d4a1a8c1fb86a7856a187a352c3ad098218aa351c44101de02aa350c377069d13ae0df81cd03ae076c2e385b102c2100c2a0848b091e13a426d849709ca061428a8423025218ac1c783f50c520eb4184c37109d50c161848247060906561fc818f032a0f9404c8095087a0b4c18e40c984b2032234fc2bf0be11a7619d869a89bb077427c8060870f0e1c0a9417b82be06d40bd444b89ba112c004469b87ea0eb41b2469987ea0d0c1f6469787b20f3c34ac3a108511a4e15682af050e0c7a262c337098219941a4429f82ba0622073c0e703210a5e14b83d5053d120e1e383cb0846073c1a4447f82ba12ca236c11d08e104d609a847e843f087c1b041cf89061312068c409039e1874068846d09b317e4164853488db1024308840b0bce073c30e84d908da1a542fc869302021a3a34ac409039e034430e4693858a18ba348c3e305311a3e1f183d10666095c14a468d81d6033222dc45b08fd1a2e049806c8d0b0dc41a84665817e11f232ac0990559175e04c8190896b0afc2fc41cf8812073c1618534839f10242f3861108da102c15e82bf0c5e073c2fc446f839203ec001826701c1073e25a810108dd034620485e70c2211b420583e307a20342097c12f039e06120aac3e307a2055222cc48f0922116422d84e5098a108c1e183488a8306c40af866a86e70cec1fd822306e60daa28ac13103091306098813e897304c40a04043808610ac12f846c824f0c5c0304125824a003409344b3837e05d2233c2130529119619d820f06e60d52230c097055511761d683f500c2077418b844088a30184218c1dd087510be1f7839d0851101e1d5839387320f021c6c09500c10df6187843885c70a0c14a42df872e0cf41a7427f80fe0a6a121c04b042208e211fc3e10875034626c8154811b102426040458a8a) (ReplayFast.packedGroup 6 0x31e14480c68e2f0dd438b471f873a1c7a31ec4110c7913362bc84cc82b317040ac406d80ee01b2254c417095108a601f8228844f00fc11347378c22003c39b473f821a04ea39ec2d306411cee107829a839f073c211473985ca0bbc00c47378c22006400b84de863f03c416d831e8357054c0d54735873610aa112c03f04491cce0e483010005087e19b821e840b080c10284528e5309243944731887610e4078831c8e5f0a6c14c825f04311cb601d803d03251cae395859f03621612395c1b5037215b2394c24f06051c9e139827108711c8e122826d04de05cc11a404387de0e74021842b07c20d5a37cc07d052d1bde1a083a906dd1a2e0b581370325172e02780ae8aaf02ac01380ae82e700ac0b9454582d607ea27cc07300e214a20c6c5450d15060e0c1818c89bb0a041f882f10de512a620784190da1112e0db81a08483094400b801903fa07ec39185008107005c0078082824f155c08e82410a3e0b1c2e381270b9a033c16482c3057616f42e185c507e20bc439482810e4e0a6414a83370422172c041806b091109062ab82410b7a0afc2e181270b9a0ae416285c50b8e040437c438d87fa0e32120c5c109f209042e384470892173c2e684310b960cdc26e844a889b0eac22b444b8812047415e82b70b8617141f8872905020fdc226843b07561bda218c40908620182104c44b09520822394c1bd0ae1090609385cd020209042e182f10d01090615a85c50202170427c827b04820cc2393c3f105e2113614c829500de0804226817c8e4b049c2e6464f87e2193a391c31307ee0a9a046c3f501191c860ba83cb06951c7e1b8871d86761c6e1f7834e8e3304741a6471787520d04227471587520d041b340f381e60182389c13906e51bee1f786fa8e23111c068469d86e21a72149c3f3052510c61d683f5086113762e084dc824f110c2e784490b8e170427c87110b96192c1d685c109f2049c1a9471189f2170422485c70886173c38885c306b61c4c2e28715057216f238ac4490b8e09ec27c85c10886173c333868f06611c4e1fb83130ce6089c13d866706611c4622485c70886173c2e084f900c203e418b864b06a60eec19780c90b151c3e100829481db196c264818906c2022410e82ac813b0c4c15382a907c60a2404e80ed08791c361ee829a8e1704c425c822d06c11ae635c81748dff0a04130423f87ea0eb411f836e8df30a041f885c105e20cb4199829505320c3412b80310dfe10a426986f904311c2615682a701de01ac04e469385520ab434983eb01e21aba383c281052902b603f829b005602b2382c21104fd0ec61d883c08e07047402b466382ba198a380c40d05d610b237fc40b02b11bf610a802f06091bde2e082eb0ded1bee1ce842b00860f841a746f98b820e6c1d181588def0bec0ac467f82d219fa37ac1310a2a0d8c25e849c8de70a54378c2990ddf00c410c46ed85de1bae13c8332821f0f7c1f4836f021e04e2374c2e50dcf0c3c19646e586da097c33a438d833205dc1c68190829f0ffc04c849e8227053c089416382c6059400446e387e6083c1e983548dc30c4c33943d387a60f9c14d46df871e1b1236ec3d5069d1b6e31786810bf11b662f882230c3d1b5e30f85f10c56088c34e412f82c204ba36ac3ab082210e2369c1610a291b2616485ec86730ce436446b58d6a0182368c60d0032003c00b85588ae717f42b946bb881a102c293800f0d751afe1ce86070742006400786be8d9f0e742cd46cd84f60cba365c40b081a140a364c11706911aee293840b081a1aea363c1fd03fe0fb226ac55f001e006400b84d48d4308343504573801e15ca345c00f0d1512d608c84b48137026c1564593897a1242281c5930a051b1608d83488d8716ac00c800f002e14fa04dc09b063e0a9a348c131066e0d820acc00f0d21011e023814080a301440ac46c18af20e84266c00f09991afe00b84fa8d7b164c001842d07320e8420685038032005c0078502899b005c00c84cc8d77006400b85208d23006400b84848d17006400b84ee8ae700642b94659828e196233ac3d10d2118f61d783410711179e2f582c50c05179629082bb0a01178600d82c70a41177e320861f057614b22eec649093117662ec86750a45176615c82c90a55174e2e8852d059217c22e8c2c7058a148a2d2c2a905560fec11344b182d2077c258426187e618f2063c0770d1502461328261053901b60b882850122031c036458d833a018406081a286db0f441f1829a86d30da41ed836c8ae7005c0a6401b8a12006a2acc5110ba5148627685208a7f13dc2d2450389ea16320a6c5030299140628285d089ff14342b944ef89de14fa27dc50b0ab1137e28984de89ab13c426a44cd89e61332253c4fd094d09462808250894b13fc25241fb807e07ea114c26f045108961378224844f09bc113408f84d207dc047425189f6094200cc01904a1003e0078250802f005c128401b8bba006a2e9c5e500351486290801a8b4b169400d458d8b1a006a2e8c5d9003515ce2f0801a8a7f14fc00d45598bbe006a26fc5e7003513562ac801a899b15cc00d44a78ba2006a252c5d3003507ee0fd801a83fb07f400d41f983f2006a0ffc1ff003511ae252846a8013137c0044481894e120225ec4d509990b4625e82d080a706dc029468f84e2049a021c1f90085))) (q (q (ReplayFast.packedGroup 6 0xcdc24c8649017e11b4148834a8043138c244802107d60c7a325c2eb0c951cee0398650878f103c21643c584ce01521e1c3c707860f1218fc31f034d1ce6107837704691cbe1bb87428e4f0fcc39d47238236015a37dc3eb0a8a1952377c4430c350c0618087368d9300e403046b58742140a1a8c39d06ee0d4210bc25f042d01d603e80748d170ff434542178e3e0e7410b80330d0901ee207842a80eb01d403d814c826f0d0c09b46a78132053c05681fa8d330bec337c00f003219ba13fc279065508561f9821504fd13ae20884ea8d2703d4030402b80561cba344c0990cfd19f62098319087119be00b852089f7003c00b801909f509060078240826f04dc1b546678d42003a29dc2c30d9104ce1728132805b00b429d46658c3606d42e1466187360d5a325c2fb0c190d561098354838f071c0d340f3850203ca323c2fb05d61cda2a2c16d0a8904ce1778133001e005c0fd86728107020c14d40db81c2036c0e180cc8c230c540304501801e005c00c850081770be405d460d802e003c00c801a8c13003c0914213842a084c303c2510c07005c00c81f88bfb0eb422b44ff802e006400784fe8bd70fcc17d83a309a1179e107871e8baf088c1d683750e9502f60b480bc8b830bc437f45ab8032129a2c6c1e10af310f418d80608abf00ec01e81828a7f034433e45278c2a0be42a34139820a04e21b3c3ad06cd1386044849e888b123c25a8550887f0bcc37f413382661ce2021c1330085020e0998082848304cc120443182661a4a1c6c13308610cfe09986fa85fb04cc1c6400f8266003a00bc133002d0066099801882ef04cc0bb41e18266078216cc1330c950abe099864681cf04cc07342738266199a0cec13303390186099806084e310540b7869884df161c0df863a81b3036407082d9019909b6015821882a7071c0a94031852a00c414c4263852a0a6426986ee849b083c14b424b838a10aa122c66502810436086813883d704640be41e587fe175a0dcc2f9038e000a099c13303ca180c0f5860d067e06e20f5c27104e6110c308835303d60aba0f8c11908fd0796224860d03ca111c30841e5826609cc1388353088a07941e7867a8187058406141b984da09c400181f1065d04ce1c58133048a0e741b885790c1a09b4138844308921634308860305fa098c2e08499080606e4270842305c20caa122c1330abe0e2c125824d0cde1b04122826e874b04a409f4245848a18441368271088e180c195833f8cc20bc419f426f8c0e046c2d583a50c2210fc13785eb06ea182409880570cbe12fc26384350cb61204330818b0282028c293426f857e09bc2fe443f888e180a137c2f104dd0e9622283f50c12098c3a38056813b0fdc04e426f84da09c419542638b560bf421f81610b81091613882730a7d04ce2af86890c0e0e2c12682450af20e9408d826f0c12015c26384810286098c02081330bcd09be13782730e961844223860304c709b4138826305e20caa344c39d0cdf18341388273088618441a981eb08920abc301466182020aba2c6c27104e6110c308853f83b60d4a228c067031111162048726878b001c1a4433f8bfa0b0c29342fd84e209cc344408b82ca022c0c442638bfa0afc39185ea83570474003870282af02fc3814153881e041e1f8867c81e7082c17e829481d310ac132842c818707440c2402d89ee16ac079856f08a213dc2d5875100de041c2d180c3039a192c2dc840501d216dc001839d074216cc2c483c502be04840bc848b0942068405980df005a0152074c5ab09ee030c32587568187114427b85ab00c203a400680c30b6e054c35a875682a703a422885ab09ee018400680c30eaa16da061c0030e9e0e8436180550186037a074c75101d2054c29f807b0335054e03a819a820f1d442b7845109ee16ac0ce81ab0b6e055c2d9819d00c203042c680df005a0154124826304ce054c0b7833f020e1a9c0d341ab88a213dc2d58003081e06ac030816f0cdd055e2d584f700de16241c781bf024205f424880d502ae05142c640e98b5613dc330875108a201840f980e901e2037c016805504ce0974399832f0b6e16e422285b08ea31d4422880e104ce1ccc2db845101c21d4412e80dd0eb203ac19787548eb313dc2d580608ea313dc2d5806108a2037407580c301d21b0c34187590e9f0e64001468387560d4a228c4510b111986079868288a319843a784508cc30bcc2d8844908a316dc17c85b10cc20bb418086c307a20f3c3a884f70b560eac22847598b6e1d5e22185b88cc30bb418086610856102c361410b8216048a3aac4490b611d4e1cb83508e9f03242d6466184ca1d3a0bdc40302f6198421140c5883203140d346b387061aca3a8c4470b7106ae20783a107321b0c17680c5085a0f5c0d5474f85da1d361cc86c28e970fd41b4836507c20d0c22b81388e930e7c1cb86d0832306640c8470b823a0cdc0ae81310312126424e80bf08b612f4385834a8e8f117c2634745866e04c4236859306c11b761f386dc87a70fcc1e9834e8e870a4c10783d28e8303441f8867985d610a202dc3ff00b50d16140867882270d140894205882a1044209815883eb07d4102420983ea082204dc3ff013516360e1858c81cf1cb407347238e4604ca33cc3f10cf119561ff86548d0b0cec342411382de044a350c39f0d41) (ReplayFast.packedGroup 6 0x17c00582f90a22004c00882f3029a032427a405f80ea03fc02f800b0022021406c80cd01b6037c124805481b3036428880130016004422184df01fe1b9a06dc0ff0dd6094206cc0750006021407f8013001600443a783a104a2015420680df059e0b740a686cd01b5021607f80d90026002c00881e70a22054c0a68085057e0b3427e41e789e602ec01f803d0026002c008844309be075c11f81a5038713c416a84f480eb02ec0bf803f0026002c00881c90a22110c26f8075013b02742f2407581fe036400980750d02036e15f84fc81b30364127824900be002c008805501b503660e1805f001600440f385110392000c1e280d883cf004c00580110886137c37586e704a1078e1fa83ad06f9070e00581c301c2015412e8332838f00fc01d81c6807300e401d8476838f0f3c1ea82ac8177071c0f184f701760ffc1c3850483c713dc05d83ff0026002c00885e4838f13dc05d83ff0026002c00881990bc9069e15a8504832f0bec12840bb8026002c00880bb003613dc0cb84df03b6157c0cc82c70dc5065e00980110016069c05dc1c709ee00f401d80bb07ca103420581970e5a09440f182f50eb102ee0f381c709ee00f401d830909da066408081930d560f5c05d430983ce004c008800b058605320f3c4f70026002c00881e70036111c26f81db0abe06642f041e7838e0bc41f884f7007a00ec184819303060f941f5842d03ce10bc34082628613071c17884f7007a004c01d81990dc60c241f2840d0816065c12881e30eb10c2617883f1085a07bc34082c909f9071e27b80130016004428881c70bca00f401d8308870f00e401d82b7015e040428441c7838e1442184c1990306076c35441c789ee004c005803b00221124221850909be076c18441a7888e006a0d2c583034e069431181c7056a18620e3c631070e071c31582f10a62040437682210d6e193c13183990cb10e1e29881c70c56167409081010c6e19741c784430c72180c37486ed09fe0eac22b85b508fe116415c82e1044217d20d2c1a7038e18ac2988101034a18642418531038e18ac08083f105e20ccc38382570d0213720d2c531038e18ac08081a5038e18ac2868610834f069c3118387038e18ac28686110c32071c315853102020696198827b03490e1e29881c70c5604041c384838c6e110c31c83f70b9613a20d3c2b50c320e1c0d38636870f0fcc0e3878f0c55069e29881c70c56040428684430c721ba437684ff05b218fa0d2c2bf0be9068e1c78459090619aa0b3c415087610f40d38387034a068c0b88166834f00540b78167034d196614184fe8c7f1a3c34145318a6218fc16186188c7f18fc31b8531038e18ac28682c90bea110c15d863904e6188a31fc531038e18ac28683f105e20b242fa82bb0c4619643834603838e18ac31f860280c70fe4031469b83ae1a6a0e3c50d089218dc15b84470c4618e406885788183067403080c1038d1e5617586c08af30fdc16c85788ea3083c3a8477b86ee0a4a36fc27b0e710c1e169830684e709cc3bd46b7881a102c27f468d87ee10ea32ec637037e160a32cc6b7061a082c20583990c9d180e209841109fd172e18984b30265020e17782e501050b7616e868c8513057c20283cc8087072402140938512024c15644b9880a068400f80b5016e196210fc5570b95073e36f838f039d06162ee865081cb087c32e8056806b06240c280e50069082e108820b0c050a761288019001e005c0fc81fd052908661f1840d08160a74048800f043112ce18986d486970ddc19f422d88da1244329845b023a0cdc3a284b9045a0d2a0efc3f903bd0b5608c815d02620b54259479387de0afc3b5852880f7071403d469985d61a621bec41306f91e460af8121036205d23c7c2f10f1b1dac217436787ea0d9a3c5c48109811c861788294852312fc245817d05221c820c7c3f5075a0dba084c1050212063a3c4c3ab0a051e1e32480710ca11db6109876c8f0b0fa419e87768eb7048402b46c187321b02143c28706320aaa231c75b0b3d07861fc81e108c5168e0ae815f0b451e0e1cc860c8f030e6435f477f86ee101a3bec4110a051dee13d83130661077e0ef818e8e3b0e7c1bb83c089a7134c1d1871c8ef310ec21682d701d210ac1bf877784a2005c36342f78a9a0bdc31644b1881210542e6431d896203ac16e831c88c71a3c21e416785ba118a0a4c1670292007a3bac39d08551dce15a85968ee31034173842e8dc7004400585208c0f00c414a820b0c0d00a61078239009a00a401386e28ed70f8c205840d0ed51dbe109860d0edb0e7c1a74753867a1d4a3a8c4790ea21b8a3b5c21305291d361d0874c8ed3198c2ee84968ecf10b41d086ba8d8f003c00c86c68d130ffc344476584b2096c001426387e2098a353c2810d4d16361fc858c88630ffc2184763823a13120bdc1b502f50d461f783508ec3102421641c7881e071a344c1990d1114fe1f8853e8eaf0c8c3ab464b85e2192a330c3ef0cc119f61fb867c817b0fe405e44eb87ea13aa09bc3fd026d1d261ce87488ebf0e8c266475d802e003c2d5475b87de166a024c04902851d661d08002842f10bc10b871e8eaf0b1c26d85288eab0e6439b475180fe11a2330c33d0cc11bc637887068e970bac1094747812e0aa23a1c3990ae50d7e098835e89c704c4061431f892e)) (q (ReplayFast.packedGroup 6 0xfdc00fc4430c5d007600f81d502520574000857f037e159408c82e90a2a124432984430c5e063c02f809b0c520e3c1a68459003a0a3c170843b0c2a0f441f1801a8137004401e83668043063c02f843a803f00042bf81bf02ba1264324866b0ac90076000844305b218ba005c095043d00060008598800b070c04940018c5a002c00080050ac9006e387834c800b0a0c175840d0afe0fc42168429085e07141c586290b8e150414a84910402194c38c40018c5a002c2bf8005003616c42b2801d049205743c18001004100761f8864b0c1a1a54205864b0c1a05542e9401b8afe1594296801f02b60f941f5816902d605b42e3801b0592177c167854b0be208442a084910ca6122c26484a1003a04641f8828b01c60a6c01786610c52113415085070c5e026c202821d044e0cdc20f805706c20d741c8812d086a082405b844a803f05dc1f8801f0ba6177c14080e308160e640f6842a81c70fc43258606803f177c3578060800b15fc316800b0aca0464002801f0922116c0bb8565074a06640c180c1812a018200fc3f10a8200842e3815b038a074c03d83c70d66192a002c57f0c5a002c2b285b102ba0084316856500020e843c140018916196c316800b05120a342e3812f0afe06c4248845b0942057408c85070bb6180406080c3000a0744202812b003e06840a2814b00d2038c01f860d04a61ccc2a580b908a601740008142807f102c01f81a7071103061f8862f01a213440c7805f0c961cc401f8223018204440a8428d87e2103c0e2807b01d21e0a144c15d0afe0464316800b026204fc23e86490043150433585c7037a0082042c3f1085900ce0af81b302e9008e1f8840d0cf100860a9854a8017185416185650c5a002c2468409075d002e2968615006618a424680850a5a072407d81cf0b620ff428e862f00c215fc04b80230b8e103c005802107ae13141c5807a8047008c2a041cf833205e60bb81f2810b14b4019848d0c2a0ad41fe86290a3a08ac317854b00e605e424584910ca602142e380230b62066404c8431044e107c19b828d0511008e245865b0186001411881290112033401140858a5a0ff4019848d0c2a152c03981790922194c245865b056a18a428e822b081e071434485b102ba08c406682270042073c09d8089071606241a48129066a02120e7c1c504561854001807b07ae0f3c1ea81cf032a0c0a118c49108b613020e7c2d304360a9c0e6831f044d05e623881790b62057c34485c6806718541f7839d046209741288033056a048c30f8105039e1472118c61507fa0fbc1ce807b0b8e0ec40af817508060cfc0e4848b0cb618bc15f85f1091a113c2148729068209dc18182d30462138c2d84231833202641ff843104621b74155444f87de0f84206840b0d421832201c3770d3d0ff608c857e87f70fbc1cd84d087eb0fbc39a43ed85b210f21e2c09503050ec60d8857e81830a0409d83ec8017002c06043af801615e21d6c00b0ea109ce00582728417002c10541e1801607821d4c00b0d8d0e360058692870f002c2c6423f801608fa114c00b045107e600581f883ff002c0ff41fd801607f21bec00b0b4905de005817685b3002c16c42af80160aba0cec00b03390de6005846880c3002c0304375836e12e20f5c6fb013206642ab41e3837a07aa0a6c00b0a4207e40fe82c30bc205341f88720834b078c0d2436786ce06921b9c4d30349085e10b81a4804300840d243718d1606921b7c5e703490dae27581a486d3175c0d243658bfa069209bc13703490d6e1ad873e84e309c40d2405b80b606921a1c6f703490d061ad83b08677113c0d243098e26069217ec71703490b3638a81a484bb1a140d2408d811a0692128c71f034908fe1c681a4821f043c0d2422985fa0692113c6d90349088e31e81a483cf11940d24023804606920e7c3730349071e24481a48387088c0d241bb875e06920d3c3a90349065e1a181a4831f0fd40d2413b87f6069206dc35b06f103661fe81a4819b0dd40d240bb86b604ea04ec369034902161b581a480eb0d940d2405f875a069201fc341034900f619d81a480730d6c114401386b6089a008c3710349002e00581a50072144405d81c309e5002e03a82e100721444009800b0022110c26f805f09de00fc01e869d07ea0eb411f850b06de075c19a848509e2100c0dd81cf09e501d601c851108921424009800b0022110c26f80750442040427e84e90572141203ac0390a22112428480130016004422184df017605fc01f809c8077057433481210cad00e601c807508160e6404284288073004c008800b007614241788038807701d4205824f00be00fc009800b0076004419184470e52137c1f88399075601ec0a8838907b6127c398407581b609440098011001601d4066814d05ce036206dc0130022002c03a80cd029a0bd406cc2bd00350336175819680eb01d428984470a120334009800b0022036428285e50572088427e40d9807e00ec24f82a90d2e0c3412840cd80160044009803980be053404382c3007213b2042c00b0022004c042407589e202ec27a815d096e142c279800b0022004c02f84ef037a19a42488653024201d41c584d1010b0fc40e381a7029901d605d815d007e00f40d583490a1a0cd40c7405f8026002c008805f00361124223851109be115415e814c80bf) (ReplayFast.packedGroup 6 0x9f40c1829382560002105c2810276070c15380cd0415038e161861d01a20fc404f82c709b20aec0c180af0c4e10a40ef8281073206e4071426b82860a4c0d083970e6d00c6018837483eb00c40fa405d80620172029c03100a5097e12f840d08160a54177826b0816103412f829505b6109c17982f90a760afc15e82e70a450be62f682c90a520b1417342f5828a074a179c3e107de1a82135c71104d50bc60bb819085df103420583470d7d0a8615f858e84bf103420583e107de0d1c12f80170032003c0fc86bf06ad097e1f083ef07460d5c12f8257041a0b6c06884470a76074c08082a085cf051411c42db81a20b6c14882e5888e02ba16dc3ef084e1daa150c7930a450a5600c860885230e7400141cf871a073a147c16703cd020e1fb814b054d00c60418030825703e403041118296077a018c111006204ac307805f051b01840ee816906a508d60e182348513000413fc16900c109f60bd8060822300c4088420b830606e40e182fd041608d213dc101015509e616982db052909de14086f084eb05140a181de8107020c2c8427387ee052c36a427181c604cc1cc842884d704f40014269815e077c0c1839d076a098c1ee8438806300c42c84253829610e2123c133048302bc21642398202074a0d1c1190345089e123876c8447047418f401f83ae007a110c2770e390846057852684130c8c1814205864609f2000c3310001079e197800083c30cb400041df865600020e9c333000103de07b800081f303e400041b9861a00020d2c2e700010686172800082030404000418384f600020bec329000105ee18a800082d30c5c0004167862200020a8c30f0001052e1898000828b09e4000414385de000209ec2f5000104de13a8000825b0bcc00040fd81fa000207fc2f9000102be178800080d703fc0004031825a17a404180cd010604b42f4806b000209ec09a8137015e0bd4018413785ce00c61108030826b069c1c940af8032005c00784a480d708fc223860e8063149416182bb0bf617fc1f882f10276070c1408345093e00c4057806b026e1292099c3e308161034071412d859214941158083058a0ae415f80010bf617fc099812d0c1d04ce221860b02020fc417886ed0f1a1372096c5ff02760c4c0d284b3048204cc13f410b8cc6164c1af40838216000404182c50bd1020e041812d0bf5020e085800101060cdc30283350ef60e74088c4490c15042e085860f01060cdc3028111025a17ec36f8273007104b6085812d0c1d0446085860f002617a415c85ff07ee1b8415f85fa8217020c19b860502560f2c1ce855d088e000408581af0aee19ac245865b0222149416482c3057617a42fd85c10bfd042e3b8839d07de0cfc215800306ee102c17882f50bd20afc2b94083826a04ac22380010aee020c302810b0992132c05f84cf092a04843c880570b7e0e2c0dc807b0a860fc40de82910bf504d604186050216132c05f81350c1615dc1c78121069104d604186050216183c09685fb099602fc068813500020adc1d785fe826b0344327838b0eb615da096c2bd057e0ad400085e904e617fa041c0830ab904ae221860a8107042c267849508be04ac29282c705860b2415d80010bf617a42ff83f306ee083c37f843f05020b7c041412b82220e741cf860b0aee11242218541023211fc000860f0b5208140f04111822217ec09585ff00720ae401385e882570fcc1358269050208540918013029e16a40ae86f502620624044812b093e0fdc307412b88860744305807b0b7d048e1bb81090525044615e82bf056a00042f485ff020209ec198831500c1042e134826b06b9009e1bb820f0ef608e401483d3004e04261078378817b0f3c38640af8276070c38440018002166204dc03d0ef5007e1578166803b0ddc23c40018002007400f402f815e02ac020806f027a04d40be401d813600742d880c1005e026c00e85b107f206640ed86ad06c900be04d801d0b6200042bf810b021202640178629071e048419b83490332131c05e84950f22171a017c3f901320a1c0ed8191005e0fa41eb86670df5042601c810b003a16c41fc809b000215fc0df819903b6159408885c702be123409581ab0c520ddc1d681090486048a095c00107160e3c3148377041e0a4c121837882230fe40b4841503be10f41ad831c821700742d8809b0be2004c321814f057e185204dc52d003a16c4000857f037e136c2ef85d30c2a0a042b2811901360ddc10786ff07e60a6c037817d0c9a1394088838b0ef60c1437e810a813700042b281190c520e3c221862f0136195c1b4411180020b84221862f084610041c3409b823200040df854102fa171c03882af0a95007600e8564805f0004221862f07561044346401d8afe00740e6802f022218a2017c57f003a073404d812b007a0004096861507e600bc32184430c5e017c1b5867d0edd00be2bf801d025a18541f9812b007a000408c820f03ce1dec350838b072e1834141826105360b84037802f02f6048c22185c704e218ba096c1cd013604ac00082b5057e1b5c00f412b85aa000204dc001037e0ba4245865b02ba0444314801106ee100c09880130c86026c30a84e10311044600081bf05d2110c31784910ca604641c780b7069a068c0108201051e0b841e883e3052a185205bc1bf071e00ea04dc0010c86)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac2b881a907a2106420b80f381e613320d4c1a9066314e401083310ae206cc2b643318a720cc41a2833e866300841f88330868b008420783318662161219fc5390ada00840d781c10b0a0cfc1e342e5866214e2010c021055715ec15e82bf0aea0ad416d857c85470c440304021804215b2052c12b04fe0782010c2e50b0e008420480a506d21604046856f047e0a8c155874106aa0eac2a88769056e0734346857c85570b942c380a506d21604010823f011a15bc0ae8356854710241a281b080430b942c38585004202942c2844906ca14e41728587055615f41b48581011a15bc151855086d30fcc10783790b0a1124130837705be0aac0c184cd0e720e7c01c809a80430b64010436182560ca2172c4430b0a0b9405284430b0a111c0998329030606c408081df0d820dc428c40a5814a15d2155c183029609cc13a82ab03bd0d161a2826883ab060c00040fd80fa03f405286750aea06a6167858508920d9207ec2ff025a11242c240438aa201bc03e856d06ce1604046856f0af60af415a82bf0afa15d40d481d5093219241b0856d00fa15ec02180fd019216121b3c08d0ade15ec1a382bd056a0afc111857d02e615d2131c3ef04c50d86046856f022a11c42b6423985b208b2052c22b05720b24162857d0a320d84052858507e21c1c183827704ae08e21b0c2c5015e1614052c0a50d450cc60e0856c814b0afc2bd82b90afa0b2428c82c50456052c1fb86730026052c05281bb020207840a182ab83421332052c28107ee052c155867d0872104426681430dca02940f04021889200841b5841306c213320b2c16508a1018e13f806283e704ac0f94179820205e2046c08d05860af4198408d8ada15ec1b38585011a161c1b483750a32111c057837d82020ca21bcc3f1060e0ddc10782fb05d60b7c26643758af602342c383670b0a0da422383f1015e060c099842903be1b041b8c1b9057615f21b4c57506d206641b843698aea01841b48371859214621b4c0f500150d9e04686a286cb01ac096832886930fc40e28778811b15ec046858506920d6c266844906c3050c0a2835d84fe077a1adc41108990d262bd808d0b0a0fe40ed8413087a11240a8408d83b610cc20483f1011a0d0422b81af038a0eac2b8834902be16041aa874106af0e2c0d5855086ab0fc436084cd05f610a21a2c409068a06c21a7c3ef01fe13421a4c587073a17ac3a084cc868b054436043418ec20cfe3ca842a8667060c0ef4331856a1464135857c85c704c414f426384be0724215842d05da0e6c3af41e5868e1114260414f85d61034141826281cf0bac17140ad8132053c1ff8281015a0aac2a281e501ce03c4364403182c200c205cc151034a079a05ac4430b3d017605c80b500b9076619885c8829307641e240b1820202c2018c149006101fe30d807f0ab10cc6093853c865f0a04041424187e20902196c65b092d0cae03f804b01510ca60c181d281bb04b403e84d703c20b7406e4085881e0844042432383060f0210dc1c5078e01ec10d8780808f047c02342cb8596072429f82bf0c390b2e2fc82cb01a20724167861d0e9e0c7e15e80fe860307243a740fd830603f2165c2cb0602060c07e80e30a6903f607e81d28603034415e82cf0c390b2e176830081cf0f6404c80e683630fc40578428803f0e2c30e82cb0c36034418f8595003e170c0d8857a803f06bc21583cf003d0b2e2ca861d08360b2c18fc595023a16b418ec2310cc508361068528862f0d3c12b83c0862b060c18886128627069409e8572862303e40bd80008527060c0a5829282231d5c088430f856e184a186c1b903bd0c1e12f842e860b0e843a141a3885610b4074839903450c0e00985ed058a14ec294827d05e70a3c15442cb8c3619940e082af0a8d08b61fb814b0879083615d8612834706942b940f781ee02640e1827d055100ae1738535089200ac0d1822d04d6083431382b50c3a083c09686f8841b08b40d1802b08920b9c29a8101083608341bb826b030600e40e980010e720654183426f856a189c135c19902ef04040f5817703c9068e31a822d0056112417385350202073c0c181af03a60b842d081a30b0d08b6015844905ce14d42fc82b9057e189c30e8099029e004c0cc810106e202ac2ab807709bd00ae22482e70a6a16e4135810104de18d416585f900260afc15c861d0c4e0a042d0870b045a0224037849f01520f3c01580bc859714d4080818303a60bcc30e812d0a9e0b2c2d082a3866e04c40ae811d038206ac0ba841d0916196c1e682a303110b2e29a81010306074c30e812d0a9e08ac16584bb0b4212b40ae811d0382023c0ba85930d210bce08082f284df1124173853504d604041378183000201840bd862700720ad439c861c84df1124173826f0a690be614082f884d71124173853504d609be2fc82b90c4e040415f861d04de09f40f0426f8502040413782f982fa0df4147c09700c109be13e800084d7112417385350836060c08081d305c2161c10686350b4209bc0d1420d8306074c066803d04d60be430e40f7819a060c17e813b038608d4184823b041a0064364823d01ee0a3a0b9c183019a070c095823503a608ec0ca817282cf059c03042f983060bce0e980c90b410bbe1f9875306a9098614181a104c10b9e15d82c7013e110c26c862705b7) (ReplayFast.packedGroup 6 0x5940cdc633030303441d7416583ca167c16c80d1018a10ec10b878882ab18d40f285a082670a0404f8131043a023c15684af07ee11ac31a835f099e168424a845f02ba11b40b28034822f18942fb86ff0c3502862248632808f06bc11f402984f21d22004c15505760b1c0048155008e0b9c16180290a760a4c30940298052004c149803880530cbc01485d8808f04c40aa80470011022e12f83ef073a0c1c1bb8183078204f40d2867107b61e12023c2c90586022c29d861b008e0c1c1a5847d042206bc3c385948117022c1f985f70c4a0ddc10782610dfe0b7c0a186d0811702bc1834047858614ec30d839d06ee060c1f7830707820c4c1c28670801305540988047058e022c23d82c305920aec08b835f099e117c09985d50b2a002414f80a10e8904ce045804702aa0b1c16182c90576045c245847b03021764312813303620e2c040418186be133c22f813105760b240c085e30012066c096854d016a01c43a2419b85920d842fb4181815e0fc4239806f08da02d208bc6330c2e17cc07a86208117055402382c709920d7c31981310cb619b432281810cee05fc0e080c30b9207140cd8246808f05540da80b48013011c0458037011e12ac0b180090312045c051c0a30281070619b81c0836b05540bf819b036a042c2218449038318d416482bb0be60a4c31041b582ba06bc0da81c10892108412384bf0e060b9c02282af0b91091e32d8515039a07ca11fc66b004105560aa85330a3608d616a802082ab04c40c38155093a12f41af8363058a14bc10e87570a4600a61bb802882ab146c098815d0312022428a81cd030e0b1422386410eae148c068853507ee0a0414383f108760eac34c860680c7061c3ab806302aa14bc1078377046905560318247047e0fc40aa8428847f145c0c3838b04a206bc0e2851b0a3e057c0d58447047e14d2128c24707e21d9a123c699030e111c1ad853481bb0fc421540638a46061c03180dc846b0fc418382df0d3106e60dc81e0830f061c1b0823481cf0fc40734235830e0c1c29182bf0a520fc40958234830f02bc29482b50a560a8c0c18523015e061a118c523030f0afc2944111830e044405782470a5209cc203852b03060acc291411182220e841cc866f02a2077c1d083990cde05441da82d906a5044620481b10a5204440c182bf0a45044620481b10221061e2048187073209cc0d886b10a51061e1288187079e1a5c268866f077a05440ef4187881209440c38439076608c42684187881209440a8866f0742000c1dc818684a302bc294824704e60ad429541118a521ac40888273048f0694123406384a214cc162806284a30fe422481db06b609fc21e84130cde05140ef81430a52032428d424f802209361cf8316848f04f4337415588161aec34c8154846b074c194814504ee1762118c3d1079e0fb210cc18301f9085e1f882fb09a1082e221863281e70fbc18382510e9603ca104c20b02e5071e095816703cd06a616681a70276089404e41978e4e09341f58285050609941d4418d8032003c00b81fa82a7065c0ff4137826e04f417b41378da203fc0c6410f83060a22083c169000103f60808000816b0b1c15d859705861654164858f016a03d605783f10502060c1868270816b0b242c782c30b2a0aec2cb82c7016a168411c84110826140c0a181548097071402540f384be085a074c49b086d0386124824f014a0fec0e4820881bf1b4c2c540c587321ad2054c2fb0d29024607a80ef043d020632f802080f3060c03c405783060d3402b820100f3033411a40558ad2158c28b85370d0e1582021c1c90152015406284550bf2111c035824102a602441f1840b081a020403c80430b5503762238534818b02a402584470a7d02a602a85ed0042031405481c90bda0d2c30b859501be03742b040df8242015c2638447092a18743c882af0b8503760e485ed0696185c2238757039e007a062c5ed047e187422380a981fe01ac194405580aa072416282b901fe01ac309800303c206e418240a588160fd202ac1c900a902461f882ff0522000c10c82ce80ab0b1402a408d82420d32042c38b003501561f880cf00d6090404280dd07c6102c2068043059219ba021c2ff00060fc43b2809104ce079c03c82dd01bd00860218021059215d2021c5190042010c07e86a50af5010e19882aa804301542c2844900aa161401080a50d45008602a8585008615ec010812d05c9015602a857b0087010c22e40558ada00840d783f10096111c2c384090cf6115421680e90a720bac0d984cd0d3615c2025c3f1048d010e02185850d4603cc2bd82bd05861464080814b047210442098001026e1332021c0430a7203cc2bd8021035e02342b7834b0b0215b40398551088a11b415e823102e5010e01081af011a15bc083804305da10b400183d700960734062857103a2161c1db868c809703cc2b681a90aa1010e021851901e60b0c2bd404381e615ec147810f01f600840d7804308de02a40258055063e0382087c28f011a15bc079856d020e098c2c0857b004206bc2a8833f0716043c3b184cd038e0f54074433f863e000a087c1cd004206bc046856f07160dfc3b1868d0386161c0e88571021e1aca0d4c26306ce1602083c40b081a1334360873281e700840d783310352041c1f8840b081a03ca0d4c0210662)) (q (ReplayFast.packedGroup 6 0x5c048814d011e0df42b982bf0eb902460488101015e03fc0078017010e030c14780aa8123005c0078019029901e626a813d028a020c17a81df020203e4190818705920b0c2ad80f50ac101061d08019001e005c0a683a10032003c00b81f903f607f435f80210716023c18282b5057e14043ae865500f2060c11b874d066e135402086c5023604c4122408f815e0fc414e408384fe020c0ef82d90159020e048808f074206940078019002e07ec0fe80af0106030a047c091081206c406980bf020210240d8809101720d7409e83130032003c00b81fd03f6020c04740bf881206c404880bf01a70b6411680c304fe02b2061c08f062502fe05a8111081206c4048812b0172074c09e831305821d7205ac18300c204ac08340ad881210f41a983cf076a1342047c2b5011d02461d5828c803f007c2b0408f834a04f428040858886006a040c2810e4d01f615f855b057a0ad40c182a30ac501a60e9873d000100ae03e80448037020401085a100d218ec00d81bd0596011200dc01b0c3a16842b58119005605740ba82bf057a0ad431381010db6006c30e85a10ad60afc2fc849108b60464034863b0056069409e873709820bf200dc0690c7615ac01585a10516023c31a811d0042022c331849101a2116c329801b058a0adc2fc86270502021432381e505f902161f880850851006e2d0802b0ad6023c31a80690c760a2c010808b0cc6124432980d1023a0fc405781b102020e2c0e9801b04b60a0c3aa408f80d218ec12f83f1011e17e416282b9015e189c0d88707073604040dc8212811f01a431d820f0052039c3bd839b07461cda045c1bd00860112044c12d008900ae2b5802b0b71020604085348057020429a8089005609bc30e402b811600ac31d408b833202bc1be80368113020429a8199089218ec15e82b70c3a189c1f880ac80d701ac0224033824e0474019408181c618ec034c02b0ad5019e0de8020805b05742d183590059011e0808061077e024400040378202002e0058060803f16542d6815d003e06aa01ac3f704a5009e15b85af0892111c2db81810b71009605a851a801300d40128027008e0d7c267845f0012168422184e30b3e162c20781c50482165415f82db0b1d0026023835f099e117c01a8009004a009c0808036808f00d401280270262166c023849d08b612f41b1821d00ce16841fb814b054e0f8c11c40678886167c18380af01160a842ca4047806a166c00480250202009c01b85a10886138c2cf84630b161b3c12f824a806f052c0f0800104b200dc0e681d701bd00de1fb822d05ae1df201ac131006e127425e8363043a0024013803505e500de004802502ba009c0988189011201840bd821900260aa201ac027004a09f2013c009004a040401a8027006e110c08785a0806b08d4013402987e60f9c3828108804f00e401280270c4a167c15c85f7030600a43198739056a186a014c35f023a1e2c2674027804a04c4013803500ce011c0618069005217bc2e2807b07e20afc3094069857216f420781c504820ad42f6404782ba009424c849d0c9212f41af804705720ad42f9811f0bd9011e2f78621008e0afc1f7825f023e068a033c025030600242198067005204041be8001015e04f407f81a50642184c2a4850101e203ac039840b0096171427181b30309019e0128183001210cc080837d000202bc0d2830b064203c407582b506260c14205804b0b86138c0e8840501d1012e0e284e6806b009c0128131006a0d7c267845f018600dc2cb858b056a012c2ca4035806a166a01bc5970572163a01ac02504be0e740d887730b29009e0138627004a034401a81b1056a187201ac38b073a020431a4027804e00d4010839d0716009415c865f0be61e040d28151066500d601280d1036200d401b8307056a0c4c15c85ed03061dfa01bc02503620ad430b403582fe0d7c26582b5017e165400f8702804f009406880270c2600a401a842b00060fbc2cb80ff0c4215241af8073099e12542364035804a03440138613005204c40d780350c420d3c2a485970e76124422d82bf011617ba01ac1af0216165a014c38b073a02043104027836209a41cc83a102a21402012c2bd058a0adc2248447004a00e430985ef0c4a189c0688597005206bc0858621073a009a014c3f108560d2c1a0838b0cbe1882012c449058a0af40048025068e00a42ca8281042a167c2c786cf024500a60128447064a0c9c22482b7058a0af400481310052133c33b8363066a087404784af08d600d42f6861d0c360d441fb84b707de0384350823d052900d601a85f7022e18ec1fb877b047a1d2201ac28107e605741a3809f02621a1c08f80450916124c32d84750312125c01a8089039a019c03482ad01a60f7c1fb81b30436173a014c15d092a117c0c48089006e047c140821507e617dc31d820f02120e54014877a823f0fcc12f80470ee900de30d804707de097c3ba4025888e0af40bf80250c2e16541af801f02ae132a012c44708920adc16281330112055401b81f7011e12ac012849d097a0d7c0cd8634804b04c40c4866d053e058c26784cb0b36120405f811f0282009420f415582620d8c267845f090206240c5829f02aa056c0b081cd09620fdc2c583490b3d04ce140844708920adc1628009026204cc1b184cf090205541fb83950632) (ReplayFast.packedGroup 6 0xc15a82a30c4900ce00183470066186c15f85f7041204d2019c0030ad2000c003814303421b440d380e90bee022408d805700ba14cc15c86250b3e00cc248845b074a0a8c1df81a880bb000c0a181a10da2001c0d380e9059217da02bc1bd0b3d01260388060800f0194001813d028a1d2431981330ad2001c044861b009214cc2cf82b50c4a09ac10485b7021e10d41114049828a000c003808900630b0c30d4007827a051401080030e9218cc032856902360e2c2cf80070a660aec02486250922194c02b4007828a000c132813d0da215a41c580210b3e06f43a486330236051c24380510266143c25183c306f6178c0368725019e057c0e780070b6e0744018820700b901b60328003027a09942208183020200040a286d107060e040ce806100da03bc075832b035a05bc2ac406580060b8409e8145024e022413286d10266008400187490c6615a408d85f70716049c1c1838106f6178c28782c9057214cc31281010b3e04940de83c3028e128c24380510066124424a845b0ca61c8c04683390d8a04ec117820307960f240a0812906860b341de800106220c2c15281490b6e019439281d100b90196100828106f6143c08980cb00ca05c406381f501660b42065c28b019601fc14d83d7033a06b20a4c19903d6064a019c66300661a242db41478c9a130c35c4145888604ca09ec133088604f40d082d30006186c10c81330886000c09fc2bf0bed04f60d0813300061bbc2218137858614ca09ac2b50c4904ce1db8061017202fc060401f803e185a096c0b90181049e2fb82bf0c35048e025811f8122006a08ec0030ad1046602580910ce5045e0608111817e0182087c443021b15a400485b68217000c2cf4109813a024c27d4107811e02a406940ff814a0f8404e8093031a01d207dc0f500be029406880f9818602e605c806081ef0af418740f387e21c02062c3f10d7a0bec17586cb018a10aa03cc00304be03cc1ce801100f2069c02140f5888e000a074c0cd0645039e0158472800f0474003871881af00ac0448296819f033c0e540cb819e032a022c0d70089038e07d804481c3072402240df88660c8200dc4390035034e21e801a818710ec00d40c186a6006a05fc169003502e60ee801a816b0c6400d40af8636006a056c1d7003502a60ed801a814f0eac00d405f80be006a052c18f00350276209801a8127104400d409187ee006a047c3f90035021e20a801a80bb06dc02e4031836e00c2042c3f3032d020e01e824e80fb06640bc407987de0dca039c3f1015101c60cc8148800b04ec002400f8592003a034c3dd079e05f4379404f82a2006a026c3f30492089a00cc3f304c2083c0c183770e720b7c0c6822707ce0062025c14b0035012603881e2808f112406482bf0be60df4161852e806b111c01a4043840a0f02020c28303420a6201fc183038603dc026823a806b000c1054017800617da007c00f0bee005c042400f858e003a00cc3f30286119a00bc2c9058e00640a580170a760cbc0098035007e06840a1875c807f04ac0f04035882206ec01a4019813e176400bc2c70169000e0018017030e003e007853a8007060c00181a5038d005e00181a5020200560b381e0801f000c0d2830706c2053a001c003001e061c1cc840b036214ec0c1818705860aec1518612801f000c1cc8101002a00fc00b800f0276006408683bf059900de02485ac803307ac114400f801e00640cc80368033005c0078225073200fc0d3810d077e027200bc017001e04d40f68046802b04040018019002e07140d78399081606c4041801b002a0b6c022801300820c0c0218049857e169a021c2bf0b1e16f403981d10ca2122c32d84970ab501061ff81990132024c0558557010d005600180410182000c1cc840b036200640208043020201840cc814901760054006804f014d010e0cc810100320e6420581b10106060c0348095029202ac2ab825501750106041801b0732102c0d88019008a005c0d781c50042010402182b50ac5010e1cc840b03621582020c041008616542e182e90bba138a021c0090ee601cc0f1848b086a0cb2020c5ad056a16ba00bc0410732102c21580a5003201140d880610042010c0c381cf0092005c0258772802f061c03982b503c6124422d82bf009617bc2d780170c41012e1ea83cf02f61182024c399081606c400c8045014a01040218187039e0084030842b079e165430b808b0b5a12d4331849108b604fc260812906860b3406683bf06220892021c0610042027c161859509f212d40f1849108b601242f682bb062901061cc840b036201f42b0401981fe0c0200bc11d0982003e0c180cd0269000e0208091001e005c0f68002802f04f4281400f8042010420d800f035e06f409b8002801f0244020800f00320b0c0c381e9002d006602180b9060e000c0e281d8802f0a2c08080410836023c15f80ff027a030c3ae801702b2060c254804b0622032a007c0bf030e040403c808f027a02e400c800f002e0a5427d82bf094e07fc1a84079868e024403c8083003604040cc808f027a02bc06180b90032003c00b86c3057e129c0e8876902e5023e05682f5057e023c2b940bf8122010416182c90172000c0f780ac817302bc18940ad85ea074c0c1875c8123024409e812b05e901760cf844b028e0172048c019001e))) (q (q (ReplayFast.packedGroup 6 0xdf40c1808d01fa001c1e083a700c20434077819900fa0114055402f802a000429980190061000600a806b0886060c0888000802b009c15e8014805701c4002401b87fe02640f582f0802b112430d808d006a011c015809d01620db405e808480230f841e8808e801b0f6c1f083e901161dda002c0fb000a003400880a901b201540174011801a00cc002400d801a001401f80110152036400a80b30035003601f84490021001602080030082004400280410886186c09f8443000a186c09a80cd001900460088015007900fe02080050886012430d400d815a003401f403d80860f4401e805f017e03fa021c0a5007a017c02d404181f600142248025857a186a00ac0cd00be027c0364005800a009402080150067110c0194041804a03ec02084430a6501062238443059201042fb400581860012020c09b0176025200dc0a5007a017c008808301fe010c00d8075012a02d41124015807a0a2c03c8443088e040400a804100ee01fc0828011009a00640d485f7052a068415c81b90c49010600a8011006a010401e804d00321b4409c81a8802b040401e80350022028c05b8007002901e622184470a660064007400580f20012026c04d0009006600c8004807f00fc00240c386de0012040c081000900a601480048107020c0024085810a001204dc09b0009030612f8004817f093400240bb84c2001205bc2ef000902c616f8004815f1dec002401d803a001201ec03d000902b618480048023004400240a78e360012051c25d0009027e1108004813b1cbc00240978dfe001204ac7490009023e3508004811b0ddc002408b867a0012043c39d0009018e1f78004808f083c002403587e60012012c005007a0044026806c800b0014010400b88860472002c0050886018c0128047006a0b2400185f700160d82031c0050886009401a800b0202000c1be85f703c20ae413e862480930b0c0234025888e001200fc091013a02d406940058042007c0248025057a112430d805f058a17dc16382b7019a14cc002862480b3021c056405587ca08a2012c0fb003f007c0248025004f11241638532804b007c02c8025003e01241638063004e007c031805480b3012400f82c70a2d00ee22482c50bed00b6162858e803f00b400f80710092009c2c48059018e034405c80c301220adc2cb4027809206f4013808b0069007e01680710aa606f401a80490aaa02dc01d8569057a0adc1c580d1003e158c01180730122135405380f88117048418e402d813e00b4038c08f015201c2016c049006a022c02c8337024200b415e82b7004e02dc2b4861b0c4a04c4048828101da11ec260408b8092038402a80c5057a165202ac0e101a2106c0248035005a0af415b808b00aa06ac00f838b01b901c6038806080d302bc069400583860cec002824302a50126001804880bb024402e40498092044409581d5001d012601a80b10042012402385b7020202a400580688093008401a80490a36145c08d838f037e16ec170812b03a607840c1804b0bb10126058810100921554054808d0aa6028c2b080c900d3018408b80bf0776079a024c0b9006a008408d8101071e02c404a8589033201240308117025201a404b805f0b1e03942cb4095806a046c080838f037e16ec17080ca80e3025403880bb02d60642058c0c1016215a2060c021006a02c42a980b700be02e406f80c10ab6012c15c8562819704440f040b1817202c2059c3d1005d02c60638116811b023c04640a3811201ac015819901ae074c0588257046609b2050c0030c49013e1f18122808f061c2994035814200d402780cb008e023c054808d0a5e0b0c30b82bb01b602ca046c199039e018406780950cfd011e2b380cb0c66166c2d98047018e008424781f10916124432d845b011a14bc06f813101460b8a06fc14501d102360c1811101f9011e2d98567019618cc2cd80470c2e17cc15c80c7011901a605f8218809f00d402780a10a5e01ac06f808905920ca42f9404f81be0284071802b0112035c0e9867503c2095c02784fb06fa029c03480f881bf185c2cd80cb008e18ca050c0cb014102b605680c281b7012c31040cb8196036c21280df0b66000c22382b70f02041c05a862081bf159c06d80cb084a000c22382b70f02031c31080b5023d036e0658003057a185c07987808197032c20580db03620adc2238621014e024407c40db80060af430b40cb81b6185c1f880cb09f60bec214803501a1036e15e8002819703d400187410c2e10341588621012202d405c80d2812f05ec04b8219043d031e1d3800900bd0236310804b011a048a059c0d3011b09d4084406d814a017c05c80ff005d019605f874680bb012c069405b80ea048c1124033845200cc0b5816d0ab20fac1eb81990d4e1c1431282b90bed00ce30d83eb057e17dc02d8134805f017c061400b80ba04040018033005e17dc15f861b00ca06640054065868e036c00185f7000e043415c83a70c4a0be41e0402f8456060c151802e80bb000c299805703060a8c02e40578006003c299402f800615a408d85f700ae186c0a181a10da202240c18033068e017429981010002167c09281bd0222037c07880ef00ca066401740658ad216dc08684350ed100be001859f037a040430d827b005e07cc03b807f0252044c067405d80060aec31240578306) (ReplayFast.packedGroup 4 0x84000801105aa0012008c0050026156c15c856300ca0182007c5890002163c2a980c70572165c025812c801b0004003800b000a004c2ec8119001d002e003800b0022110c000801702160084001800d033205dc15c8624801b001408685b7086a125c24c864905d20afc15c81bd0c3600343124011888600040038056801f003c118400b800e002a006c0350112039a003c005088e001c038800d088e00040088015058a169a00ac063010e01ec2d180c1085606bc0008021058a0014009855b0cd60af415b848b0bda17bc32d809109c20b8a008c00100590036000803a800f1744000c0010006003422380f7012200040608006801b011c000808d0182018c0438073014e008c006400180320014008801500020b6c01c40118022006430d81370023006c2218019000a004401c8001802a00041be8183011a065407e82d30881006e22180190036004600a804b012202e400f805d07c6024c15380110319006e358820c8033006400ac449002a0adc3124015804e112400a838d003500562cf8025000a16dc000828b0052025c0408569021a0b840378077074e01fc08184470122019c2f1850f0002194424584930922016432d847501aa1734057801d004204bc193838b022a01440294007817201a403040018002001400a802f00d6)) (q (ReplayFast.packedGroup 1 0x47400480030b6d00260028009074e0ae4050804b0122013c153400f800e00340058001001e169c00882b90b5d004600280010026046401b400f801e) (ReplayFast.packedGroup 0 0xb001a00ac003800b001e00140008013002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425680 : (runProg 5 (evenMask 217) (s2425680,get4 s2425680 0) p2425680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h88 h90 h96 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425680 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1712,Z3105,Z4118⟩,⟨Z484,(R u121 Z2093 121),Z3515,Z484⟩,⟨(R u96 Z803 96),Z2375,Z3920,(R u96 Z803 96)⟩,⟨Z1353,(R u101 Z2734 101),(R Z4011 u86 86),Z1353⟩⟩,⟨⟨(R u1 Z37 1),Z1787,(R u64 Z3173 64),Z4141⟩,⟨(R u44 Z550 44),Z2170,Z3589,(R u44 Z550 44)⟩,⟨Z882,Z2434,Z3947,Z882⟩,⟨Z1470,(R u120 Z2793 120),(R Z4033 u90 90),Z1470⟩⟩,⟨⟨Z141,(R u37 Z1885 37),(R Z3262 u128 128),Z141⟩,⟨Z628,(R u44 Z2238 44),Z3776,Z628⟩,⟨(R (R Z994 u28 28) u52 52),(R u121 Z2525 121),Z3968,(R (R Z994 u28 28) u52 52)⟩,⟨Z1519,(R (R u120 Z2906 120) u128 128),Z4055,Z1519⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R u101 Z1937 101),Z3341,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨Z704,Z2329,Z3874,Z704⟩,⟨(R u57 Z1248 57),(R (R Z2618 u52 52) u59 59),(R Z3990 u84 84),(R u57 Z1248 57)⟩,⟨Z1598,(R u121 Z2939 121),Z4094,Z1598⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1734,(R u121 Z3132 121),Z4123⟩,⟨Z493,(R u121 Z2106 121),Z3531,Z493⟩,⟨(R u65 Z845 65),Z2381,Z3926,(R u65 Z845 65)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2748,(R Z4017 u90 90),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z64 65),Z1817,(R Z3205 u128 128),Z4147⟩,⟨(R Z594 u108 108),(R Z2218 u108 108),Z3632,(R Z594 u108 108)⟩,⟨Z917,Z2463,Z3951,Z917⟩,⟨Z1497,(R u120 Z2833 120),Z4039,Z1497⟩⟩,⟨⟨Z161,(R u101 Z1892 101),(R u64 (R u60 Z3276 60) 64),Z161⟩,⟨(R Z646 u69 69),(R u60 (R u44 Z2243 44) 60),Z3784,(R Z646 u69 69)⟩,⟨Z1028,(R (R Z2563 u52 52) u58 58),Z3972,Z1028⟩,⟨(R u96 Z1542 96),(R u57 Z2926 57),Z4059,(R u96 Z1542 96)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u7 Z1971 7) 37),Z3427,(R u1 Z398 1)⟩,⟨(R u71 Z745 71),Z2359,Z3881,(R u71 Z745 71)⟩,⟨(R u121 Z1274 121),Z2643,(R Z3997 u84 84),(R u121 Z1274 121)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R u121 Z2943 121),Z4103,(R u96 (R u88 Z1637 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1753,(R u121 Z3142 121),Z4131⟩,⟨Z520,(R u44 Z2132 44),Z3568,Z520⟩,⟨(R u65 Z854 65),Z2412,Z3936,(R u65 Z854 65)⟩,⟨Z1390,Z2772,(R Z4023 u90 90),Z1390⟩⟩,⟨⟨(R u65 Z70 65),Z1845,(R Z3210 u128 128),Z4153⟩,⟨(R Z598 u108 108),(R u44 Z2224 44),Z3661,(R Z598 u108 108)⟩,⟨Z926,(R (R Z2486 u108 108) u128 128),Z3955,Z926⟩,⟨Z1505,(R Z2858 u87 87),Z4043,Z1505⟩⟩,⟨⟨Z261,(R u101 (R Z1904 u69 69) 101),Z3320,Z261⟩,⟨Z673,Z2299,Z3810,Z673⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z2589,(R (R Z3980 u84 84) u86 86),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨Z1566,(R u121 Z2931 121),Z4080,Z1566⟩⟩,⟨⟨Z452,(R u101 (R u71 Z1999 71) 101),Z3446,Z452⟩,⟨(R u71 Z751 71),Z2367,(R Z3900 u84 84),(R u71 Z751 71)⟩,⟨(R u121 Z1280 121),(R u120 Z2674 120),(R Z4001 u86 86),(R u121 Z1280 121)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R u121 Z2978 121),Z4107,(R u96 (R u88 Z1646 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1761,(R u121 Z3150 121),Z4135⟩,⟨Z529,(R Z2166 u108 108),Z3574,Z529⟩,⟨Z875,Z2420,(R Z3941 u86 86),Z875⟩,⟨(R u96 Z1426 96),(R u120 Z2781 120),(R Z4027 u90 90),(R u96 Z1426 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1868 u108 108),(R Z3258 u128 128),Z4161⟩,⟨Z609,(R u60 (R u44 Z2231 44) 60),Z3713,Z609⟩,⟨(R (R Z964 u84 84) u87 87),(R u57 Z2497 57),(R Z3961 u86 86),(R (R Z964 u84 84) u87 87)⟩,⟨Z1509,(R u120 (R u88 Z2892 88) 120),Z4049,Z1509⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1933 101),Z3333,(R u7 Z305 7)⟩,⟨Z699,(R u101 Z2311 101),Z3854,Z699⟩,⟨(R Z1102 u24 24),Z2593,(R Z3986 u84 84),(R Z1102 u24 24)⟩,⟨(R u96 Z1585 96),(R u121 Z2935 121),Z4088,(R u96 Z1585 96)⟩⟩,⟨⟨Z473,(R u120 Z2051 120),Z3503,Z473⟩,⟨(R u96 Z794 96),Z2371,Z3908,(R u96 Z794 96)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2697 u84 84) u124 124),(R Z4007 u86 86),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z3038 121),Z4113,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1724,(R u57 Z3112 57),Z4119⟩,⟨(R Z487 u90 90),(R u121 Z2096 121),Z3519,(R Z487 u90 90)⟩,⟨Z811,Z2377,Z3922,Z811⟩,⟨Z1355,(R u101 Z2736 101),(R Z4012 u86 86),Z1355⟩⟩,⟨⟨(R u1 Z38 1),Z1799,(R Z3183 u58 58),Z4142⟩,⟨(R u44 Z555 44),(R u44 Z2174 44),Z3593,(R u44 Z555 44)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2435,Z3948,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1494,Z2796,Z4034,Z1494⟩⟩,⟨⟨Z152,(R u37 (R Z1888 u5 5) 37),(R u64 (R u60 Z3265 60) 64),Z152⟩,⟨Z629,(R u60 (R u44 Z2239 44) 60),Z3778,Z629⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R u121 Z2529 121),Z3969,(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u96 Z1529 96),(R u57 Z2923 57),Z4056,(R u96 Z1529 96)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1938 101),Z3384,(R u7 Z339 7)⟩,⟨(R u7 Z716 7),Z2335,Z3875,(R u7 Z716 7)⟩,⟨(R u57 Z1250 57),(R (R Z2619 u52 52) u59 59),(R Z3991 u84 84),(R u57 Z1250 57)⟩,⟨(R u96 Z1633 96),(R u121 Z2940 121),Z4099,(R u96 Z1633 96)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1749,(R u121 Z3136 121),Z4128⟩,⟨Z496,Z2117,Z3563,Z496⟩,⟨(R u65 Z847 65),Z2382,Z3928,(R u65 Z847 65)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2753,(R Z4018 u90 90),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z65 65),Z1818,(R Z3206 u128 128),Z4148⟩,⟨(R Z595 u108 108),(R Z2219 u108 108),Z3644,(R Z595 u108 108)⟩,⟨Z919,(R (R Z2482 u108 108) u128 128),Z3952,Z919⟩,⟨Z1498,(R u120 Z2834 120),Z4040,Z1498⟩⟩,⟨⟨Z182,(R u101 Z1895 101),Z3317,Z182⟩,⟨(R Z647 u69 69),(R u44 Z2245 44),Z3786,(R Z647 u69 69)⟩,⟨Z1032,(R (R Z2565 u52 52) u58 58),Z3973,Z1032⟩,⟨(R (R Z1551 u86 86) u90 90),(R u57 Z2927 57),Z4060,(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z415 65),(R u37 (R u7 Z1974 7) 37),Z3430,(R u65 Z415 65)⟩,⟨(R u71 Z746 71),Z2361,Z3883,(R u71 Z746 71)⟩,⟨(R u121 Z1276 121),Z2644,(R Z3998 u84 84),(R u121 Z1276 121)⟩,⟨(R u96 (R u88 Z1640 88) 96),(R u121 Z2944 121),Z4104,(R u96 (R u88 Z1640 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1755,(R u121 Z3143 121),Z4132⟩,⟨Z523,(R Z2142 u58 58),Z3569,Z523⟩,⟨Z859,Z2414,Z3938,Z859⟩,⟨Z1391,Z2773,(R Z4024 u90 90),Z1391⟩⟩,⟨⟨(R u65 Z71 65),Z1857,Z3211,Z4156⟩,⟨Z599,(R u44 Z2225 44),Z3663,Z599⟩,⟨Z938,(R (R Z2487 u108 108) u128 128),Z3958,Z938⟩,⟨Z1506,(R u120 Z2886 120),Z4044,Z1506⟩⟩,⟨⟨Z264,Z1905,Z3321,Z264⟩,⟨Z675,(R u101 Z2304 101),Z3823,Z675⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z2590,(R (R Z3981 u84 84) u90 90),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u96 Z1580 96),(R u121 Z2932 121),Z4083,(R u96 Z1580 96)⟩⟩,⟨⟨Z459,(R u101 (R u71 Z2000 71) 101),Z3454,Z459⟩,⟨(R u96 Z787 96),Z2368,(R Z3902 u86 86),(R u96 Z787 96)⟩,⟨(R Z1309 u28 28),Z2676,(R Z4004 u86 86),(R Z1309 u28 28)⟩,⟨(R (R u96 Z1655 96) u128 128),(R u121 Z2980 121),Z4108,(R (R u96 Z1655 96) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1763,Z3158,Z4138⟩,⟨Z538,(R Z2167 u108 108),Z3575,Z538⟩,⟨Z877,Z2427,(R Z3942 u90 90),Z877⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z2784,(R Z4028 u90 90),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1869 u108 108),(R Z3259 u128 128),Z4167⟩,⟨(R Z620 u5 5),(R u60 (R u44 Z2233 44) 60),Z3729,(R Z620 u5 5)⟩,⟨(R (R Z966 u84 84) u87 87),(R u121 Z2516 121),Z3963,(R (R Z966 u84 84) u87 87)⟩,⟨Z1510,(R u120 (R u88 Z2895 88) 120),Z4052,Z1510⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1934 101),Z3335,(R u7 Z306 7)⟩,⟨Z700,(R u101 Z2313 101),Z3861,Z700⟩,⟨Z1235,Z2594,(R Z3987 u84 84),Z1235⟩,⟨(R u96 Z1586 96),(R u121 Z2936 121),Z4089,(R u96 Z1586 96)⟩⟩,⟨⟨Z477,(R u120 Z2054 120),Z3508,Z477⟩,⟨(R u96 Z796 96),Z2372,Z3914,(R u96 Z796 96)⟩,⟨(R Z1313 u58 58),Z2700,(R Z4008 u86 86),(R Z1313 u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z3039 121),Z4114,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1728,(R u57 Z3118 57),Z4120⟩,⟨(R Z490 u90 90),(R u121 Z2100 121),Z3522,(R Z490 u90 90)⟩,⟨(R u65 Z840 65),Z2378,Z3924,(R u65 Z840 65)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u101 Z2738 101),(R Z4015 u86 86),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z39 1),Z1813,Z3193,Z4145⟩,⟨Z573,Z2214,Z3613,Z573⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R u64 (R u44 Z2447 44) 64),Z3949,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1495,(R Z2804 u86 86),Z4037,Z1495⟩⟩,⟨⟨Z153,(R u101 Z1889 101),(R u64 Z3267 64),Z153⟩,⟨Z635,(R u60 (R u44 Z2240 44) 60),Z3780,Z635⟩,⟨Z1023,(R u121 Z2532 121),Z3970,Z1023⟩,⟨(R u96 Z1530 96),(R u57 Z2924 57),Z4057,(R u96 Z1530 96)⟩⟩,⟨⟨Z387,(R u101 Z1939 101),Z3424,Z387⟩,⟨(R u7 Z722 7),Z2356,Z3876,(R u7 Z722 7)⟩,⟨(R u57 Z1251 57),Z2641,(R Z3992 u84 84),(R u57 Z1251 57)⟩,⟨(R u96 (R u88 Z1634 88) 96),(R u121 Z2941 121),Z4100,(R u96 (R u88 Z1634 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1750,(R u121 Z3137 121),Z4129⟩,⟨Z514,(R u44 Z2119 44),Z3564,Z514⟩,⟨(R u65 Z849 65),Z2409,Z3930,(R u65 Z849 65)⟩,⟨Z1388,Z2762,(R Z4021 u90 90),Z1388⟩⟩,⟨⟨(R u65 Z66 65),Z1822,(R Z3207 u128 128),Z4151⟩,⟨(R Z596 u108 108),(R Z2220 u108 108),Z3647,(R Z596 u108 108)⟩,⟨Z921,(R (R Z2484 u108 108) u128 128),Z3953,Z921⟩,⟨Z1499,(R u120 Z2837 120),Z4041,Z1499⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u101 Z1896 101),Z3318,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z651 u69 69),(R u37 Z2285 37),Z3789,(R Z651 u69 69)⟩,⟨(R Z1049 u5 5),(R (R Z2567 u52 52) u58 58),Z3978,(R Z1049 u5 5)⟩,⟨Z1553,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4063,Z1553⟩⟩,⟨⟨Z436,(R u101 (R u71 Z1988 71) 101),Z3443,Z436⟩,⟨(R u71 Z748 71),Z2365,Z3896,(R u71 Z748 71)⟩,⟨(R u121 Z1277 121),Z2645,(R (R Z3999 u86 86) u90 90),(R u121 Z1277 121)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R u121 Z2945 121),Z4105,(R u96 (R u88 Z1643 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1758,(R u121 Z3144 121),Z4133⟩,⟨Z525,(R Z2164 u108 108),Z3570,Z525⟩,⟨Z864,Z2415,Z3939,Z864⟩,⟨Z1392,(R Z2774 u56 56),(R Z4025 u90 90),Z1392⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1865 u108 108),(R u64 Z3220 64),Z4157⟩,⟨Z602,(R u60 (R u44 Z2226 44) 60),Z3665,Z602⟩,⟨Z940,Z2488,Z3959,Z940⟩,⟨Z1507,(R u120 Z2888 120),Z4045,Z1507⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R u37 Z1913 37),Z3322,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z678,(R u101 Z2307 101),Z3830,Z678⟩,⟨(R Z1097 u24 24),Z2591,(R Z3982 u84 84),(R Z1097 u24 24)⟩,⟨(R u96 Z1582 96),(R u121 Z2933 121),Z4085,(R u96 Z1582 96)⟩⟩,⟨⟨Z467,Z2048,Z3456,Z467⟩,⟨(R u96 Z790 96),Z2369,(R Z3904 u90 90),(R u96 Z790 96)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u120 Z2679 120),(R Z4005 u86 86),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z3036 121),Z4109,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨Z35,Z1765,(R u64 Z3160 64),Z4139⟩,⟨Z540,Z2168,Z3577,Z540⟩,⟨Z879,Z2430,Z3943,Z879⟩,⟨Z1461,(R u120 Z2790 120),(R Z4029 u90 90),Z1461⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 Z1875 37),(R Z3260 u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z621 u5 5),(R u60 (R u44 Z2235 44) 60),Z3741,(R Z621 u5 5)⟩,⟨(R (R Z991 u24 24) u28 28),(R u121 Z2519 121),Z3964,(R (R Z991 u24 24) u28 28)⟩,⟨Z1517,(R u120 Z2897 120),Z4053,Z1517⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1935 101),Z3337,(R u7 (R Z317 u5 5) 7)⟩,⟨Z701,(R u101 Z2317 101),Z3866,Z701⟩,⟨(R u57 Z1239 57),(R (R Z2615 u52 52) u59 59),(R Z3988 u84 84),(R u57 Z1239 57)⟩,⟨(R u96 Z1589 96),(R u121 Z2937 121),Z4090,(R u96 Z1589 96)⟩⟩,⟨⟨Z479,(R Z2059 u72 72),Z3509,Z479⟩,⟨Z797,Z2373,Z3916,Z797⟩,⟨(R (R Z1314 u28 28) u58 58),(R u37 Z2710 37),(R Z4009 u86 86),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z3040 121),Z4115,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1731,(R u57 Z3124 57),Z4121⟩,⟨(R Z491 u90 90),(R u121 Z2102 121),Z3530,(R Z491 u90 90)⟩,⟨(R u65 Z843 65),Z2380,Z3925,(R u65 Z843 65)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u101 Z2742 101),(R Z4016 u86 86),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z63 65),Z1814,Z3194,Z4146⟩,⟨Z593,(R Z2217 u108 108),Z3620,Z593⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R u64 (R u44 Z2454 44) 64),Z3950,(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1496,Z2806,Z4038,Z1496⟩⟩,⟨⟨Z155,(R u101 Z1891 101),(R u64 (R u60 Z3270 60) 64),Z155⟩,⟨Z637,(R u60 (R u44 Z2242 44) 60),Z3783,Z637⟩,⟨Z1025,Z2541,Z3971,Z1025⟩,⟨Z1536,(R u57 Z2925 57),Z4058,Z1536⟩⟩,⟨⟨(R u1 Z389 1),(R u101 Z1941 101),Z3425,(R u1 Z389 1)⟩,⟨(R u71 Z739 71),Z2358,Z3877,(R u71 Z739 71)⟩,⟨(R u57 Z1253 57),Z2642,(R Z3993 u84 84),(R u57 Z1253 57)⟩,⟨(R u96 Z1635 96),(R u121 Z2942 121),Z4102,(R u96 Z1635 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1752,(R u121 Z3138 121),Z4130⟩,⟨Z515,(R u44 Z2128 44),Z3566,Z515⟩,⟨(R u65 Z851 65),Z2411,Z3935,(R u65 Z851 65)⟩,⟨Z1389,Z2771,(R Z4022 u90 90),Z1389⟩⟩,⟨⟨(R u65 Z69 65),(R u44 Z1833 44),(R Z3208 u128 128),Z4152⟩,⟨(R Z597 u108 108),(R Z2221 u108 108),Z3651,(R Z597 u108 108)⟩,⟨Z922,(R Z2485 u128 128),Z3954,Z922⟩,⟨Z1500,Z2843,Z4042,Z1500⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u101 Z1901 101),Z3319,(R (R Z190 u72 72) u84 84)⟩,⟨Z652,(R u37 Z2294 37),Z3792,Z652⟩,⟨Z1067,Z2588,Z3979,Z1067⟩,⟨Z1564,(R u121 Z2930 121),Z4064,Z1564⟩⟩,⟨⟨Z440,(R u101 (R u71 Z1997 71) 101),Z3445,Z440⟩,⟨(R u71 Z749 71),Z2366,Z3898,(R u71 Z749 71)⟩,⟨(R u121 Z1279 121),Z2646,(R Z4000 u86 86),(R u121 Z1279 121)⟩,⟨(R u96 Z1644 96),(R u121 Z2977 121),Z4106,(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1760,(R u121 Z3149 121),Z4134⟩,⟨Z526,(R Z2165 u108 108),Z3572,Z526⟩,⟨Z868,Z2418,(R Z3940 u84 84),Z868⟩,⟨Z1393,(R u120 Z2780 120),(R Z4026 u90 90),Z1393⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1866 u108 108),(R Z3237 u59 59),Z4160⟩,⟨Z605,(R u60 (R u44 Z2229 44) 60),Z3666,Z605⟩,⟨Z958,(R u57 Z2490 57),(R Z3960 u84 84),Z958⟩,⟨Z1508,(R u120 (R u88 Z2889 88) 120),Z4048,Z1508⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1932 101),Z3324,(R u7 Z304 7)⟩,⟨Z697,(R u101 Z2310 101),Z3833,Z697⟩,⟨(R Z1098 u24 24),Z2592,(R Z3983 u84 84),(R Z1098 u24 24)⟩,⟨(R u96 Z1583 96),(R u121 Z2934 121),Z4086,(R u96 Z1583 96)⟩⟩,⟨⟨Z470,(R u120 Z2049 120),Z3500,Z470⟩,⟨Z791,Z2370,Z3906,Z791⟩,⟨(R (R Z1311 u28 28) u58 58),(R u120 Z2685 120),(R Z4006 u86 86),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z3037 121),Z4112,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1773,(R u64 Z3172 64),Z4140⟩,⟨Z546,(R Z2169 u108 108),Z3579,Z546⟩,⟨Z880,Z2432,Z3944,Z880⟩,⟨Z1469,(R u120 Z2791 120),(R Z4032 u90 90),Z1469⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 Z1876 37),(R Z3261 u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z625 u5 5),(R u60 (R u44 Z2237 44) 60),Z3775,(R Z625 u5 5)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R u121 Z2523 121),Z3967,(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1518,(R u120 (R u88 Z2904 88) 120),Z4054,Z1518⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1936 101),Z3339,(R u71 Z327 71)⟩,⟨Z702,Z2325,Z3868,Z702⟩,⟨(R u57 Z1242 57),(R (R Z2616 u52 52) u59 59),(R Z3989 u84 84),(R u57 Z1242 57)⟩,⟨Z1592,(R u121 Z2938 121),Z4092,Z1592⟩⟩,⟨⟨Z481,(R u57 Z2070 57),Z3512,Z481⟩,⟨(R u96 Z800 96),Z2374,Z3919,(R u96 Z800 96)⟩,⟨Z1341,(R u101 Z2729 101),(R Z4010 u86 86),Z1341⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z3041 121),Z4116,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2425680 ok2425680)
