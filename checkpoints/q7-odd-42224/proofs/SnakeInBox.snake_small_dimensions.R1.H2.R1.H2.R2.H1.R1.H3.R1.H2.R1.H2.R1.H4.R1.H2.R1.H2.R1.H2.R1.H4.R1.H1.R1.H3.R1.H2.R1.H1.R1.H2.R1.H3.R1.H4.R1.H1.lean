import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12886007872) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 1794255) (lf 16040943847)) (node (node (lf 5436088337) (lf 13892911144) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 103367511405016791359471638) (lf 8523620417)) (node (node (lf 102265185861787) (lf 647235) (lf 102265185861787) (lf 102265185861787)) (lf 35738221977645) (lf 121510330736797) (lf 3244331)) (node (lf 2617548835) (lf 11806208975238779502624) (lf 108203214782563847118569510) (lf 3539287))) (node (node (node (lf 1122439) (lf 2031623) (lf 1122439) (lf 1122439)) (lf 59926672416811) (lf 13758931085) (lf 130857723297968)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 136903762026697) (lf 3522821)) (node (node (lf 8117288054694580748428) (lf 138551887888456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021045) (lf 140202699612319) (lf 3408183)) (node (lf 55528357437477) (lf 55531042086981) (lf 15638241481) (lf 3539301))) (node (node (node (lf 109960827576454) (lf 14227767320) (lf 109960827576454) (lf 109960827576454)) (lf 3288719399) (lf 123709085556937) (lf 974935)) (node (node (lf 14228357269) (lf 123157382692916) (lf 14228357269) (lf 14228357269)) (lf 1396180759831953430) (lf 122060556427418) (lf 3277077)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 123709890961617) (lf 3195205)) (node (lf 1026919682362613922) (lf 98531217785703672605851654) (lf 16040943787) (lf 3359091))) (node (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 1744981) (lf 16980345020)) (node (node (lf 10330320810210796666888) (lf 16644522042) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466222637226) (lf 68725718491165) (lf 3440927)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 96114251527134608856825886) (lf 59930430971973) (lf 3293515)) (node (lf 26940786663433) (lf 119311039013063) (lf 139104127639725) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 1105999) (lf 1409359877) (lf 1409359877)) (lf 96218878664867) (lf 1679437) (lf 17114718383)) (node (node (lf 10805715081) (lf 125355600674856) (lf 10805715081) (lf 10805715081)) (lf 12953460881) (lf 53332287348821) (lf 3162371)) (node (node (lf 51129237069845) (lf 15435874371) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311917) (lf 8265136760400524181660) (lf 3522861)) (node (lf 11476967587) (lf 12953575585) (lf 1908841) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 17046683655) (lf 22541666164741) (lf 22541666164741)) (lf 59926403915789) (lf 8707854109071898083468) (lf 1007735)) (node (node (lf 46731190509587) (lf 126455380754476) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136010772) (lf 136354476007624) (lf 3211529)) (node (node (lf 8117414157133615890572) (lf 704591) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138605) (lf 6510338141) (lf 3522871)) (node (lf 29140078338053) (lf 97926681079912863791333380) (lf 16712016073) (lf 3457383))) (node (node (node (lf 42334217805837) (lf 15435874328) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 14027432081) (lf 8389615723)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 16711688361) (lf 68725718605909) (lf 3473689)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 1013431976714764448) (lf 3162439)) (node (lf 3154452519) (lf 126457663250566) (lf 59930565189677) (lf 3539315))) (node (node (node (lf 1433735) (lf 125354795368476) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 12544182333624451366932) (lf 2089087)) (node (node (lf 10330573015638421438472) (lf 109964048269376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 104466155389082) (lf 139103322218715) (lf 3277089)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 1603338648727093284) (lf 3227987)) (node (lf 10920688686960707141640) (lf 8560262142083443769540) (lf 16980484301) (lf 196615)))) (node (node (node (node (lf 4630683653) (lf 704519) (lf 4630683653) (lf 4630683653)) (lf 129205167038635) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 14027071633) (lf 139649252048936) (lf 14027071633) (lf 14027071633)) (lf 3557187619) (lf 53332287348761) (lf 3260675)) (node (node (lf 85837127663781805736280084) (lf 13422420040) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 53332690034775) (lf 3309873)) (node (lf 24741763391523) (lf 565315) (lf 57731139051561) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 11543085080) (lf 40133852274697) (lf 40133852274697)) (lf 6936768500368374268044) (lf 909391) (lf 1007667)) (node (node (lf 46731190542357) (lf 102266661453876) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 6241869851) (lf 3244301)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 139101174472877) (lf 6510321753) (lf 3277119)) (node (lf 99517145063587) (lf 125908377215173) (lf 9150634525732254580904) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 92369446043676) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 15101206673) (lf 8523833403)) (node (node (lf 5838659603) (lf 109963645616186) (lf 5838659603) (lf 5838659603)) (lf 16644571304) (lf 68725987057749) (lf 3244315)) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (lf 8523358271) (lf 1892581) (lf 3375433)) (node (lf 6912598055) (lf 57729259986953) (lf 59930162339885) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 139648446742556) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 120960776315076) (lf 140203773386943)) (node (node (lf 50031738724379) (lf 12885606464) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 139103053766813) (lf 3211559)) (node (node (lf 123705863938193) (lf 16644882534) (lf 123705863938193) (lf 123705863938193)) (lf 864796144299262110) (lf 15906676933) (lf 3424597)) (node (lf 10920940892388331913224) (lf 8560262142083443769480) (lf 139104127590573) (lf 11275395112)))) (node (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 15906513101) (lf 16040927409)) (node (node (lf 1812111379) (lf 11543273516) (lf 1812111379) (lf 1812111379)) (lf 417811) (lf 48933972287513) (lf 3449251)) (node (node (lf 121506572230797) (lf 123158724870216) (lf 121506572230797) (lf 121506572230797)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 3473717)) (node (lf 55528357404707) (lf 55530505183301) (lf 15638257833) (lf 3391845))) (node (node (node (lf 79791760533807327459983364) (lf 548888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709974640019669132) (lf 1958095) (lf 8523800663)) (node (node (lf 46732801187861) (lf 12080242740) (lf 46732801187861) (lf 46732801187861)) (lf 1396149972701069334) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 4228112407) (lf 2031695) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 123710025212113) (lf 3440961)) (node (lf 99517413531813) (lf 125358554316997) (lf 13355992209000642732074) (lf 3285391))) (node (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (lf 16040583343) (lf 5704933395) (lf 14020088513050138345532)) (node (node (lf 18143619768329) (lf 12482953274) (lf 18143619768329) (lf 18143619768329)) (lf 94905178124558541550665770) (lf 68725987057693) (lf 3391773)) (node (node (lf 35736342732825) (lf 2031702) (lf 35736342732825) (lf 35736342732825)) (lf 4228341791) (lf 1892515) (lf 3539273)) (node (lf 1035923583015338118) (lf 99135164195684672269221896) (lf 15906726117) (lf 3441021))) (node (node (node (lf 2214731785) (lf 105564391079976) (lf 2214731785) (lf 2214731785)) (lf 106114751766697) (lf 120960574849172) (lf 140203706269886)) (node (node (lf 102815008792731) (lf 16644571200) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 139103322218701) (lf 3424553)) (node (node (lf 1008894837821505680) (lf 17047683198) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4362592317) (lf 57731273252903) (lf 3359063)) (node (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 1957999) (lf 12080701492))))) (node (node (node (node (node (lf 1335431) (lf 13422362631) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 1925327) (lf 17114718443)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 106114751733905) (lf 103367511432038939215052822) (lf 8389402689)) (node (node (lf 119857371906203) (lf 14227767363) (lf 119857371906203) (lf 119857371906203)) (lf 35738221977629) (lf 139103053717661) (lf 3309867)) (node (lf 2885984291) (lf 12953575613) (lf 13208400242012120989734) (lf 3359067))) (node (node (node (lf 1368199) (lf 2031751) (lf 1368199) (lf 1368199)) (lf 59926403964965) (lf 15906611405) (lf 130857723101360)) (node (node (lf 15944596496403) (lf 11543429164) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125460) (lf 136904298930377) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 139651399532616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399599773) (lf 1008928926708908190) (lf 3424567)) (node (lf 29139809902597) (lf 46734412128261) (lf 15638241449) (lf 3359079))) (node (node (node (lf 1155085) (lf 704536) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 14027432137) (lf 16712016089)) (node (node (lf 116560313417877) (lf 125356405981236) (lf 116560313417877) (lf 116560313417877)) (lf 12953493673) (lf 1810525) (lf 3375385)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 123709890961569) (lf 3227973)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 1925291) (lf 3391859))) (node (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 51132995625029) (lf 139104060407996)) (node (node (lf 10330573015638421454868) (lf 138550948364346) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104466222637210) (lf 105180088500219139439820828) (lf 3490079)) (node (node (lf 53328528744465) (lf 16644833376) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 1603340847951945796) (lf 3342667)) (node (lf 26940786647049) (lf 119311039013061) (lf 16980484325) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 102816082665643) (lf 7315529805) (lf 140203773485287)) (node (node (lf 11879456905) (lf 126455112319016) (lf 11879456905) (lf 11879456905)) (lf 7084346957107568115856) (lf 48934106603593) (lf 3195139)) (node (node (lf 51129505521685) (lf 2031683) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3178801)) (node (lf 1351843) (lf 12953559217) (lf 57731273498697) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 17046757502) (lf 40133852209157) (lf 40133852209157)) (lf 90673421238059478307651596) (lf 663631) (lf 974931)) (node (node (lf 46732801122323) (lf 16644407340) (lf 46732801122323) (lf 46732801122323)) (lf 12685058213) (lf 1794139) (lf 3227913)) (node (node (lf 1302559) (lf 1695830) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 53332690051105) (lf 3359035)) (node (lf 55528894341157) (lf 97926681115943859833552900) (lf 16712016041) (lf 3506535))) (node (node (node (lf 9887797112474236461060) (lf 2031640) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 15101206729) (lf 8389615707)) (node (node (lf 2080579607) (lf 139650057355316) (lf 2080579607) (lf 2080579607)) (lf 12886376616) (lf 51133398294557) (lf 3490073)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 1013431976714698912) (lf 3211591)) (node (lf 56628003282983) (lf 1646665) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (lf 11215841098488869093392) (lf 12544200349672429617172) (lf 8523735103)) (node (node (lf 1269787) (lf 12885549120) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 123709890977949) (lf 3359011)) (node (node (lf 123705863954589) (lf 16644866148) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117023) (lf 1603340847750348836) (lf 3277139)) (node (lf 10920940892388331929636) (lf 7969930299079227113608) (lf 16980484269) (lf 1105944)))) (node (node (node (node (lf 4630814725) (lf 1106006) (lf 4630814725) (lf 4630814725)) (lf 102816082649251) (lf 7315496973) (lf 16040960233)) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (lf 3557187603) (lf 48934106505241) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 13893173320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 69825498701911) (lf 3375413)) (node (lf 29139809902627) (lf 581699) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 12080021528) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488486564) (lf 1712335) (lf 679987)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 4228276263) (lf 6376087635) (lf 3162383)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 139101174472861) (lf 6510321697) (lf 3350935)) (node (lf 125905424130211) (lf 125908377247941) (lf 1925227) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 8265082710607389065360) (lf 8255266875)) (node (node (lf 5838725143) (lf 12482895930) (lf 5838725143) (lf 5838725143)) (lf 136352328220840) (lf 53332555767837) (lf 3277083)) (node (node (lf 35736342749209) (lf 15033172054) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956079) (lf 1925349) (lf 3408201)) (node (lf 88859811084653856798556166) (lf 57730333745221) (lf 68726792233005) (lf 3375485))) (node (node (node (lf 1187857) (lf 94569274638376) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 990910679573102740) (lf 17114710238)) (node (node (lf 32437673615379) (lf 123158187999296) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311931) (lf 123709890928845) (lf 3309863)) (node (node (lf 123708011454621) (lf 138553901154406) (lf 123708011454621) (lf 123708011454621)) (lf 1144019321196232862) (lf 128108474179749) (lf 3473749)) (node (lf 11879653543) (lf 8560262142083443753096) (lf 130307497500845) (lf 11543085063)))) (node (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 1417261) (lf 14027432077) (lf 16040730801)) (node (node (lf 1812127763) (lf 109962706092076) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 53332287234073) (lf 3457285)) (node (node (lf 103914654638229) (lf 125357748158536) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472891) (lf 105785658228184424664121374) (lf 3506485)) (node (lf 55528894275619) (lf 55531042054213) (lf 136904835915977) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 13422362648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 1712209) (lf 1040503)) (node (node (lf 46732801122309) (lf 13893009460) (lf 46732801122309) (lf 46732801122309)) (lf 1396180759832051750) (lf 14967087323) (lf 3293455)) (node (node (lf 6375596055) (lf 2031823) (lf 6375596055) (lf 6375596055)) (lf 139100905906333) (lf 123710025179345) (lf 3522881)) (node (lf 125905692598437) (lf 1630279) (lf 16040960235) (lf 3309935))) (node (node (node (lf 385055) (lf 10469531676) (lf 385055) (lf 385055)) (lf 1450033) (lf 6107619411) (lf 139104127525053)) (node (node (lf 48930482233367) (lf 123157785346106) (lf 48930482233367) (lf 48930482233367)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 3440925)) (node (node (lf 53328528777241) (lf 16912449622) (lf 53328528777241) (lf 53328528777241)) (lf 8523341883) (lf 1925283) (lf 3195211)) (node (lf 1384489) (lf 99135754527523827993837576) (lf 16980484331) (lf 3473789))) (node (node (node (lf 3288473609) (lf 11274838056) (lf 3288473609) (lf 3288473609)) (lf 11879686313) (lf 990910679573102740) (lf 140203706269886)) (node (node (lf 120407194837147) (lf 138551351017536) (lf 120407194837147) (lf 120407194837147)) (lf 33539064438813) (lf 123709890863261) (lf 3457321)) (node (node (lf 1008911880453079196) (lf 139654889193596) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592305) (lf 13208400242012188368966) (lf 3408215)) (node (lf 1400875) (lf 1695949) (lf 69826438324327) (lf 12482723847))))) (node (node (node (node (node (lf 1327238) (lf 13422878792) (lf 1327238) (lf 1327238)) (lf 58827831861283) (lf 1925339) (lf 17114718439)) (node (node (lf 11879456909) (lf 11274993704) (lf 11879456909) (lf 11879456909)) (lf 12953460905) (lf 103367511432038389123694614) (lf 211114689265760)) (node (node (lf 1286173) (lf 704579) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 139103053652125) (lf 3375405)) (node (lf 2886000675) (lf 106115691421873) (lf 16040927463) (lf 3277149))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 59926403964941) (lf 14832738445) (lf 130857454665904)) (node (node (lf 29138736029715) (lf 123156845821996) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 123159866671304) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 14227767375) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021037) (lf 1144036915530023070) (lf 3473719)) (node (lf 55528894308389) (lf 55531042021381) (lf 136904835899593) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 15033171992) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 15101206733) (lf 16712007896)) (node (node (lf 14228553877) (lf 126455917625396) (lf 14228553877) (lf 14228553877)) (lf 16711688373) (lf 53332555817045) (lf 3408153)) (node (node (lf 14966595743) (lf 14227783764) (lf 14966595743) (lf 14966595743)) (lf 4362592315) (lf 123709622460577) (lf 3260741)) (node (lf 2751782947) (lf 113263121064070) (lf 1941613) (lf 3473779))) (node (node (node (lf 1695889) (lf 10469687324) (lf 1695889) (lf 1695889)) (lf 26941055115281) (lf 12544200349672429731908) (lf 139104060407996)) (node (node (lf 10330573011789929414664) (lf 139650460008506) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 855787295844155546) (lf 105181121531399715726917660) (lf 3522847)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 1603340847951945764) (lf 3178833)) (node (lf 57727112224777) (lf 128107668906181) (lf 15906676941) (lf 3211649)))) (node (node (node (node (lf 4630585349) (lf 14227767303) (lf 4630585349) (lf 4630585349)) (lf 102815948431523) (lf 6241755205) (lf 140203773485231)) (node (node (lf 14026940553) (lf 16644374568) (lf 14026940553) (lf 14026940553)) (lf 434227) (lf 48934106603545) (lf 3227907)) (node (node (lf 51129505521677) (lf 16912449603) (lf 51129505521677) (lf 51129505521677)) (lf 33538661785629) (lf 9298154428528259072156) (lf 3211569)) (node (lf 1400995) (lf 12953559201) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 10469212184) (lf 40134925950981) (lf 40134925950981)) (lf 90673421238057828838834188) (lf 647239) (lf 974899)) (node (node (lf 15944596496389) (lf 138550008840236) (lf 15944596496389) (lf 15944596496389)) (lf 12685058197) (lf 6376104027) (lf 3326217)) (node (node (lf 2214846491) (lf 15033172047) (lf 2214846491) (lf 2214846491)) (lf 139101174472885) (lf 53332689952801) (lf 3391803)) (node (lf 55528357404677) (lf 117111747322053) (lf 15638012073) (lf 3539303))) (node (node (node (lf 9887797121270329483268) (lf 16912449560) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 123709085524113) (lf 8389615675)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 16644571316) (lf 68725718605853) (lf 3522841)) (node (node (lf 1318945) (lf 16644735060) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 1013431976446263456) (lf 3227975)) (node (lf 6912548903) (lf 40136939708425) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 1695903) (lf 16644276252) (lf 1695903) (lf 1695903)) (lf 11215908654132681342992) (lf 121510599237829) (lf 8523604031)) (node (node (lf 32437673631771) (lf 13893107776) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 139103053766869) (lf 3391779)) (node (node (lf 123708011454623) (lf 138553766936676) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866543) (lf 13134568226422339960868) (lf 3375445)) (node (lf 10920940888539839889416) (lf 8560226109437932765320) (lf 15906480301) (lf 10469212167)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15033171975) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167055019) (lf 14027432133) (lf 16040960209)) (node (node (lf 7674638256168252833928) (lf 102266124582956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 483379) (lf 53332287332425) (lf 3326211)) (node (node (lf 88521223397517) (lf 116561655005256) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187765) (lf 53332690001951) (lf 3391797)) (node (lf 55528088969251) (lf 680003) (lf 16712016103) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 12482723864) (lf 40134926082057) (lf 40134926082057)) (lf 8707655931444491223180) (lf 1695943) (lf 1666398940255895602)) (node (node (lf 46730922074117) (lf 12080144436) (lf 46730922074117) (lf 46730922074117)) (lf 4228276247) (lf 6376087579) (lf 3211535)) (node (node (lf 2080595991) (lf 15435874383) (lf 2080595991) (lf 2080595991)) (lf 103915996946589) (lf 106389051217826615441096736) (lf 3375425)) (node (lf 99517413499043) (lf 116561924391109) (lf 7315742763) (lf 3162479))) (node (node (node (lf 112160656195725) (lf 98966515908636) (lf 112160656195725) (lf 112160656195725)) (lf 12819226791) (lf 5839167571) (lf 8255135803)) (node (node (lf 18143619768341) (lf 13893058618) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 68725987057741) (lf 3326235)) (node (node (lf 53328528793625) (lf 15301640278) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956063) (lf 1876131) (lf 3457353)) (node (lf 127005338443943) (lf 57729259970569) (lf 13429720636300764741676) (lf 3391869))) (node (node (node (lf 1140957193) (lf 98967321215016) (lf 1140957193) (lf 1140957193)) (lf 11879702697) (lf 120960776315028) (lf 17114710206)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504365) (lf 139103322218709) (lf 3375401)) (node (node (lf 123708011454609) (lf 139653412798566) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 1062977070777794724) (lf 3490133)) (node (lf 15637749925) (lf 647245) (lf 139104127393965) (lf 11543830572)))) (node (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 26941055131685) (lf 14832738501) (lf 15906709713)) (node (node (lf 5570224147) (lf 11543371820) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 123709622493385) (lf 3482023)) (node (node (lf 121506572181645) (lf 126457259802696) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665325) (lf 140202833862875) (lf 3522869)) (node (lf 29140078370853) (lf 46734143692805) (lf 136904835915945) (lf 3457381))) (node (node (node (lf 110512261177481) (lf 647192) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 53331750363153) (lf 7986798679)) (node (node (lf 83418980840616371454885892) (lf 116560312827956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396180759832051734) (lf 14832853147) (lf 3326223)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 7084401006900703232156) (lf 123710025179297) (lf 3547567)) (node (lf 125906229469349) (lf 56630687899719) (lf 1941739) (lf 3342703))) (node (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941189365801) (lf 5839151123) (lf 16980476124)) (node (node (lf 18143619751945) (lf 125356808634426) (lf 18143619751945) (lf 18143619751945)) (lf 94905178115550791936065562) (lf 51132995575837) (lf 3490077)) (node (node (lf 35736342732817) (lf 17046683734) (lf 35736342732817) (lf 35736342732817)) (lf 8523341871) (lf 128658297356450) (lf 3244363)) (node (lf 26940786663461) (lf 99135754527527676485877768) (lf 15906726061) (lf 3539325))) (node (node (node (lf 5435957257) (lf 109962437656616) (lf 5435957257) (lf 5435957257)) (lf 106114751766673) (lf 103367511432038939215151174) (lf 8523849825)) (node (node (lf 120409073885339) (lf 139650862661696) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 139103322218653) (lf 3506473)) (node (lf 1008911880453062800) (lf 4362592289) (lf 13208400242012188368934) (lf 3473751)) (node (lf 32438747504683) (lf 1794253) (lf 61030076833839) (lf 12483354682))))) (node (node (node (node (node (lf 872488965) (lf 647175) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 128657491869900) (lf 16040911023)) (node (node (lf 14026940557) (lf 123156577386536) (lf 14026940557) (lf 14026940557)) (lf 11879653521) (lf 1777753) (lf 211114689036352)) (node (node (lf 15944730714125) (lf 15033172035) (lf 15944730714125) (lf 15944730714125)) (lf 35738221912093) (lf 9298167940976811344076) (lf 3457325)) (node (lf 10699336765825203077155) (lf 12953575601) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 59927477723173) (lf 15906480269) (lf 129757943038128)) (node (node (lf 46730922074131) (lf 125355869110316) (lf 46730922074131) (lf 46730922074131)) (lf 11363464594523139899412) (lf 136354006204616) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 14228774996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021021) (lf 1843297) (lf 3506487)) (node (lf 55528088969221) (lf 97926090784102505085681668) (lf 136904835899561) (lf 3424615))) (node (node (node (lf 24740957888517) (lf 15301640216) (lf 24740957888517) (lf 24740957888517)) (lf 3154468903) (lf 123709085556881) (lf 8523849851)) (node (node (lf 1677910035) (lf 16644472884) (lf 1677910035) (lf 1677910035)) (lf 16711590057) (lf 53332555816989) (lf 3424537)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 35738356244527) (lf 1013431976714764496) (lf 3342661)) (node (lf 56627600613411) (lf 1035941177416278150) (lf 68726792478821) (lf 3506547))) (node (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (lf 35737416605713) (lf 12544200349672429731860) (lf 139104060407996)) (node (node (lf 10330573015638421454856) (lf 12885450816) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103366643761306) (lf 123709890978005) (lf 3178785)) (node (node (lf 87046201075363972919820304) (lf 139653010145376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117051) (lf 13134568226422339960868) (lf 3342673)) (node (lf 57727649128457) (lf 128107668906121) (lf 15906676909) (lf 3244417)))) (node (node (node (node (lf 2483200005) (lf 14228185172) (lf 2483200005) (lf 2483200005)) (lf 129204227498147) (lf 7315497029) (lf 140203773452463)) (node (node (lf 11879587985) (lf 138549740404776) (lf 11879587985) (lf 11879587985)) (lf 3959857203) (lf 53332287348809) (lf 3252619)) (node (node (lf 85835946946058649289785356) (lf 17046683715) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570810925) (lf 1826911) (lf 3244337)) (node (lf 1351717) (lf 869299194305052832) (lf 57731273269289) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 11274616856) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307602444) (lf 778319) (lf 1007699)) (node (node (lf 29139004497941) (lf 139649520484396) (lf 29139004497941) (lf 29139004497941)) (lf 12148056213) (lf 6241869907) (lf 3178765)) (node (node (lf 2214846487) (lf 15034081376) (lf 2214846487) (lf 2214846487)) (lf 106115557073053) (lf 6510338081) (lf 3440955)) (node (lf 55528894275589) (lf 125907840344261) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 17046683672) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 14027399313) (lf 8523833451)) (node (node (lf 5838675991) (lf 12482797626) (lf 5838675991) (lf 5838675991)) (lf 16644473000) (lf 53332555767885) (lf 3195163)) (node (node (lf 18144022470681) (lf 138552693194836) (lf 18144022470681) (lf 18144022470681)) (lf 4362592287) (lf 1013430876934635680) (lf 3342663)) (node (lf 6912532515) (lf 44535120453641) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 1695919) (lf 138548935098396) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 121510330671253) (lf 115457101795695841518534718)) (node (node (lf 32437539397651) (lf 116561118134336) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026797) (lf 121510733455517) (lf 3457315)) (node (node (lf 106113677893777) (lf 139653278580836) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866527) (lf 15906709733) (lf 3391829)) (node (lf 10920940892388331929608) (lf 8560262138234951729288) (lf 139104127590605) (lf 11274616839)))) (node (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 14832771277) (lf 16040960177)) (node (node (lf 1543675923) (lf 105564659515436) (lf 1543675923) (lf 1543675923)) (lf 417827) (lf 53332287332377) (lf 3350935)) (node (node (lf 121506572230805) (lf 13422477384) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187757) (lf 52232909938719) (lf 3424565)) (node (lf 29140078338083) (lf 1613893) (lf 15638257865) (lf 3375461))) (node (node (node (lf 79790579942186610048679940) (lf 12885426200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486540) (lf 1827023) (lf 8523800679)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 4228177943) (lf 6107586587) (lf 3244303)) (node (node (lf 6375596059) (lf 15436734566) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 123710025212121) (lf 3408193)) (node (lf 125906229436579) (lf 125358017413317) (lf 7449960491) (lf 3211631))) (node (node (node (lf 112161729937549) (lf 102265050841116) (lf 112161729937549) (lf 112161729937549)) (lf 16040452263) (lf 6107603027) (lf 2072701)) (node (node (lf 13745439023113) (lf 116560715481146) (lf 13745439023113) (lf 13745439023113)) (lf 94902964506261946789871642) (lf 53332555702301) (lf 3375389)) (node (node (lf 18143888220177) (lf 15435874390) (lf 18143888220177) (lf 18143888220177)) (lf 4228341807) (lf 1925351) (lf 3490121)) (node (lf 783718705347707014) (lf 99135754527527676485877828) (lf 13429788191944845393964) (lf 3416479))) (node (node (node (lf 3288473613) (lf 102265856147496) (lf 3288473613) (lf 3288473613)) (lf 12953460911) (lf 118761551593620) (lf 17114579134)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064504349) (lf 123709890928797) (lf 3408169)) (node (node (lf 864779649745649808) (lf 16913465468) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356260897) (lf 1892455) (lf 3539285)) (node (lf 11879653513) (lf 876635) (lf 9298226494919463764140) (lf 12080021511)))) (node (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 26941055131661) (lf 15906480325) (lf 130857723298000)) (node (node (lf 82814444134824463330082835) (lf 13892943916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 136904298930389) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 16644636744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 140202833862815) (lf 3359031)) (node (lf 24741763391493) (lf 55530236715013) (lf 16712016101) (lf 3506533))) (node (node (node (lf 92368641532038) (lf 1695768) (lf 92368641532038) (lf 92368641532038)) (lf 3288719403) (lf 12396644407632502292496) (lf 974951)) (node (node (lf 117110136348821) (lf 12080300084) (lf 117110136348821) (lf 117110136348821)) (lf 1396180759026647062) (lf 14967070875) (lf 3358995)) (node (node (lf 86441664369572614550798358) (lf 16913129596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298023808194401697964) (lf 123710025113761) (lf 3178821)) (node (lf 125906229502117) (lf 98530627489893313900199942) (lf 15906726059) (lf 3482023))) (node (node (node (lf 1187975) (lf 10469629980) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 16980476092)) (node (node (lf 48930482233365) (lf 126456320278586) (lf 48930482233365) (lf 48930482233365)) (lf 105016045559963) (lf 68725718556701) (lf 3522845)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 8523341855) (lf 1876069) (lf 3260747)) (node (lf 22542605918217) (lf 99135754527527676485861384) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 3288604689) (lf 11274936360) (lf 3288604689) (lf 3288604689)) (lf 12953460909) (lf 103367511432038939215151126) (lf 8523849793)) (node (node (lf 120409073901723) (lf 13422362691) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860061) (lf 139103053717709) (lf 3522857)) (node (lf 1335331) (lf 4362477601) (lf 13208400238713586106406) (lf 3490135)) (node (lf 58827026571307) (lf 1925325) (lf 13503584176538449985582) (lf 12885426183))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc59c4b418b76189259fc31d05612cf62d48a5e967716345768b130ac92ce60748b378e2a0a8a59ac28f05da0a8a599c28d057d2cc614783450fb52cbe27684c0965b18c432c879d0ac92cae22a848b073611a4594ca4b0ac52c9e268846693670d1414a838113661f6a592c62f08cd2c8e1468ae49643032c06386b0963f069453f49c385f2270a58ec39b0ac52bfe1528a458c66119a37dca450df52af632c8abd08cd1f6e067864105791f361de857e84df09f413780708f3b1f6c3ce46cd89362bfa363c7cd0d8d1a8e35186cc8d6b1ad402e429f851e069414f898d8e2a03a2352c6a50c82033c4c64b1b8b36191234ec69d0df51be63e686f8963306fc1584b1781622bfa58ac295068a07345798a0b03dd26ae4d586f88ebb1d741fc49e38df61efc364476f93c61dba589c7990ded14ae29580e29623009c0f84b0f892e05940714b0d81722c2e2698b07892a2c1a584c39b147d2c1e1cd846a95ff056c57f4b05872e11aa581c5a50c892c0624c8aff806a03a257ec0b708d11d7e3c2869387f21a4c3af4afb80a608ea57cc1c906ae0aea365c7950d952bde1c089ab0d8d2bd617a828f13a92bce31f81cd05752bc62c4856295df006c00e82be95db16340e681ea95d707342c781ec95d313b423c447b89ea127c23d4ae7816e0aa23bcc7e10ef12b9618782a095c712f408147318d721ee43984ae1828a023c0384adf876611c256ec60315b12b6e300861e95b3176c30f4ad793621f4a56ac55900092b4e144827700e12b461b48674959f176c5654acd889e01c2565c5e9080d05f614782ed054105ee0bd806102f92b2622a847e958f0f6c03e83d6958b02dc24c82a30c6611a2561c65105b12b064d282a0957f231c0d2896a84eb182413a8624957b1f643b8c7cd0ee12aee31d835b05792ae64398ab785d628f24ccc5db13312ad610682e095671a0c4434ab1898611e23adc75b07f12abe14a834505b51b7618e82e28d3f1a7c36e4aad8d062132555c2ef11c52aa64b28309114929561768a54954f0db41b78070954b0d6c47e4aa3841a0b9a550c5ad14d129361b18a4c953f140c54ec3270cc12a6e1b682e0953316a43224a9789fa198254ac503076211ea549c2c710952a4627e8a8f86721982546ca6307712a2e34189769513140c543c3330cc12a1618082ed11292a0e1b4836b00e12a064f0846894ff0a341524a7d841a08ca53dc301060a22b253cc55b080d29de4f082a694eb0cc43304a73883a0ee2538c33714df06d415846d98fae1b62536c3b10bc615d2333c3370bd6199a51dca3b108d29ae2e284c30cb929a613d85eb0c4d299e2a3854f028a05da532c65d0aa62662531c41f083a1972530c4a10c89297e251864494bb178c32e4a5b8be2197252cc6050ce9295e2b4879d0d3a1c6414682a694ab0d141c04a5384ea01c24dcc9b90afd29462f385748fb71efc3ed4a4f934a15a2526c36500e1292e3ce87bf0ee52926127814300e1291e40089ae948b1a7438c46df8d461b7a383c7bf0e0d09ce13980708f331f5c3cc4a43866228f2520c31109b2044a51bc5f1146d28fe22a8468947b17ac32f4a3b8aa2212251cc551118928de198865e946b0c4426f8658946706ec0fc46cf8fa21b3a518c823000928be164884a945b1fe40024a2b898611c2514c5f10cbd28961818a25053e289e4c587368feb1fd40024a2586060e02511c5f10cc9288622583f0943f203c4938070943b112c2a74a1b9002001250cc2c710651e6e3e6879a942f1ff40024a15865a1982509c2850c4927b62ef89ec9423164c3224a0f868a26d2506c2bf141726c437a4a098292040a503c41d076d2816131889a9407038c38fc71f0fc21b0a500c05d07f21ad44ffc7d10eb527f624f89fb89ee11d24fcc59f0c8927c624f89f093ef140c33049f58bc6197a4f9c3430a1e19da4f8c4f508e91e4e3ca87928f4f1f343d347298d461ca24f7c0eb05b51f7e3f087de8e471f34391499d8702267423549ed8bde101a4f5c5e7050208ec04386268e3b1a8c38e49e9857e15e424049e78c2a152a4f2c0e50e2b1c544f1c7d70d8927863ba871a8f831f0431a46a780ba00ec35987cf0d4d277e07c82e293bb02fc15849db863e0ac24ecc08d03f1275e027823a8d7b1d3c34bc05d0d2e1af24eac19d0541274e18789d183560a824e7c2c910f927361cb84689397096c31349c9834a0a824e3c28f0cb20a8c4e2c6990fb11dd634f877493870a3c15149c1890e119c22a8916937f009c04a4189847608dc0c482188fab1f5c3ea49bd88a2152a4ddc63f034207342b2857d13731e5c4dbc7e10f4526d631f8263039a0e0415d89b38e6a26c63f0871e935f155400249ad831615724d5c7cd0e711ac6000805d0d161f4435a404d8226044402680ef0d621a3e000868d8d1e1a324d4c2a1134f15944d2c71913471efc3ce49a1851a0a8a39dc6a30e75267e27684ff080d267639b899b8fae1dba4ccc4e909f2101a4cbc06100c60dc24cac0a10561264e00083f90d1a1f2c3ae499189ea197238bc32d0cbd1a6634c8716931f114414386248d2b000434b8694931b1c7c15e498b8fae1c52385c05d04d61acc3e7870a931305c40b58070930f182433a4985839a15f24c1c641019e1244240498189e21414203497f81a614541a7847f0c660af24bec3b108e1) (q (ReplayFast.packedGroup 6 0x31460d78568989f293c1534c4d8aaa1ea2625c799180d31260db87a8988f128c58144c588ae13142334c458c722562621c3a1140131062ac8a30987f15545184c3d8ad21e843cf871d0eea0a943198afc986f258461b8956987723b42034c3995ce1c545804c3788aa306261ac69d03e12e4e0ce8b9298671c6c3ba8afc9863006c00c80e48df71bec0f84c2f867619823a6c74d05220efc152857b185b1bbc38c4c2b86a60d5434d4c278b1a159260acc150ded2c5e05884d3184e2c5a60bcc1707b530a63d08568984f1b144cd8b068bdf17bc2ef8c259176101a611c39b07bd30860b2815910cd307e22a8497161e11fc60ec7790d85306e0db8a1a9833125c05884d308cd305e3a98c158f3215a2609c3ef18230e5c2b44c0f898a133c3b1456f8ade1972606c1b50f29302e34d874d0781302631f81cd0b1a15fa295c0cf08aa125c389871b0ef21b2c3ba87b50a56119a603c591180b0e6c2b44c038fa20a92600c02f02c603a25ffc641091a033c5fb82bf01ca07841174bfd8402061a5fdc02903d92fe62fc89ba97ef123422a80cf08ce0434071409f88b2031c04f4bf5913e2b2a5f9c2eb0cc12fc622c846697df0e6c2c8856c97db02dc1514beb8dda1b225f4c5590f292f2e2c88bca932b063c4ca4be786b618ec14a8abb05762f7e0e48bde97cb0d0c33b4be38fb627cc3da4b7386ae2dca5f0c1fd0d612f7e0e28b2097bb06842b24bdb83422cea5ecc0e50e3e2aea5ebc1c5032207b235ec42d0d7a0e4a5eacbd510a60bbc42b4bd585e20c1c44a46bb84021aea5e9c5950c892f460d081f0979f18ec15d4b73852a07240fe82bb0c520b625aec87f10f61ac2507c907125a205435849ff88a2153a407c4510c4d202e34b878e8fc3147426047d7851a1f2415187d193161c82148c29105261a3a3e7c423083e11e23e5c851034a21a23e4c28d05791f1e14682ba8f8b08343c647c3846e177420347bf841a286a3dcc295141d1ed632089fe8f5f205c00247a9904e00123cac7eb00091e3640780048f07204c002477f903600123b5c82b00091da63f880048ec3201400247339016101a1e4c43507910f1621a83c4878f10d41e343c3901600121c9c42d07250f0621683c0877f10b41df439387260f0a1e0c39307810efe1c983be8dab1ccc36a46ad8e661ab21fcc78d07f101763c6805c80031ee400047458f721d1222fc7cb08bd1d363e5874c8eb71f443ad468b8fa21a2a3a0c7d10e811a863e786a08e931f3c3da473d8f9e1d2209fc73d027d005639e80148dff1cf437f47098e7a1c22371c7d70dc51aee3eb86ba8e5b1f5c39646b38f2a1aca3abc7950efd1d563ca87568d7f1efc35f46918f7e1a42377c7bf0f511bb63df875489731f8425c41878fc2061a04fc7e1013d18d63e286348dd71f1c31a46e58f9218d2371c7c30c6916e63d785b889731e0c25c445f8ed2117a370c76b08bd0fe63b083f8830f1bac0c346bf8dde061a35dc6ed030d04fe372813e8d6f1b8409f46b38dc604fa04fc6bf013d017635d805c8d431acc02e469b8d6e017200ac6a100291a4634d801480031a440004b5b96c62dca590c01b164125fe320897e9383128c4e04b17892a2c5a507c2ef141d26ee2c689ba8d4f006435349ff891a27fa55dc2951575074e00e81d288bf0e5422f45ff886217fa1d4c3910751146e217851a87570e441d543a787220e9a01dc019007500e600c8038806f006401b43c3803e0f0a1e0c01f07810efe00f83be887f10ac21f4ae188722d72229c43715c100fe010803e8083008402041d78866114a011c02303ad076601181d88a4b10dc2924523886e148a308c4390c212b8e1298b5a822f045c57149ff88aa033c23f46b98d72017228cc51907f227fc3c34bcd819e2362345c68b00012f2e1cd83da979307340f64bc7839a17e42be4bc5934615b25e1c2db14931c4c395c7e10e55023e0478a48978326bc47a4bbf8fb219625dec51d0ced2eee062812897730a041388070976f270c5dac7130f831f843e04bb381ea1a36000868d0da12ec625d8676975f29141514bad8846109411b47a38fc21e8c2bd4bab8b7619ca5d4c6030ce92e9e41781a5108d2e9630285869747105c2118622974316ec33a4b9f86220be442b4b9d86ce0b825cdc6050c411b9e373805c95f72bec1da85748e63154440f46e78d661f3c373436186c21cc402e46b98f721ae25ccc55111bd2e5e2a888dc972b063c0fc4b93834a229a5c8c28d15e52e3e25e82e2971b17b43114b8b862e0d9c1c74b898b2e18143124b87829a0e3a286c1050a192e1605c8b489707180c2ee862297030a9437d81ea96ff1bec1524b7d84b6188a5bdc3970ae92d560e18b5496f311542334b77887210d42c34b75903e00125b9c6250c4e108c2dd840696e3154447a4b6f86862bca4d4cb2d13512db60d5819d11112dae01180250b0d2da61b3831905c60e3c07c8ad285070a344ea4273850609ca5b3cb5f11e92d960d5884696c710e4219862496c311542404b5f8aa223da5aec5510aa618425adc5c1042d2d6614782f9054d2d5e22d851108f91a263e7868900011d0e3e5874296ab0d0c15d4b53819e03925a8c0c701c91aae3e586aa969f17a432e4b4d8c8225725a5c9b70de92d2615189e108cd2d1e18288fc8ec71d8c1fc4b4585461c540704b43892e) (ReplayFast.packedGroup 6 0x34664cd877a952b2ffc46e80a11a32234441a80b7015e235c42b84a11529346661988df18d7163c4f64c33972e2ffe06b88db0c8a0b24162883510ee22c42c888d10942236446b8b99816e14ac58f49ed859221da30ec4f1080d046e3ab871a81af035c16288b1059221dc4f68331112a0674199885705d6046c46b88350c3a1c64383871b0eea1b2c38989b1051a02dc46c8cb714d62ffa4f6c0d70236235c41a82c910ee0b14458861d0e361dd405b8661098632dc46c461d816e31ac58f89ed11b9046e24f864501ae13d432e8661071a187206bc11b01ae235c4ccc49f0c89035e08d86450946234441a848711b2115468c88cd0c82033c06b88dd18660e6c4cc88e506a22e6445887c915fa2eae3ba87269733191425188d1106a121c46c8455058e21dc01a8cc701622a5c42b499991aa198427c84e90a6e2eac20340d7973234cc25188d11a32171446c89990b16035a699c11b0c8934be59588949a4702dc3eb4b2b84c62f6a525ca4b08c926662f188dc81af122c1de863d08aa0e6c59585630f2e1e7c3bc875509020f6c06b8834823734642f188dd0236235c4cc8d2f066e348c4584d2f93320bac08d88d711ba34642e288cd112a34cc3d0871d1a6a22c416388770342098c59d8d2e9a6b06ac6934d33912a1624578839b11a216bc5ee88769333198468c88d5133134c60d582a88237190c68c811b0b5e34c420f83b69a6313d4238411b823620d268ec5e1080d046e27a866102362f1615689f0823721dc46e88b1034a13d432185891a321714175811b0676215c057847105520e5c5e28718823713d43218d19067a046c30ec61d0a9d046e08d89f09a3334644c888d69a33197c68c88dd119a347469888b1058e0cdc43b88950342098c2ca88df15da1bdc2d48799180e2342698cd230cbd34be2ca88de987b02dc61e4d239a46162417581a50b522344696c39b1a5715a4694c7a10e3a349e14682a09a4b05142924d238b5621da68ec8dd0cbe347452f88d09a4305642338d1f8ede038a68ec8d9106a30ce245839b08aa30cc42b80b102b228fc68dc7770d46308a619c2eb06720cec4588895035630ca68cc8d514c930ce6198ae69a2f197c33085e1133d345632f85db133e1982689c47f183a038a4cfc8d5133d34460ad80e299b30ef466c4d0f8bc60d0c1a888e514ba197c5d883390556142420ec41d0ae91eae3ab87aa9a1b1ce41c049ed8cc2197c27489ec9a17164401a89e383e2278c0734a07940e11d2531ca63076d335e66b867293db23544f649ab935607ba684c9b70afd341e27a86609a07125c6814d05860a0bcc4584d03851a02dc5938d0193c20a8a67fc1651685095e12a82570ce933f6315845508b215fc345874b077d004e0598cef01d21b144c5899b054a004c57e4cfb835e0a92677c00b001a33ba67ccab50f5133de3ed8cbf0f6933d631d80b919e1294e1438a52878f19142ca85a9078d33ce01586b099e30c0c1a887d6958b262c4cd8ac499df2a041524c23819e038a5beccef016216242ca85ab0b52167c4b9888f124225b424c8035073618fc0e68c3d11922df466082c511f52df636186c50d9226dc3cc869d0dda15f42b181ef184617e42e28b7c987b069461e4cef99de167c4b64cef92ca16ac4478b170b522482676c1cd15e61604675c6ef0e4933a61db847099cf11142a74ce585d60e3a671c4e70a3a1522670c029015a03a266fc5c917b9337622d845d1325145e3ae85170d35033606680c90d61336e14b82990d1533662c7863f039a15fc3d687ab0e521d5c579863308f92e36140844917191836306867499af17e42bd4cd5836a1e32669c9d5033a334638c869d15d5333e13f8ccd865e0e3a665c5cf17b9332631e8a38998f11a4662c76f01c906fe0df8a509987112c251854e998302c40ac8b00997f1d5c3934cbd914a0cbc4334cbb90aa0cbc4494a3f891a28fa65cc6ed0ee532de2468b78996b03b40a78110996706d450d4cb1892e2c9a657c35906ae1a6a656c7d90ee211aa655c55113af15545ba427d84fa275a654c45908d104be09780e495f30a5457c4c87852a032c6434ca78c0619ca652c79919470e940d3856899430bcc17c88b28e230a54579426d8e2209b22eac5d50f630fe43d84c9f8d9e03d264ec45708c9291e52388f4993720a44878a009933055406580e68ebf00d41ed44e38ebe138a64bc32b0652214a64acc3118ba2802649c2bb17be0af2648c1610d35308e21d844b124200d46114c8f8052069c0f84c8d8c5e194c32a84e50ec5322e1d085d69913092c15f4c8786b20af249fc93f080d32164a485511295320e49384069597178c5654c8184ca07c263fc5e9187531f6222854a98f700bc0ab80e8959724cc5654c798bc6230a63bc5e3114d31d62f1886898e7096c1c74c71851e2fb2637c50f0ce531b61af835d0d6931ae175833115ce067444a4c69805e05840744c67820a0302265c4ad08ce13942654c65803600640734c63865a0ce442c4c61866e0ce44294c5f881e11aa3c2c75b09cb119c206846889971a4c3c284e48973115c07884cb095a12e262ec395072211a2256c457095a119a59ac0b71669316e35086b50e7e1a2c22c846708d210341d446e78dce059a62cc3950f81315e440840698ab1bbc2bd43ef87de0fa4046803e98a7121c23484551109))) (q (q (ReplayFast.packedGroup 6 0x2b3a6c8c2fb05b5363e0ce88311152226c45181cd119d1cce3998004943b127450e4bab97560afa4eec33513b93636344873f074d2b463078ad094af11d423880a1072e295a122c5eb1321090612282410af9362e345870c9b13066c3474d878bd60cf26c2c5050bd219926bfc16f1afd360e39e87649aff05a403843b588420ed2566cb891aa22b326bec5db0cbd35463028673029619d2470c0d711c103ee07d84c093db053407447fb84f6188206bc7fb10ee035c47189ed1b060b2446649ed9aa227b44664d5181ae238c34188db1afa35443fd883511a6236432080cf091a11546bf88b1051a02dc6918bed19de0d341a787130e361de4365877516c2038c57e8161079a1a9a6a8c8d91aa2035c47187fb10ee27b44668d83106a0b1c4588d811af9354606b88e313da354446649ed8ff627b26becd7d11ad360e1638d049b031234067828d016e27945f64d7f8ff60b1c43b4d7d893e1fec43b8d7b8b5619126bcc6a301cd30ce1de8482942f1e1c28d46b18392071435847fb8ff6285a5d5c1df01c92986238854f082a0eda3fec0cf051a351c5d582be8ff71fec46687fd1865234637187a48ffb0a3446881cd0c7e15dc41a81db01ae238c3fe85a911b20f240678089057e236c39084911336351c53048d1839a20d4468858f119e23626acc39d08d1233e31f80cf09260ef446784810c660afc675857e919f18fc6ac47fb906a076c06b88e30ffa19fc34188e511b61fec46b88cf090e128c46888d9078a190446e88df039a163c1de8d6d1ab335643be48dd8b2a35ca467c7fb11ae20d432285a90b3e165446888dd11be236431f839b09320ef45cb8d6c8ff7035c471868311b620d43fd88cf11a6127c6a7864511a216242cf8595006a237446f863f039a236406783bd0afe1eb43948d61058135de22a89829aeb336c35a40898946112c1f8803f0112022c661854d09762d6a6b9c60514b2161c2ac8255004535c631984809adf171c0ca89929adb18fc06783bd16c1285e50b88de9ad71e642b14d6983de282c1604d67814e02d43454d65893e27ec1654d6381461a3a4fdc0bf13f535861a7834d0e521bfc0f681ef034e06541348b210d6a357e66d82be9abb15540ec4d5b8c7e073457583cd0afd3566377857e9aaf1bbc3b94cd78a1e335a6aac49301cd354e0578159131b26341544d518d06236a6a7c4a11531353635a869b0d160a4405282a2987b0e6c61e4d4b8bf2070c2c14d498986119a6a3c455016e2c9a6a2c59d0b0d32e665c83de94570e5c5154af1872e2bc2297c52f01cd285e2ac8a169a871eac2414d2f8b1a2612501ca030f911abe2fa866480971a84357804a9a2f115423e4d1587ae15ec4db8750933b13b423a461d8bd614b619b865e81af23644ce82c711620a3430e852d119a035c46d883502ca12440678d3f1a2e235c44a8d15067a140c52e865d11ba17a40d582a10e361b2c07180a108ea11e425083b69a1f1e8c3cb4c39816e30e2128c6270c3e09443084c7b815e1b32613c6270c3e0944570499f834a309a4cec8770a5a0b2c4ce88dd0a5a233406b88db106a31ec2d4859511a2237c24d8d0f133e17142f58d2e98f731ec687c2eb0a5a233446a865f0cc2176c2f485eb080e13c45ea4c7b8c8a121c4ce88dd0a5a233406b88db106a059463d85c50bd6225413181a11676237c68788e50c0a19d433983430296143c1c0837111b21cd412b8641019e1de42c383bb0905343e34088da98f71914243899d11ba267e41a852d119a197432f83370672225442b82630342267c1a1835111ca19d42fc860511be18fc0e6858d15da2d2c2be499f8a5a233406b88db02ca233c46983810e6a1cdc39c89b113361b1c37c8ce115da237c2ab899f11ae02c460c8c7b0c6618ac649499d8a5a233406b88db106a05942cf85e313ea0bac19b83390556225442b857504c6154c1cb864514ba121c261899f11ae343c058899c972f162c5cb4d17851a187429688cd01ae236c0b280cf1a7e235c68b833b10ae02bc6a0cb3701c534fe14680b70a562fb230ec52d119a0bac1818a8510ae197c2f0861c94b70bac52d4a6194c2235a69ec3a90e8f1a543a349c9851a272269dc79917b934e62508b1a9a6f1dbc587461d91aa19842fa861c9a67108c3304c6b94b632da296cc6b11b2035c46d8835092214b42c485ab0b3e16a42ca887711ba234446f8035077a345446b845507360f6c3a88779130531ae41a852d01ae236c175832d06660cc44588857112a02bc2d5859f0b5221dc5b688d105521c543664b978ef61df43cc86ed0dde15a41ed81df0afd2a562fc867294b7130c330452d91b214b446f82c910ee20d43228487058a22c40678a9511ae1284468803514b631ac0578a8710ad296e07286c51316296a54ac0d711b602dc2958a5b963e2e5a296c8d913da14b441a82c51162035c53088d7016e073431f828d11b6033c29582bf054a2c7c390819d11ba266c44a8cb70986296a296c2c511620a3454a80d711b62344164883510ee073401a852d11b1346615f871f01c914b624d863f077a033c15f87250e4e1bb4365875707ba039c296848298d7140c41a80af10ad2ffe22a84671a3211f254acbff152a30ce16288b097ff30cc46f8c6b11a12a5654a828d17fe237406b88db106a191425088d711b214ac5f682eb13e9) (ReplayFast.packedGroup 6 0x15cc1f283b680df073415c406d852a2f3a032c31b0cbd008e49d806d03b610d42008403086610e401189331596179c706859f0aa2227c49b81cd00ca250c08b88bb033a0c3c14686250542096c38c869d03d6163c33e8913011224ba032c06f00ca10cc21b84390cf218941c3828a822f19fc46a402380da171408b81f30045235616288ec83e716542d48913126e227c46a81f3058a098c47648d5913e22ec720899e83e72f6c44f4023913e06840ed85c5086610e4312825b00462cec49b402380de2ddc2ac8022822f01b420085eb1c02045c2e281f287f706940f643c3877a26e458e41f39c6a0f0c0f982c5117507ce71a8401080610cc1fd84390cfe23b413f862503e60c4443088d5086610dc0b986430a99235633e892e878719fc47641f3933e1e8438e89c880db2204036827b127616ac5b14117926e15641e1406d910224ec03685ab03e62d8a036c89f00da100c1fd85f70aaa0f0a036ce3b126e38e42008403159601b446a811711da171449388bb058e24ea5fbc1591365249e17781ab124e34a42b24117886610e4721406d8b8a045c5fb88bb05ce01b40d883c297ef10cc21c8bf711da390e50985ab12752fde0d589270aca1e8438e83011a4d249e0d584330872162450988ed1c6a0c0441f892b051a349c1a88de8822f171421a8401080610cc1fd82eb06420c9c45d88610356349c38d87190d961dd438389a30ad615946ec893b072e16244898b6307d2128412d883f1256249c5fb822e80db01b415881170cc139060d087a10dfe2bac01a883e9c7f06841318aec9c7716645bb4e3980de100c71c818d042d38e671d8e389c7b0a6406382be9c7708341e14e3980de100c0c682189c6f06944cf89a502f92b060d28ac1133d38d621c84370ce6250a719c4a3078938c609c80e29c5f252405b88469c5b2ee42f682368583282c57642b9858218b415c4d6b9ad61bda715c71501c538a631c88be98571e644cf474d8c6e07c4647802f0e9a30aa68ec0b71095014e1918ab500a6000c68e814717713476106832305cd2a8e14687da80a7014c1068323031608c2029caa300a529e62fa8d1c80a7014c53c47c3846e17b43e14e278cfa223a699cd330cbd049e09181270106015a5e7c35b179d389638a82a895470c8c07e8aa29c4702dc2334bf1814e2fc21b1c36305c9388620a84729c3f167c2ba86270c8a10541f181d69c3b189420c862097870bf40d58bc29c3703f409241b7836e0ac270cc5db0cc5385e0b1802f01cd1eee02e87ba842b0d8c10a82e095ff266c57f4b598c9a2d644e2865883eb07d43104e1581fa0b8a709c5bf05c1384627886609c1f0d444b74ad18b0e156456880229c1b17942ec893e9a1b1c7c15e46f98df23432702c33505612f462c88bd09ac3039c38f82c09ab7073431f80351ac23812588c1a5051a18fc0e682bf0e421c943cc869d0dde356c2b443f38b1a069434e89a3133e15a42e283970c4e0fcc12d8b109c1316347044e0b8c121882704c63f039a2c7c703cc2d0afd38160e6863f006a1ca437f8af305822bac0f78297034e09a41308b209c071ddc3d08469132a15a2700c5ed0bba24fa6ffc4d3017211542448b489bfb19142d582ca9bf713b432e44cb98ba132a67ec39519f934860588d20887b00c421e409f814e027a62dcc5d18b5132e21784ca9ab7163c6ad47fd89221ff2669c28d19a52fde0588bf69aeb00646ba443d893610f26e2c3911b8936e62498db88d63007435840cd80360332676c63f19d933be05d8cee8a2f10bc28b4cf18c7633c225cc65509711e8e31e87a29b7b124c6de4d8d872236326a9c3031aa533e61918cf899bb0e5466e4c9b9282326a5aec7ef16b935b62458d6c9a8f125c6a340898b5202221e3c025078d2ff614d8bfc813f0a6404f4b1d8b162c7213ec32f04f932ee27387e08d7b007c35e4bf58bd62fd264bcc97197531de2f58c769bf3227c2034df79276101a1e4c025079137d619689f49aeb00bc0148d7498070a3405b8c03057d37ce3ed8df18e521b92690c4df1a4137be3478cae9aaf11541de848b073615fc6ab84689bdb1bfc0f5443d887a058c1ee8beb97d6039a6f5c9b71b9537a63e887da9bcf0bb41a287d69bcb178432f4de3819e1244688479d8f3a19626f0c3210cc1377e0e68dde98a30e7c6284ddf8b1e233a6eec4931a81376e4a184069bb3162c2b24dd78a2633da6eacc4112e1374e1cd8468878b00941e24665864e199265cccb908c937461998dcf8a0a198a6e6c0b11615372e2c5857e9b93162c3e64dc7887a0f7a6e2c399073e264a6dec58b073635b46de85689b4b189c6d286249b8714a432c46eb89021d5c3754dc188aa137c0588abc9b5f0ffc6d74dbf876e2ba229ec53d0a7602526dec7570f3d36ee2bd848318df17e46374db98c7e0ef40678d430af536de18781ab054d36d6432832f1145281e0a5852288ef281c23b4db3804e0fb26d8c15f105936be20285089b5b318c3304dab86420b8a6d4c41f0771369e1b489869b4b16ec3084da19b42368c4a384911289368e24b848d12a5368642088450912210a6cfc6b90da6280407a865305b53676059802b01d1366e26f8cb6987b12642c88c3c9b3302e405788409b2f0c4418188fa9b2b262c3ea82a11b2718c432c486190c2101a5e1c28f0c9a2f0c5724acf9276)) (q (ReplayFast.packedGroup 6 0x3ac412a8be89bf3190442145df8bbe37e2762c3250cbd18ae428862b10e53b0e32e8dfb1d113b0673786609d7f2c4c6034ebd835625aa75dc61f0126188275cc4f31bed3ade2f0840694d729ac2b1459b8b36297a75ac3431d6717e428786789d63210c31e88489d5f18ec47e4ead89e2376a755c63b109d3aa633f89769d4f1a044b14ea591ee3a8e2ac8a1a9d43259c74fc68312f53a7634089529c831984699865f10e239044574e9b8d0221126e7c5f51b9d3a662f08df699430a746504e939c1a380447d82ed1d253a5e4ad82f911b13a564a782f911ad235646a89609d2733e44714e7b91de0c144a74c4191de0bb446b425584aa310473d4e9189e214146fb4e8f8bca37da4ebc9d712d13a3634189529d1726942b54e8989fe101a41fc4610e2a20fa1d6c3ad080d3a1e4d1856a988309546204e8589da376a710ce210a9d3a0e17b886e9d030bac1868a2911410ece1d984790a02101a1d9c3b3080d39fe27f8e7d8c06101a2f9c3b30be615d273dc63f12e139e63308d3309da37da73bc4e91bed39d630285970c3d29962f18a649cdb2a2c4b14c7f8bb631fa732c4ff09da154c6fb4e5b8c1201c272ac0f90a4538ee4b68c3d129d34a64f086c0996319842f084f1190524ce490862d947a226a315c4f10bc2315a2cec13901cd164e726889684ab164c736862b016e18b44998bed0e361dd412a8cb10b3a34a212ac59304aa167431689331cda2fb438d87751a5318ac732863f0d82396c2a88e628b3b16bc72a864484ab34a42c9852712662ddc164862d1cda2fb4315871b0eea306405b84971692130c12a84a50b3909562d786450c7e38e471d8e5b0cc20c9c3028a591aa22dac5298371171209541f08d449ce71a0c4a74e71867634cc32f86610bc239be27884068b27395c2c98487126618ac3168e6d016e2fb438d87751ce22c9c7374e719cda39642c98e551cca30f47314e6f9cda02dc2c984870c5a24cc5f6871b0eea18ac5a484c3053a0b2c60c8e39150e38ea736cd291cd719044a24e618c7e258272ac4a31ca924de33083830ced164e69489330c5618b43228e6111062fb431f871b11161dd449b86c10b2539863228d291cde2f4c7368e6b187a16a47304e6f942239a2736c63f12951b0624c86c09a5334a473682c91c8539b65bb89330c5a39b432184a1078a399472b8e69006a39647318591034a0a8438c869d03da2e960e18ba49cdb2f4c7344e6b8c7e25a2734c63f1cb5398631f891c9caf19044424d299a5239843418e569bfb247424989569a530dd45bb8933053a18b47308e570a4e05946fe84870c86128471c863f078a396472d8a590c0a35445b586731a8a294c29181d50c4213b41b885c50bd619841938d291c7602bc1518b390e32268c73181ab0ad63994733c3d50ac9399632089169cc719044aa4e6186ea1cce14e82ca88db11b443e858b111511b62c8858d1239062e52e85e309fe13b423685750316154c39946bf838e1afa72fc4ed1371397627a89b89cb719044ab4e598aa2155431f8b749caf395c2cec63f0c82167272bc49f1cab19044a9459d8c8a16744ab4e53867627da728cb6d172621ca727c5530e29391e02987689c5b154c6ed498180a61daa011c023130135fe0118e2c84e7008c1394a79804629e23e1c0230f85014e0118052959b008c5664bb9804635fa529c02314a509be011826e880f008c203408f8046023a553c023154d2a0e0118a8296d3008c5b44b4d80462ee2569c02315a529960118a64949b008c5264071804601c24c4c02313112ade0118053000924ce5a682c9156e38341758d330cc2391c44b863f061a23dc42c84f11265391e17586611a660c0418188530c7e13c445485571bf12ade5a682c9053a2adc7238ca191c20bb465088fa9c9b008c0298a1a9c9725cc18288f69c8f008c5a682c9156e38040298e471c93008c02987a89c8f0c1450d4e458c7e23da721c64111e1390627885e11bb52f3e4ba85590ed52d36175863b053a2f3c1658b4d1c6a390417c830f11c20d9c31f86751152182c3078559042e2e72720c63b1c6a22b431f82f512e623841b38a589c6b22bc187897a969b2f3c5a688e105f238e25a6c29d059618ec71a8367169938d61758e350cea2ad431f860516e938ee32088649c7319044ad4e3585d62ad431d876a9c1b29ec47d830f112d38066cb886f060a21625a3cb4712f52f3e55b8bcf11c20bd4694c64111452f3e175829d0596197c699866116ee0d9c0118ba11762101a5bbc63b16992d8e3308d330cbe2a5c27488610bc2214a565c02310e2014c3b54a63816e2c3a4edc4ed09fe37da4dcca6308e1250e32f85eb10e524ee24b84991231164e2ce8593111124de2ce859b10f924ce2ab8c3a925f245c4a28c3d12a924ae470892790da22ac489c02300a628c2476c171025123562ac87ae9177126448f489f98ee179c4564881929a21b4281897683c30784073483f929e21bc28084ef127d1c5628184ed09fe2182360c39b15f91aae2d589708ccb033c69140bd877a11f2000c0010d8202f22b9c6b1057d10e619c89f6886f039438a8b1e88670c945144023907e24ec01184330872187c2d585950b52220449b89131bbe24aa21ac455172e11f2201c19d0551100627e8664807300e4355869a87cb063c70241f3817e276a08bc47908ea) (ReplayFast.packedGroup 6 0x30545764b6385d60c0c1808b629ef31784793c4e910c13b9e71d882c9c93215471dc4fd153929ee06a8f951dce19fc4268a7b111d30d66ef897294f711844908e3b0aa20a741ba8973186a29ec7008e491a0930d64ad83bd0b1e118471d859f006a123461a818f033a22b45288397158a3c7261ac03515ce30e438c837f18693b9e06a867f12b61154426893d121a209444788c91f2a248424c803506a2377c06789730aa225b42c8839b198e02c405380b510de35a407386c50d463c9c701831f01ad35a60a981610d6235a41308f791dce32427bcc6b10d6a3de40f64f9997a625ca7cbc2951be53e5625183c701113e4e6ef88be96eb2dd44354c9182a632420e9c2d9030a074a611cc2311253e4601a81ee9853189431385db0c21005602381ad005600546144f8f85e63e36185892a9f0f0e6c39687991f0e0b627c5c4f90cb93e261e48a209f0f2c7411185689f0b0c846abc6610cbe13a45674a218b5a288205ec455091602f23d5c58b1aad160624583bd16c21eac2c04f8390ee0c7c4284bdd8b1a2f7276ec4b708b203da06ac46106ea1d9c34088c101aa221c163896281ab1a044b1868106ea211423087671182035476e88a504c60bac33f896506420ce406b886717ee254a7c0c1610d693b7619b8edc81ab1a0406a8f810342257c33f89f512c93e0634088a50cfe28f44b24f7d831a08ca0f0c7210d8a078415c40d586ea118434080d51db93dce2e3856494f32ad4516420f852a238208ec11d09e2008c53c820f04712bee2f3859f15f53cde4348f37114d3d8605a8f609e77014c3ca4c498bce189a611cf3b10a92eb636c86c49747392443744cb98920ac206ace9b1ee61a0475380d506a20b1c44380b102b21874452830704c60e0439c86c71b42308c4a94425975a10945d18253031103567538f7306a20b1c34088871ee6219c19c8ea7120e24b474d86571e52098c78489f511b6257c1778295058225845e984871efa05840a980d51f02036455d87210e5a266c4a98ac308aa33dc10184ca9f03121c5ec8f7f819e254a7bec9b312a53de637a86f7136232947bc40d5816a029c06e80d50d620ae450581e89e4b3c94428446388c615aa796cf2d10a13dee00d8019003a35827bcccdb1925012e003804a9d2319846f28e909eef154c4b54f7584c62f427b9c7671ee31a044604f6f86723c1a606cc0d10613d7e1a1834b106a3b6e1908dab0cbe198469984bd1c26101a3b3cf5f0ece3b6a3dfc5e70f7e08ca76dcedb11e539367268e009edb092c2be4c3b8bea30ea3b3cf5f11e620dc4778f471a7e23c2356c6ad0ecd3dae28284f118753d1e1758661147a197c44b8f4718fd3da636786b49ebf3d7c3408edc9ecf070c7b2c02703f13d8601480e89ebf3d7c7ab4f45864e3d127afc6811ec2211417583511ebd289e131819d0702289c1544f6388ae116407a4f618d023a9c4228f631ec20d0c1a580d71eb719846998f5a9ec73c2446d834b108a3d867808f5f8cca254a794cf2910cd3d762f0821104653d6e5c785089eb30e842354f038cc23c0c32f4aff93162bfa7abc681128d3d5634089649e6b0a4c79a464f8c5e193c2654d018d2a1e3a654c3950722240c57e88389303260445740ab8156340465442c185822bca7a6c5e91e993d4e77688669e9f3c9c39b4e6f9afa34cc7374a8189e2154c64141818302074a1d2c0bb074a2a047a74f5181760e947a789e108d53cd60558f349e9f02ec67d4ca9815632a25cac25b17293d362ed84068f9b163c3e64f4b8ab223da081c2e102060b9a049c0930c413d2645682f31129175e14c86b08817102c2eb4f4789e20c3442c4e4d9c1a3934650414789e231fa081c14702053d163308d330cbe13c47a1c5db19053d0679e8f3f947a224a79ec3390676224a79dc05314593ce66c286610cbe13c42ed8c249e6f014c3bf4f3588b22d22799c1cd00d929f60da8a7c8f63154c62b45d78f62175a744c4ed1d113cc60e68dc89e5f02e44d04f2d9c8e21ca795c58f123d3ca673888a49e4f0a5432886e29e4b1984699865f09e2176c62b4f1f9e3e226a659ccb305613c8e15d82bd01a21ac2790c3a50ad13c7e02987609837306c1584f1d8ea60f6a78dc98111c93c665648483077a245278bc5ad1e2d2ed61478bb49e2313b427f8f109a87372424783bd1a853c5e22783f096eb22a40298b749e2b16346654f138aaa1e0a788c553080d3c3e19d82329e1b117404b84809e170bc4176885494970e6c5258568976b2ed40be4f09864e3c1e32f8f058cc234cc781c5db1cdd3c061758301147a22925cbc39b172d3bfe33e89729d5b176c7564baf9316266c5d74efd8ca20a3c3e04efb8a0a376a77cc86b077a217277bc01b003e120a77ac5e918493bce181885296f3134c05c8b789de319343e04eef9dd6236a776c8a51dd7014c3d74c0b885a302a774c01b003e2d844084ee7832a1a3a772c0530f193b8e53d88c90612224a682cd0519422322770c3050f513b7e32f89769dbb19fc4b24edb8cfa23ea76cce4911593b5e02987829dab06c45184ed3924618e448b4c45988a25e2714c2551c52232a01bc3db158e00da768c557080d3b3e2278b889d9b259c31c89529d9725ec31c895a8ff716643fd4ec9915617b42ee8df68127024c0eb4ec785d60c14180897717d328f4455425584aa)))) (q (q (q (ReplayFast.packedGroup 6 0x336c3714d05864e0c9442947bf84f61efa00ac0ad0029292e2c58a4a8097006402543c38c7a0f0a5bcc63f1a5d12262448b7899eb16446ad47bf83761efa670c6411be500561cf80148f9b18f43e64bb584aa2ed22c0c63d0b01012e03a804a999318f478c4cbf8c7a350a1e1c58b0785280e12a8a028ffb19043fe47d784aa1f5a08ec33b02390a4e19d8e9081570a4c0554c91953e3d12645c6411e6118ae211862a98d313cc71046658c8219925fbc2f117ed314e0d28b3a981709546f34b118b1e2c423d5c63d0f55300e12a8c0296b30be45ac4b0984aa332257bc2551a452b6e19d8dce952f0c947ae40bd8c7a02f253ec01f181529ee01e8f1694d718f46e44a4f863a29f23e4c2550f911f1e12a87c6944f0dd4682489f8abe227a1e3ce33078d270621083b690ef0a4c151474d82b202c4071462d96ea237a2cdc3091f1d102e796887682a303540a88a65081513763ed8cbf1ad9054626e80d50816054433482c7118625545b188471c1e199226ec0d5081613745b1862d0b360e6c3a68499016e2684327871b0e321dd44d1846b098619742e285eb0ad606ac45149338bd63b123a6c0d50b362d8c42184550c9e02e44168f071c760cec06b88310ca206ac5da464f891626844f08b088c5b035420581510b5613745b1862d167a193c41d462d8b160e6c3168499016e2b14390877b1dd20d441468d6d1a4634ac15d80ab125224140d7819b03a21a3c5908c9100622ce2316c39b0b16210c69583bd091606ac41885eb04f629a4310843b0bf234522cdc0d50b362d8c32784a3163618b44ab459b9092166c41d46d39c76219226ec0d50816054426e874d058e20cc45f8351019e11543d988551c761b4a3d9c49902b202c468f8b088e9b0b1c45b859b11891b4e06b86511f2d137606a840b02a21b4c26e82c7167a22da26ec0d50932137445f80cf1ada1e043bd872913362aec58480d701623922384c5bd0ab91b4e50c81508d5f171458e440b81aa0544293867f109a256c22a866b06a20a342058df28cd70b1c464464f922e18b61a8866489bb0b1c0a8440b851a0d4467b828d016e123406787db19ea1c844cd864e86ab054c7c04353851a2fb2102c48b1611054606a8a7b14ca05420eec337145105460a880d514f62224102835310ea02dc0ee871b0eea3e5443e8499161222120eecb63166a2b9c06b81dd1ca10d4e10281511112035453d8f951f3a21f406b8a9110a20d4c5e9888b08da18741788873052a02c40ac834b0ca20e6c00a8f870e6e1c841c08c8700da2aec133825f039e031c5ae435382a2035453d8a9110a208147ca887d111222141cd849902b202c468d8c52840b054441741dd864a3b142b685e10cc213a462b415181aa3e5406a8a7b14ca102c53d81dd02a20d5406b820510ba0d4c44d833b0c590d4e06a8b631236069457387130e5619441a5828f05b20b6c4018911016e289c0fe815302c21ae43698f631769081606a8a7b03ba2d8c0a8840b1236069457387130e560d5406b865106960a3c16c82db0e32268c38d87750d96200c47f8911016e195c0ac80ef01e203b41a98a2504c209a434b86b50f6619ac5e984871382338426e868b040a3252335c1a5123a11b471b85690b6a322a1aac40b01aa29ec0a886571c7621740ac835312660c9444d43538816035453d815103ba246c0d28b6315ce1c6434e871b0d961c4c3bc8803016e11841318a2706a60d54336866b0d5e15dc5e9848718d224bc6058d168d5f0d4c0d2880311fe244405b891d08da323c0f881eb0e9a00bc0e38455091a033423f440b81aa29ec0ee8b6302a202dc24c8c3d006a299420580d7051e2ce40ac886909fa30bc0a880d514f607745b180b7006a126461e846114ca102c06b828f16720564328834b18e21c4c39582d905b605840a989311032229c0fe86b90da624bc7b18df2881738ec7cd8869064a39446a941dd81aa29ec532815101aa29ec0ee88b71f3a035c20582eb05de18b2205cf9d01ae1abc384862d1f3a102c06b46af86720cdc42e889b0817098c5fb891683bb035453d81dd11861abc06b840b1e160bac79c440b81aa1abc06b834b0ca222e445a865709723d044498855081628f225cc03504c6068475f8bd088170e6c2c8803509320dd408280b119820cf436186c50d92086c395899b0f321bb423484b90ac60f7c319840b0b6a0b62357c39b0b22126471d885501623304362899b0f3229ac23541dd9f3a035c0ee82f105d62a5c35741dd9f3a035c1a58a4f052a0d2c0ee8af7152e2b6c773ca3d10a52b6e01a8ada95ef00d419c8c6115b7098c5e886f513621f6c4324a4f9f360ce419b8869114e0564660826315ed1c2654b885c8d5f0bac5ea856d0cc23de432f456d89f21aba0eec35102b2330436186c50d8e26c43cc873900da301c0ee838085832e443e889c882a3035453d815114ca20ec06a8a7b08c2211c5d385910736293c5b182a902fa366477380d682bb098c0d08bdb0582171414a865f0642035a0a8c0d514f6299406a8a7b10663e7441a8f6f105a1874418830704c63d7c41d883d1072211c2c8839b034230544248bd30b2a210c22a82951e9e0e040ae815115b617142b687970f4226c43848f23008e08ba56dc65d09f213a42a08adb080d3e761908f9b8cbe198469985db09d2101a60ac2630342) (ReplayFast.packedGroup 6 0x247c4ac896b118e238414782ed1272208445581ab02fa1c4c39582d9040608046ea81ab02fa1c644d1858b1bb22ed462885d119b915b622a8d2916690a4e0a8896b0e46231c14989590cfe15b44a684f50cc219fc2b78151123e124c1758325064e22ac43681ab015e354c1548719134626442e28e670ad515b62b78151123e19fc22a86c108021ddc38e8ae7031e06ac455827b0bd60c942b68a971c1d1c8e0a88ea70cfe054448f856f12b2124c49c882112161d9c470834b0ca21ec427a8d570cce0bac19c88ab10da056414a80cf13661f6c12f82670e461c9c39786cb15860b6c07380e3040203b404c8cf28f6319fc0a8896b123e15bc4ac894d1aae0ce443680cf0f651d9e33f81511f090dfe43681f39daa07ca149c1511d4e19fc3348151188a0dfc48f856f111a00d44b58959092613d43b388e10696355c3d888c7157e1bec6a9826310da0a4c45547b185d600d43338339115621b40ac86f88ecf19fc0a8891f111a15bc01a895909261d9c4638abf1aa638ec43647678cfe19a40a88c4506fe13d46f044b988f21f3c1db437f82a222344b5891f0cfe15bc4a680d5187a231c6ab8337097222aa0a8c7b102a20d4433f856f0ece0dfc79d8f711d3a1a040678a5d16c6140c433437f86fe1d9c2d3899902a11d9e3d8815106a219fc2b78a611e763104470868111823c04147876719e3254c4af8e710fb6229439081ab1316349a620cf3b08c232447b887678d02254c3b3886694c305447ae867e8ecf033c5b141518f620dfc1a8867f0cd20dd471481510ece29945304b6382b202bc5014a6186ea19a471481510ece22f45b1856f128a252453088631c76238414787db0e42262c396817d1586063c0d581fb114209ec2f58f0e94c302bc0678cf08f630b1c1bf45bf8b7e0b9a31cc95f128e30f4460443385de1be21bfc67f0ade0dfc21988e10f62221431c81511106379c75c47b18cd20dd43d88e2902a229943b38a398bc62816788865c8f6329944fa833706721a044a98867114a098c5fb44338866221431c81511106297427f84ed0f6110ce4f88a391c663e347198f3b08c200d44fa8c9108660bac61086811182219c45280af033a26324f8c32113e90dfe1a8867f0ade19a47ab88e1140a38a40a8837f10fa22dc48d891505da06943408919093e13d4748846d14ad0dfe3348a051c5205441bf88831d72149c7bc437f940a00d41bf8f3b0d0223044af81a50df6354c1318f288ecf1d9c45e437f8cd2281471481510ca23d5c1bf849f09ea27c40a68a608df706942c886fb1e8127c632886691c5205441bf849f09ea3884249803518820bb414789f101422ce2620c4f506ea230c5f986610df23cf4122833c86ff00d41ba88bd12922514492890318820a3c0d285911e82124c389871b0e321cac365869d05b207c40f6823f04d20dfc0c28d9d019a039a7a0c1a502f93b4e7a088549c43255445f81a50b223882502ced31f1e21f448b8f8d09ea3e6c3338a049f372a445fb885c9f1f3b4c7c78eb9006a10e4610868112be219c17886f90c3a22927cbc9550df2228a7c7cf5d1da53e064328ddf10d53b4e3348ed31f021a04766cecd02a2251a769c6691da6054448a4f818cd22ddc0a88883129200d430e88a105de1be40ac8f808df3098c37c8bd09f032a444314f579eae3d747c08f8d8d0224627c0cf571f023d742308c9118423cec34088871182257c4338f01006a06947c3c0af13193e067ab83211be53d7e33085db1d113d5e3348f571c52054444188bd1ebe24527abc66916ee05447ce8f5694733e0412a863714713e060a88375117a29943b34f5f929206947af4f799eba221a7afc375110625143b38035092638ec6a988629ebb127c72e4f558d2a174a4eec9dd10d93d3e1848f8c8ba7174c2e587628cff19fc7544f45872e15aa608c9c108f11d963508765087d19fe33f8f550cfe30447a28de7129d3d163348ecb02a13cee73b89191cee124448b4f319232254c6ef89609ae3033c6b84de7893e27e26b8c9b10ef235c2608c67f1eaa19fc6f38c111e32223a785c0af0fad3046785867f12da24846f38f5512b6127c2c8856f006a069441384931aa621bc27b8c11156e127c0d2829d144e295a608c591034a0a744568ee304c62f4437b898b0f3230441544f238d86038a78cc49f1af53bde2f6862698cb319460e8ef69e1719fc4648f0b1e2f0b1c4474f0b8cfe15bc6f38f551242256c6ef8e9112e535c66b887da9d731a044434e9b893e27ec4284e91893e2f4a73bc49b0926254a6f3c63b02a2379a550caa1115538de2738eb89c6713d452e4e2185da295a2b7c56f1095383e73b866288030bb4180830311c222ac43685eb0801379e33f894e978b3b94431456f978a379c2b78d7b105d15be4198de70cfe15bc4264c1181423044239456f9d3609540a8884109ea19142c4856f04aa054442084f516c6211c0ed8ba714ad379e419825502a2379c4204dc99e7620d25e2cdc9178a212a6f8cdf115e52f164208bc51d3537ce33084ff09da35f42034bc58cfe213427a8bc50cc1379e24f8e9a9b9f13d44ce8acf0cb9007600f801d0afd372631d81511095356e2758df69a8717342b14d2f8fa22c7a691c5c3031a157268fc1b9167d3436686874c83a70a5432881d300d90e8e1d1846a9a3702e418189a09a2b)) (q (ReplayFast.packedGroup 6 0x1de44d8828d17c533e61a288da94c3355c4b148d994c20ac233dc2e105c6385467c80f90a4619ea2b7c5e90a0a19721bbc3771d3a15bc1a18345116238c446080cf0c8219dc2878c1f016221541938a9d09e22362718c0cf091a19dc28787b50f021a8c3a68e48975b19d43308bb1159334cc32f85bb080d217e0b280b10e9a2eb4405456f819e0d0c75c856f1c62308424684550686296433b850f1592344c3c080b10d461ca4436885f10b621ac073834d069e0b1c42881cd1aea0afa718c3431c6115be1a18eb9091a115433b850f0ade05640588d129d732964734456f868a2384190856e9d5317e4302857d12e53a7617488c906ee0ba41a288e3019e209c24683430cee143c3da87810d461d34437831f156e35ba1bbc34506ed39f65de84071ce317a47c54e31867238c2719c45708cd38c66c286610cea2ec473e4e0f898a3252620c191038e2ff25a3c86f09f6259246ccd330cbe2e84612480b89a604421bbc34305d2256c45f8edb11b10ba662082e901aa0ddc465825506ea02dc22a848d084e1a0c32b8b47128220a41a6828d06a6033c5a487130e3613243bc86cb0f6a038c28d8161101531061bb80d512b92ffe0ed82ca850311241408ef6976f19345db4a7b885e38824ffc48d1dd230746184427827a109a3afc1311c6118a64638bbd0ff219dc33a8dcf117e143c3028603091a23141e48c250c7a18a442a80b109be2ffc1de88b70112128c53d4629918e22fc24687f91b9e118408284fb02e2330c45b80bd0ef61df43cc86ed0c5217142f28b1d118518a633a8605118a22fc1de87f91b9e2ef43018c2510aa014427d845113fe10a443a83970b1e1d7a1bbc34505d2195c1a188e10c520ba41bb868311820a341a9871313621de45f1895294f3160c2be83d1077d18a6175830514f23b8a213c1310272344a1bbc8e106ee109c31886290c92192c1a18675177a180c71983430cee143c174834d069e3b5474e8e0f0f6a1e0438e872906a62bbc45c8c409c1f24a47074d159216208449c8df708122802632c0b706a61234611c0cf1c55109e1a188e106ee0ba433b86750a1e18141e4834d084e121c24c848d12b2245c76a8f01011126fe52985ab0c4d109e470837d06ee0d0c33a86051cd2180c33b851f0a1e2ef41748375069e3ae46e78c23059611440398e711cd23ae452985ab101e171432c84df084e115406787b518ca344c3bd80b7016a22e445a8d150d69109e45f840710ca02dc146842702e226fc59c4c23918e3aa44ac437785d20ddc1858309060a2f9445f850f08aa123406786411846344a780ca7b1b9d24be497888493ff19d430186770a3e2ef46e78a5313fe203c2d58df69dab000c3fc87831d9b02dc3da811b134127fe33b851f1b9e294c4ff880f0b5621b275cc0030ff21e0c754c0b708aa3a9e0678d1293ff111433a86090cee147c6e78a531312203c02889ff0b0a16ac2534e9d80e6373a738c7dd0e3a1f4c3bc87b506a622fa733c76f196d37b62c68f15034237b43d04e5b931213ec4de4e21885a345c4944dcf8cee19d428f8e5a85d30ba4609c34511c116165298c1285d31a0c1a180d505d2259c4bc829312460b1c448858510e202c426f8cc10d8a266c65b895c8b0b0c7c71082e085d30df41a1858514be0c7433b82e90ce92b8e7c0885c85d3282457182e894bf0b8c33b8a09897e28222c2c343020a0c7c70a82e301f2373c10d8ab50cee1e0c291834305c2084455a8641019e123422a8c45124e2f9433a850f0f6a344c3c080a10d462c64073855d006a16140028a5f100938ce20484069c4306343b5467b95c619ea707c905102228026eacddf0ec1373e18f8d6f8cea0b84571c18d15c50e8e05a83a29a53242c163887a99e725641638884988b31147964c9d8a1e1ed2622c2c7124d310645a8a00984702dc611429b85360804561456f8cbe19846998e3b0add304e01e8094836306c41584ba38ece15a46b7856294cf0c2c5334a279dc62e8c5134aab9e920c245554bb7851e2eda5b1c72515431bbc2c142918d1e0a440cb8ae4952f17942ec840694cf0c0c4644767899232722b7c5db1e4d1466771821b144e23241858c228803236418f886482a30aec15e81d1039e2c8206ac34b02a2035420087cf1d4d10061a58ea7069625ac3b380d502a213d424e8dcf0896355c050899105d617142388397055a231c53383519d160aa206ac34b129a1d9c2b783510c76035428c886d152e231c200866512b12a5e19c8d568a330d2c1ba82cd0ade0d2c0a8863b01aa1d9c1a88d5706420cdc47088ab052a2a5c28c8cf712b12a5e2438d0d0cb7033c4ac451985d6112c0ac850f0a32151c39b865b0702096c13186270b5a223228cc99b0db2149c05889391216143c2a384c309f213a465b8cb50222044c6fb80f1009216cc28c4a67918e25ac55f81ab15422232530c1b905a11f3e24e85531c6e25f23d8c68312c51d9e1a58ea88d033a2433043ef89420fba2d2c4070ab600121f7c5a507620fba1a5c1510696128432285a902a10d2e1a586810cd23b32397c4a116051c8e0138799182519fe34188c08adb033c3eb4433889629ec533434b967a0542149c2c71f29091601a843282fb00c4066415182fa054461f417d82a23a9c33f81510ade247c4ac896b0e46231c14988e10ada2534328834b048a) (ReplayFast.packedGroup 6 0x12ec0ae86730c0a21aa2ebcf6f009516be3208d708287050c1b841fb80962a444368a9101bb0b1c0fd88508097037402584dd9192004c332895a8803148433b404b81ba0ba4025840101b7004c06d440186ea0f1e1e388dd0b5618145b58a591a8a263c0ea8aa7073b35441b8404b80260dd402580d901b71a0c46086651d19036625186450b5e0b2a025c013009624ec3418919118239844b08907125a205405b828d15ee0d4c06580c70e261c6c4d887550eea07843e38b39039e07440b08a0f073a1372025c0131cd210040a981610a4e012c05b828d15ee0d4c332801b01b2036c389871b1252241448b895713621d543ba81510f8e0e740e884dd88d6136c3b283df0af20f62200ce690026012c05b828d06a63194389871b1252241448b895713621b2c24c8d9d01d200c40a8404b90aa1fe445b88c5117e377c03e887501ae16ac314836d154e262402583db8ce2263a174c0130457256433288c683cf199446241e3851a1c4c59c89b103c300c40158150826f033c3ed897f0572385c2eb40dd85d2037409b886f0456259424b8165121a24f4412801307b6238c14a895b019e26cc67b87db04d2098c13081e10a22145439388ad0e5a1e64365833501ce2c3c0f181e70142029c58c8d9f12da0e842b443db826e0ba40ed80dd10de08ac4b2849702ca209c009831f07b616a44ad8e390cf60db4553844f0802237456683bb04b635c439a83808803256c0678455092e05940098973079207340378d610e421c9c013899b0eae0fb43da83970a5211921edc0dd026e0ba4115896502ca004c230892107b612945e943db806a21bc4b981cd0b1e0f6c1318ed887b726ac1c042e981ba3c5c09b422b858e05f6447895b078e0a4c46e8c35124103760be813701ba1a0c43381fb83b60f1c14988dd15c503760fd817d026e08ac0ed801308c21a0c03e881701ae0c7c06e8bd30b2a181446e8d51094a0f8433986750c4a148c553808f010a12ec70d40dd863e205c067848d00263cc41e489610b52073403787210e4a1c9c4d8899b0d3a1b2c3ab87350f6a143c33b8aa7089e3bb4131838101ba03944ca81e881bb123422a802701ba27341f6422b83f605f409b81db078e0a4c46e80130456033c00983db100a247403787270eae0ba21edc31f019e12340098ddf006a2dd440f8909126a086c1318d6f06da2a9c4c480730096143c67b87b505321e0439d86a30e520e0407282b902a602d435841fb83f621921bdc68310cd07ee746817d03f604da1bccaf319d630221a3cbeb07b507ee0ed801308c20f1c14988dd122e255c01a81cd0b1e0d1c3268295162a2bcc12d82630e421c94451872d0f321a7419a82d915d607ec0c78afb04661abc4aa43479026035c2008ed7114635bc1318ded06da2a9c4aa898908a2012c2cf851d0ce22a5c30f417d826e05f416388508457238403ec64d00f905f609b817d19e501f622a807c82fb004c1638683110e0f1c149817d11ba21f47c1888b052a13720bec0cf058e004c1e3829311ba21f44458d6d0f021dec39d86a30e52266c3cc87db05720a6414a829703a2035c0be8d6f043631120bec2c7052621f43f8887f0fde34a4246845500260db4553898900e61144025867102fa054c1aa8b5d1ace35620bec38101c6096c05086250c460ac42cf85c5031e3764444413782fa25dc00980d51272242c410886d063e0cd447088ab0c9a0a54341895908aa123467b87db0e421cb44cd82d905b6080c10084b5026e0d1a0bec97712b21154009822b02fa23821a3c51b0f0e359c3c2422b8d06258c4368823068e0dbc1b68aa71312012c22880cf0c82208c24684550a1e19c423f877b0f320de4529898f0456188c2d18599123e17144b58b1d12e10de61ba82d0868f21b44898d6e85d31ed4287822f8cee0db45538989009726f4275804a845716b44c7417d8c9a01f614a8ce0809719cc301840709f631f2009c37901aa01f43c9801302b205f406a82e900fa25ec1a1822b12ce1b4c025422b80fa035402580130f26123406a82e900fa25ec1a18dab01d6033c42f417d98ca232a025c34511c9004e03e80d510e2355c2e28793091a1154174897b121e250441483431c82232c71480b7084e376c193833b11ca22bc1a38b35051e1c6c38c86cb0eea1c1c57e84e506fa0dec59c801301c6012c064822b045e08040be4ddb8cc234cc26184f11692376c1478e1311c9390619c8a8f1a663ab26abc793091a115406a82e900fa25ec32f865d06720c9c26188cb11ca02dc69ec28f1691304e17582ef05e239023c9c0d500fa2572369c3210cc234cc32f84e91c26376a03ec37d00f908be176829d06ea086c19e810500960ddc115822f040206ac69e437780f6098c353407d80fa0ddc05b845504aa12341a186770a1e3a9a03ec3431aae01f41758bac80fb304c6ab807d02b20594369895280fb0ddc1a7834d06ea0a746ab8e7d1d3a0d0c72480b7051a2ce412a83530e2626c4577871b0f261dd434f82d5068619dc28786750c0624a44a98eb9064e21942698c19101614d403e8edc9d7334cc3308bb1080d01f603e8f689d3b121c24c8645059616bc48b4e7d86fa0de473e4e938bd2101a73ec37718ca2562724c6750c0639f2718ca5d1d79355e174837706860dd4749837705d22f8c4ad4a798e9e29e25f1c3530e26))) (q (q (ReplayFast.packedGroup 6 0x63451e821686f7176c5fa422b8a462b2433941fb8026001c1758f0683cf28f45ea417d90aa0c1c79f415d819e280a09bc0071d8e004c00382eb026e21b41838be8826f231c7b7801281bb33ac5bc40858b4e28ca009c013010a001c5338a26810b004c00383050109023e70e8406810b1464003401381ba05f44b2849702ca25dc0038137111e243449e815d00260214470829512b638e422a80cf0fb633dc39287270a1e145437786cb0eae3d840718e171306029c35883bb11ba25cc2c68ea90ce502164b2888f08c2256c067822b010a02c426981e6810b38e4413800705d621bc33d836d06de2a9c76c895b019e2594413800705d6004c0fd80a106f625cc3028acd0ce6023c0428523097e047a1bdc06f141638fa115c95b124212946ef8f9883c717e45bc417d800e0bcc47080dd02fa001c185837b0d063baa0bec0070d062aa206ec007026e05f4003837506160c2417988e10b360a4c06e83c716ea078c0298ed71baa3cb20f1c8a31136377c439415d82ba3964731415d800e05740f18965045625b2155c0b109a60aaa115c95b000e0bac0fd80a1099507ee0678c1f0a52079a0f1c00702ba001c17981e311c1079e69b8cb683c7001c18583090d063d4a0aec13702ba05f60be897682bb0dd4185830905e6238479b8f4f188e0f1c789840b01ba2dd46ef8f1e826f0b1c2cd8976800f0354003897901aa001c0098137119619944ae413781aa001c4878941002605744b38165092e1a0c4bd82c70c3a2244457826307021cd439c89b10ef21b1c7b0813712b9057606a8007121e25044148013167a2ddc49182c70932224401a895d08aa033c6ef89750aa225bc1cd85910f66331c43880a7016a35a437c80e7115e1a8c19a8e028097208c65386730cee18240258aa681b701c455389868097208c4c48e5b1ab626f2003c1e30456012c082846106ea001c0ae80db09ba16545e9860514b235442528b6b0ce60b2c2918a5309763b3c3108661154e361a0aec1e31b46001c115804b02b2004c230837517a6181416384a511ba0eec1f08b8904b60e0439a815d0d06079c52c8d510ce6093c2918371097637820f3c5af12b505762d78952800f004c1ba8e6902ba079c00382ca83cf079c4ab400783c6118411585ab0c8a12941e5804b1b4602c400981fb09a6001c15580b102b2004c4948905135622fa003cda30162004c0fd80070557399c6f14007802605647bd80b1125222fc5d78353051a2bdc39b87210e362ce415d80cb07021a7c3ba81cf03a201ec089800718b507ee0fd88c082bb078c6d1822b009602c40ac8013058e1e4c2d486450a0a0aac0ae874d12ad057611581e31b46012c30e80130e9a33cc451815d12a9141628289cc855727d42f182ab0da615d43bb83e30e761e1a282c0b100261414341895b111e033c6f1871f00dd14166d189650a0a254a3c9c22b058e078c6d1804b08c2129432289f90f261d344e689e116fa1a0c0588907125a20544b2895f110e137c1cd8cf50eee11aa4f0c9190d0624824e6c96113971a0c4b949ab851a2ebc59c8f510e6e1c841c0807b02a126564f0835283c708ac0f1848d09322cf448b49138d8a266c471c0b11b351e4e115859f009602c40ac801319e6245c4aa8cc1006a0e6c3628f97133611ac26184df0cce2df23a6c0b1019e19043a689950d8a1e4c06b41e391c608ac0258375078e2cf44898a6502b2004c0f18013019e199445b87b31185078e73480b11252241445f891712ae078c797491386ea0f1c7348b3d1f3a2384489899580260a540678d0c9227244c67948e386ea08ac47180d90096004c1e3899512b6199446449958162056400984df0a0a39a44948905117e245c4ab828d16722ebc39081e091c708ac0258375078e2cf4163817d09be238c28280b10026255c48b8cc10d861b144d8899b148a2bca489c01312ae245c14a8cc10e3e2bca471c50519e51b4e52e85e30aea130c582422b80961b4c1158e6c90bf16f46fb4805951a0fb2209c11308261962115c0b1002608ac4ac848d019e1904686874d052a1b14470879393360c8463546d38a4e012c00986d314c208ac4ac8321091a033c32088e1052a34323c3c9cb07011e160e6863f0c662d8c57946d392ee012c369848d12b115c62b88da88da72564282c455019e3482174c95f123230f444341fb8cca254a025c1fb0026012c33288648097012c1ba826705d2141436945d7864e39ba174c3750026012c0fd82e904ce02dc12a84610cc22a7419d80d7051a2cd4389871b0d3226c439587790d961dd439c8aef1b4629ec6548a5d19e2059467f8a63098a0e0403d86650026228c4aa80cb018e097c6cf84cf1eb10ba60fd829d05d1099e27e865d1c7615bc2ed8267080e05ac28e8bbd0ce609641b8426789fa19742b785db080e14744f3867283f7012c0fd88550ade175c4608f391da60c9c45882670da713c420386298c06329c503867484cf0594009865d18f2176c61288bf1366097c13386288d5f143c67b462989560a5424b88b50fee22e445f84550fb633dc67087210a521454329899b188611922ebc1fb0096215427e865d0ff215bc2ed8c250a3a19cc30486151312152a0fdc1fb0bae21b4610804b0026118416388510c520c84630885704c626cc4324629858e214432f86611a6628f463a850910a6) (ReplayFast.packedGroup 6 0x1fcc44c88930a062a7c542828d0cba23842e2834503e6229c45180cf1546302c3908727014202cc052898b0e5a1e643658d2703361a3c3878267114a059424889b306f6039c03d826b0956016c11f8bb305ad099e4cc8af108f507ce32b889e81b3001c020804b00a20364175830113ee22f206cc0070082012c028837503e6140c54f88e114ba036413382ca89c726c45514267868a0a5413381650a4e140c32e85c51a9e15bc2ed8f3b080e0df40ae80a11b7d0df61e28955122e06ac69a87130e3226c44d187c71bb2070c4ab86051a89099e1ba826719e1036600380510a06297414a83450cba0dd406c88c102ca22fc06784910fb61c9c36580e31a9e15bc2ed80a11b7e101a06cc49f01b226e20f9c0070082012c02888bd03e60df44a48d350e2626c4551894486fb001c52e856f150107ce1a1834511c20c9c54e8d330cbe13c45d08c8280a32a3c28182c71105012e0208007111a2534455804b06020bbc46381f311c1012e00381050cae220402888c70096231c003894d0e2626c454f88e116622562028c007020a195c4408a8e809738c4693404180820df4020804b00a23b8c341888f1192138c37c896d0356349c38989b11546256a37cc8c9051a0954412890d127a001c4a78ee302ca256c06784910fb605743908727136202cc4c586cb0eae1cd46a780e707022484018825f0aa225cc1de84830a2a35340cb8d2689c70954003894f189a25b40d58d270e261de46bd848712b6033c206c3431a9e2f9433a89210a1e181424183bd12e50f1e45f88b7118a0ef42d7437d8d0622b2028c6831e2d012e5458041800e0dd4020804b0df2001c028822f929e3c644b24051800e0b1c7718505000e0b1c334815306fa12fc12a828d00a2251c48388150b56353c3228919090e254c0678aa30fae1c8439380a50166262c3ab89d30522257c3c4855112c20ef41174051800e0b1c25f8f19051a001c3c380071206203412a866906ea311c4fc83c7122a2514243894b019e2a8c1de87d70e421c9c05280b313161d5c1488cc909021e2402843db8b9e0cfe0d58dd882432c8c0cb83da809701040a6800706ea22344a688ab12ee258c27b83090cb60df402588e1052a193409088c7067e302c3e480a10e42048c39689ee824325dc1be804b11c2193414a8007129a13dc0a68a1d061202fc20684e30e421cb416d80eb18220482271c7db12b11036003894d12ee23843268295029a287448f837d0cb60c240b0815312b219043ed84930e421c9c2a8872d0eae25c416c82db077a080c0fe80eb090612d4206404b800e253432d897703e6231c14687c90e6e1c844c589d3009625aa206c5530fc234521edcb2303523532117c48109060146259851a8097208c025874d07b62a9a020c00706ea010411788e115561be40038505068a0a5402889650c9a0b1c460895313662a8c390898b081901460038505058e0142206c72d1646087416c422f8082001c1ba840d11061fc444384f7093e0b2c18f80bf052608bc4fc84730a3e270447680da881b001c1638ee30a0a01444b288c1128e205c483892d102a16ac6a786451232121c4a9840d12c218146a885510aae19cc2918a5307fa17dc310440d819e0a3412a83bd1bba029405984e3154616bc39287270d861c4c39a86ef0eae039c5918381081a120a271c0cf04aa0d341a78be50a1e120c3c0871d0d460a4407380310d35014678c8007129e22f4146805109c61e1e4a489d30e2614f64d887db1289138e2d58255000e0dd462389f9078e2454243894512960ef40678aa30b5e1c9439386c30e261cd4377875701ce2c8c1c08cc9081b009c0c7825b0a1e07e46a5867280a3001c1a18be50cea2ef4287851f128a18243018605019e287c641894b02e20a1c27d805119ce330c29e84871992009c6bc87808083223445589770612196c3c388e1068a0a543268041118e1f2439089b113161cb439a8b230f260b62020c97712c6196c47087b306120414020896b12ee173c00388e10c9a0a541a28309121624e44ac89b30fb61c8439687990faa0b6416d86590406087425884e3081a15aa020c007129a06f43e788e106ea1d344cb8959008226cc2a8825b03f2095c6ae47b38c9a0a541a283090b1216642d1897112d618fc2e782bd0e4226c439687990e6a0b642b28793843a0e023c3c007129a0dd40f982cc8e9b208c33a8bbd1b9e180c1438e8f101d1cde2d685990b46247c4b8896b0b9e06ac4e989a51bb11be64418d65110d1b4e1a18be50cea19ee28785f91b71146624386448a0b228478c88a489bb2514265cc23134112fe45e8f191181004e0d78d88800f004c06a84bf1196001c1818871060222bc1768f1a897f004c00380d5097e23941798c1312f512fe00980d5097e21c40038307115e0c2c30e897a897f0354009800705d612fc6c28a8f1d5a197a25fc01301aa001c4bd8309130103ee29080fa8817085c7798892842f0c1c180885483f7097c1bb41e786160bcc42b417d93be01c209bcd010a35004e00382eb002607ec0be813706060c04773417d83f6004c00382eb03cd04de0fd8013000e0bac0be81fb0026001c17581370cc234cc2308bad06da102c14982168817001c1758013026e07ec32f86611a6611842058509094a12ec32286130ce5102e7ce8012842f142420284bd05ce)) (q (ReplayFast.packedGroup 6 0x124c0ac80cf0c8235c4361873501c6039c1c080a30062362c13540ad873e00ac1a3405192ee0104446805112d61ec4020888d000e253413d8107020a0dd4056844b093a2e0c5c48e37079210ca056c041111a001c4a6827b020e05640dc895910460dd448f83c5015a03644b88605131e07da06cc493019e19041de858b01b2233c36181c31eca039a056c49300822234003894d020e05640dc80cf0c82242c410821b0b12166435588cf077a07440e780d90d86038c07380a1015a028c0188b3f0d1e2384387826b17ed0146003894d0b36043c0288159020d078605789a0821f09ec0dc85510bce168c2ba86210be6155431383b10c1207644ec81d6820f06e44ee404b8a1e120a020c041009621444398307020e043c447413f8642341c3308bad09da0dbc115410f910a033c72b888d02b2001c4418d4f10fa0f1424988dd11160ef406c86c30e6a1e4407180e7014202b40518031021e127c44381e10316222423688cf0da607440e7838116ba096c28a8db9090617e43c08625027e10ec084853483c3190c446410f9a9e21f4442864513f226742c48f79119e149c0e881cf16ba04ac28a8523152a36e2083c0410096214443981590cd2223400388831a9e21f44428e57078a033c24988dd11160ef406c86c30f2e1f4c07180e70062041c24f8ab2820f028c05080071106353c43e8493019e0c1c0ac87ef10f619144fc85891112233c2e781d1039e00542b1839707321a543478b5d08e61ef41a784c303e61964324851681b3033c3bc85af13e6120a025c0d900960104003810f058e041c20588930a0a0acc4514107858e0c1c10f822f060e16ac32284a1078a121c51c81590cd2078432080cf05661fdc45c88b5116e230c16b86c30e0a1cd43cb8de301ce028405680a3004e00c41bb838104b6097c08388c50c0a155c2c386211c3a19cc0e185c5184a143c15c8ae90e4e0e5c3ab848307a2158a083c0a3015a033c320858b077a233c0e181cf03f21a54347818f0f7a1a6c28a84831b721e042ff813f0b9216dc083822c86ef22d445c87f706860d341a78be514b21ad428788c50d16073c65f42d7916e033c1e289b10ef20b5c1e38ba505710b5e320834317ca29642878c33118907863228487060e056445f89551252241448b8255051a02bc69a81ab0e261c6c59c89b1136e1b2c01880e305ae28941be81e104b617145cd895685af032c494881106860d3415b867514b21a5c2fc8a7912ad0ace057828d166e378a117c007097e16ac159421f82b2001c45e89451af60a3405780cf090e35020aec7250e4e1bbc3ab8dba821f001c43188531a9e0b1c6bd840b10aa121c12a8865019e043c4348d350e2626c43bc8aa306862f9452c850f1df2120a087ce4f14b9012e06c8041115621b40ac8307000e2534087804b118e0a34057815d12b2033c6f186c5131634d41548ddd12d6063c536891e82bb02bc146825502b20c1c48589390b12168c2cc85ad12d625c448f8d350356126c389871b002a2ce469589b1136e1b2c01883cd02a2038c15b8dca8097001c4a682d710da043c293893902ba0c8410f88e112b2012c1e5822e85af35f473c422f8922033c320815917ee0d1414a825f057a1c9c3658de301ce02b41bb80938a2a03b4359404b809613fc27689db159e2b743018092843f399452e415d8a4e21b42c485990b5a25c448f84a912b2033c1de843d119e073c0e8849b0a4e001c4a6890b1272208436985af0d86378c05080ad014626743478acf0d36197409589db0a46329a087c159060e001c4a6890b1042195c334896314c2196c4c884f5159e256428e84c101d6043c470832105be231c33c828d015e18546ee8547093a247a087c64102b20c1c5fb8345052a0af439086d90e5a0b5c100821f0d0a043c3f380ad1ac5036606c8041000e08bc0b2839d129e21bc1638d7b1192121c12a80af12b605740678de3183a10321cec04101b21a0c117c0070a0a08bc0038275061216ac16384bf056702bc4d0871b0d96056400382b3019e038c2438d7a8567254c4cc894484eb16ac431899910cd03661ba82cd12ee30fc4b588ab00821a0c06c42678b7a17da06cc86d10460dd44b1826701b225c4302898f03ee0f1422582751aa201c20fbc60514b2161c553825707390366436826712c6001c4a683750aee036448f844b093a0f242198a2109ce07dc5ad40d98cb6173c18381590b1600544ac80d90b16233c0e183bd092618fc6b886c30e6a1e5c07383811bb2009c5ca42678cb605643d985990b5a23844b8891f12b2124c2c488cf039e07441de801501b218fc00389630cb619a44a685cf060e05644858939104235c436187970fa6038c0738dd90ac602840518031031e0e5c158868b0f6e1ad409581f30a1e162441180db08a206f416f8cbb194e19cc71b8df70c2626f4041842883e70ef431f84831b721e042ff813f0c92042432c41bd8cea19ec33b40d98c7e196c3348159121624e44108343069a0d3c4ac8493077a233c15981cf01b200c407386c30ef21e8c759848281b31ae434d878b0d1e028c22e86eb1a26192c28d405b8c7e2a843be4051800e25343e7855112e206f42d1874d0aaa0d0c48f865b0aee256424983bd0b5e1b0c39a80e70702009c12d81f904ae0762025c4a91371010608280070082012c02880d91142) (ReplayFast.packedGroup 6 0x76c46e83bb1aee23c213ac0cf16c21ed41dd85131ae623f20dfc837037e09d20ecc85918c63dac33041bf8562076433d88b3039a15dc72288370c8a121c06187ff11d6239c25084a311de23cc47880cf08aa0aac42c867f11f619f426888fd0d0a1c84393872913361f543ab8b2708ca2fc43da80b5072e143c28886730f5a052447a81bf112e0a5c371864d119a0c7c60d42978c620a5c7aa86588d0b0afc15c82950686233433b831f1c2a3954171467f9ed62a3a314c58f1f210ac633d88b3106e191415885db0cbe197419c862904eb09d447446298942128c6d742b18c8a23ec41b840511e2377c47484a311e619f431488fc83b319ec45980c305d632cc0ec42678dca1ca415f41d98aee19ec459867f05d6030c15881d90cbe176c4d641d98cf622cc33f889711ea073447d85cf1bda26ec12d85f91c3a099c310414785d6200406d889705d623340ec82fb0cbe19840a388588cff0bac0618c1a8cf7076c399466b877a163c0e6828d04aa381c15041498bf218145bc88f681b72a9c06d867702920b8a2f9c2931bc621622d1c28d04aa0e6c24c80b70ffe23ac22a8205019e331c3b68777006226c43518aa3057e038c3af824b0dcd167612a858d1a1e267a2cdc497016e033c6628d46818b022c031844f1b49030e06188e90b52031432244b786b61f5a062c0c311d2128406288011782030c47488f1106e033c72184a111de115425188f3090e028447588e7096e1db43bb89b10ef226dc35187b513060394289851511fa0b1c43c84bf0776237447b44bf839a01bc5bc82bf049a35d225bc45518322c9c65b88fb098636b2061c0c3148d0e7e4f282a88187030c45988f1096e286c41b8ddf1e95030e75188f7073e23c42c58255018623cc24783bd097e15bc41b44bf81421c4c25f456f819e1de42d787a31d6a120a1cfc255018623cc1e580a111fa20dc2b788f11e7626841de80cf0e261de41cf44bf8ade2682205cb1f0e32268c34e8591034a382457583cd0ad1030e2cd88f1081623bc06188f5014212fa2cdc40b018915be7a38e4c8a0b3d1c706440b893e23c478c840a8187167c061899911dd109e6b8866d0905030e478852701421ffc475846108aa122c28282c711662c2441b80c3019e041414685351b022684265866500621c4c21389b119121b9a29ac2eb1e8e38343df8ca08a0b21e4478855111ee377c41b411b823635b225fc83709320e6c22a80cf198e00d425bc2c710f112d634c862f177d11ee41b8879173223c2219c59f14a1103648982d6881721e441b8f9517a623a46ef88f687ef12ec20343c7889e18921d8cddf12890e7e2898482873b20c46e4882c8733018c570437d851e06ac17a82a086ef2934709436386462ee41058362868f014442542d78162378a166c0d505672544003884e852702dc05788ef0a06216213acddf11e109ae1fe84050bed08be2c88cca82cf1154246828d016e31943328d81169204c403c84df02cd087e47a8897034221e20fbc3450e2107c634188f883b32aac47d889705fa233209dc13b0f9106ee0d281f081b304c42ce405988621eec2ff4051800e010402c8051110617ac32e89911bf613fc3148c5680a30164020805101b2041e2f585ab04f619746fd8e7f0c41036600380d910c60b1c51e82eb043d037e4cb8bb081b30cec56d8cb10cbd016602c888f01be01441ba8683110e036474d82ca81b3037c0288059111e036447082f3068a221414a87db0d06221c24f864d0e421cb416d82d90e4e1b2c06787ef10fe010410d815917ee03b411f870b153201ec6aa887c81b301641ba82cb00b2223c4428ab300a20a4c02c80411c8e21443f889af111221f4249805101be127c322858900b2223c1858159019e1fbc43d804104362f4c44583bd119e1b4c05681d1039e041a046cdeb0ea10166117804100a2037c0ec80851a9e3cec1e2827b0b560dd40dd8ca1051a238410d8345011a041402c882712ca256c4b6892102ca2a8c390898b0542063c06c8973021f29644cb81f680b30d1412a864d0d06254c483881512be033c5518c0b0e421c9c05980a513161cb43ab805905420b6c0a9819b021d07660288f1901bd06ee15980df00a209ac24f8487011b08bc0288007059a02bc437868304e9021613d85ab0376179c2a885550c4e387c046806303b20212166cc2106ea38042658e8d12b50ace020805101be09ac02982b30d061ea2159c49f1dd509ae6bd805084bf1934470422f80a219ac02880df1e320b1c33f40df84be001c4a7888312062034028804104360dd44a28e6b019e08bc73d8d9901660294146886305662384326834515461c84393898b0e5a1d5c69382d905b6060c02c815301be043e0878bb280b30d1455187211316349c146864d0e5a0b640c1868f0e021a2c38682db136608fc103826b07ee01645d942b3800e3b9212fc00706ea0144441822f1cf6251412f81650922137212fc04100a2001c441822f06ea39ec4a280cf181623844d0871313622a8c1a1871b0d96251c33a825f09ba03842438493004e24543028f8884bf001c0ac8bc4845f001c16388bc845717d474c41b99c562682028c88d008206e402841f38be228120dcc007129a0dd42f5827b0cba3b144c884ff13b62e0c30186210b5a075c4cb867480a30dd402882cc821f12dc25a847e820f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd407380e5029a02846718c690b49166e29a88f7139614d447b80d512ea237c2cd88a910920ee413185a312c22a444358bf712ad168e2cd88a90a6a23dc06a89750772098c42488df05de05944d989568b37164c19b86610cbe34cc2768eb68b2714d447b8573929615be00388488a6b0b144b8409f93622be434d868f01de027a1e0c3c114fa1d2c0e48d5e829f032c0a780e28a2f149c4ab8c370ede0b5a28ac0ed05b5141661b884889c70c3c18882f90c59108627984e70b490f9606a805112e90ee6028884886b3056c7c34351814a21da14bc04b11f10a4e0c8819f1325048621083b88017033c05b828d04aa1db43bb89b10ef21c743518aa3057e2d8415280e501c61d7c1258bab001601e4353805d077a1bcc090429184aa3bf20efc1df1e2909d632882db158603b40778be084cf16543028ad0843f0ef41bc41f9845e077e2e7879c83b31e643718c51038d072e39286ef0f99071e22e845b19ba37146a1418183022e7c741418191920bfc42a4167858227244ab84e30e25058e0678f0a81e712744c88e710bb6101c4ce80a1093a13d4330844b13220bac2f585c50a8e297428e847112de22bc1cb80f3119606ac1a840f389ea0ab433040cd80a2257200ec26302aa001c1be871913461a7438989b70d320bd40d5828f04aa16345608569003a06ec66f8c8f03d6103c1c8802f0396071c6c683a70e7e1d043a1873d0e9217fc2bd842d077e1a841aa80cd0a2e0d2407986b682ab00d437d4131869615dc057813115122194067815506620c6c42983e501ad055632b86610aae20fa098cb6702572a24434412183be0602087c1cd04cd030e3ba846a8097012c43c8837018623a447888791bbe3a92083c29506b63382042c5910ac9012e16385ab116620dc322804b11d22cf425088f111e623bc05b8d3f0a56087c7a38a7f04f623ec0c7859b1ece1ff2025c5ab0c8a121c16388b304aa20dc3ff88eb11ce23c4067810711f6043c47a8535026223cc04288970cfa23f42a888f7077a04ac466815506860d5c1ac812100961c4a090c0cf04aa048418f86c300971de4025867682ab1934067828d04aa1f243eb85af0e421c9c05780a501661c4c396875705220b6c2418b570da2145407a412b8aa223dc1de80cf04aa1ffc47588e705aa076405280b302561f242d787270e261f4c3ab8b23090612045ab81970c5e1a542e98dc28257239c47587ff019e0b540ec80b3014a154447b83bd04aa0d0c0aa86750cee17e428784830f02016c38e86a3039e2c8c148831f0d16063c1a180cf10021ffc4758c6d11fa154433a867711ee17e428783bd09061e0402d86a303860744073869b004e04ac52981f882ab0d0c067828d04aa1ffc47588e702aa058c0b3812106ba092c47e82bf0aa21c9c33b88f70eae143c61941d9851a09540dc89a10fae05540b181678e2619f44d88c8906c104c6067828d090e09543ff88eb0a4e127c47780b7037226843eb8d8102ce01e409887130dd226c464486b8821f0b1c459810707960f1447885ab0c8a121c41b8275021e0a4c293849f11de0764327429391f620dc47880cf090e23cc14b82930b25043e47d80cf119a32840878aa50fad0a4e149867d11f90a5e42c8e0102b606e2087c2551002233408789c311ee1c4c1de858b0add09d616388b3020e23ec41b88f1019e0f2c1e2828d0b561914243825510021ffc47588e7016e02bc05280b311de216424f88f304ea23f41498593119a328432682970e421c9c4c5872d0d961d5c150819b0d1e0c7c65782db021e23dc1de848316ae11ee28a8bb2863f00c40b180e6852f033c14682550ffe23ac4738aa3057e0d0c52c88f7077a162c0e7843d1bdd0a4e14681ab13a6173c38987191362268c5518dd90686296447b42758b56191441b80b711de127c33e88f2820f20dc47880cf0b56191424382c711663d1c08388fd04ea23bc24f88f3052e23d418f80af052621646488c2f119a225c1f2c37d0fa22aea18fc1b90fae056c1ad88591922233214bc8f1106e0b1c4598f47020e23f42d5864504ea23bc24f88f30a26033c24382550aa223dc1de84830f021a8c3948abb119a2a7c2f98a5c84eb23c41e5883708c202dc32784a514ca23d20eccd970b4506fe0578de28293163c5358b4b03d9041e4788255051a2f8c47781490e26062c47a89c913a221e408388968317167c0c589f88293033c24989b10ef21f6c1a1867714b2143c61988f6828f178461d40c383b623ac47385a90c8a06fc24384a1094623dc4788e4311de23cc22a80cf04ea0a5c06187810efa266c3ea86a30e521bbc16b8e1710b2087c4598147029223ec2688b270cfa2fc405a88fd0562237446683e1063e35bc73a83430b8a364c3ed41498aae07620a3c5a90c8a23c425088ef094623cc061821f116606fc47b85510aae076447a88f3018606fc47b88fb0cfa23f40a481471aa219cc75d826b0a45087e2828d3e818711ec061821f0cf622ca061c47b0186167c2ca88f511ee30f458b88b310b20f94288c0351d7e2baa23dc8e90b5206fc47b8b7111d216a414b899b11e2115460c885903b6030c23d88b3066a32ca158c295190e15ca10fc837052e076c06182b111ea2c5c42c8c4b031e381410f42b1837e2d7a14bc1bf11ee076c32284870ef60a5c757827511e10a5e0df88f70ef6) (ReplayFast.packedGroup 6 0x114e00184528843000c5264403800626ba038c00300e109d617d827482630c342014069815e3442033c0af06222682002c0030009017e30483690cf1009626f80b90622005c153871b0d321dd43ec8021964a196200bc6310c662af2001c6a10006208c00b80211a9e1d82010c0030ed2208c01280210ed61acc371402180061e5400180d5143600843d4801700be1e0c4118769006a377c0678cab09c60b145168131086d008600180210f5e19f400187830ed2208c012876b0dc6377c3ca405f800600843d7848f0f05005e001879500061e0c001805f00d2019c50f8007143600843d784970ed2208c404801708aa0b145168d3f17320a3405b82eb0efe002c2958b271c460a943d484c3033a288c3fa40219046000c010849f09461e0c3b084210f29008635080030ed215dc3b0844b00411a1666c8c6f19d915de001878310461a1436943e58aee0f92062c577018904567688114826304c408a426784ce04523a6c5771e611d262bb8f808e8315dc614473d9d22045239bcb1b02291c262bb87088e672b5408a446d8aee11b2398c5771d611c4676781148e1f1fec08a470d9cea0452128c57704a11c1656681148e0335cc08a46fb9a72045237cca5902291bce6a281148dd3354408a46e391ba0452369cbd302291ae65c481148d6f284408a41d583aa0452303c6070229183e30781148c17182c08a46018c0204522acc559022916662cc81148b6315dc2d845978b2e04522c3c5870229181630281148abb15dc2ae45578aae04521e4c577079118462bb86108b2b165408a442180061e34003880110460b2416287f10ff210846ef87308d570d9c33a46a180061aac3508a1b01aa20aa359c0030f2a377c40946a18006076c35086ab8592208a350ca1b00a21faa010c823004a00842d483f08d0b377c3f5467f8bb6197233dc28d06062e12316c38f04f20b3a2f9c4c91c65168e17b8f2e8217042c0734551806a2f2228bc0b319f5138e40f85511035108661e881a87df173c4d38b2d13a909c61388e0a87cb0964308439f8a2e101a0b3c31109be2eba08ac9711092045444583e50b4504560b3897308422314271839f03b610844628849022a25847ca891d134200d438d86cb12ae37f45a9439f9092108446280b71296028408a8961015e27f44354167909210840b388f717fe0f920b3c11512c217cc4a584f517e6127c4248421118a191416485891116255c0678167123a37f401a8a890cc221ac19880af1b1e0e7a0b3c5f3022a25844a584f507920b2444583b911be2fcc4248421118a03cc1f7835b02ce25a22f9c5f3022a25841648f948bff11540058be314b6388a2f9c91d10920b2444580350932255c4248421118a02dc49a881d0016360452d8cb68baf0cc46f245a5931605f22b7c0130eb90ee618d866082fb0a3c17c82a0822b108446289d70b4a222c0d2811511be0a3c0be886b05ee0a8438d86cb109206fc4ab417d92e20ee447b817d12e6141619985ff1e0505f60be894b0842231408a88df051e275c2d2888b034a095449a82f90c9a134415087130e361a644d886cb0eea1f6432c85cd0b8e2be44248497016e321c6008e0e82fb0ee447b8a8912e605f46a7891c82fb045446f8421118a0be44eb85a51116069414782a11092126c01a88490e361b2c38989b10b4a222c21088c5126a24244ab80cf0add04561dc88f7103e141408a8b6912ea1694445817d123a275c21088c5109230f44a58a9f1dfd045640f83b911ee14142d2888b02fa247418c8421118a275c0d2814d177205a4424849b006a30f44a58a9f12e608544ab80cf01ce1b144c58b2311520d8c10580fd022a35fc203417d877223dc40f85a50a0a17cc526831902fa09dc4b885a90bad17fe2f48dd082fb0ee447b881f0b4a14142f98a4d063205f22f9c421103e018c144816f089e2da416785a91b49145e2ed80648a0b0ee447b886b0a0a0bac18d831712e622a44eb85cf09b2108446289d70b4a222c0d28971109227240ad80af0b261c6c34c891d0eea1f646a786591296125c592450590d6145c4ba85050be5145e424867d12e61984699865f0bb6101c2768517129517ce48e884902b6108446289d70b4a222c0d2859306220c344b98933115114162828d4f12e114164358421118a275c2d2888b034a149c4a580b90be625cc18882a90e361dd428245f3877223dc1b385271eb50dee276837a8baf3854170821504a6023a2d2c9710772168e16488f68b372ee41b1820b022a08da2b9c3330cbd15be64c828d04aa385c07282bf0166029435842dd851e0b7229ac5030bc60ccc33143b992e215bc4a585a30842231429a897101aa25d42b7894b0772222c0d2857310d6057c6a7891d1092164e24d80351f0d15ce2b9897101aa25d41dc888b0b3622a41318421118a353c48e859311be21240aa85a392d2062c4e5459b9ca6272a1dcc1db0771164e2c98a9d1395164e2eb89ca8a6b0dd421088c505d6392c1808a3d115110862108970824f03f409344218a6a23dc2b9853511ee03544ba8593027e25cc40f8421135e164c691859b12c2127c4fd847508e22cf415683b707fa040a210c81f0b4610844b045a392e6166e29a868311ed164e46f853511ee164c06a897512e20d1414a881f10920ee42cd8961093e255c3ed80cf0e4e1b2c6a7891d1bfa)) (q (ReplayFast.packedGroup 6 0x3545e7401d852e03541668025003a25bc74f80d514ba13fc2768e2c803b0a5c06a8025059a213c0d48923003a087405682eb060627dc43840ad81aa03341de858b0936059448788291282095406788cf099602b421e81d1039e0294057868f10e21a6c729834f115e35c43898d3485d334cc33085e11d09087614b80d51d41007614b80d5004a0b3442781a91246126c0d280351aa621c474f80d5003906a606a8d4f12f100767298a9f115e0074470412d8ab60012093c56f0ba9030e6088128804b23540968887004a24644a98ddf108900964b18d4f004901065588658804b251c02088450186236c4b1874d004a23040a682f918ca254a012c21d024e086c0128947108a001c4798cbd04fe04b4443874d11820e3c65580b70686257c69781a8843b049c0128947108a258c3a688c1016e1e443a688c1051a04b444381cd04aa01044e1871313623dfc15f40c38c7200961df8947108a258c06185190049030e09685a90b3e0ba2012c21d004a251c05c804102ce1e944228127000e23cc13f8255025a221c06185e7178e1882061c94701720104188812d0186221a10ec947017201041888845025a221c65580c392be0694154871b0eea238c4a94025928e02e402081670ef61c8426f8311108a04b4443821d1956257c0d282a9004a1c6c2b080c2843b09544a9828d043904b609689628c73219c77581268767369c1d98a5e87830a547784127824e0efe460874d12c50ece3b586a0843b115406789e8836706cc0024127914a049c10e8962848b02e426f8b48843b2114122821d0abe21141468041061e24b440a8887033a0a0c38d87190d961dd434e83b3128e02dc1df83cb12a6368406784551b021d7c6018cef005e092c0e28c5a877f02dc0038041061e0a0c38c869d0e361dd4365819d125a241c40a8919127630e401a80d90be6039415b81e904ca097434b86e70ba600921d9c887108a1cbc48c803515d632aa122c845051a01044af89d30e32268c10e88871e2a091437d822f123109164af828d108a01044e9871913460c3c10e88871e2a1c6c36587130ef226c414e89470c721b4c05b828d04aa241c40a84870ebe254c067845516c2132c6c083a500f20f0210ec245077d049e09381a9908a2a8c4a9412d825a0efa093c28d00822294187872113162754443812711e604b61228844824f04b446d828d008222941878721131627444af82a30142211405788670632049c05b8946824f154c1d983fd09de049a096c041114a0c3c146872113160a8c4ea888715ca065c0d489b10e6a1f543968907102a193416c82db0446087404c8659096204245d9812d14aa23cc16489628e9b1d34422478788aa2344645474d8e9a251c00387868e9b1d344b380d50f0f0b14479474d91aa0b1447987b7110e353c3a6424581aa1edc4b3404192ca258c3d988f300822114003818b128d010642287b311e6259402088c10c3a22944af8007128e1ea4190896301ae1ecc47980d5008223044228965087230844b387b7110e33e43dc82450f0d1ede0ed80508f67258c02082c511811ec630286728f5f16642c347a99be62592020c04112c51006359840100e11e8e7448b4f080d1e762cc82850bb618043104793851e0bdc15047919dde219a3c5c6050b321e0a3c4c5970c0a1e0e33a86730c423aec0a58761049e0dc2336c66d0f691d3e21082e28bff0c3469841558d6619da03dc1cd19550106020894700f6001c422407b92ca010403d8967108a251c40a892d12a636842ff407b91e605544af8783066222940d5894702aa23cc422874f016e257c12a8815120e0b2403d828d110e1c4c4d8877912a6368422a80cf0fb60e94601843716c20d7c0e6802f07811e0e4a38155108a02dc4af807b0e361dd4422894718d6254a3a7c8f307960b24174468185ee0a9a0aac8f302aa238414fc31b13e905564a3815505d60bd451488a482ab254c422835b0cc901064b2804102aa3a2452e829f12bd0efe16488f2853f035447981551d1229d445283b901ae21141be87131362254c0678aba82ab055406a88f30bae22945448867061a1bec2a9895f0f06035447982c106b635f418d88e082ab246406a88f30bae22945448867108a155c06a80af11e60b24443819d026200d4668404192ca259c42283bf01ae01046a781f311e6055402841f38662175c34041559ca6219c17b80af184205540f9895e82ab246401a8e77053d01064b38965077e035c42288a50e9e23cc02081550df61cbc00e895e82ab098c48c81550316257a3c3c6fb12311d3e17a8df307060a3c0c5895f13a21c4c4db874f0f070b24443474f8cea17e45bc86f8877f259c54f83bf06ce0c6c52f43bf91e6259c4228051153e219c05789331a9e062c452891912be098c09880350b221c6434e81ba80f723cc16282c911822c7c4434039839a0a3412a82bf172204e457683fb048601ec01c4241839a0a3412a80b7180629fc7048b81019e032c3898719077e26dc34e874f04820fec01786968207083402981028b372ad400240038006166a06dc00301b50dde001837686c7000c1b1477f800626fa2c2c0030b091dbe0018ab68e67000c3994273800609ca382c0030e091dae0018bb88ed3000c529426f800609ba3b0c003154d1ace0018a828d43000c5b4457780062d32271c00315a5) (ReplayFast.packedGroup 6 0x211616288bc870b197c32e84f909d2320c3018ca70cea147c1c286228b3b06846ec87a10e3a167457a88d68b3b0d9c33a85f9128a0ef42ce456d8a9213a44a784c30b8a253413f82c5108222f44a280af062220f446b8317071e0d0c2b6483d8c9a271a415c17309d61522413c5ed0bba320a411c6150ce5207e2d68638903b1474338881b8ed2189240bc9451082056c6cc8491102a253c74084ca902b0c44265481389460f123c6c5550f19203e32681de8ac305d40b685609013139c4be480781de028c088480189ee11d23ffc17505120e3a1a5c2d1069621e23a1c3a70e861d723fec519080d1b9e24e864486af095414782a30e2626c4643852b0fb631946c08357024f01e4373401d803a049a01cc01d0071090600e8240813f007404f41c7803a071a005c01d0015076600e81d8897f007425f42b1803a0ac213ac01d04e90a4e00e829283f700740fd47fb803a2e8a2e9c01d0ba51fe600e89928ecb00743b24151803a05421aac01d06a91c2e00e870a8feb00746ba47f1803a33d23f5c01d1b891f9e00e8c0e8fc700746cf46b1803a1ac21b0c01d06c11f8600e8c8c8f9f007465746e7803a1b9a3e4c01d19251efe00e8c5a8f7b007463647bb803a28023d9c01d19290fe600e83f88d270074349475b803a1d6a3b1c01d0ec51a5e00e86968d6b007435a405d803a01723d4c01d17bd1d7600e875c8d37007434d4795803a2f9a3c8c01d16411a9e00e86a68f0b34744a6477d888a150a3a6ca0b0a9d1d1e1c685428e7b01b415f8bcd10690eae4318bed10590de65dd8ccf009e108208ec297043a001c3ca81b5023a0de4003879500a620d406a83ab105e193417985c5109e0d1414a873d0e421cb43ea82db0cb203ac34184c30bda1774203851909811cf614a834515e615621d5c00715250de61bc827b000e1e540da83ab023b213408e8a8e8757001c0298835068a014c41a864d052a20bc2ac855108aa210a1bcc0070f2a06d419a8f7c843b20c40038896803b007449c4213889a05d4012413f88960fa200ec3ab1172007449282c506f1007600e893d042624e41d588b90d0604fa109c939093a08741d588b90da60b1c43f85a9122220f46ef8928828313cc2a1410189ce151c0028475085e130405f82ad028204040bb807104262e72350c4e7080d121622284f30a8910c622886b2885f151c0488544885b13e42ea405b89f2198a00ec05b12821ccc00e88b91272035409fc2c511d5016e39989290c7a007445c842f086210b449c82c511d620f40678051000e0734492805b027e121446983450f0918e622586268be30b1c2ca83c50e01175627484068b0b127c330456f8a8a150c0a281750ac301c427186070c4912fe31f84be8483163412041518c7e05420e9c35b03a5043e31f810e8aa318fc6f843ef833a0fba122c3110489153e2c785508a9b09545db43b386ce0eca18fc49b063d152e03085848a4f0c0469a418185aa06020bcc52702f1142e293850a8a13149c28445078a4e141a254c5270951129629384a483af149c0eb417b8a4e05ea291c5270a4500962a680248a93152c01245478a9200922a2c5470049150e2a7802482eb05d4012416b82d600920b6c16d004913ae275802489d313a401244e789ce00922a0c543004914ee29d80248a7f150401245398a8a0092223c4470049114622880248a6f14fc012444d889a0092225c44b0049147e29c80248a3b147c01245198a3a0092222c445004913ce279802489f713ec01244f989f20092220c441004913de27b802482e305c401244fd89fa009227ac5370049127e27a8024893b127c012417382e60092215c49d004910763508da70ed50fd6211841c87bb180456c43d98e7a00921d5c929107a146443f8561122200d4146890107ea201c217842d0856095424980cf09061e043be86a30e521bb407282bf07b20f7405b80a5016607142c887470755158641e851910fe0074217842d04aa1bec49280b7125215842468d17004a1e04623871d163e24c22b0c83d092e02dc146851910fe09544948a7b019e14ac3c082a50d461ca45d544a38946009228cc83d03b60b2447580d500a22502044c9c9185a2de200ec01d0112009428c868311d514660448519004a095441e8561092224a22b0c87f107a0734494842f086210b4067805b090514661648938811324e428c82c9107a24a41e4887f1bbe02244884519907a0a7447580d5128203ce3db82ca803b00740798911107a124c494421d8c8a24e2079c01d090e24e432285a91271007649e801d124a087443f8939107a001c079421d84aa10bc710877b13361e0438e892908aa0874475883d016e388c26183b911a60a3c6388af5054a0bac44e81a50cc617c4498437991d60876003883c803b00741bc8939043a353c488421d84aa087441e43799272250443f883d00a203ce16488ea803b24f4079893904aa19a400e8379094220f44888519043b10b421580350b1e0f7410e875086f324e4164887f06f227e44984379851a10c4216859d06f217141ad855b80ca2382079c939085e10c412a84f501e6035447583b911a619441ad866f0fc61ca45c8851881e7127c0798de71cb91466164887e887b0c344e8421d936e08721dfc8ab1142353c44d421d885a10c42bd41a9915627e445340ad8df60f1200ec297003a))) (q (q (ReplayFast.packedGroup 6 0x9d614d827490ff12ec291487784360cf212cc44d00e1050e33986770ec209640a1486b89fa19820f0c30303c1219e21588638896150a42cc5610a91215e225861e90931174068847e856b18cc15a847e8e9b0c6c4208f5f00c9049e071812701c90ade4bd83cb0abe12743a6424b83423c54589854e80f30adc12580af13421c6c365814f01ca06e403c8360908b195c17c83111c6a2b2c47243a187421fe2358cc990d61209e027874e85d30ba432f41a7834e2fea406c255166515ce24e82cc856715cc15988fc8ae720342ed85728567209c28182b2904f19fc406c80d185e20344578a9d101a2a3c4658a5d12de06ac47282f5104e2a1c47e4827901a2a3c46588e5051e2574693884f068a37a2406c4f11df51f1624e84748f1b112c5ad47898f321f542b18a2b0cb11d3624f89b88dfb127c32e46398b5218e2306c677028615222cec603194e14741f1417182e201c22b6c4f1151d01fe3c6807e8a7b14643d8407f80fe253226ec7b10dd2148a25fc16906ca0e3a1f9c24f0c1909462d6828516b5076627c865c81bb07ac5a58a6a80ff01a447780dd11420b1c441884103b225241288915006a3dd437b87991e2a253c2c68263162a235c190807f0cbd094603488ef058e220c4a4884103b2163406e88a104c6068448185a9128a191424384a315da033c0b286f513c626c43bc89b712fe12fa0ecc06911de03544a882c71106037445085950da61c0424383bb102609443c4894503b20d0c37c41d982ca098c2d787350d060e044a782eb060e076433084f110c5094603488ef01aa17c44a840ef81de03c43fc41e38dde078c31140dd853a253406e884511dd03764a680dd01aa2544296894f0d060b1c441884104a2191440983f30e0109462d488490b29037606e85eb129d03762f3882704a2235c26e8883052a25244a6806911de03541a289510a7a14643d8867315e617e406e453d929a01a434188ee89bb0b1c4a6425184a223bc14e88451299094612880d512a10946128831d129a19dc3b08cd509ba2524294c59f13d513764a6831d10820b1447782c71106094433985f9101a240c3d88a3d16f2253c3d687f10d0624541f98a9884a3094418e87c505cd0f8e2bb862286c705b40ba807084a33b9450441d98bd23d0a03fc5c50bd62f74450407b839a00d42a7862917ae067c12e82650f2101a6422825505922104441828d00fe0734034871313620afc067894480d30b24441807f039a2114146884104aa01ec1b184dd090e190c0ec8945019e0afc39386cb00d2218c12882a107c6228417a830f11ae32444a743e380f6254442282550592220c03f836309ba07644a2828d039a210406782bf0e4a1bbc321825105420bac1f185f90e421e6413f86210b8a179c4cf894887c72de433e894913ea253a128c18f033a069445089490aa629442f383e304a1076626e864306c601fc1648883108a01ec48a81d9031e06740d288a1129209fc2a98a510bce309c31084150c22018c0eb41d986c601fc422828d0592220c420807b12a2153c1c286fd06860d6c36588d718f6218c18c8c91129e2b94450827f03b1137603f82c91106210454c884886c701fc164888310820fcc1b140c5889600fe1f880c5007d0fce251884886c701fc16488831082211403d895113f225244e48b1f05d602bc431817306c60d0c1ad838f199e235c12d88a118a60c3c2e28065129d0d8e0d28b91070a1c9448a85a908960fca03fc8450592220c03f807b12a2210414683630e26137445082d5195625244e48a431d2913761be8c8486c70d6c29e407f9082211446b807f0da6121c1b1894f148632444508863061a36640ad84dc86c701fc03d867d12a10766667800306c603f4413407f91ae165442282c9108201ec4a8807f0c8906ee18c8173071d01fe1468883101a240c24384a3122a32ac4a280351292033c0d28591086e02bc05280b310c632444a7864707b6071434581d90e421b1437b87db01ce06ec03f87bc83b309543cc8f7303b10f6e1468255141a0fea1d8c9a507b50e163a68b9080f721142b6859d0592220c03d83670d66235c14483850bf21814044894907060ec44fa89150a52113c62488a0870b01ec35982890ada18942278385094a191203dc28d0592220c2ce8255070a369c37c86750bf202244a4881700f6218c390876b1316333c14188a08a53076c147894f0c9a167412a838510822bd438987190d3226c43bc89a30fb201ec4a485cf1e2a196413385290a620eec4a280cf090501ee4208945019e01ec15f459d85d6167452188a107660bd446b459d929e3a54188841d10c50ec616483b1110515b62d585950b52215c44143b1876221021c2cda710d60e1428c88271142167443343859b4e21ac33b867310b21acc30a838502ea20ac2b6886290d721ac33b87b10d660dac14484511082189c3bf85a91092220a435c51d09c601c44a284510c46189c3bf86050b52220c48a8ddf1081219e6d3821b0b8a0e1442c851d09c601c422886250bf218143018c830bca0b244a489bb1105216633b8ca70ce61acc641861502ea108c2a44385870a09ac28c82c913f21ec444184a310af2104424c3b112290e161c285e90bb6320c2748519126d16762ce894f070a184c2f485db0ce61464641459d8b3e25242d489150b56220c2ca85cf0b3a) (ReplayFast.packedGroup 6 0x121c042877b01ce1b0c4d88abb11c224cc376477b85ae1b4c24e843311960354459883302b6215464b89f70dd902360468bca85af20cc45f84331196035445987051bbe0b5a376c67d119117be52880848a2310cc46580d511661c1441988bf11a20b5e1648874840b238445f8705093210cc465863b01aa22cc22a82d7040a11fc6b6850f059232ac43a88c3006a0e6c66380b110aa144446484fd0771144621988cb01aa22cc38282c9195621d401a84550932230c1cd8cc7016221540b980a7016a164431d88b50fee14443b986ed0aae0f7c21d8549105613ec61242058866232c06a88b305ae1c1424c863b116a1fdc3c0877b0d46266c10288c911c621540b982c910ea00d446880e5118602d405385910a21081621988cb01aa22cc3828065077213a427e85ef10aa230c058820485af10cc46580d51166144c33e87b511921e0418d86a305ae3ce442a47059156232438288b7094222f445f8455094610cc46585131066035445987b50ef6266c60c88a491571c1445b84a3086619f446548a38b2212641cd899b0f3232944514817806a164424c839b19720f7c3a9899b0f32329440b48a3902e1192450c63f1a1102f631e83bd0ef226dc66b80bc8a230e6c22a84650986136c3fd87970f3e1de43aa847f07be143c21d8548886720cc45188750a220aae1558832856b10cc04242ab856a22cc0038051117a0aac341849c856b20cc1648875114220cc15588ab116e128445e82b5117d22ae0ed83cb115602b425248ab9f2620ca288c5111065229e13f80848a231c147c986d285572324453855f0556144445e849d1a9e1bf472f85db1de9144646488a70556001c4598a43010a068445087050a221b4a450c1db0946204c45b88bf1bbe099a155c8c9114222dc38284a1117a22fc00388b305562292453c8c318f2167c4fc818b13ea297445e800711660e0c1c583330cee2ec431384f5082e1422450c8c90936228c43a8035114222f400388b3148602140d08c4b0ea62f2c1dd826711021e7c3ba8dcd114b21541998f3891470b243db88b29143076c7c980ac913729d40424899862e02123c3c63f0f0d225e1cd8c14912b098c6f6459d8bba16723e1c5770f850a0614080848f7b1824312824f0ce91c1654c88b6856b033c22a867d081a232c42a8da7083a22c43268295021e1be41c38704842716342898491019e073415f806f056a1e0435186ff1c2e069c66d87bc82ab084c0aa48938662021238ac6610bae1c52356c0af0bfd04ae47a8949025625b201bc43f0d5a00da22bc45908ae1fe2439c24d1ed9148e3018523194d0a6e37486050c42138c3c1417185f619446c8829b01dd05ae0b5817090a721f4560891a906320c44a6806911dd20c64fb8333052d202626287f88d4f1a9c1ae8150874f26c43bc82b5057d09661b185470a86147412c413f885604fa008c42b101100361d38011001a03a23c8c02b00621e42291c6750296148a40bc4591a861fea0f6c009001e07b23f9c0cf10191cde26d8c5e8bbf138c1c744b988a2152202fc05f06c615221dfc603004506a624f85850dfa00142aa82ad0971068e2158474810b177c41881a3112606a404288ad0fe6228c10ec497077d068e2ef81a30439177e450889510e6177c6a788aa8bbf226c0d488a31156021445681db0bbe02b445245df9bbe20c21dfc00b1a8d064e0e6880c810b064c10e83bf0bbe224c4188193112e1cdc43988ab043a22840d480350936062c7288d5310a627dc28180850cb902b62ca80ad0e01177e0c9889701aa22ac45785df0be220c40c988970e6e21cc2ef88c11135177e0c9821d07960efa0c9c1931126068e16288aa832722ac16481a310a620c40c988a7035221cc4518b99151222820d1c8310326229c0d480af034621cc58f871b0d9606fc45141a3859222aa0c9c8ab0592064c6fa8892832720c445585df10a606a43f980af03261cbc40b849709a6228c0058cb6832721cc4668831015e06a444c889b18f61b0c36489b10d3a1bb4655849b006a0a3412a855f0b1e07345c88aeb1a3218a4121818f0326068c3c88dc718ee2dea466c59f1155231600586c08353228c45588c503520b2443941a9915620c446688a711a2226c25181a891a3377c65548cd9156231446682c5112523364558831119a234461e86e71141234646688ab118a20c43f9889b0946112c46886fb0ac222842a180b708aa12340058d4891a3157c0ed8e5110621fcc12083be919b20c445585950b52377c44d48c5906222ac44b821d0e6e2284439849d0c8a0efc2ca88c19bbe228a45cc39709ee11c22efc3330cc234cc32f84f10bbd22a62768470914b19f44574085810a21cc44ac8ab0592225c418873781aa1edc4574085915617141758b93114a021439b88310b2a1c644d1871b0d96229c32285650b22226c6a784a311460b5c4504085914a2e4c45388ab1a0a214c44a8333112e3d0438c89a3114e171410e88a10df6021444d48a5914e1714175899f0f421c7439bc9c9114d117e2518736813b0274067845e84eb011c022829504e9227e161888c8a97113c2a5401d8b8e173400e489d8a1e0092297c65104aa0df4389871b0fbe1b2c297866e9117122405c8a7689cb14642748548895b1394256875b142d221e33e886e91070a444704681851e1a02440c58b1809)) (q (ReplayFast.packedGroup 6 0x127454c40db8e66166c41a808d00fe127432284031532162431f8cf301b6210c4828811122e25540e684510fe216743d6857d0bf219cc33387fc811b0b140468007009508e61cd8d6a811b118416382c5106a1fa441c882f109a30343b884870946204c32188431bf220ec11c88550dc600b62c8839b039a322c1de83c30f561e940468b970b9a3c344cd8799005a1fea11cc8350aa613b42f785550a5209c41da80db04711dc63b8878793f2211a3b8cc0d109a0b1c4178a990da620ec0e6877111c20a54326878710851dc63b880a10f56210a452ca990da620ec4408797136e322c4214239843208e242ac85511e920de0678bd8906b0b1c2cd80d5059a224424e8645106a248c42785951bbe257241ac59b0f8b353c166459b858a012a111c4f7017e1f12042c2230109051e0a3808484ff09fc04241f383e6021219ec59b0109086e10d833c862f0c5c0424833914a0212413c82701091f0e3e180848e2b1c5404248239a3e02121f1c3e3010914b629680848b3b167404241dd83ba0212174c2e9010914a6294808486f30de40424103820602122ebc5d7010909c613880848007000c042470f8e1e0212316c62d010909ae10d826a903b29bc042480d94860212115c22b01091f9e49980848f7728f4042405380a602123d9cab501091b7636e80848f6328dc042478b999e021213ec27d010909be13780848f072e2c04245778aee02123b8cb3f010918a653880848bef29a4042404f809e0212104c2090109084610880848bc3178404245f5843617da106c20d01090cee19d808484f309e404240578436015a145c21b051506260c48084847308e40424235846a021211bc237010917b62fa8084846708cc042423b847602121a0c21b068117762ee80848bd717b404243358bd60212192c32501090c7618e8084836b06d4042427b84f60212197c32f01090c8e191808486530cd404242658652021206cc02f190101ee0e680350a9e01ec3148bd7033e01bc132825d0d1e036434d41bb868606ea053c0a716a11d1e43082be8e831c4c4d8880c8e6332b432c445788aa3382212c465017a1db20cdc4df08d61ddc38e86810ee21f643b6819b035e0954326828f146a1f042e385cd08ad082e3d08c06827b082c042413b827a04ea118c23101090cde4ad8f1512a909b641680cf10c9088e1378ccc84430bf43268295039a2bcc39087250e5a1f5434e82d90cb2088c11081ea828f0cdc296866109d2051a01cc1cd16f206943d6871d0e521bfc01c8b1e83db01fc45e403983da00e202ec05d04d90cc60e1858684ff17d4198827f084a29d236dc33701091a166178a5d16ca021230ec61d010910be2a3842f0285193e24583bd0d09184e4d2837c886b10d442780d5106e184c53a8085142a20cc36d82eb06660c6c416883510961d04164882f06b6193c36982c114ba211a327c82f1076127442188411b32193c3988a3a8e83112c25187468ac3112c2cb85608db71984309c84b0c2610b42ed849f09fa20b421a884f01aa20dc32f806514860cb441a80851066366436d8731105e1dfc2d5828500d61d02398c19d0d021c4c4d8835b17211b6e2ca83dc8c2710b42ed849f108213f44168435109e035441b853f10960b2432f80650da620bc175832d106a20cc1ad8b910e42262c7974435886a184c2168add0a3e329a309ca5d108e19742f485db080e14643d885c50c26151442584a3093a20ec42188410b161b5e58e867b817a1e5a309c5e90bb6101c28c8822886b10d432e85e90bb6184c20385190ce510d624f842d1082210c33d883b0916212c2cf85ab0b2a329c423882f0e620ef4287839b08691066216865c822b1be43d88599103a14643c584190229166e18e859a8cf716a44254667971a021232ac8d90109179e24f86670109169e31384ed8bce02121dfc28d08aa19ec12284c314ba213219ec2cd0b4e0b1c2f18a5d13ea1e0c1df833c898f0bdc02e87bb0e06131c078865502221b5c36d872b0d320b741548183040d0e7e1dc84ff09da0e7a05ac0b50fce13141d187b28bfb041c46345b98bfa07fc2dc431784fe0c5c1c7476f8ede0212455c96f01aa23d2452ca4f146118063008df690ff191c2e7865890eb13a427c8df6904f0c5c0b984eb01fa209c09244dd905a0a6e1868dfe82ab14640aa424f8dc6181414d8a9908be19d433983e10dd2137443f8625070e15dc12782cb04d637841b84861839a1cca42ac007108d200625087f79086001c4a24723837e02bc71246b1800e01fa109c96d0cd23b2c06a88fb0936256c28986b0807f248425086691d96256c447890d104a033c39786fb12da0f240e681a10b1a16a401f82c50896041c10986c987b61c8c39046b18b2200d44868825058a041c06784370d920f6c05980a51c2e1ac23bdc49d10011d7e14782f71bfd1c16028882e8ddb1bb427c8b468ddb24fc27e88608a231d7c09342d7852a0d6c561420586361612083c8bf05ae10cc4658833020e0b5c41980cf0409041e22a8651020d0b5e38284331196035445982d7059221d441980350c761b4c243851111861fdc45e849d117e144c067877b0d92039c0ad885510621bb2364c1a10b221b0c36286c90ef21e6434e884908fe2f5c22d8cdf0fd615a23bdc4331196035445982d710661b4c45f80cf093a1c141648875006a) (ReplayFast.packedGroup 6 0x163c04885e51c3a189c2fc86090892105435980710aea19dc0c78145071e0bac1468985185a0a82048c15d0c06101c30486030796052400d80c11956003c2cf840100c20704313809108a2021c06e8bb10cba065c0428783039a036c470821f0f26063c2aa81dc843f1c4c38d89b70d961f3463d884281bb0b24655838313ea03720e0c00f0292006c0608cab0bc613b40cbc19d0796040c591830f19a607343898035136e1f34421415d87960b240a4801b018232ac007859f13f2189431085e30ce614ec33a80dd8306040a007c2c907960374164801b029203042cf800f0d660e0c4fa888f02ba189c0c1845082bb057465382f30686179462b86730c2a09a40c1882a82bb167c4fc86710c4a060c29d400f859220bc00d81490182167c4fc8677001e22143d884ed111e09c431382f30a760ba4158400f85920a3441787ef0036052406089f9090e09541e583750a1e22141de80cf09061e0438e86a30e522a8c15f81d1001e01a42528353016e0c34288400f8036052406082c90316223c18782c9105e21ec3f7801b029203044fc848704aa127444283bd019e0ac4241841d0f02238438e86a30e520d444d08b23063e2a8c00781970d1e1f3a0a4c2c900360f2c45380dd080622245b681c081bb0f14133401b87960f140ae81db04ce16440d283750cd20a340e68b1100360eec4218c8b043e03740a480d30f5a090c019871d06c20df402e43bb82ba0f2c1e281db04ce102c58881a5187a153c06780af00d21bdc06d898b1512107474b89c882bb0b241e583c504ce22140ae882e837b19ec440415d879611b41de8255019e124c0de834302ba2a8a0dec3cb08da06f21dac49308aa23120cdc0b90335007e05b8e09003e09060d28240818303041bdc2c50865030616488890786211c060896d0df220345b681cd0382246c6a7842500d107061da828d108e2dfc2a740c1859222240e0837b00d2211c12a83c31752119c2038477039a03042d4844316b6387431385f90c1217142f5841f04b22db418783e909a236541dd87a50b050306164888907862ea442381c106f601a42338407018211da1bdc8471a9e030436941c185922224423837b03810306060891a83830f0c5d4884700d2119c203847700d20b2442384590c8617ac16482710c4e111420d81c088ef18142ca8e1c88cf19dc40c8519043a255222cc889039a2db4212cc03019e25521e1c3c3059222221e1c6b303b60c740ed836711c20a541a18af30e42262c162838308660ed44e1896d0f762db417a82a8876b076c717884706f725540568ddf1a9e246a0c1c34306ce1acc470831d05f2060c1608b91039a1c844c582831342349c0c7837b076a25540e5891a876b1acc1c1852886f71acc6a785a9089e169c71741838fde22140c18d4f00d20874417418390f622143f7836711c20be432686b3063a0d0c146825510fa123c1de882f04d2033c55185af020a1f5c39087270e2602cc052872d0eae349c16c82db09062d5c0c1847a863b099c38883c485e70c4417c8851083a035a174c76b0f150706453829d05d20d9c44c87b3038208ea174c8a704320a34470818905f20cbc18e82b105e6211a158cd3f05d201a40ad8d4f056202b218ec2f9051a09544aa8811120a210c4428db51392069426c80af02b6164c389871b16b2245c4d8869f0b8e17346a78c8715f2290403484c700ea2d0a179c82f174e20b44e4888b0e2601a44db8d4f015a322c41d42e99a7e124403484cb1a9e02b405782b181b62142156c0af102909a6417885102c6221211ac9551a7e211a10cc4050a45077610c8234823b069421b817d01660294389871b13621b2c70b82b08153116405484668183377c4aa408d858a077403f808d023a0302046c2c50119079e42a8948811b02340ee807e811b012c15680070db6023442641dd83ba166a046c683011907760ee80d5011a3a7c0ee80d50db60ba20eec73304d2079c29681dd0c521c22156c81d000909a6156826103cf0b1c3828733011a353c0f342618a5a0dec33042238e0a079e34181038206213206dc85d0e9220b2046c08d01b6127415681e70df61adc23b41e7906a036c16382c5011a1b6c025870503ce088c42641e7906a036c16382c5011a0bac194831d11c2012c24e81f703ce0ed20fbc49d13f1036e162804b106a023418e88e106521b6c162807f000e0bac06d882c832b11541cd842481b701fc00382c70e0a0a541a280db0946204c421883b0dc6051e2c7864e81b701fc0038345052a0b1c382884d09be193441c87e90c8a162436981f70e421cb43cc87d50b3e0b6c32c88550b9a171c4528ca3032a03ba046c2c5011a161421a86b1028d02362cd80db109a20d4046807f058e1c1424e86d30447353c081c95b1bbe248206dc835011a01fc24e810101b6238408180048203146408040db811a01fc24e86d30b3620d4163808d00fe127411180db03cf0bcc32687050c8a0a541a281f70e421c9439686ef05b20b6c0f389f90cd22a646ef880310ba246c0768bf716f209a413085b700b1079e2cf8d4f108e087c41d40db8b3620d4046807f0446127439980db11c2079c4fc83b58c9a19a424e86450b120ed431f8cf3108624144088865122e25540e68295068a07dc01a87f10e422c543d6857d0e5a09a413082d905b616dc0768058876b)))) (q (q (q (ReplayFast.packedGroup 6 0x3440698645018208643fb848707c20d0c2038641052a03ec21982cb05da1edc420875f08aa20b470880230676297432e868503ce171430a80bd1a4e19cc03887130e32143c12b89b10ef2268c23e86f3057615e42b240fb81a2353c0078033089e012c22180d301820a540168219080e0d0c2d4864507c20b1c046807f0ada1c1437182ef000e03766d889b481a300cc221844f01ae1d84060cba90cea19dc20386090a4201c2019cd4f018216a40078033011a17dc1654033806616a43de80710c8a121c007804b10022b746a7802d017a189c32e828b058e1edc219884100460a3426e40bd8dd218f4007804b0b8a178c2f481e7080e12ac290867706860dbc4708b2b052a014438287e91072210450c84550356149c1d28bb50e261c6432989b113460af43e3856b01a2073c1d040338b52353c016800f00c2086401980bd03ce034c06e80fb0b8a17a420381010d720f241f68397024202540bd8e110ada0c9c21988e10356184c2b5410181f616a46a780bd00660a1c12783c90ae20fb207dc5a901a602f40198d4f0e1a0f2440240dd8aee0cd431340d39a9e0306007804b007a00b205ec033005a086403085a91a9e003c02580bd0e1a1dfc1e483ed075e101c060807f000e2ab432e89f101bd030600782ca807b00f455640bd801e012c01685e3155a353c007804b005a00f60038e728067003c025802d0b52353c01e808b0d72189c2e280330bc60b2c03f8007155900ce6a7800f03ce003c025803d00660b2c595808c806700f4382402d8176003c0168bff006500de41d8007122900ce007804b00a220ec01b800f009601440198841105e12746bd4037801e012c0288115105d00ce007804b00a2210c230800f009601440168433091600cc01b81e7105e02f42a983bf105a030406e86730cee034c30483710c1a111407d840681bb27e428c853b0a3a101c2f2877e81a719cc33b86090ec205ac25c40c187ea13ac20340bd801e012c016843300a200cc23081e7036620ba04bc435109900de2cf85ab111100ce2c581bd00a206bc2c5839b09160ef40ca80bd0dae10443a88ac7006e0f5a016c0c101ba0234163800f00961c14131810100fe001c41c87e90292121c32188130e0218fc421858f039a0ef4016801b006607ac45086f4806711541de81cd0b1e001c3f4883904c60c240c7819f0aa6228409986f50eda101c0f78409088a1794019861f0aea034c2fc83970b9616043b38469012e0a4a069c18f0aa6067c0c88455077a07342c780070fd220e4131830911421d443b68133080e102422285e50c3e15d42fc8397130a16043b3846907ae1e9c04b80d30ff21d9432485b88267163c1de81cd11421cd433484ab0a322f9466c8147070204cc66d8a168293003c025807f000e0b1c382808d13f2079c0d088a48203003c025870504c602b424e89f9003606842e78b3a81bb0374163800f0096223c426800700fe040c05640dd801e012c21a800700fe127437e81011e99030604682c7001e012c43e883b04c6001c03f80ad093a27e448d81cd03422cec44a85c50dfa248205dc4a3153102462e788a680731fbc442882f043a223a007c0c1058a10cc6a78069012202ec30c82890d66138c33b851d1b4e100430d8285114e096c30286030bf2003c1c583b311c20bd401c88851a7e20ba01cc8e105ea0f2401c819d15ea073411a87190d3a101c0f483af1b65030604880bb0512369c2008285114e1814301800f10fa101c48b81cd058a0e2c06e8433076634cc390819d11c2169449040bb801e02ec4e78d4f00d20b142198da702aa02ec16487ef105e125c4428d3f0016087417584891e4a223a05dc149058a10cc6d381551a9e01a40ed80910c0a17e400780bb00720d0c3598383030603045c889f50e4221344c5815c82ab16a4251825902aa1e3205dc1491a9e01a42d480910c0a180c2fc8da7001e07341628433051a00e406089f9090e128c05d819705d627d41c7876b03020ecc06b4197816e0a3469f8bed0e361a643ba87d9032e189c2e285e312b607062688020832f113c2218401080d02ee41c88430fd211540cb82eb071a37fc416841d0a0a1e2c470884d033a275432684d10e261c6c34c8f3516922ff43ba87d901761a2423286590e7e103c1d4419793ea0e3c426876b048a20b201cc58d003e1fa401c415d816e0d4c53f82eb031e067429441498122181400781cd058a10cc41d814903b617e46d3891701ba1c84392872713161bbc3658b79037e030406d89f9083a1dac25288e1031624840c18af50f15052600780910c0a17e431f81cd029227e416284870556127448b883b051a01a406e80cf016e1c946018d190dde07944c241498122181400781cd0bf203045bc89170f5a1ca406ec2c510761fcc2194091801e1aac33a88e106860dac35984e301ba024414a84510c4a188c2cf85ab0b2a1714060887d058a2bcc2198c2b0e41024633a86b306d6138c06e800f139e19d4359836b09c603740ed8091063903762d483c681231aac16284330cea0dac271834311c2003c5c8872113160e0c048859f13ea188449084ed033a05f2048c6750d5623841a1836b09c60b14219800f07062e44390898b1076200c0ed80c1139209041be818305ee01a438a8920803725546ef8846801f0dec12a801b029203042cf800f1956) (ReplayFast.packedGroup 6 0x2b418880d70ede036a00dc0bd02660f6400f880d0236229c04681070122006c0d28115018a13dc06d80af08150456056831101ae036c0dd8384818b007c0468107034a127452b40bd803e023408381330122003c02580d5059a0484448896f093a0f646a7858d034a248c01a895d09260ef46a98c17117221c200fc00f022a02f400f804b1156035416682b71a9e248a00fc13302ba007c2d483c90189007e00f89170306007c0ae8133022a0b140838b6d04aa0244007828d039a153c37a86f713621e6419b892f12ba081439e4183803e04cc442401f82ba04cc08a82c5020e2db41ba80bd0122003c08d817b003e222443e8dbd019e01a4418849f10a20ee418680af096e238200fc13302ba02f408d8115058a041c5b683750122060c01b891b061a007c41880da83070b1408380910b1e00d400d8493077a30f460b8069072e127424f847082f722446ef892282bb0b140838255022a04cc048800f07b201a405b845f125e05744ff815482bb02f4162810707b201a422f8091016e095408a81330aae24bc4ff815d02920bac186866109d21bb20aec3d900d20b140838091026604545b68ae70e361dd4389845f016e095405e845513fe32dc26181490772220a0a4c921076a25b205ec0bd0292041c1878091026604545b683d9001e0b34025806915ce1c4c3bc82550da6117c2438ee902aa057448d888912aa00d46c0415d861e03cc48b866d0cc905564b78923076a25720a4c00f058a1b4c2b9804a817b0454099800f017a041c162804b1156035444881cd112904ce00785ab0592012c37382cc817b04545b6830f0122003c0a485a9026602f401b413390fa22444428493077a04cc5914149853a0b2c0488115079203140a486e700d105265b6830f15ce1c644d1814910fa22044444149861e00dc78a801a822b167c090804b059232ac1e480c5028e0b1408d8107061e04520a3c59f0242012c4fa85e314ba0e2c313853f13f1046e081888e822b048402582c90b3e024400783c9022a031443e8891110a124c1de811b00d204cc4d080a1015e1dec4284133819e09543898779084d046e08d83528243003c0fb82cc822b167c1e481db018a024408a8917019e0a0c0e68740818b003c0624115812202f601a8cd2812302f4420849d0f0e02f4420849d0da6003c42780d500960b14083828d059220bc21a884d022a2b040488120822b003c42780d500960b140838435109a0c3c08a4121801e213c06a804b059220bc05e8841093a1b4c2c682c5020e06940e6828d1d56272456087130e3217144db869d134618e42bf83fb0ad20f3441d4115801e213c06a804b058a041c21a884d015a0c441ce40bd801e213c06a804b058a041c21a884d08c204544538121108e02f417580ad0622035c41684bf02e61e2c4138379084213ec027840704221f0a090c00f109e03540258115114e0b14083828d086a2134164882f1d56191c2cf8cab09da18e43108843107617e422a83bd0b1e315431a40bd801e213c06a804b022a0b1408382c9105e272438989b1024220b40b9878b068602f2090c435109a003c42780d500960b1408382c9105e272434c87d9034a1c7408a88a70c8e28d42e28639041620ea08ac435109a003c42780d500960b1408382c9105e191c18782830d321f6409088470b9e045451a817310590486007884f01aa012c164882f058a041c0ce8435109a0c3c2cf8cab0792210c335883b018b128c0624115886a2134007884f01aa012c1628107061e0b2441782830d321f6438c89a3033a173c43f84c3022a2fbc41d41158946218a080c4630dc903ee1db83fd088a1214692854281e7173c1cd80b7035603cc36086331d1636da079c1ab0b9e3a1c3b940df816e0d5a060c19d018103760d086510b1a0734799835b052a1c843928551194a1bbc35d8cfc81a7171469d40c182b60c342c940bd90c21f1a056c2f905fa0234083403d873612540cd403385d60c043dd402d8fce035a011c24900b1003e007804b005a00cc011803c80a3177420340379236245c06781cd0e822722011c033004600b4007804b006e1edc11180ac806f00cc016800f155a012a019c023001e012c01980d70fce3c2401b818b017a0c842198255018237ec2e28051078a20ec423828d0a4e06ac38987191362268c6ec86050b2a1be45aa858680a3003c025803301ae3c2401b818b004603046fd85c5017a0c8421982eb0fce00b40b287b7015a2db402880db0b260a3442940c18066035c78480370f46148c01640bd8066035c7848df3006f02f400780c103ce012c01180370b1600cc06b87e701a60b1c03f88970e09034e219821703562ffc0288d2d10810306011802d094a27e2019c2d5004600b4007804b0066062c10c83c5018210cc06986050b2a1be437480ad0b0e07541b840d385da0d1406980511076211c744865d0b8a0cd4309833e81a70b04068c01b123503060198023005a003c02582c7011a17c421c870501b6057c3dc4033805a003c0258345052a02f401982c7011a01fc17780070e0a3dbc06e4033817a003c02582d508660bb401980f3108102f6011802d094a1b4a019c00f08660b2c007804b004600dc01685ab00660cd43dd85f70cba0cec20b850901be075a019c21b03ce06ac2c58d2c804700b4007804b1a9e16a4019844f0886)) (q (ReplayFast.packedGroup 6 0x40c65540298006007c014872f005a036c655402d800600a4397801f058a041c00d800f0122027c034891712ba03043d8802c813f32ac014409180061cbc230801f058a041c00d800f109e32ac421883b051a09540e681cb0e7a1d34016c67d020500a600180291a9e00b2035c35b058101a606781bf0e3e064a016c01f058a041c00d800f00d2211c4b78955123602bc33e8491006a030441b802d12d901a61628107051a0f140018461003e095400d800f034a01a44278843107600e428981f30e9a0c3421e88e10cd61c4c328835b136216543ef866f0f8e17e41984069815e2c7c38d86cb037e1b3448b40298006007c16281070592006c007882d10e221a43e5886504da124400c80db10ba0f142ca80350b220f6c0e185870bf219f4437880d073e23841ad852e80330b140838003003e16a425086fb039a064c1e4858d0d91000e00f82c5020e006c0348019000620b4014886917322192014c00f0032000c438806b00360a7c443400380d6003c00d82c5020e007c0348029016e027c032800314fe14ac048895a80070c640c7819d04fa229c2108003071d027e034801b0052125c1628107016e01ac00f828d04aa171404f80ad13fe11545cc800b0a5628fc71182a5072e130c0c7819d07720ad44b640ad8b8a027c4ad806b06323c1204fc069003600a424b82c5020e02dc00f828d09a2027c1878283096a2d2204fc01b00d6003c33e89808053006c007802880d7003c00d88e1013e01ac014c84f0a0a00a2035c8e1013e006c1628107003e01a400c828d04aa02dc24b806b06a61c4c38d89b10e561b2c3ba8aef15f2321c60084c519521ad434b86cf0fc202b41ad8abb05b6031c07a40ad8036125c05b83530e361dd426282550e2626c464386990fb21cac00782b312f6134468180211ec61cdc16e85b5193501ae470809f001e02b403582b312f501ae162810711c20bd4007801b003e01a400c828d00d6027c1ad8dd71d2e175c708827f080d027e007801b058a041c00f806900320a34438865106b6027c0c082f51019027e4168497016e1fb412a83ab0fae1c4c38d80c7019626c439586cb0eea2be416d8c01098a03d436786b480d70954175806b105a21c43f6885b075602dc24b835b0e261c6c3eb89b10e561b2c3ba80c701962be40368c01098a1f8c3d484cf074501ae175825506660cbc57a871313622bbc01c8af50e261cac4d88b730d321f6438d87750d96095405b8497190e3004654869700d625ec3ca82d7040602d2035c4c509a2174c01040198036003c0348019007201ac20680918cfa2572035c0690036003c1628107003200e424b882512b6002c2444039909e00a633e884c80330b14083806900360064146880d0536210a00cc2c5020e3664034803900d600e400d815b00d2125c1628105020e3664269801f05920b543f3831b0cc201945b6830d0262108c57f83591e6a1c6c28486c5003200a434f87750956038c0888ca9000a04d407b817f0d1901ae00d815b092e134c00f82c5020e095416488e1051a0bdc6388d3d16861c4c38d8019005200bc34f8cb500d620345b68201038a061a035c395013d00e600d815b00d2125c16281071b32134c00f800f0abe167c3d885e313ea03040ce830d026201941c58aff06b21c4c38d88e10c421b1400c8029005e2b8434f877501c608f465a8ca90f7e1ea45fe401f8592006c007801f00d6167c01c888f0bc627d432e838b0c4e188420b839903ad021633e801a80d70b2400788910036389c164806b003e2214417801b10fa126c1628107010a056c05784cb061a0bdc016408586ea20c4428406b858a041c1648889105e006c00f887d09360a3412a80b70072223c035871b0e321c743ba89a3160e2c346e984c310a218bc44d833316da198c2e2810080d70b2401c888f105e0b1408380b7051a0a941518b6d157100e6164801b001e19f4448401f803e01ac581401f9a9e0b241628107003601a441780b7051a221401c8d3f0a560bac00f82a480d70b1408382c9051a20bc00d84a100d2221405b80391a7e14ac17582a513ea007e5b68942803702ec00d859f0dce034400f808d020e02f4099801b0b3e32ac0a3811b114e13b431086270122003c03480b70aa62b844fc83e500d6121c29c8317010a238406d854d02ce11543908f3312b9034600d859f0dce04cc43e80bd003632ac44283bd0122124c067801f011a041c14681470236003c448864704aa01a422a86ea818b02dc26f8311132a11aa01bc35b11c1006e048801f011a041c05e801b00d202dc12a8133125e27fc01b8889076a21f201bc00f0122007c0468107017a006c0348255016e04cc49789ff02aa11542468375006e30f40d288ff101a29fc14680cf086e0524389871b074a300c017824513621b2c0e487c906be049a01bc00f0122007c0468107017a006c0348255016e04cc49789ff02aa1154246891b051a033c0058035196e039426186a31136052432386e4803704cc1ec801b08da0344444401b817a04cc1ec801f101a046c0468107093a0954048800f0036224444487ef10fa2214323828d09260ef446780cf039e0744375845b08ba00dc27384f309ee315c42885b3062202bc78588150fd6313c1af8157035e2d7201bc0fb08e1006e05e813307b2007c406811b011a041c048801b006e) (ReplayFast.packedGroup 6 0x19e404242498a3a0212121c60b010909061b68084847b0dbc042423586d60212111c3690109087e3078084843b0d9c042421b8c12021210cc6030109085e3028084842719c4042403f893200fa105cc5d0959049e6188126840f0bec13a42058c820e9a06fc00701bd07de046865483e70be441e41f1861e0fba0f7c48d1b81002e246800a83ab0bc40ea419d89a606720cdc295033505c6001817082cb19040b241eb87221d0a0f4c3111e15033606a80cc80970a1c02541e78c8221220f2c08d124d07860018ec881ef0b1c07b41dd8006247a0ecc4e1082507561a485148397000c41041c986ea040a0dec00312ed06ee28c80848367000c42541af8006242a0c6c0690cbe17842f68ec080a70634118403380660c0c034830106ea32840298ee0827f37642b2856b123e16241cb813e835306ac1878b23138a21fa0cfc5c50b9e3b7a0cec0b102b6044a0cdc345057506560ca8084832f0c8c0344195827a2a6a095c00312990046008842b0aa604ac203419184aa19341478c588317000c4b54131815e04c20c3c3ff080a141a0c1c9a10bf90606042853d1d9105ee030808508a20f8c31385b10c0905ce0f88976825304a403441718bfa0c544bb866100ca2e3c567416b80da1f442d1416780d20cbc0914165851a218405b80cf091a300c0f28d1882bb196456b8f3282ab1ab42fe414985fa23820a3c003123e16444b5414389e201a2099c4ef00d104b61878282825713cc56f4121827a0d8c31640c185b20b6c10380f10181046e17c811b02f9041e0d583b11645036e00180fb01b5040e14e80f3800623e407d8085068e076c169404389ce11d201cc00308c2010c3c287130006016c4bb89c311c20a344d08db7060a00e441388f88087000c48f80431095017e26d85cd0cb1010e39589b1073612ac12a800300b625dc410890b01e6001c05b849911f20a34062806902e6209c3c584eb065e23841a182f90c9a270c64382db0f8e0b64055871901d603d40c281250da21a3c021801300561a4202dc05f010a10d40838003129a016c2748103142a17f444d812111c20bd46388713052211544ac412180b613a41dc8102823b000c31386230b62181a083c10300b6161418d8a8900d21bf42e284e9142a226c0018a5d086a25ac2fe88e1035602bc34087191346041c48f842b1e8a22a2083c0af03561a0438c89a3067e1cca081c00300be03ec042405b80be021402d80d518fe04b420c405b8006040c2c48acf00b60a1408a8627123e11146fb879d0b163dda02dc003159e040c2c4888d020e32ac4b58591123e112c08e86271bee0e2c02d41078b12017c001858d1e5625ac2258c268207040c090810700d1048627e83331c31041e08185db020e156a08ec44b0b2e0f7208dc7130e560b5a08ac285103d041e08185db0e2e17f417b8435051e1bf4001894d017219742eb84c30aa625ac0d582a70e361dd465b89588207000c5678df7000613e452e896b00b60cb42fe831b11c20a3c44d81ab1ba201a417584091042242c02f8085086a02bc15387130e321cac4d180a30dfa2534790835b02e1028e2e4856481170bac19980a31341017e04581070bd21ff408a810300be10c433b4115820e17a404585d4820f022c20c4103820e076408141078bd2040e081808b080e1464274842e8207022c08185191d26040c27a865c8207040c29f86730c2a1972081c677052e040c00384348207022c00181031d862532081c10300c6022c00185e9066a101c272816b020e25342c282df165d041e4a68585085606a443b4103811610b40a185488117180c33985db0dfa180c001851d02062b7431183f30ed201c4045867f09ea155c1e485530b6229cc1f541038bb6147c32e4101816e123422a8017169103ee06a88f8817f02fc03440f7858a0d2c43c87050109036e1a180d081af000c44640d18df20212064c53d0109030e05c85fe81830fe438140bd90d601a205dc6a50fa502d61978068815b0c04186883100d1029e27b8068814702bc034409f88561584431409182e601a2042c00312f1020647081a50f2501ee44c82e280d3000c436404b8b5a0f1a01fc035014e01ea01cc003062221b2016c7991336329405387fa8053129c2a1401f810210fa00dc0c90146038a00cc0310e15003e13d881e8007003c00d800300960354427801910e2007c44882c7020e078438d86cb037e033200fc00f0006012c06a801910e2006c42781650052041c181802d1246164c0d2801e805b000c00787c5009500a600780030096035400d884f02ca0b3404682630d0625ec0c58d4f1156248c4ae81a10936033c685401f880622aa00cc01b0006012c00780d505663a7a001c01b001e0dd4162810704aa007c0018029005a0064414890f109e0acc4ae897b12de353c24880cf108a248c4e48591006a1c4c38d83db023a26c436581c91546326470b8360803300a400180390032140c44d4019810a00fc00f82c5020e00a4082837500061184016812b034a00e4197801b12b612440678019078a24840818591006a16542ab843707b620fc05081c30b0e181c3b580c2807f00a4282884c8073006c33e8029000611841ba8831005a007c164801b109a084c01f402d800600a429a801b001e00e400182c90e5e003c016895d02f632aa016c0030e5e00a429a801f010a))) (q (q (ReplayFast.packedGroup 6 0x118405380bf06fe238414a864d068a1f6c39087270e5a1f54365875705b22abc32c81fd040212c400081a3123d000606784930002054c1aa81610d2e1b3c3c780f50a36079a000c0e301ce02640158000801f0a9414b82d1020617f404682f3109625640fb8019001e247a00cc1590616033c046882103b6124c0db88e117ee0a5432683450fb61c84393872d0d96075416c80e7047e00620dbc493019e1ccc0db8823077a02842d78f2283ef0a6c05f81f682ef085c2cc8624801f10ac225800f002205dc2a242f5842e1c3a179c08d0bce25da021c42b0086101c1d684f308e50bc643082b8854f07242fe42a585ba04aa0bbc867089605140bb81bb01060a9410c8407075a17ac21442a5854e0a92168c00305a10b1e13f8660854b199c203424184820a920aec2c702b90bbe2258597056a00442b7423d850a166411e42e78142048a171c0a7088e113467442df84b20e3c124826e8567073c5fe4289843a095a005c0b7001509de110838e8017002c65b426d8a920044311424585120912125c38f0a6e188a07cc0f90122177a04ac0910ffe0e3c13b824480c702fc04a80a708f210ac031419784ea06540cb826f00e205bc1c742458e9e03e4038423d842e1894228815c841b05bc03841ed84ae08642ae41b786860cf20cbc23d032e03e417141b180aa08da0aec22101a1055610c82568293000c4bb84a900b5040605f81b10009025605f82b280df02fc053847900c7270409440398142001407480e302fe1e42012c24f0492138a008c4230006217c001806301f6004401281ed12d600e42fe40638006256425d80850006139c4a68455050e016c4bb806f0bfa0a3408c8244804b000c008805b12ee171426184ed152e12ec2738287129a00942fe806f03da0212012c313017207cc47089a10d321f6432c8647043a0962008c05b000625dc2e284c300c617f401284ed00220c3c04a894c804b016c001897700c617f42e284c3004a139c143894d062202560d9810112b10096001896b00b625dc03185fd0896108c2e284c303c237dc0d5830f0b7626a410a8589111a18942c684e30ac225640d98101129a029c2158155004a1a6412487d910fd018e02d800312ee108c037820d00a2018c10a8095111a25ac0e6814903c214346f6809104ea31ca0a4c5c5098612ec25e828704d6093c36e864702b900e600184e70072253204ac5d9084601bc04a81ed07ee093a04ac06f0bb2108c2e2805b00a201fc173850d0976093c0db814880c7112c03780630b420e1c312406380de0854106800300c622342c6896a80c70d0c04a821d012a01bc10a820d0846016c03185dd04da101a031c0030986018a04ac09500a30044273842305be01420f6c29d0986016c001824b03da139c053889f000625dc0018647152e25ac48f81e1062607e2125c20d0b8a130c02d800305ca092c27682ef058625dc4858821152e06cc48f888d050e0c4c05880210e421b1437b803e85df08340018f2b05d3000c44f424b85ca08342e284c300b6000c4bb81b312d6247c58e839b0f3e1dd423580b1050e0784125889e841b155c21180031bee083414342e5800622ec0d94253800625dc4858821036622344b5891f11460e6c01a8f1c841b016c172825300fe06dc10642e58846155c0648406859b000c16642df80b616f42fa42538b7a0ba2037c4230b761a842dd8423000637dc16f806f012a085a037c2df0586000c4468287097a12ec17686150b8a130c0378487004a0e341c483630436094c32382e502bb238417f815c80df0a1c03f82df0586000c44682ed0c2e17142618095039a18fc0d980b10006086c1b18959019e238c3b689b100de0afc1a18ce5002d0bb602d81bc85bf16ec21182de8043266c3ea802085d3108c35042e7850e101a16fc40709ce01fc16ec0030366001c47c426d89760212110c235044601c210ac5ad0896284a05dc599010a095c28f814b1035025603f80bb062a06dc20282151c260ddc1b1836508a2099c04a80248177016c05d820d8b8a0526001897711c20bfc16940bb88460a1c05d80508233000c4ac848d036502ee21184c300b6000c14384070bb225dc4b588e112b205240d9887f06b60a5405d406392ee2384110888c80c3018c030826d0ffd025600184a70a7e1504211805b062a06dc20285bb1c260ddc2df850d070e046431283e7012906de211831500b6101c25e84e7050e0b9c0028c67041a06dc2fa42d392ee25640d9864703dd0b36485882112d6247c4468817036505260a48976859706ac05c8b0b061a29da069c61d01a61c5a163c597078d0b1610b87ae857b13a41dc80fa824b013c09242b7809e04a215ac59710ad0ace05384748563124c5a9412f893200d40978b00855717e404242a78bba0f8a152c21b04ad0a8e10c86228543086c03841798896219c2d68545028a06ec3b48b41075904160828178853f04142854177820a05da08fc10506810156082805480d3047c0344125824a01a2091c12300d10a6e194806885270cec034428b89f601a2143c4eb00d105a60b48068809f013c034416f82de01a2141c31900d109fe19c806884fb0ccc0344275865601a2138c50100d103f607e80688233046403440f981f201a2136c66906e509a6334861084cf19a429240858ce6021212cc6770109095e33a8084849f) (ReplayFast.packedGroup 6 0x21414b80f304fe2a4c0038101025500ce042800100e20a5c03e833505ea09ec30e800303b6072c2fe87bb064a2384019812b0cba13fc4ed82190c42188c2d68098806700cc31f815f09a6346c05c87130e361a644d8869f0e72066c405811314aa074407680770e1502660eb899704ad021604280d6812b0a4c32f862b0cc102160d98071052e072400385fd0256021404a80031be60c84470826317ee256204ac6db04c1023e24a8a4a810b09fc163865f00ff050c7a6407d8526063203cc0fd1bed01c6000800302e5000602d800080571abc4ac4001800206f200bc2790055004e05884df09320e6c39840018002004c12c4001802e0004001807f12b2033c10e88e1052a1934110817506860b0c1c180630bfa1c8417c81630cca1f5c396894d01420b6c053805f81d6048a00ec2f904aa0a543268821121625343c28499073631c457b8ac501561c4c38d869901961c8439587750fb20aec16c85f300be091c3f14013803a01fc1248017000209cc287818b0592004c038807900fa0b0c16a824904e6047c1c7808506c501f60c58001002e01fc00e82c90a1e0924139801300e2256403c82d5123e124c16185fd023e2e1c15640798316000400b850f049209cc03f807105fa2564048838f04ea17f400a894d014e219c0c58001123e041c11e40718b9e256432080cf10420dd447082c30bfa0c3c766828d035625344e887130e3226c44d187db057e00c403c8493123e01f4020c3c9027d00c60488283071d004e0c58001002e01fc00e82c912b22084485824904e606ec28782c3005617f418880af1d9a058c033894d0e261c6c38c87790d96268c02088e10026247c215803100e2021610d8214806305d422682510a85004e32080cf09260ac40f3848300620f441e687cf002615a2020c89902420b8200ec001043a238400e818b00fe005c02080630e42262c1be804b858617f2020c00312b10076000822102ea0874470834300fe143c00b81db0316012c04280031216208403180cf0c820a5439087270eae079c23f845b003a227c2fe401d9316010400e817c80970004110821300fe005c04284930592012c48f40858592256203fc017145e0002020c2f90c9a262c39687d513860b6c32c80a101d6042426181668073192c32481ea8057024405a838e803313cc3be40178032005c0018977005606cc0c588211216223400083750cb600e431f8f15039a16343cb87a113621bfc15f81a719b61f943434039800200e4215804080fb10ac12b8259043e090c12481bb06c601c46fb844d0281018e1a1821d041e1f6a01cc0010626062c2e7891f006a085c117828904be018a015c1b3000625dc4468017003200040c5802b0bfa099401c88e1052a196c04285c500fe229c31f81cd00fa0afc22581e30e49021632d80010072238432682ff052a0994446818b00fe18fc0e6858d00fa0afc21587890e4101fe00088a7042e06040ae817b0442092c127407d923e377c4ac40638f421e6c35187d90cb2256402bc0cf0562124c085402b8006008614e82ce802f00640c58003111a25dc425802b0626173c4a680b109be256408c80cf0c82008400b87210e8d00ae00c8003111a25dc4a6802b1096137c000818b04ca00e4470829500ae171445380630896189c31185970bf2086c5bc83630f5a0e3c3948b6e80c7000445382cd02f610ec110811d06c60e3a02bc64d05fe2534021c1ef12b100e6132821d032a0d8c16f402b911a17f455f83110172212c154871b0eea0096471895880330004048802b004a029c00c8275017e04a4608842b0a8611342208056804b0004048803904ea01fc001888d12ee212c4ac80cf08aa010c47082950c9a01f40878343042e00941c7404384ea087404a40398056062c2fe81ab000622344bb894d025a0c3c389871b0e3226c43ba89a312b211544258165091a3b3405b80388083085c1774039814604ec105402b8056000404880b500c60b3c0008091016a029c24e85470a86092413782e304ed00ae0d980010032023403f89770036238414a864d0002256405a809108ae0d0c16f401b843a065a00cc003059d005612a80b713fe037a007c08d1095000602d82d1052e0a94007818b039217f40ed80f7109625dc4ac8001002a10ac2d6844b00320f2400d83e9068a2384015861f103e08643b48043075a092423780ff098100ae21580388033112c0bb801904b62fdc470401b889616b4215884b02b2256406783090b9e208448583c907d20fc4013801b0f421f7409f8199035a00ac1c0825b103e00e600881788057056406787350e7226c436387db01c218c414c80a10cb21a5402184e1099a16cc3b1401b889616b439d86a30702038412d80a1103e18942dd80428033112c10b8177048202ec042845310cd00560ed80f712b22084485884b123e0f1400c849302b2033c32080db069a0d3c1de858b119e00540e7802b0f021a8c00d80e70d1600c435a402b8902120c259845d026d00662498159019e190418485cf00321f6c15c863103860b141de858b03a216bc36187970fa600e401585628033124c390872713621e643ea86cb0eae1cd407183810142096c00c83bd0b1612042b1862f00570e5c02040198192085c2cc8557011d00061688297054a003c0c581c90bfa076c07b884b12ee0c242e788211216)) (q (ReplayFast.packedGroup 6 0xc40d980930e261c6c38c867d03521b2c38389a309861334270809f03ba1594057828d061a06ac12a87c10ad60f541e9814f131a03940ab810d013a1a6c11681ff0eb900c60c585fd000e006c0008647051a008c4a685cf0cae06ac01c80930e32268c02040238b9e02e451a89c51b6d006e001801a803b0004035818a803717f40de800101aa0a5c00d800d06362384147865100b6001c18681cb035e0d6c0d980af0116056c3eb87130e361cac148869f05ae081c16d8203022603c426b809d0eb9006e0de85fd000e0c340c581ab039606bc02d873300361634061871b0e321a7c3ba89a317ba328c66f85d10366125c0ce8c190092089431986be8037062c02d85fd000e0004399807109a602e418681ab035e0a3453f87130e3626c4365869f0366125c0a7819d1ea20d6402286a6800f000c04c8006801b37cc4a64007831617f40d5800101aa0a5c00180d7050a0a3400381bd001a024400d894d014e219c0ee8ae500461c4c47089b10039008e000835b061e0a340c581ab15ca06a4083811b17861c4c25881fd13621cac0e98abb0de2026c09a8c9e803700342fe8007037a000c06b800101aa0a5c1468285031606ac0d78ae503521c4c26484db1362006c470801d80620d0c0d98aa312b1006e0c581ab051a2b9438989b100020d6c55d811b1786080c04d813501ea1b543b1400d800e06f433e8000800f000406a8047052d000601e803b000e003400e808d011200040c5805f0036013c4a6802301a2001c006801d011a0994453818b0002022401d803d00be006c027894d00460e3c026881d03d901360468a31055e01343d988e0809b0234518817f014207340ad84d91042242c17f864d00a62de42fc824f0a1e05140828083009a08ec2e2865912b21f4c24880cf0409014e32682ff0f5a1e9436f86ff0faa04440ec81a70cb2171c077402382b6136404688a71042099432b8343043a08d4110822311c201cc17f864d009a008c10b80530b8a19643e989b100c62562029c6671d760f8c043823b0312021408b4023852a2bcc39087250e5a1bbc16c82db16f216dc0768022809b01cc046882112160284518817f0ab20a5432682ff039a2bcc39087250db21f5434e81d9034e0132027c01b00760074006808d0112000420689588037001c00e800d011a229c132801b129a013c00e80bf000e0034132808f00f604cc0f0401b801a007400388a704ca0224000801b009f01dc1c7401b88c2006c45382650cae08841c4804f00a601d403d8069097a0782029c221009e229c0468265055e014c518408f803a001c00682650036229c1108223009e06242e1823680f708841c482b680eb08841118389009e06240c38128807b001c174801c80770034007801d8bfa06cc0c58001000e0034044801d00fe02bc188815b09b206bc0e581830e261c6c34c86cb0d3e1f640df811101d600ec470821d00f500ee057815b14820c4426c8111051a0954326880703e603c40ec85c70eb61a4c35483c10dc200f424b8b431ea201d401d401d803a01fe0018098803b003400380b50366062c044800301ae01fc453808f11c20be4326828d016a0d0c110838900e6013c2a581dd003a028c09982711bee078410c81f50475028e0278125025203ac05082db1492060a04cc1db059d017e00680070316051c2c6805e811302240de400b909a2094005895a81130034406800680ff18b403bc16902de01da02fc217114e057202cc343170d00ce1a1838900be0b6a006c733001a001c000818b000606cc4bb85cf00b23c543cb87a10dfe01fc01988e1043a2fe412b407f936216340d081cb035e18fc0e68b3b01b238f40d3825b011e2384620868f00fd0216202829e80ff0a543e78150801b062c003800d00b21c5c2e28a151e9a12ec15589ba80b3001c174800c8093134c05880a9101100360038001031617f4006858d00920164001897709b207c202cc00312ee173c1878ac1051e2384141808f04820912024c00d0bfa062c0248003061a16340d58821109604c4389871913621a744d180d919be0b040448193049a04e402c4049800e011e13e807c801b035c0c58007000201fc0068003007317f418681ab12ee212c04985cf020e13640ad80af0e361c6434c869f0eea268c3ec8113010a15ac32c80470092118401c400d801a000c2fe891f020e25da006c3cb0019024e2fe8b2312ed00362fe81ab00060a140e581b312ee173c1878b230e261c6c38c86990d961dd44d187d90ad60214230800d014a02cc04c864d0cb213541598d8c801b024c0068099811e2382006c25507822d6425784d50a6606e4265800d018e1d143704093811e238432685310cb1023e10e828304820e3c12c8145041902163c2894d092e070203fc18b0002001c2fe81ab000606cc03f84611be602b413e872312b101fe0d9800303561e144a68a7f0a56256203ec65f00fe198203bc2a104ad01c60d584d3059618cc047403385f613644074007800e0a5a004cdcd07361ddc3b986df134622042b18229044e0672003c00100062a2c1538001010a00cc0038657060e057c0ed800303660b740958df3019a0c8424880cf11c226cc14a834504b61f6c39386cb01ce378c00480a1012607ec1e5814900e226747a640718cba01c44ed899702a901c632e84ff13b6075c151400780e2) (ReplayFast.packedGroup 6 0x8060024000867d00060014095400380060034003800f03b6002c0f282ce8017212c00080d5052e003404888e106b60a5400980110016112c01585488017004c008800f0016000400280d5052e003404882e5005210ec00a401391c2003c00080d5052e001c0c588a7002e112c00986270f5a165c3948f32802f000406a8297001a024400388a7001e076c00582e5002a10ec3118627002e16c414582870c01005e0028028802b212c48f803503160e6c0a381db1042242c16683df09b61d643a986a30059003e00680071256212c446800101aa0a5c00682c30bfa002c17c801512b1002e04b80070002035414b801b016e0034048818b001e0b2400b8c3d163e1c4c3bc80191242002c25184c30a8e32744ad400f800e000406a8297001a02d405e8976801b000c42580b1001e0034008801d089604644ac88e3019e1db43bb87790d461ed4071850f029a152200ec00d001e00744258011000a02c4410890b03b6137c32b818b059a0b940a3891f04a610ec1e788a300521b144f6400d801a003c00e884b003e000406a8297000e22640c588a70042112c00986230c4e1e942c485970f3215940c78233027a08441344021909602c400e800f09be062c1728147123e0e6c594846a803f02c400084df01aa0a5c003818b0b8a229c00f891f00261e944cd8024803f000406a8297000e229c0c585cd0b8a208448581db0796126401a8817114610ec36287530c4e2c041588bcb0b62007c6c18392803b003c001800101aa0a5c446804b1096223400086470316035414b80670d321f6451a85c5022a0b9448f839b0189003e003800101aa0a5c006800f03b6000c010801a801f003c0018007000225dc15e822a801f000406a8297001e0b24032888e801f000406a829700ca25da006c18b11c2003417684df05fe003c2fe80b9010207cc0d787130b8e173400e400f91c20bb417f80010ca2001c046800f00862384176800d0316171c2e68007011a003c17f890b003a1db4012401d852a00041ad863b0ca2001c4d8872b15f201b40e280c0803717f4046826512ee175c43a8660801b062c00e84df003617f405c89c303e61c4c2e385cd0e560644006401b8036000200ec00101aa0a5c02d801c801b0a3c17b80010ca2001c1ad816b05ae091c006401d911e0b244bb4019816a02f200bc095111d004e22586230c4e17e45bc8596800b00040028030801b06140604005802e00f400b8013001a001c00081b30032238400e85fd011a099445380050896018427384f30022188c0d885c11bed0076000835b05fe00740f486fb0cb5006600b8007003217f404688a7000a00444194019800e00340d980010c76072c00b818b00260dd40ed829d034a019c16787130e32117c4d889b70d3a16345c881cd15da21cc1af83fb005e017200bc007002e17f4046891f001e00344ac8ddf0e65005e14e807f0019004e003800312ee224c2c2400584ca00f44538867000a0d8c0ba81b5041208c411985eb00a9003606b8003000203ec17680031096227c2fe828d001a112c01e842b0b5a045418880af0022027c433814d12b20f2406783f1004e2d12006c5fd051a212c0e5800704f6000432381dd0032166400689590926004c053801701220d0c551872113161cb401188e10aae1084092828100f1008e17c89c3014200ca006c00d12b100662fe884b000e09ec4ac818b0b160a34000863b0c8e001c24980cf077a233c37581cf001a004c00b8343154616bc39287130f2e1bbc28b857b0bf6071a009c311055a01640b1400d800e000417580b5113200dc0b14009800625dc00080d5052e2034003c039001a06cc00c81dd0012001c00182c301ae25640c580010c8e00d4189822f03f21e8435180568013001c0018013129a00640048039012209d40374013803207740d98001001a191c0c585cf00460c4c00940238316001c004800d036600e400c81dd08c20b94011839b039606bc00185cf01220b0c06b81a1028e00d42b3823917a22f5c3cb87a10f3e036412e87790d461d541ef8bcb087600ec3da84a7113900ee1c986bd0e96359c0974023839606bc2e7858b163a1e5c3d082c313621a8c37f803f01ad00660048039000600ec4a6842b0046158404f82ef0032139c3004023801a002401c80030076253401e83130046035c215844b0002191c0c585cf0cae077c26188670a8a05b4271826704d62fe4311403d8122029c433403b80060004006818b0b9e195c01d831305a500ee004844b007206cc00180070002024413a82c301ae00ec2cb89590232033c01e88590a1e1ed43c086a30e522aec47082f101220dd41a1835d06be03e41738126807b0024001801105160a1c30082b48077062c0d08009089600e400685cf0cae00044dd8b3b0bf2096c311838f04da09ac0a5826680730004018c00301f5008e004805b0002112c08a8051085609ac433854502da099a006c2ed0013000433e80030366072c0d7800101aa0a5c003818b037a0cb4399800d092e01f40ad801b0b1a00240c587330b1a0a74196807d0162000431b8003039a037447081710686067c0698bdb0e421b1412e82bb01d2053c3fa401b81aa0ba414b40078006000400d86470316173c32b80070bfa06ac0e581af01aa0a5c1468023129a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h58 h60 h64 h66 h73 h76 h92 h107 h113 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u101 Z1895 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z343 7),Z3989,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1224 120),Z2194,(R u64 Z3274 64)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4081,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1511,Z2373,Z3521⟩,⟨(R u1 Z814 1),(R Z1627 u28 28),Z2619,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1080,(R u101 Z1938 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,(R (R Z1310 u28 28) u58 58),Z2263,Z3338⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,Z1533,Z2424,Z3574⟩,⟨Z877,Z1729,(R u120 Z2685 120),Z3783⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z3951 u76 76),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u7 Z1135 7),Z2048,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z4027,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,(R (R u27 Z1366 27) u28 28),(R (R Z2325 u105 105) u125 125),Z3417⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1551,Z2472,Z3633⟩,⟨(R Z914 u66 66),Z1788,(R u101 Z2742 101),Z3833⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,Z2117,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z567 u28 28),(R Z4062 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1495 u89 89) u125 125),Z2349,Z3463⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,Z1577,Z2553,Z3668⟩,⟨Z976,Z1849,Z2788,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1050,Z1905,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z365 71),Z3993,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1228 120),Z2224,Z3317⟩,⟨⟨Z659,Z4093,Z659,Z659⟩,Z1515,Z2377,Z3534⟩,⟨(R u65 Z843 65),(R u92 Z1638 92),Z2647,Z3753⟩⟩,⟨⟨⟨Z155,Z3937,Z155,Z155⟩,Z1095,Z1957,(R u57 Z2919 57)⟩,⟨⟨Z447,Z4012,Z447,Z447⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2274 u76 76) u107 107),Z3352⟩,⟨⟨Z704,(R Z4116 u107 107),Z704,Z704⟩,Z1537,(R u64 Z2438 64),Z3579⟩,⟨Z881,Z1735,(R u120 Z2690 120),Z3789⟩⟩,⟨⟨⟨Z267,(R Z3955 u76 76),Z267,Z267⟩,(R u7 Z1145 7),(R u120 Z2053 120),(R u57 Z3110 57)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R u92 Z1438 92),Z2335,Z3436⟩,⟨⟨(R u71 Z746 71),Z4134,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1556,(R Z2484 u128 128),Z3642⟩,⟨(R u27 Z922 27),(R (R Z1817 u97 97) u107 107),Z2760,Z3841⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3974,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,(R Z2141 u58 58),Z3211⟩,⟨⟨(R Z572 u28 28),Z4067,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1499 u89 89) u125 125),Z2358,Z3472⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,Z1588,(R (R Z2565 u49 49) u58 58),Z3701⟩,⟨(R Z991 u28 28),Z1865,(R u120 Z2793 120),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3923 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1058,(R u37 Z1913 37),Z2858⟩,⟨⟨(R u71 Z369 71),Z3998,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1244 57),Z2230,Z3323⟩,⟨⟨Z675,Z4103,Z675,Z675⟩,Z1519,Z2383,Z3550⟩,⟨Z865,(R u37 (R u1 Z1666 1) 37),Z2663,Z3758⟩⟩,⟨⟨⟨Z159,(R Z3941 u76 76),Z159,Z159⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z453,Z4018,Z453,Z453⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2285 37),Z3375⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1541,(R u64 Z2447 64),Z3610⟩,⟨Z892,Z1752,Z2697,Z3816⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,(R u71 Z1165 71),(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z509 27),Z4053,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2341,Z3445⟩,⟨⟨Z761,Z4139,Z761,Z761⟩,(R u27 Z1560 27),(R u121 (R u113 Z2516 113) 121),Z3652⟩,⟨(R u27 Z935 27),Z1828,Z2772,Z3868⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3979,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1212 120),(R (R Z2164 u105 105) u122 122),Z3257⟩,⟨⟨Z609,(R Z4071 u107 107),Z609,Z609⟩,Z1503,Z2365,Z3500⟩,⟨⟨Z799,(R Z4159 u60 60),Z799,Z799⟩,(R Z1600 u91 91),(R u113 Z2573 113),Z3710⟩,⟨(R Z996 u28 28),Z1869,Z2797,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R u101 Z1934 101),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z392 1),Z4003,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2238,Z3333⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,Z1529,Z2404,Z3568⟩,⟨Z871,Z1724,(R u120 Z2680 120),Z3776⟩⟩,⟨⟨⟨Z163,(R Z3946 u76 76),Z163,Z163⟩,Z1127,(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R (R u27 Z1362 27) u28 28),Z2299,Z3386⟩,⟨⟨(R u7 Z722 7),(R Z4126 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1545,Z2463,Z3616⟩,⟨Z901,(R (R Z1763 u66 66) u97 97),(R Z2722 u49 49),Z3823⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3965,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),(R u57 Z2074 57),(R Z3183 u58 58)⟩,⟨⟨Z551,(R Z4057 u107 107),Z551,Z551⟩,Z1469,Z2345,Z3452⟩,⟨⟨Z770,(R (R Z4144 u60 60) u107 107),Z770,Z770⟩,(R u27 Z1565 27),(R u121 (R u113 Z2529 113) 121),Z3660⟩,⟨(R Z969 u91 91),Z1840,(R u120 Z2780 120),Z3876⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3984,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1219,(R (R Z2168 u105 105) u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z628,(R Z4076 u60 60),Z628,Z628⟩,Z1507,Z2369,Z3510⟩,⟨⟨(R Z806 u76 76),(R Z4166 u60 60),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u64 Z1610 64),Z2604,Z3716⟩,⟨Z1019,(R u37 (R Z1888 u5 5) 37),Z2806,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u101 Z1896 101),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1225,Z2195,(R u64 Z3280 64)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4085,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1512,Z2374,Z3524⟩,⟨(R u1 Z817 1),(R u92 Z1633 92),(R Z2620 u49 49),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1083,(R u101 Z1939 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z441,(R Z4009 u107 107),Z441,Z441⟩,(R (R Z1311 u28 28) u58 58),Z2266,Z3339⟩,⟨⟨Z701,Z4113,Z701,Z701⟩,Z1534,(R Z2430 u107 107),Z3575⟩,⟨Z878,Z1730,(R u120 Z2686 120),Z3784⟩⟩,⟨⟨⟨Z247,(R (R Z3952 u76 76) u107 107),Z247,Z247⟩,(R u7 Z1137 7),(R u120 Z2049 120),(R u92 Z3098 92)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4028,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R u92 Z1431 92),Z2329,Z3432⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,Z2474,Z3635⟩,⟨Z917,Z1791,(R u113 (R u101 Z2745 101) 113),Z3835⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,Z2122,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z569 u28 28),Z4063,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1496 u89 89) u125 125),Z2351,Z3465⟩,⟨⟨Z776,(R Z4150 u60 60),Z776,Z776⟩,Z1581,(R (R Z2562 u49 49) u58 58),Z3670⟩,⟨Z982,Z1855,(R u120 Z2790 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1051,(R u37 Z1908 37),Z2843⟩,⟨⟨(R u71 Z366 71),Z3994,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1229,Z2225,Z3319⟩,⟨⟨Z665,(R Z4097 u60 60),Z665,Z665⟩,Z1516,Z2379,Z3545⟩,⟨(R u113 (R u65 Z847 65) 113),(R u92 Z1643 92),Z2650,Z3754⟩⟩,⟨⟨⟨Z156,Z3938,Z156,Z156⟩,Z1100,(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z450,(R Z4014 u60 60),Z450,Z450⟩,(R u92 Z1325 92),Z2276,Z3353⟩,⟨⟨Z705,(R Z4117 u107 107),Z705,Z705⟩,Z1538,Z2439,Z3589⟩,⟨Z882,Z1737,(R u120 Z2691 120),Z3791⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3957 u60 60) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),(R u120 Z2054 120),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z499 27),Z4033,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2336,Z3437⟩,⟨⟨(R u71 Z751 71),Z4135,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1557,(R Z2485 u128 128),Z3644⟩,⟨Z924,Z1818,Z2762,Z3854⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1205 u56 56),(R Z2143 u58 58),(R u64 Z3220 64)⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,Z1500,Z2359,Z3477⟩,⟨⟨Z788,(R Z4155 u60 60),Z788,Z788⟩,Z1589,(R (R Z2566 u49 49) u58 58),Z3703⟩,⟨(R Z992 u28 28),Z1866,(R u120 Z2794 120),(R Z3896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3924 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1060,(R u37 Z1915 37),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z370 71),Z3999,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1245 57),Z2232,Z3324⟩,⟨⟨Z678,Z4104,Z678,Z678⟩,Z1520,Z2388,Z3563⟩,⟨Z866,(R u37 (R u1 Z1672 1) 37),Z2675,Z3762⟩⟩,⟨⟨⟨Z160,(R Z3942 u76 76),Z160,Z160⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z454,Z4019,Z454,Z454⟩,(R u27 Z1352 27),(R u37 Z2287 37),Z3382⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1542,(R u64 Z2451 64),Z3613⟩,⟨Z894,Z1755,Z2700,Z3817⟩⟩,⟨⟨⟨Z293,Z3961,Z293,Z293⟩,(R u71 Z1171 71),Z2059,(R u57 Z3123 57)⟩,⟨⟨(R u27 Z512 27),Z4054,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u92 (R Z1446 u76 76) 92),Z2342,Z3446⟩,⟨⟨Z764,(R Z4140 u107 107),Z764,Z764⟩,Z1562,(R u121 (R u113 Z2519 113) 121),Z3653⟩,⟨Z940,Z1832,Z2773,Z3873⟩⟩,⟨⟨⟨Z334,Z3980,Z334,Z334⟩,Z1213,(R Z2165 u105 105),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z611,Z4072,Z611,Z611⟩,Z1504,Z2366,Z3505⟩,⟨⟨Z800,Z4160,Z800,Z800⟩,(R Z1605 u91 91),Z2583,Z3712⟩,⟨(R u92 Z1001 92),Z1870,Z2798,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R u101 Z1935 101),(R u120 Z2895 120)⟩,⟨⟨(R u1 Z398 1),Z4005,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1253 57),Z2241,Z3334⟩,⟨⟨Z690,Z4108,Z690,Z690⟩,Z1530,Z2406,Z3569⟩,⟨Z873,Z1726,Z2681,Z3778⟩⟩,⟨⟨⟨Z164,(R Z3948 u76 76),Z164,Z164⟩,Z1128,Z2011,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,(R (R u27 Z1363 27) u28 28),(R u101 Z2304 101),Z3388⟩,⟨⟨(R u7 Z723 7),(R Z4127 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1546,Z2466,Z3619⟩,⟨Z903,Z1765,(R u101 Z2729 101),Z3824⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3966,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,(R u57 Z2076 57),Z3204⟩,⟨⟨Z553,Z4058,Z553,Z553⟩,Z1470,Z2346,Z3454⟩,⟨⟨Z771,(R Z4145 u107 107),Z771,Z771⟩,(R u27 Z1566 27),(R u121 (R u113 Z2532 113) 121),Z3663⟩,⟨Z970,Z1842,(R u120 Z2781 120),Z3877⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3985,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1221 120),(R Z2169 u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z629,Z4077,Z629,Z629⟩,Z1508,Z2370,Z3512⟩,⟨⟨(R Z807 u76 76),Z4167,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u64 Z1615 64),(R Z2615 u49 49),Z3718⟩,⟨Z1023,(R u101 Z1889 101),Z2817,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3916,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1041,(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z363 71),(R Z3991 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1226 120),Z2196,(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩,⟨⟨Z652,(R Z4087 u107 107),Z652,Z652⟩,Z1513,Z2375,Z3527⟩,⟨(R u1 Z823 1),Z1634,(R u113 Z2621 113),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1086,(R u101 Z1940 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z443,Z4010,Z443,Z443⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2271 u76 76) u107 107),Z3341⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,Z1535,(R Z2434 u107 107),Z3577⟩,⟨Z879,Z1732,Z2687,Z3786⟩⟩,⟨⟨⟨Z261,(R Z3953 u76 76),Z261,Z261⟩,(R u7 Z1139 7),(R u120 Z2051 120),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z4029,(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,(R u92 Z1433 92),Z2330,Z3433⟩,⟨⟨(R u71 Z740 71),(R Z4132 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u27 Z1554 27),Z2479,Z3637⟩,⟨(R u27 Z919 27),(R (R Z1813 u97 97) u107 107),Z2753,Z3839⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3972 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1194,(R Z2138 u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z570 u28 28),Z4064,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1497 u125 125),Z2353,Z3467⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,Z1582,(R (R Z2563 u49 49) u58 58),Z3689⟩,⟨Z986,Z1858,(R u120 Z2791 120),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1054,(R u37 Z1910 37),Z2847⟩,⟨⟨(R u71 Z367 71),(R Z3996 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u27 Z1239 27) 57),Z2227,Z3321⟩,⟨⟨Z667,Z4099,Z667,Z667⟩,Z1517,Z2380,Z3546⟩,⟨(R u113 (R u65 Z856 65) 113),(R u92 Z1644 92),Z2651,Z3756⟩⟩,⟨⟨⟨Z157,(R Z3939 u76 76),Z157,Z157⟩,Z1101,(R u37 (R u7 Z1971 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z451,Z4015,Z451,Z451⟩,(R u92 Z1326 92),(R u37 Z2278 37),Z3359⟩,⟨⟨(R u7 Z707 7),Z4118,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1539,Z2444,Z3591⟩,⟨Z883,Z1749,(R u120 Z2692 120),Z3792⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3958 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1149 7),Z2055,(R u57 Z3112 57)⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2339,Z3439⟩,⟨⟨Z758,(R Z4137 u60 60),Z758,Z758⟩,(R u27 Z1558 27),(R Z2486 u128 128),Z3645⟩,⟨(R u27 Z926 27),Z1822,Z2770,Z3861⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3977 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1206 u56 56),Z2154,(R u64 Z3221 64)⟩,⟨⟨Z602,Z4069,Z602,Z602⟩,Z1501,Z2361,Z3479⟩,⟨⟨Z794,Z4156,Z794,Z794⟩,Z1594,(R Z2567 u58 58),Z3707⟩,⟨(R Z994 u28 28),Z1867,(R u120 Z2795 120),Z3897⟩⟩⟩,⟨⟨⟨⟨Z61,Z3925,Z61,Z61⟩,Z1064,(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨Z386,Z4001,Z386,Z386⟩,(R u57 (R u27 Z1248 27) 57),Z2234,Z3327⟩,⟨⟨Z680,Z4105,Z680,Z680⟩,Z1527,Z2389,Z3564⟩,⟨Z868,(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120),Z3763⟩⟩,⟨⟨⟨Z161,(R Z3944 u76 76),Z161,Z161⟩,Z1125,(R u101 (R u71 Z1997 71) 101),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,(R u27 Z1353 27),(R u37 Z2291 37),Z3384⟩,⟨⟨(R u7 Z716 7),Z4122,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1543,Z2457,Z3614⟩,⟨Z895,(R (R Z1760 u66 66) u97 97),(R u37 Z2710 37),Z3818⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3962,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1172 71),(R u57 Z2067 57),(R u57 Z3124 57)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1447,Z2343,Z3449⟩,⟨⟨Z765,(R Z4141 u107 107),Z765,Z765⟩,Z1563,(R u121 (R u113 Z2523 113) 121),Z3656⟩,⟨Z950,Z1834,(R Z2776 u56 56),Z3874⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3981,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1215 120),(R (R Z2166 u105 105) u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4073,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1505,Z2367,Z3508⟩,⟨⟨Z804,Z4161,Z804,Z804⟩,Z1606,(R Z2593 u122 122),Z3713⟩,⟨(R u92 Z1011 92),(R u37 Z1873 37),Z2799,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1077,(R u101 Z1936 101),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z402 1),Z4006,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1288,Z2260,Z3335⟩,⟨⟨Z696,Z4109,Z696,Z696⟩,Z1531,Z2411,Z3570⟩,⟨Z875,Z1727,Z2682,Z3780⟩⟩,⟨⟨⟨Z186,(R Z3949 u76 76),Z186,Z186⟩,Z1129,Z2029,(R u57 Z3013 57)⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,(R (R u27 Z1364 27) u28 28),(R u101 Z2311 101),Z3390⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1547,Z2468,Z3620⟩,⟨Z905,Z1773,(R u113 (R u101 Z2732 101) 113),Z3825⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1183,(R u57 Z2080 57),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,Z1472,Z2347,Z3456⟩,⟨⟨Z772,(R Z4146 u107 107),Z772,Z772⟩,(R u27 Z1571 27),(R u113 (R Z2537 u97 97) 113),Z3665⟩,⟨Z971,Z1843,(R u120 Z2783 120),Z3879⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3987,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1222,Z2191,(R u64 Z3267 64)⟩,⟨⟨Z635,Z4078,Z635,Z635⟩,Z1509,Z2371,Z3514⟩,⟨(R Z810 u76 76),(R u64 Z1616 64),(R Z2616 u49 49),Z3721⟩,⟨Z1025,(R u101 Z1891 101),Z2819,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3917,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z364 71),Z3992,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1227 120),Z2223,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨⟨Z657,Z4089,Z657,Z657⟩,Z1514,Z2376,Z3531⟩,⟨(R Z833 u49 49),(R u92 Z1637 92),(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,Z1094,(R u101 Z1941 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z444,Z4011,Z444,Z444⟩,(R Z1313 u58 58),(R (R Z2273 u76 76) u107 107),Z3351⟩,⟨⟨Z703,Z4115,Z703,Z703⟩,Z1536,Z2435,Z3578⟩,⟨Z880,Z1734,Z2688,Z3787⟩⟩,⟨⟨⟨Z264,(R Z3954 u76 76),Z264,Z264⟩,(R u7 Z1141 7),Z2052,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z496 27),(R Z4031 u60 60),(R u27 Z496 27),(R u27 Z496 27)⟩,(R u92 Z1435 92),Z2333,Z3434⟩,⟨⟨(R u71 Z745 71),Z4133,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1555,(R Z2482 u128 128),Z3641⟩,⟨Z921,(R Z1814 u97 97),Z2758,Z3840⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3973,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1196,(R Z2140 u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z571 u28 28),Z4065,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1498 u89 89) u125 125),Z2356,Z3469⟩,⟨⟨Z782,Z4152,Z782,Z782⟩,Z1583,(R Z2564 u49 49),Z3696⟩,⟨Z989,Z1864,(R u120 Z2792 120),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1056,(R u37 Z1911 37),Z2850⟩,⟨⟨(R u71 Z368 71),Z3997,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1242 57),Z2228,Z3322⟩,⟨⟨Z673,Z4101,Z673,Z673⟩,Z1518,Z2382,Z3547⟩,⟨Z864,(R Z1656 u128 128),Z2657,Z3757⟩⟩,⟨⟨⟨Z158,(R Z3940 u76 76),Z158,Z158⟩,Z1102,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z452,Z4016,Z452,Z452⟩,(R u92 Z1328 92),(R u37 Z2281 37),Z3372⟩,⟨⟨(R u7 Z710 7),Z4119,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1540,(R u64 Z2445 64),Z3593⟩,⟨Z884,Z1750,Z2693,Z3805⟩⟩,⟨⟨⟨Z287,(R Z3959 u76 76),Z287,Z287⟩,(R u71 Z1163 71),(R u120 Z2056 120),(R u57 Z3116 57)⟩,⟨⟨(R u27 Z503 27),Z4051,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2340,Z3443⟩,⟨⟨Z759,Z4138,Z759,Z759⟩,(R u27 Z1559 27),(R Z2487 u128 128),Z3651⟩,⟨(R u27 Z932 27),Z1825,Z2771,Z3866⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3978,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,Z2161,Z3237⟩,⟨⟨Z605,Z4070,Z605,Z605⟩,Z1502,Z2362,Z3483⟩,⟨⟨Z798,Z4157,Z798,Z798⟩,Z1595,(R u113 Z2568 113),Z3708⟩,⟨(R Z995 u28 28),Z1868,Z2796,Z3899⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R Z1072 u69 69),(R u101 Z1933 101),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z389 1),Z4002,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2236,Z3328⟩,⟨⟨Z685,(R Z4106 u107 107),Z685,Z685⟩,Z1528,Z2395,Z3566⟩,⟨Z869,Z1712,(R u120 Z2679 120),Z3775⟩⟩,⟨⟨⟨Z162,(R Z3945 u76 76),Z162,Z162⟩,Z1126,(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z456,Z4022,Z456,Z456⟩,(R u27 Z1358 27),(R u37 Z2294 37),Z3385⟩,⟨⟨(R u7 Z720 7),Z4123,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1544,Z2462,Z3615⟩,⟨Z899,(R (R Z1761 u66 66) u97 97),(R u37 Z2716 37),Z3820⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3964,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1174 71),(R u57 Z2070 57),Z3158⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1468,Z2344,Z3451⟩,⟨⟨Z769,(R Z4142 u107 107),Z769,Z769⟩,(R u27 Z1564 27),(R u121 (R u113 Z2525 113) 121),Z3658⟩,⟨(R Z964 u91 91),Z1839,(R Z2777 u56 56),Z3875⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3983,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u120 Z1217 120),(R (R Z2167 u105 105) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4074,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1506,Z2368,Z3509⟩,⟨⟨(R Z805 u76 76),(R Z4165 u60 60),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1609,Z2594,Z3715⟩,⟨(R u92 Z1013 92),(R u37 Z1885 37),Z2804,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1079,(R u101 Z1937 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z410,Z4007,Z410,Z410⟩,(R Z1309 u28 28),Z2261,Z3337⟩,⟨⟨Z699,(R Z4111 u60 60),Z699,Z699⟩,Z1532,Z2418,Z3572⟩,⟨Z876,Z1728,(R u120 Z2684 120),Z3782⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z3950 u76 76),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u7 Z1132 7),(R Z2035 u56 56),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z485,(R Z4026 u107 107),Z485,Z485⟩,(R (R u27 Z1365 27) u28 28),(R u101 Z2317 101),Z3401⟩,⟨⟨Z728,Z4129,Z728,Z728⟩,Z1548,Z2470,Z3632⟩,⟨Z908,Z1787,(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3969,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,Z2086,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,Z1476,Z2348,Z3458⟩,⟨⟨Z774,Z4147,Z774,Z774⟩,(R u27 Z1572 27),Z2541,Z3666⟩,⟨Z973,Z1844,Z2784,Z3880⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3988,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1223 120),Z2193,(R u64 Z3268 64)⟩,⟨⟨Z641,Z4079,Z641,Z641⟩,Z1510,Z2372,Z3515⟩,⟨Z811,(R u64 Z1626 64),(R Z2618 u49 49),Z3722⟩,⟨Z1027,(R u101 Z1892 101),(R Z2830 u56 56),Z3909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
