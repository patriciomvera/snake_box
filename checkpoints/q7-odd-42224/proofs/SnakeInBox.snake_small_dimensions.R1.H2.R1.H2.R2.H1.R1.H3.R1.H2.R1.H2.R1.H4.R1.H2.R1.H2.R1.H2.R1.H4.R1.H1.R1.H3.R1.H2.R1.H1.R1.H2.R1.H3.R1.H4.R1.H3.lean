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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 33538661785629) (lf 1908841) (lf 116559507521576)) (node (lf 5838659603) (lf 963883583378350214) (lf 1666398940255895602) (lf 116561655005256)) (node (lf 29140078370853) (lf 48933972369477) (lf 3375401) (lf 29140078370853)) (node (lf 11215841098488869093392) (lf 68725987057693) (lf 3285391) (lf 11215841098488869093392))) (node (node (lf 40134926016521) (lf 139101174472861) (lf 1925227) (lf 123156845821996)) (node (lf 10404369013426501148690) (lf 8560262142083443753096) (lf 68726792364093) (lf 15436734566)) (node (lf 783718705347707014) (lf 47834326425623) (lf 3408183) (lf 783718705347707014)) (node (lf 483379) (lf 139103053652125) (lf 3383707) (lf 483379))) (node (node (lf 1302673) (lf 106115691405487) (lf 139104127639725) (lf 16644472884)) (node (lf 12819095703) (lf 14832738501) (lf 17114710206) (lf 126458199326806)) (node (lf 102816082665643) (lf 14564384981) (lf 3244363) (lf 102816082665643)) (node (lf 1581237) (lf 6510321697) (lf 15301640199) (lf 1581237))) (node (node (lf 14027071633) (lf 565315) (lf 17114718383) (lf 12885549120)) (node (lf 15100813469) (lf 123709085556937) (lf 3547567) (lf 16913465468)) (node (lf 4228243495) (lf 16711885001) (lf 3318163) (lf 4228243495)) (node (lf 855787295844155546) (lf 1925283) (lf 116558702215196) (lf 855787295844155546)))) (node (node (node (lf 4630585349) (lf 106115557187757) (lf 57731139051561) (lf 126455112319016)) (node (lf 1319063) (lf 40136939708425) (lf 974951) (lf 126457259802696)) (node (lf 55528894308389) (lf 12544200349672429731860) (lf 3309867) (lf 55528894308389)) (node (lf 12953460911) (lf 139103322218715) (lf 3391859) (lf 12953460911))) (node (node (lf 110512261177481) (lf 7084401006900703232156) (lf 16040960235) (lf 138550008840236)) (node (lf 85837127663781805736280084) (lf 1925325) (lf 16980345020) (lf 16913129596)) (node (lf 57727649128487) (lf 122060287959238) (lf 3359035) (lf 57727649128487)) (node (lf 1387141674136125460) (lf 69825498701911) (lf 11543085063) (lf 1387141674136125460))) (node (node (lf 1433735) (lf 140200686117023) (lf 16980484301) (lf 109963645616186)) (node (lf 35736342749213) (lf 14832738445) (lf 8523849793) (lf 125359358771296)) (node (lf 1417261) (lf 136903762043081) (lf 3375445) (lf 1417261)) (node (lf 2039989) (lf 123710025113761) (lf 2031623) (lf 2039989))) (node (node (lf 1812127763) (lf 55530505183301) (lf 16040960209) (lf 123158187999296)) (node (lf 15101075617) (lf 14027432081) (lf 3211535) (lf 15101075617)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 3375461) (lf 16040468655)) (node (lf 35738222026797) (lf 13134568226422339960868) (lf 126454307012636) (lf 35738222026797)))) (node (node (node (lf 188423) (lf 139100906021045) (lf 15638257833) (lf 98967589650476)) (node (lf 1319049) (lf 99135754527527676485877828) (lf 8523849851) (lf 14227767375)) (node (lf 99517413499043) (lf 121510599237829) (lf 3309873) (lf 99517413499043)) (node (lf 12953460905) (lf 123709890928845) (lf 3449251) (lf 12953460905))) (node (node (lf 24740957888517) (lf 4362592303) (lf 68726792478821) (lf 109963242962996)) (node (lf 8117414157133615890572) (lf 128657491869900) (lf 8523833407) (lf 123159530176596)) (node (lf 10920940892388331913224) (lf 122060220711062) (lf 3408193) (lf 10920940892388331913224)) (node (lf 103366241058964) (lf 140202833862875) (lf 12886007872) (lf 103366241058964))) (node (node (lf 1187857) (lf 1581121) (lf 139104127393965) (lf 123157785346106)) (node (lf 53330676293649) (lf 909391) (lf 3227907) (lf 139653010145376)) (node (lf 6936768500368374268044) (lf 136904298930389) (lf 3490133) (lf 6936768500368374268044)) (node (lf 2039977) (lf 1013431976714698912) (lf 17046757502) (lf 2039977))) (node (node (lf 46732801122323) (lf 55531042021381) (lf 130857723101360) (lf 138551351017536)) (node (lf 11476967587) (lf 15101206673) (lf 3326223) (lf 11476967587)) (node (lf 8781505959783715651750) (lf 122060556427418) (lf 3539301) (lf 8781505959783715651750)) (node (lf 68723570860085) (lf 1062977070777794724) (lf 94569274638376) (lf 68723570860085)))) (node (node (node (lf 1237127) (lf 106115557138589) (lf 16712016073) (lf 11543371820)) (node (lf 32437539397651) (lf 7969930299079227113608) (lf 8523833403) (lf 15034081376)) (node (lf 3154452519) (lf 120960776315028) (lf 3473717) (lf 3154452519)) (node (lf 434227) (lf 123709890863261) (lf 3416479) (lf 434227))) (node (node (lf 112711552966797) (lf 4228341791) (lf 59930162339885) (lf 117659824472116)) (node (lf 4228112407) (lf 5167947789) (lf 69827243663423) (lf 138552693194836)) (node (lf 32438613270563) (lf 53332287348809) (lf 3375433) (lf 32438613270563)) (node (lf 1396180759832051734) (lf 140202699579551) (lf 14228185172) (lf 1396180759832051734))) (node (node (lf 5435957257) (lf 11806208975238779502624) (lf 16040943847) (lf 138550948364346)) (node (lf 12953329823) (lf 1958095) (lf 3449251) (lf 139653278580836)) (node (lf 8707709976289488437388) (lf 16711885013) (lf 3473751) (lf 8707709976289488437388)) (node (lf 94905178124558541550665754) (lf 1925349) (lf 102265050841116) (lf 94905178124558541550665754))) (node (node (lf 14295474325) (lf 125358554316997) (lf 974899) (lf 15435874371)) (node (lf 24741763391523) (lf 5704933395) (lf 3326235) (lf 24741763391523)) (node (lf 35737416605737) (lf 68725718605909) (lf 3506535) (lf 35737416605737)) (node (lf 35738221977629) (lf 13208400242012188368934) (lf 11274838056) (lf 35738221977629))))) (node (node (node (node (lf 1335431) (lf 68723570810925) (lf 57731273498697) (lf 117659019165736)) (node (lf 5838725143) (lf 1035941177416278150) (lf 8523800663) (lf 117661166649416)) (node (lf 24741763391493) (lf 46734814781461) (lf 3408169) (lf 24741763391493)) (node (lf 11215908654132681342992) (lf 68725718556701) (lf 3309935) (lf 11215908654132681342992))) (node (node (lf 9740061023700435124228) (lf 139100905971885) (lf 7315742763) (lf 125355869110316)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 14020088513050138345532) (lf 2031695)) (node (lf 1035920284480454790) (lf 103367511432038939215151174) (lf 3473719) (lf 1035920284480454790)) (node (lf 3959840787) (lf 8265136760400524181660) (lf 3408255) (lf 3959840787))) (node (node (lf 1433745) (lf 106115691405471) (lf 16980484325) (lf 138550545711156)) (node (lf 14966579351) (lf 15906480325) (lf 17114579134) (lf 16644751446)) (node (lf 102815948431523) (lf 123709622509769) (lf 3293515) (lf 102815948431523)) (node (lf 16711688373) (lf 106389051217826615441096736) (lf 15301927012) (lf 16711688373))) (node (node (lf 14027202705) (lf 680003) (lf 140203773485231) (lf 13893107776)) (node (lf 123708011454621) (lf 14027432137) (lf 3227913) (lf 17047683198)) (node (lf 7449468967) (lf 1794139) (lf 3408225) (lf 7449468967)) (node (lf 103366643761306) (lf 1876069) (lf 117658213859356) (lf 103366643761306)))) (node (node (node (lf 2483200005) (lf 106115557187741) (lf 136904835916005) (lf 16644374568)) (node (lf 1319061) (lf 44535120453641) (lf 974935) (lf 16644636744)) (node (lf 55528088969221) (lf 12544182333624451366932) (lf 3391789) (lf 55528088969221)) (node (lf 11879686313) (lf 123709890977949) (lf 3473779) (lf 11879686313))) (node (node (lf 13490266249) (lf 9298023808193998979228) (lf 1941739) (lf 139649520484396)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 139104060407996) (lf 17046683727)) (node (lf 10920688686960707141640) (lf 999917878962077846) (lf 3391803) (lf 10920688686960707141640)) (node (lf 1387137825643986964) (lf 53332690001951) (lf 11543830572) (lf 1387137825643986964))) (node (node (lf 1433759) (lf 140200551866543) (lf 16980484269) (lf 13893058618)) (node (lf 53330676293663) (lf 663631) (lf 8523620417) (lf 126458870415456)) (node (lf 90673421238059478307651620) (lf 14564384969) (lf 3391829) (lf 90673421238059478307651620)) (node (lf 1581225) (lf 123709890961617) (lf 2031751) (lf 1581225))) (node (node (lf 1220629) (lf 55531042054213) (lf 16040927441) (lf 125357211287616)) (node (lf 123708011454609) (lf 15101206729) (lf 3244303) (lf 123708011454609)) (node (lf 11745452199) (lf 14967087323) (lf 3391845) (lf 11745452199)) (node (lf 68723839311931) (lf 1603338648727093284) (lf 16644276252) (lf 68723839311931)))) (node (node (node (lf 319495) (lf 103916399599773) (lf 136904835915977) (lf 102266124582956)) (node (lf 1777801) (lf 99135754527523827993837576) (lf 8389615723) (lf 14228774996)) (node (lf 1368103) (lf 121510330671253) (lf 3375413) (lf 1368103)) (node (lf 11879653521) (lf 139103322218709) (lf 3187075) (lf 11879653521))) (node (node (lf 42333143932933) (lf 4362592287) (lf 59930565189677) (lf 12080242740)) (node (lf 2214846491) (lf 1679437) (lf 8523735135) (lf 125358553464916)) (node (lf 8560081976655523119240) (lf 1777753) (lf 3440961) (lf 8560081976655523119240)) (node (lf 4228177943) (lf 140202833862871) (lf 13422362631) (lf 4228177943))) (node (node (lf 3288473613) (lf 35738356260913) (lf 9298226494919463764140) (lf 125356808634426)) (node (lf 10625612834976808796176) (lf 1712335) (lf 3252619) (lf 126459138850916)) (node (lf 8707709976289488486564) (lf 15101272277) (lf 3539285) (lf 8707709976289488486564)) (node (lf 1531963) (lf 1013431976446263456) (lf 92369446043676) (lf 1531963))) (node (node (lf 29139004465157) (lf 125908377215173) (lf 130857454665904) (lf 139650862661696)) (node (lf 1351843) (lf 8265082710607389065360) (lf 3277079) (lf 1351843)) (node (lf 1450033) (lf 1810525) (lf 3359079) (lf 1450033)) (node (lf 33539064438813) (lf 1892455) (lf 98967321215016) (lf 33539064438813)))) (node (node (node (lf 1368199) (lf 139101174472885) (lf 16712016041) (lf 13892943916)) (node (lf 50029725442067) (lf 8560226109437932765320) (lf 8255266875) (lf 15301640271)) (node (lf 6912548903) (lf 118761551593620) (lf 3506485) (lf 6912548903)) (node (lf 3959857203) (lf 139103322218653) (lf 3441021) (lf 3959857203))) (node (node (lf 112161729937549) (lf 8523341883) (lf 15906726117) (lf 123157382692916)) (node (lf 12819112095) (lf 7315628109) (lf 115457101795695841518534718) (lf 139652204838996)) (node (lf 58826892337187) (lf 53332287332425) (lf 3408201) (lf 58826892337187)) (node (lf 1396180759026647062) (lf 8265145767599913156766) (lf 14362402902) (lf 1396180759026647062))) (node (node (lf 11879456909) (lf 12953575601) (lf 17114718443) (lf 139650460008506)) (node (lf 15100813471) (lf 1712209) (lf 3457285) (lf 16644882534)) (node (lf 4228259887) (lf 136904298930377) (lf 3490135) (lf 4228259887)) (node (lf 105016045559963) (lf 1876131) (lf 105563585773596) (lf 105016045559963))) (node (node (lf 14295670933) (lf 1630279) (lf 1007699) (lf 2031683)) (node (lf 29139809902627) (lf 6107619411) (lf 3490077) (lf 29139809902627)) (node (lf 26941055115281) (lf 51133398294557) (lf 3539303) (lf 26941055115281)) (node (lf 68723839311925) (lf 13208400238713586106406) (lf 109962437656616) (lf 68723839311925))))) (node (node (node (node (lf 1327238) (lf 68723570810909) (lf 57731273498665) (lf 123156577386536)) (node (lf 10256777031044682629126) (lf 1035945575865442438) (lf 1040503) (lf 123158724870216)) (node (lf 55528357437477) (lf 51132995510293) (lf 3457321) (lf 55528357437477)) (node (lf 11879702701) (lf 68725718491165) (lf 3482023) (lf 11879702701))) (node (node (lf 9740205138888510980100) (lf 139100905971869) (lf 7449960491) (lf 126455380754476)) (node (lf 1286173) (lf 1695949) (lf 16980476124) (lf 2031823)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 3506487) (lf 1384489)) (node (lf 1482805) (lf 1826911) (lf 10470088732) (lf 1482805))) (node (node (lf 1695889) (lf 140200686117051) (lf 15906676941) (lf 139650057355316)) (node (lf 14966841503) (lf 13758931085) (lf 140203706269886) (lf 138552827412566)) (node (lf 1053937981860438178) (lf 136904298930391) (lf 3342667) (lf 1053937981860438178)) (node (lf 1482921) (lf 123710025212121) (lf 15435874311) (lf 1482921))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 9372022478413690945710) (lf 116561118134336)) (node (lf 12953329809) (lf 15101206733) (lf 3326217) (lf 139654889193596)) (node (lf 7449600047) (lf 6376104027) (lf 3490145) (lf 7449600047)) (node (lf 1548349) (lf 1603340847951945796) (lf 123155772080156) (lf 1548349)))) (node (node (node (lf 78582687194285503361908741) (lf 139101174472891) (lf 16712016103) (lf 138549740404776)) (node (lf 1220745) (lf 48933166964745) (lf 16712016089) (lf 138551887888456)) (node (lf 55528894341157) (lf 12544200348022960848916) (lf 3457325) (lf 55528894341157)) (node (lf 12953460909) (lf 139103053766869) (lf 3539315) (lf 12953460909))) (node (node (lf 15944059559941) (lf 1564735) (lf 16040943787) (lf 102266661453876)) (node (lf 8117414157133615939732) (lf 1925327) (lf 139104060407996) (lf 17047347326)) (node (lf 10920940892388331929636) (lf 122060287959190) (lf 3350935) (lf 10920940892388331929636)) (node (lf 11363464594523139899412) (lf 52232909938719) (lf 12080701492) (lf 11363464594523139899412))) (node (node (lf 1695919) (lf 140200551866527) (lf 15906480301) (lf 116560715481146)) (node (lf 35736342732817) (lf 647239) (lf 8389402689) (lf 16644833376)) (node (lf 90673421238059478307602444) (lf 16711885015) (lf 3424597) (lf 90673421238059478307602444)) (node (lf 16711688361) (lf 1013431976714764496) (lf 16912539772) (lf 16711688361))) (node (node (lf 29139004465171) (lf 55530236715013) (lf 130857723298000) (lf 126456722931776)) (node (lf 2886000675) (lf 123709085524113) (lf 3260687) (lf 2886000675)) (node (lf 12819226791) (lf 14832853147) (lf 3457381) (lf 12819226791)) (node (lf 33539064504365) (lf 1603340847750348836) (lf 138548935098396) (lf 33539064504365)))) (node (node (node (lf 581639) (lf 139100906021037) (lf 16712016101) (lf 105564659515436)) (node (lf 972865490509791368) (lf 99135754527527676485877768) (lf 8389615707) (lf 14362001487)) (node (lf 2751782947) (lf 120960776315076) (lf 3391797) (lf 2751782947)) (node (lf 12953460881) (lf 123709890928797) (lf 3219847) (lf 12953460881))) (node (node (lf 42334217805837) (lf 8523358271) (lf 68726792429645) (lf 13893009460)) (node (lf 2080595991) (lf 7315529805) (lf 8523735103) (lf 126458065109076)) (node (lf 1400875) (lf 53332287348821) (lf 3522881) (lf 1400875)) (node (lf 1396149972701069334) (lf 140202833862815) (lf 13422878792) (lf 1396149972701069334))) (node (node (lf 2214731785) (lf 4362592317) (lf 1957999) (lf 126456320278586)) (node (lf 10625756950164884652048) (lf 1695943) (lf 3293443) (lf 16644866148)) (node (lf 8707709976289488486540) (lf 136903762026697) (lf 3359063) (lf 8707709976289488486540)) (node (lf 67624193450027) (lf 1013430876934635680) (lf 94568469331996) (lf 67624193450027))) (node (node (lf 46732801187861) (lf 116561924391109) (lf 129757943038128) (lf 15033172035)) (node (lf 11476983971) (lf 5839167571) (lf 3244315) (lf 11476983971)) (node (lf 35737416622125) (lf 53332555817045) (lf 3408231) (lf 35737416622125)) (node (lf 68723570860061) (lf 57731273252903) (lf 102265856147496) (lf 68723570860061)))) (node (node (node (lf 1630343) (lf 106115557073053) (lf 15638012073) (lf 116559775957036)) (node (lf 50031738724379) (lf 8560262138234951729288) (lf 8255135803) (lf 15302516836)) (node (lf 6912532515) (lf 120960574849172) (lf 3522869) (lf 6912532515)) (node (lf 3557187619) (lf 139103053717709) (lf 3473789) (lf 3557187619))) (node (node (lf 9961593105864873607174) (lf 8523341871) (lf 16980484331) (lf 125356405981236)) (node (lf 14966595743) (lf 14027432133) (lf 140203773386943) (lf 123159664394326)) (node (lf 58827831877675) (lf 123709622509781) (lf 3457353) (lf 58827831877675)) (node (lf 1396180759831953430) (lf 1843297) (lf 15033171975) (lf 1396180759831953430))) (node (node (lf 11879456905) (lf 12953559217) (lf 17114718439) (lf 12885450816)) (node (lf 123708011454623) (lf 53331750363153) (lf 3482023) (lf 138553901154406)) (node (lf 3154468903) (lf 15101272265) (lf 3539287) (lf 3154468903)) (node (lf 104466222637226) (lf 1925351) (lf 109961632350236) (lf 104466222637226))) (node (node (lf 117110136348821) (lf 56630687899719) (lf 1007667) (lf 17046683715)) (node (lf 55528088969251) (lf 5839151123) (lf 3178785) (lf 55528088969251)) (node (lf 35737416605713) (lf 53332555767885) (lf 3457387) (lf 35737416605713)) (node (lf 35738221912093) (lf 108203214782563847118569510) (lf 11274936360) (lf 35738221912093))))) (node (node (node (node (lf 1409359877) (lf 68723570745373) (lf 57731273269289) (lf 125355600674856)) (node (lf 1237141) (lf 1646665) (lf 7986798679) (lf 125357748158536)) (node (lf 29139809902597) (lf 12544200349672429731908) (lf 3522857) (lf 29139809902597)) (node (lf 11879702697) (lf 123709890978005) (lf 3359091) (lf 11879702697))) (node (node (lf 13490069641) (lf 139100905906333) (lf 13355992209000642732074) (lf 16644407340)) (node (lf 18143888236565) (lf 1794253) (lf 16980476092) (lf 16912449615)) (node (lf 22542605918217) (lf 103367511405016791359471638) (lf 3522871) (lf 22542605918217)) (node (lf 1387141674136125476) (lf 53332690034775) (lf 11275395112) (lf 1387141674136125476))) (node (node (lf 1302663) (lf 140200686117039) (lf 15906676909) (lf 105565599039546)) (node (lf 1318945) (lf 15906611405) (lf 8523849825) (lf 139652339056726)) (node (lf 1053944579064422562) (lf 15101272279) (lf 3342673) (lf 1053944579064422562)) (node (lf 16711590057) (lf 123710025212113) (lf 15436144742) (lf 16711590057))) (node (node (lf 1543675923) (lf 46734412161093) (lf 16040960233) (lf 117660629778496)) (node (lf 15100813457) (lf 123709085556881) (lf 3162383) (lf 15100813457)) (node (lf 12819243183) (lf 6107586587) (lf 3514795) (lf 12819243183)) (node (lf 35738222026805) (lf 1603340847951945764) (lf 125354795368476) (lf 35738222026805)))) (node (node (node (lf 73735) (lf 103916399665325) (lf 15638257865) (lf 139649252048936)) (node (lf 1777813) (lf 48933166948361) (lf 16712007896) (lf 139651399532616)) (node (lf 55528894275589) (lf 12544200349672429617172) (lf 3178801) (lf 55528894275589)) (node (lf 11879686289) (lf 139103053766813) (lf 3252619) (lf 11879686289))) (node (node (lf 24740957921293) (lf 4362592315) (lf 1941613) (lf 105565196386356)) (node (lf 8117414157133615939724) (lf 1925339) (lf 2089087) (lf 117661971955796)) (node (lf 10920940888539839889416) (lf 118761685827734) (lf 3375425) (lf 10920940888539839889416)) (node (lf 1387141674136010772) (lf 123710025195735) (lf 12885426183) (lf 1387141674136010772))) (node (node (lf 927837191354318982) (lf 864796144299262110) (lf 139104127590573) (lf 117660227125306)) (node (lf 53330676293661) (lf 778319) (lf 3195139) (lf 138553498501216)) (node (lf 130303739125901) (lf 123709622493385) (lf 3473749) (lf 130303739125901)) (node (lf 2040001) (lf 1013431976714764448) (lf 17046683655) (lf 2040001))) (node (node (lf 46731190509587) (lf 55531042086981) (lf 130857723297968) (lf 16644571200)) (node (lf 10699336765825203077155) (lf 14027399313) (lf 3293455) (lf 10699336765825203077155)) (node (lf 16040583343) (lf 14967070875) (lf 3506533) (lf 16040583343)) (node (lf 33539064504349) (lf 13134568226422339960868) (lf 139648446742556) (lf 33539064504349)))) (node (node (node (lf 1122439) (lf 139100906021021) (lf 136904835899593) (lf 109962706092076)) (node (lf 32437673631771) (lf 8560262142083443769540) (lf 8389615675) (lf 15033172047)) (node (lf 56627600613411) (lf 990910679573102740) (lf 3424565) (lf 56627600613411)) (node (lf 7084346957107568115856) (lf 139103322218701) (lf 3391869) (lf 7084346957107568115856))) (node (node (lf 95118293082253) (lf 4228341807) (lf 68726792429613) (lf 116560312827956)) (node (lf 4228112411) (lf 7315497029) (lf 69827243663455) (lf 16644735060)) (node (lf 32438747504683) (lf 48934106603593) (lf 3547567) (lf 32438747504683)) (node (lf 1396180759832051750) (lf 140202699612375) (lf 1695879) (lf 1396180759832051750))) (node (node (lf 3288473609) (lf 4362575921) (lf 13503584176538449985582) (lf 16644522042)) (node (lf 123705863954589) (lf 1827023) (lf 3350935) (lf 138553766936676)) (node (lf 8707709974640019669132) (lf 14564368585) (lf 3408215) (lf 8707709974640019669132)) (node (lf 94905178124558541550665770) (lf 1892581) (lf 98966515908636) (lf 94905178124558541550665770))) (node (node (lf 46732801122309) (lf 125358017413317) (lf 974931) (lf 15301640259)) (node (lf 1351717) (lf 6107603027) (lf 3277083) (lf 1351717)) (node (lf 35737416622121) (lf 53332555816989) (lf 3457383) (lf 35737416622121)) (node (lf 35738221977645) (lf 13208400242012188368966) (lf 105564391079976) (lf 35738221977645)))) (node (node (node (lf 40134925950981) (lf 139101174472877) (lf 9150634525732254580904) (lf 117659287601196)) (node (lf 10404368998033204142098) (lf 8560262142083443769480) (lf 2072701) (lf 15435874383)) (node (lf 6912598055) (lf 1761367) (lf 3359031) (lf 6912598055)) (node (lf 3557187603) (lf 139103053717661) (lf 3359103) (lf 3557187603))) (node (node (lf 1187975) (lf 8523341855) (lf 15906726061) (lf 126455917625396)) (node (lf 12819095707) (lf 14832771277) (lf 17114710238) (lf 125358687682646)) (node (lf 10994736874783114616866) (lf 136903762043093) (lf 3195211) (lf 10994736874783114616866)) (node (lf 12953493673) (lf 53332690051153) (lf 15033491552) (lf 12953493673))) (node (node (lf 11879587985) (lf 869299194305052832) (lf 16040911023) (lf 109964048269376)) (node (lf 12953329821) (lf 12396644407632502292496) (lf 3514795) (lf 139653412798566)) (node (lf 7449468971) (lf 16711950553) (lf 3359067) (lf 7449468971)) (node (lf 104466222637210) (lf 1892515) (lf 13892812828) (lf 104466222637210))) (node (node (lf 1237015) (lf 127008023060679) (lf 679987) (lf 13422420040)) (node (lf 55528894275619) (lf 1744981) (lf 3359011) (lf 55528894275619)) (node (lf 35737416572945) (lf 53332555767837) (lf 3244399) (lf 35737416572945)) (node (lf 68723839311917) (lf 1071984270166769830) (lf 13892911144) (lf 68723839311917))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5323d7c61b0f390d261a4848e80030004284813e8f2f08b426145bf820a0f9a2dcc1050f8916de206848e8b4b041409845a1890a06da2ccc2f107a916560cc858b0352164e28a8520804f009c1778064833b06740cf84d28b1b0db40f1458b833206e22c4c199036d07a60d081e88b0b16fc002457d8b9a00122bbc5b90009159e2dd80048ac31694002455f8b8600122adc5d10009150e2d380048a6f16d400242d58b6e0ac2142c2d505090a0616a828085070b54141452d8b6e001227cc52d09f1139629684e485471584151403d8ac200f2000c5610001133e2ca84ce89b7164c26d45078a6e141a273c59909cd14ae2cc852a8a7b159c2ad44278b0a109a006c585001913fe2c2857689df161429e43698b420da2077c5a101dd12062c5848089d7163424044e78b121202213c57d084d0da62af83688547150c15140ef89fe03ba01ec4ef0079136e273803c89ab13ac01e400d89b60032000c4d500011c9624387968e071f6c3f543ab89160eaa0f4c1e90e4913ee202870288af068427d42df85a2115a012c00f0049008e007802285970b2c16f4085802202122c7c2d90b1d0bce16b87ae82430b4c179401b803604821ddc2d70775119616c84648247006c09144ed89da00f2267c4cf0001201e03f832e8e9711541fc45298b4214a202fc05f0e9520161d884c2830b063c0c2804e8e23144c27ac5a10e21134604f800109a213d2401c36b0985200622d84c0857f0afc16384708fff0f64311458186060c1a27ec4fd0079034e01e80d309fb139c2c984fc89db160427647fd8212188a3fdc1990f711c2622684708b0f16842c387088ff301d43e947f788b61fd621f84708fe71414096430386060faa3f8c2f506111fbe16c82d507fd1fb62e380048fd711cc23a82c708520ac23f4c36b06511f9e1eb866a8fcb0b0415f82968df31f3437c47e3886e1bda3f0c10d0202181a3efc1990e1d1f761d983288fb70b6416984728fb30bd4193458f87ae0f6423243a785f60e9c19144e38b1e138a3ebc4890dbd1f562b985008fa706a438a83088fa307ec33945458a8a0a8a3adc4190eb51f1620287b70f8a0f9a3e7c19b03ce06a216ec19903750a5616e82948f9b11f4251856d07cd1f2e23d83088f9306643d847c782121dba0acc1f102b11d1e13583e48a0b1d1c282454d89461534184459d84fa0fea2b6c59d0ad913a6274803c8827104c24744dd89ba14122a0c54105451f162b585028f8701d43e0c37f0f7f0cec3df474384d61d0a3dfc26b061d105e20b848e8f7b107423a4237823208dc0db47bb82360fea389c0db0e251ee6244811b036d1ede202811b02591ed608d8407025d1ece1c6831c8aab16842aa47b18406069a3d7c0bd00be013a3d6c45b0f5710f423647a9875e0ca23d3c3b1097d1e961ef80048f470ecc22e84be8f4306540c4804e8f3f10f43cec44905611e6e17883d28f33066c0f381a68f2f06e40db8081023e047437d432585ea0c9202cc29300b20a423cac49903ad1e4e23e879187d61e3e37a81a68f1b190408486d48b2311840c384728a9b166c2c8854c89f7121411d81b883bb050c0ee44df89be13ea3c5c1e70ea51e26125824d009d1e1e1d984c28ed7050c0f1424380f21daa120c241048513c627881dc8f0b0e7c3c1c21709511e061b0877f8832123a3bec39b09511dee26686e08ef30884254477785d60d741ea477583ee079c3094773848e092402747718e2a0c2a3b7c1990355054e0a181528edb07dc0fd86288ed70e7c18c476987c20ac23b3c71503591d9619786028ec7087c2544761858209e20d8c11103611d7e0c5844b08e91bb625283d90dd91d7616182c109491d6e1ad848e8eb3110c252475788ba13023aac3eb0ada137428c819903591d4e11782588ea3061c027474f888e0fc22cec5850b391d3637a83ea8487090c027454f8ada16142a7474b82ce02ec02747498b621bf23a3c4dd0a3114362c2850c8ad716642b54745843e1d023a1c2f506151d0622584a68e7f08141c184a28a171664285473d8b96001239dc29f053a0b8c13c47398b5a0012227c44f094d16ae2d580048e6f074439ac1c50c811cce0e881cb0cdd1cc62dc8693009d1cbe17583d48e5b16c4002472b843612a2394c1c9038a182a393c36106961b0a205c40b091d1c9611786fe8e47147c2804721858209da29fc03d054613a42ca853e8e3f0e5418c471d882a123a38dc39f09511c6622184a68acb0e4c18c45278ace1592270c4e10a4d167e2d0859e8a3b138428e471788d20f4238ac5510a351c4e073804e8e23161c24044f18286001226bc03d09ae13c2387c101034d1c3608681a68e1704240d3470985ea1202341c34d0d051c1e0cd84a303521c1626c859a8aa3137c2a84159833606a20a3c15902aa03c40a345978b32165a381c489020a046c1f383f90e0315a42b9c5a10ae51bfe2448179023609640db852f0a3f168428f46fd87b6001237dc001007a133c2ca84e889a70004268c4d309a11be60d386f787ce1bd628c86f38b0a15b2378c199035114d627085348ddf0e341ce82b08a9716642a546ed87120e5c15840438082010c12746eb80020a8c268858f0a811ba61c984a48a2f086c25344d989b2145a28ac5990a29060601e818109ce164c28746e782360fe21d5c083075608cc192847f0371) (q (ReplayFast.packedGroup 6 0xc2c38a87c6907f20fc03884ce8e471edc39187fa90f721ec45940bf842602fc0ee415181e6055a05fc1510006237c05f818491bf050c10981e282a31da40a1821301e605423b4c76b0ed121ee228887a8ed300e43b448dd869a0d8414045bf8b7e129a14ac0210529168611d85a08ed7084c051876a91b710f425548d986d612fa2c1c03d0b05235e200846e91ab0e3c25448d3846a1b62083c10701f6134a27ec44508761aa206ac4fd01a9169620485a491932324468c1c90c85232624784150dae103436e841b0c1a10643468401119201fc467c1090332122408d81bb0a42148c2b584dd09fe217e42f83ea919b10144664865890a2192464c77f11912336244811b0f8e232e40d83fa91930cbc2db82829167113421f86a891270dfc03a82f5066a1f4a435c27310d50c3e1c684a4861b0c34187474d89161d3242fc4071125214e0cc885284c3098445946fb80261bea24ec48910bd0eb616783ac86cb12741b2485984c62162434c01d10d11d1e20187468f5f112c3d74839889620e2463c61b0561231635282b0850b00741424283803a0a0a275c4e109d5230e283812c9183079c1178594917f110425345058a0a1eda45ec211095120ce13688329177100c1f348b990561b6a140c01d050112b610b84ac916f08841d084aa916b100c2ce48b384d209b4375437b88aa0dea458c203021a06b2457c4c1097e22b606283ba8e431c8418d48ab87b619aa454c27d05210c36131826106190cf619e8564914f08140fc8670914b1b6434786bb0f8619122efc5df05611e7e352879e85ab0b5400248a385b20b5c25f472f869e1cba450c341065d1d5618c831500d609943aa489f88961ba207fc0ff09a5227608483ee913710f4253489988ba12fc06284c08caf07ac32b447b8b2e152c183847b0945225e0c5846e912b0cfc18c488f8836123a37dc119022a1bea3a6c1bb0cb321741fd4653881a184e22e875707fe0f7c0b6801a83d707ac309464d80f20c5a0f5c1eb0e9917d637b87c883d7073c32381c90bea19640f5862d0c9a194c20a848f0bea19640e7888f0c8d22462ba854b060d193620481090e16144c28c857309ba1bcc326835907d62244449c48902361ed414483fa912316dc32a464d8fd61932447c35f111d21561d28854911f1334328435586aa1dfa43cc771035d21c628e81a690331014373477588a212b23a5c2f506451bbe14883f70ae614e2327c38d0631192e22584658446129a0b4c47508da05a4232458f88ea11b40b4858e8c93042440c45f58bea184e3c086488beb184c32a85b7069a0d640e881c90c9e19342fa862d05ea192c0cc848b07ae194c204826b0e1604243c987108c27184c32686ef03ca0d640e7864703a207242fa862d080e122408d848f082a194c438870b045a08d4289865b0ae61d2c26046138c261d360e885f48c271d343298719080e072431681cf0c8e122408d81990c26144c28f85730f720fe4116823508aa21e2309c1e50fbe06a43098075044e17623a6c40304d607440e485f50c5a192c084874d0e15049e20181268c97073c32381e503f21dd42ec84a70882192a385c1990e1522161aa84128c97192c2548451110916fe16384a889df1bd42df41278aae15642b584ef09fe0fac149812707f5223622a84be91170dcc254488982120faa443c37f05ea0c24191854b0aad22161c782b091070d44247454f8a9e0c1a440c10d10e521fe08681ae90fb099418a487b88820ac243cc4c10cb521de135887587d615c428e88738332069a438c1d1039217d43168109023606640db8593034d1bbe253843d0952192c377470984fa1c22437c53d0af11c8639083188ebb1d7413b485590aa12fa436c57307f521ae1ab831a83d707ec0f5862c82d70cfc19440f582d603d20d5c10f0355219e242807510cd03d607a81448ea3064c3a84869891e103420c828290cf07e411a859490cb066411a81b88fbb0d143ee486385d60a82430c0790631217e08d87b907fa217627f852290b710cc2df485985f60bf437543ad8a820eb426a4709880e122408d83fb0af615e4270853d0f7211fc19142e9831e0ba4384485786a61f72231c4630981215622a83f690a71c3c080851909ba1ed21bac18d043a097a187c33b061e0dd4133853e8a8b10dc2df44f985d60d6c1ea409f83b201a40eb81d90846027c27c854490a314f4292484f87ae21361ed87ec90970be418542f785ee139a11bc1a1046d212622d84be821709c408583ea908f07ac0f8862e908b06843dc45118a22060a3a4c7490cd5210e1ed8584908302d40ec483f84c6098418346a98d520ac2349c69305611e76221879c907b1124410479d8d3a1e7241dc4430c7920e6221862286f70e9425f4369847e08f427441a383460be4273436585ee02741bd836905ee0d94184483784c613d241ac5ff056120ce08783ea906309ac3a681ac905f0d6c20b437585ee0dd4184482d89061b0a415c3df0e7920a61ed873c904f08b4412c4550981208e28c86f31011208633182b08ffb04043fe481f8a0a04c240ec2270959206e27f8518903310141f34817901a140a40ac53b0525204e24388118af60fda407c635056114ee29d880d8ad60faa1bec37506fa15121a4c4190691202e244811b080a0fea404c4090fd709ac1f547db87ae1b6a0bdc17b005e) (ReplayFast.packedGroup 6 0xd341b081c90d7a1a1431d84c90d9e229c310817903ee040443985130a32136428f84dd0a66162c3fd858904b2020c365811901aa0f5c01085a50d91060e453862082771b34069c0a5066621e41a6836111ba072424684cb0cc219742d785f70c5e1994333865f03320ea417a856f047e08f42d1866d07ae19ac08484090eda155c2818563064a1efc04081b3025a04bc010801f0516034c1b484d709b60f0c267850f096212d41be8183090210cc09d84268b47046c13e84070f7e156427f84b507f915be33282f50752197c2fb88510cda0f5c3358109081209ac3b685210b46131c2c4867102260ffc22a83eb097615bc445879290a309f43fd88510f7d240e0db81b901021bea47ec1110e7923c6311826b0c2d23be19a86b690e3066c43848e9842a18423f6c625017e1fb246fc86b0cd51516202854491131014444474982121d2244bc3d90561221e03a88868bc718e40fc85e290f3132c33744b7896e0fe22a7c26b0a9e0faa438c7110f31210610b84a7095216fc21e88a2824f09ac093482d8932066c27a482187b22082198c2830661015602a80d4905707dc46f40cd86fe01d43f840c98192033426a47db8ca202fc2c247bf87521d2a3b6c26b0ad622220ffc76d0c8607fc30847a18be607ec306458184d615ac2a585810f7d1a760fd857c8adb129c37043ef8ada0fba331c10904d621e223cc4c90d9d11de263867087e307e40d7409f9082027a149c82d0dc5084e16b82130c89008e149805900450b5e16b88e905ae20aa06cc0e501b2013a16bc1cf07e2122c36182d7068e1b341a5868b06821adc24486db0cde198c23c845d0f421a7436a84cd0dc21e7c25284a706e61f6c0f284770c4e154c086887085af0fc424586c309121b6c33182d70f461b3216bc3f10cde0b5c3bd48478822225a3f7c627089a10fc46247a1876e12fa16bc6630f420fc424586c309121b6c23c845d097e0edc3cf84a506e60f5c36a82d70d6e1f6c313810d034e146c2a884770d1609fc1ee840f0fca23123edc89908ba172c1ee8185057e231216bc2d709491f4647785ea8f430fc447847918e82189a3b9c34104851a761f884890fb50fc60e886630ee6211c47e869d07e20a0c3e8834d091e100420a87a102121e44132826b0fde0cbc043831a8d3b23f434e4901842a129a47ec6630ee60d342db47d78fae1882423c66306921dca34ec6630ee60d3434e81e503f607dc42388d9091d1dce3b988fd11ba194a47ec77311fa0a0432948ff914612a247ec4130ee5222e2a881e511160c1a326c39f0c9923ee1f088c480c711b4031846e8faf1104158479188f21e4223bc47704d60cec18346638cc612143eb4663890a198a47cc4c90dc10b5e1c6839d05ad0f7e1ef872c91ef133437248f588822312356c1a50d5923c633781fb11e117660fc81e70bb123c6478866e860b0c1436548f38cca07ec35c48f183f207dc0f385eb0c4e195c00d873c91df0e3c1d088c491db213436948eb86860f4a474c4890db512b6256865691cf1174207846c8ddb110c376483d887a20f2472c44905c611b2471c461009d236625384a908ce10f446c87ae9167133435c45e18bc21874453c2270b7e129c254844111470e3c158484789121b723f7c4890d69113e113844e8fa3122430447a189121b4a3b9c4890ee50fc6244868886230b542fd84030c110b5620484050d1103ce3ac8443073a0e3418883f101e60f6416a4789871a13f23bec39309f91dce24586c08e37089c38d41518fc21ff42f8401b8036054205fc01b017d1d4600d87508563006c158405f8036017a3b5c01b0f111d7600d8772830b006c0c2475580361e82376c01b0dd91c4e00d87128483006c120404f8036013a356c65703ce211c33846a5803602fc39646a18dba07ec336469d891219b2331c3df0ab518d63b686710406185230dc8a70bda07ec2ed45ff8fa21b922d0c4a90b7e129c3be83890bbe11042ea452d871a0e7446244fd8eba0c52271c4a7089617c2256c627003602fc39e43db82121d52182c3df0b090b6636d82d787ba2312169c839088e18a2156c41b0db50aae13e8322808b0854227401b85a60b6402286a507b61a74155866303a207242ff863500360424350847102e6228c39186ac8557073c352401b8d4a103400d42a5873612b212dc30507d5009601284e309a9070e08d81b4832f06842d0404d841a129a022c6a511ce049415582ad03861a743ce844709fa105402286ad09922392022c04d008a0b4c16b82d9098a11cc12d81968387239c21782a50a5a1034350861b0fde1dac0e181790cc51fbe30d863511c619223b5c5b90c3514b630d8105024a10bc16982d908e605cc00d87c50d41006e02687ef07be006a152c8e70556112c459852d085e0a9234cc109025d0a963b588eb054a070c31a42a58ed60aac15682d3054a0b642648663031a11cc47482050bbe1a6416982d701c612341e94699898e1a62475c4c90cc523a632485710a3a1c2a296c6a107be14b2473c8e70bfd0f6e1ed852c91cf074435248e38ae2238c472c1cf0cc5238e28388e1820a05e43db48df82f204040a5487b82121e3c324476b85b20b5c25f86ac8ed30d6c1a28280837b1b4c084863e836b06f423c81b489071bdc3854213890618e20a8c76902861dac109887b02a11c8e11a87228617))) (q (ReplayFast.packedGroup 6 0x182a2cac077107d160619d85808a9f100c2a7458b89122062066c335019916262458902827704ec392456f88121db225ac4870969158e16b887086cf121c1b3455782121c8a2a9c2d70b29090e3c28242847f122c11f454785ae230227ac407119d0aae24382aa89c7121c45a4111841e044226dc2d70b15135e16b858885a70f8c16942c58ed221a20d4c2c504ed01c610888e880ab01c40cf81a8801f003c02a442388962402131c3370de21c543a140fd83a203f208cc3370e8503f61be81190dda03f41be811904c613940e485f284c703f41be811906be181c17f85b710d2135c2fd831104d607242f988750fc205440af81eb04c6174c11384e284c7126407e837d03320d7c433807500fe1f3c28984f505ea1d920afc2151202057c22084a9071220d207ec37d01fa20bc1be80fd06b60bfc26d415f872e1dd207ec37d023203f427286ed06be16dc0af86870d1208d40d1c7fb0b261c2a0afc4e5034a057c36981bd081221da0afc4e5046a06643fd85210a2a1c2c43986f10642054403a883909f2179a07ec37d06be1c7408c837d06be16dc07e81c90c7d03f607e81c90c6103f6203815f04d603f427d81e50e82151a0afc1c90c7903f6203811b046a09ac27d8547089624040f584990342065c29085230a5615ac27381a309fe075c3a383eb0216098c3dd86e702be108c07e80150001151e0e486108a1f129c25485bf087a0e2415844fb82f2041440b87b689f30e6c40e44e583ca07e40fb85a089670e6c3c1440b8c22240410a8451088212a41c4880e82330df43ad837d09921834468835f11921b143468337046a066408c86d708161b74203827d0e1212cc24e411989920df430688d10d1a0d7c46486c5023216dc36e4119846a0cdc08c870889b721a426bc2eb06b6106414b829f012209e43f284f885530e5c252416984f20aa40b444cb8db6100c25cc6ed0da912de24c8657042212c625484a707121e7a155c2f5066e0aaa1b3c33704fa1f6443783fc81430d9c17c80a088f323f4313437d84a20df223bc3d90da90fe6204858087530ea430d43ab82c20fe2192c4e50a8d0c2e0f284a90e82129c30a84b11079090e10b8324836b0e3c44b401b86fa1b4433988f706fa006c32281c908f1006e1be8479003607441ac81b50c1e16dc24783550e3a1b7c14184010d1e1b64467870b00fe144c1978573047e1b1a0dac67303f2090c2f7401b86fa11e436884770036074435d8199034a1b440da88a70bde01d40d4851b0aa2123c38e8419114906d630786730c5606d438e86d8836b0664190851909ba04040bc87b70b6e1b7a00dc67303a2066435d834d0d8e224c2f783610666127c1d58233045e196c10b801b0c1e1aec36382f50d1e0664355867d02f20c8428d85510e321b64185826b081206d425b43ab8c1e066435d86c7112617bc355867d0756229c31543ab85ea06640bc83210a26136428f85550a660eac12c83c101a21f4c03b890288ef0df4339849f03f207dc0f384770bdd12de084876d0a0604c4096848180421bea23cc37d0dc5006e00d862a88ef18ac32d801b8036156a139c44904e50df61be81d10119109e44d85bf11450df61be86cc87bf0854254437d811a074443c41ab80ee09c43b88077035506d6038884a81a71a14203812c811b0234069863b039206d2139c43d0561034e046866908f2023413986690c0a08d406981b50b6e1b2c3fd85210a46145426e837d0c42229c2f281f90e161c74364437d823605e408081f70f6e06bc09686c900d6101c4358684864307dc3874273836a023435886690c0a08d406981c9091e1c7431d8401083216dc36481090d0a1b2c13587fb101a14820dac6cd011b132c23b8879099608f426583df0996034c1be8879084e02340cc86670bee19b408d81b500d61cb445587c7119a144c28f8481064206ea0dac4cb0bee19b408d80d306fa21e4213808d0332199c18d8265036a19ac084840507d615a428f8573090206ec19087ba836b06d418c408d8bee0f7c333866d050a046c3fd85210a4614542b584ff096a197c20c84b700d602343e3829d04e619aa25bc31b11be099444444b5880e1672240c4050ae613d425c86e6884f21e426585f701a60724213862e86fb034c43c84cb0bee19941be823b0c8e131c25a86710b6e0724336862f0332109c33384810e821c6425386150cd610bc27d44b1871e08042ed448183ca085c44985da884f16dc247866d0802105420c866b0cbe0a0c40388ce875318d435286ac86fb132c33285f710f2034c2db866d0392123c3178401082a10643fd866b0cbe1db4290430b80ee09c41854325895216fc253838f087a1a4a08cc1090332046c3fd84050a42148c28a856b09fe1f1c25b8118860716dc31f4153844a089c30841198606139a088c11102a5034e06983590d9a0464069423f823622d20dac38d073a2082069c0d3066606d433486b10bca08d411f834d06c21af417a832506d3072431d43258d0a181435881f900ea1bc433185130d92147c1eb87fb0d9508fe36681b581a60ccc26585db10f20d341b08667075206d411ec1c90c5d06d632f86650bee033403a88870aa609f428e866d0f8e1f9a0d9c0750de104ee00880130369034e06983590d9a034c08cc35910f10356203868a81a7029406986970b7a181433482350276) (q (ReplayFast.packedGroup 6 0x1d6212dc2f50d1218242fb863f0da606f4135831104b6098a156c5f70c9e1ad421386550db618fc20a82ad08321b4c30486890212208c3cc425b84b60c1a327c3bd0db6003c36f835900f2133424786dd0c9e0e7c252877308ce22ba32dc6d301e60dc2213c4270f060dc2213c42706e1194612885f70c7e079435081f70e821892323c4cd011a1b2a215c7a7076210aa2fbc1c90db513c62e384f089df0804277870a8bdf16643b581ae8bdb084c337410385ae0ca43d483b70035021e047808681f303e408186ea8b9b0b5c41644e7869a0cba25ac27d07b50bee2b584e710660bea1f2c52309fe12d217dc2fd05f6216413083e48873138c38088ba87d316c42d681fb0b990ae621c814d05720fa2246c101025908f613e874c8427084c11e430b88120f9a109c30b034a1ccc2fb85ed091e123410945ed8802105420684190cd619b432f81090e16144c28c857309ba1bcc42f448d8e6617dc24688dd0bda17ba31ac40709c61f5409740f3882a03cc38e45ef8c2619b22f6c23d0e92123c2f6865f0616176c1a686668bdb0d8424745db84fa101c2dcc11b03320b5c46581a68753102441842898f8e146437984dd0812042446687b505120faa185c30b075116be1d2874a8b4b10543a745a385de11ca2c1c1010332046c3f987b08acb066c08681ed034d114e15382af08a5155e11788448a8f13343374131821204c218dc2d10b060b7a160c2b105820c6a27cc45111e913ae358833f0d79132e08e84d2896310dc08688ba89031bd445d40ff821e03fa215c46b07990fc621e87ae86e3133436e433185de1ef20edc42b118903063c383b3097e05bc3d181db0176093c1f880c10661076e15483b310921e1c158838906e2076c2544445803a1f7221dc2b108b6212445684c0884f085c213442d80fe151a06bc39b094a12cc181843d085a0ac406b83b1100a12fc0b7824e885b0e6c2528303087a0ac41d88717097d102e21e879c817702ec127429b80520a6a1f8c2eb076623aa1edc7b910ba202a1bec8c5087e189a19ec44905610c761178650860711241d084a48553112415442a58bda0e64367425786fe02a2121c4050a8a04144618570846b0b343a58694835f130c26083b511c503d621680f4835310d413783ec82d7111421d82b082d301d41f8415f91f61cf2095c1090812207c094c1090f31032613283ec814f06a418e408d86a21c72045c3a502d5003e0648129001e029c046864105ae12bc128801b07260d4c1be808b0e5d04a6094800f105104a6064800f014e023432082d7095e094400d83530ef9032600788f8814f0234007864105ae12bc128801b014e132437686e0814f003c45c800f0daa023432082d7095e094400d83f3014e1324370812902560324015841d05d6218c3af82650c4e043443985190de60fb42178168819312bc007808d0c820b5c35b83f30256094400d81290d160a0c265826b019221d4361810d0c4e112c0af85130de201d427c85ea82bf003c04686410a3e201c432412b85ae094400d81290d6e0d741a3868b0d86132c064412983ce07dc0fc86570c4e17ac22582a4819309ac43a8263021a01d431385eb0167112c27c40a7811a003c320860b046a068c12b8556801f023400784af04a2084c38e400f8252003c048c1d10c0d003e094808d0192024416b84af04a2006c26486d70426003c18186d2801f0234064809102520b5c25782510036132436b819911a613941de82130ff6148428a852b02be195c24c81d903ae227c3fd852309ba148428a811b03321a6c31187fd02f21bfc09b81af025602cc053800e82bf143c3748215087a1ff43ce81af00d6193a094c1d1011a032404884c9095e0944109815f025216dc304412984a20b5c257801b042604a427285b70d4104a608482d7095e094400d82430cae08d43cc851309b2147c29985b70dba0e4c26b83db05aa04a43bb80c70f150a4e00f84808487042416b84af04a2006c17f82c50b6e1b7434f867904860a4c11a81990e161ba42f486c10a261464217844b0a3e143431284db02f605e4041814d00621622181c3930961057e264808d0192024416b84af04a2006c10983030c1a13941c9815f0dd212a4224844b087a20d411480790c9d057e1c9815f02a21ba4439842f0a321bcc43e83ec8607094416b84af0036084c11a81a303f213942f680790e3d024631e81d1095e0944264864304260c0c12884af090a006c2f983930426046c16282930c720cf431681970a4613fc11f863108321ddc1758091053d0cf620586e902f210bc2dc4293867a021e043832e81930944257808d01920b5c00d80fd0526132437686b885270b5c07e8251095e084c00d86b309921ae42728293046a0b5c07e870b0a26147c3fd85b70d69032604680c90c6d084e1a6835f0426006a258c88509f902360d280c90392071435b8251011a12c225cc4eb0f7112c62578251090a006c03d84b0896f12a41ce838d11360ac2258c4c90aca1b82149c1d10c010236257834106a60a4c046437d8726193c3cf84a48193121411a80fd0c82032407e88b8819303f426486e106fa1ca425882110cae06841118627044a17ac0f284b70d4619ec2e481790f7207a429085230a5613743ca81d9026e04e404c80c909a6040c3db84b887cb10d41f245a180ea07e4378459d8e6a) (ReplayFast.packedGroup 6 0x35e00187548183000c179404f80060902024c0030df9011e001804e807f1074177829a800b000c002401d88c2091c2624017870601d41028017035a146c26c85510b3600663e584a2802f11f423f854c80070b1400185cb002e00641aa85368033000c00b80c10ace150c2e581bd003a0a1c00c857d0456156c07983dd0abe09dc11f81cf06b207242bd872d0c9a1ce428e856103f21c2a00cc003036a1614263849f0006005c06085670a86172c00e855b07ba073c1ac81c90e3a1ce41f4855f0212176a00bc5cb003a005c00180190a6e0d8420b82a8803300fc02480470e62000c2e581c90e7206640e782d7036a006c39685430b0a06f400e828704ea00642b383dd04fa0dec2af80d70a2a152c19080cd0b5615842d2844f01ee0fa42ed40d78236035c16b857507f500662e5801d0032139a1bdc56f0aea08fa154c4190e7506d62e5835f058a172c0e780030a8606d429b82eb0551098e384837b093906d6001872d001e156c0da85670b961c741eb82630abd01b6209806c87e71e94036431187e60c4220fc84700d91046473806c881f184c036440d8eae01b21ffc89900d90f76329806c87af16dc036427f84fe01b21bbc45f00d90dc622c806c86831044036431587e6107a174c40f00d90b9e1ff806c85c7117403642d587ba01b2142c3f30509048e1f9812285070fcc14142c9881a01b2161c2c3058e0c520dec5cb037a0b142d382c901af101c20480d68457003c11585b0837b172c0de85d1001e073c2d841bd8b96073c2e581bd059316d41718361055106f600e85cb058a194c03685a7037a0a9c16485c30e3a172c02381c9069a16b42dd83bb033209f43cb888d09390b2600182a70b960b542bb826b03920b2216ac5cb008e007400c81c906b216b419781990b760eec3cb84b4859316b4084887503ca16fc1f442c583a2172a0dec5cb036a16ec0de871d0b8616dc036822b05ca0aa42da826303a2169a154c5cb003a005c20c829e84c7000c39685cb047e15ec0e4851d0b5a1c2c27283e88457073c2e541bd86be172a0dac4450b9506be21e84a482c306640fc87f8825707bc0d940d78b8e0f5c2e140c1803a0064197833f0b9502ce03a883080db1b6c0da88ed0182195403686cb0bee18fc36d81d10c1204a428c86f301661ad43ad83e30bee18240de868906221faa059c5f70c7e030432a806d0d9602cc36e86db03a2182409485190de6144c28f84c90dbe1a7c33c888306aa0b14200868910ae08bc26d84d70d8202040418293025605fc41986fa8183035c06081d10db5030603686cb0182038412885f70c7e02cc35086dd0b8e182442686d3037a1b6c1af878106221fb40b083730bdd058621b86f70f9a1c3a060c5f7035e094405980c1045601b436585c70db6003c1af86df049a1dac03686cb01ce171c0c282f102c216643fb84bd07620afc15841af84a202cc2fb80c1045618fc350806d0d96171c36d800f06be074438e86df0c121b4c0de81af100a130438580e7031e116c28c859905621bcc1648391004e1ad44048688818309442fb863f01661a8413186b50dba17a4060862500da1b2c36d835f0366074438e86090da606f43c082d50fc5098e06086250bee18fc05986dd04a21a8403686cb03321b6c44181d10c8e100430486d3037a1f8c38740c1818213c403686cb0b8e003c36f86db0ed60d7c07382e707a612f4174416181ce1e6a060c06d0d961b6c00786df0182220c03686cb06be171c0b082b108b6212426083b50ed6061417887f482c30e1c21540c180da1b2c36d835f0bd217dc31f86b503a21c7430481bd02d21464379806d0d960d7c38e85f703a218240de86d3091e1d6c20087eb0d1102ce05981610182035e00786de8183035c03686cb0dd201b436585c7055210f406082b081af17dc31f81f7016601b436586b50db612cc0e887810bd2182434481b302021464379806d0d960d7c0e8860910121c7436940c187120ec43d3846108d21c4c1e840b38caa02cc0a4825100da1b2c2fb800f0dbe143c06b82288167003c36f806d0d9618942fb863f03ce0944059844b0bd21ba435a80750db60d7c38e875b01821b4c34482630d810ae610f88be855b066c0f881a6836b073c336406d80da06d4336425b887a01320dac1cf0db50586211862481370d0418c406d8db6096c35a865b0ca21b6c12d86b503a218241aa8689036a17a406785f70c7e1a7c33c8311021221cc28c84d909ba14cc04d806d02c218940bc8131025a0964119829282c317dc31f83bd0ca21b6c007825b0d6a0744304810906aa21cc289851f06b20a0c0b084db099a01fc36e832f05590586117865508460dc204dc5f70c7e0ef432886db001e096c35a81d10c1206d42f483550d120d6418882830d3e19e42e2809b0c4a109c1b8409b821221cc26c85330a321bcc28684dd0a36137c06781790572216c098812d04b2008400f816104661bec29f8377013602a2213c5f70c7e0ab4211832f085a1952156c6df08961294187839d0875096e12d86d30bee18fc0da85e900ea194436d81990de2224c28d86c10aa20d243e1868884b706d42f486510db617dc31f871d069a1b040cc8892836b0dc4156864f0d6a17dc31f84270caa194436d8303091e0744199834d06c2182436081b50da604a428d85190aa21bcc12d41b5836a)))) (q (q (ReplayFast.packedGroup 6 0x1c0a23ec3410949117e09687d509c51176171841e81d703dc23840dd81ba03ac023445985d60a7a227c34f0651111615f812088771bd4258442d845a068a215c4970e0d109e071838907290eee20e83ba86870d3c2614133805204ca14bc66511e607dc0fc85e084f30bac174834304fe0ec414b838d0fca09e21d8c0eb01ba0ec20d8c07b036102361a882b080ef023403b4025811a009217dc08d05f503e604680f8882f02343754293811a0a4a0c0c08d0301104e046858884c30234130409f811a027a186c08d06190fee046853e8547023415143f3811a13b21f4c08d09d100f6046803c87bf02342a043d5811a135209dc08d02750f4e172838c87a30d3c1a38328879f09241a984c4852f09fc1a18296879b0d241c643cb86d20ac21e4c2f1030901861c9806107210f1e1a78848878b0d041da43bd868212aa046c003011a18cc0e486a287770bac23a43b5870e0ac21d9c2d1095102f61c8838d017a03ac1d8c04701ae0ddc23943af86ba03a41c643a3891212e21bdc20506f50e6e0fb888087330ef41d14121877a04821cbc3bd0775006e1e9801a872b0f4400d4393879e006a1c8c3cd00350e361ea801a81cf039c00d40eb81d6006a06dc0db0035037606e801a87170ebc00d43898716006a1c3c38900350da61c3801a81d303a400d4347868e006a1a1c34300350d761ae801a86bf0f2c00d42f185e2006a1adc3c900350bb6176801a85d70bac00d4355878e006a1a9c3b500350d461d8801a869f0ecc00d42e585ca006a1a4c39100350d161cc801a86830e5c00d42e185c2006a19fc39500350386070801a863b0e6c00d4305878a006a17bc35300350b461c9801a859f0d7c00d42cd868a006a162c3510035038e071801a84ef0d3c00d425586e21eaa07ec35b00350236351827701fa19fc203808d0d460b4416682d704aa0b1433081fb02360ff42bd851d0e16105434d42c5839e1a8a12ac6a3063a1a8c046848f046b0d7c266801a81fb023435182d101fa006c0e7866103f620bc34d81bb8e16206c2c540fd8d4602340e784cd0cc1023607e83330d46123c3518277037608d433f80fd0d461a9c0468691066e0b1434a408d88020b3416b82d10d46046c1fe857b0a3a073c33084e50e16023434d41bb846a19fc14180fd06661a8c16882cd05ae006c19c8695065e0744247807f0bfa066408d840107fa21740dd423581fa0ccc351848f08321a8a07ec6a30d4e09543488277059e0b5c17b82350ab213fc182867f080e03f2182c2d7059e0bdc11a855909fe0c14351431d839e1982182c2d106c2105c2c5869a85ef1a8c1a486a3058b073c33f840705061a8c16882cd05ae19841a681030332046c24e83fd045e15ec32b851d064218641f8890084ab1a8c35382c504aa1a5419f82f7050619fc197807f01e613d434d42f786aa1a8a12ac6a304aa0d5433f42558d460b3c16882cd05ae101c408851d039e1984384825501e61c2c34d42c58d4609de0e885fc809b013432b40fd859a0b441fb40458c4e1c74311400587c2001200dc30510860d0430280450d9203f434282830d9a072431d8109033213d403f801b047e15ec28e81a7039e07ec334401b80360bfc35e84eb065d03f63668355003503ee17a85cc8037006c36640778e16146426e85130a3e042402a840501fa21d202ac109080e21da00dc2c50bca0da435887db039218ec16b81cf0cd201141a086050cea16f40e98497033607c400d831d04ee046c0d185210d921454295871d02b20ab402a81d906c20d3403b80fb05ee1a1435e84d1080e020c11e401b839e072431d82d70682040400d42c5871a1ac40228205036601d41c186cd0a36154416283df0802123a1efc3410c0a146c2a882c50e3a1b2408485190de61374289851f07d60d0430281090d2e16f413582710d0a009403642f38f9a0bca1b4c369071b18ec0e486cc86d318841b486cd039e011410181d10c0a1f7c28c84dd045a0b5c334801b02f2103447085830d92101c38e83610d090dee03a83830fa50da61b481990d9a0dec00786d103a218143dc810086f719a40e786cc86d3066402286210406148428a870f0c0a0d060e886cc85e71bdc0d642c586660d343f886bc808b1b34022836885530b8c25f429b86820b9a022c0450d9909061a08191087a0dc423741df833607bc0d34063898212fc2378063018a06d40b3824e8307013c0ef415b840221fa07ec2710049034e0b987b6808b056c35886cf0482034c31081830bca01d40e8860501fa1b24022884f03d61f3c289851f04ef0c743fd40fd821205a428985190a3e137437980fd00da202434240fd821216f434b840502160fac135802481a7056c358824101a61b2407e81d10c0903f60fb888105ae03f4368851909ba0494470810080db0d84036410187ae23741ee40d383ee213c0e88605020205e43ef811b0a321c7426e836101a509d60f781ac8483073c334415b8d9e073c1ac81d10cd218140cc815b0c4205e408081f70e3a0f5c36485050e19056e0e88605039e19a41ac815b0e36176418e871d07ae068c364415b82920f7c1ce838d0fae240204dc07b0135009608d819905ae06ec3fd80b90f6e1a640ad8057004908ae0ee80048007000c1f940d9800603620dec0030ea1017e001805e836b000c3b5418580061d7207bc0030309) (q (ReplayFast.packedGroup 6 0xdd61ba8044899305243fe44958ebe011201bc0370089053e0a78044831f063c0224441888201120a1c1430089089e11380448077052401d4145829205120a3c1470089055e0ab804482ab0554022403980720112228c4510089113622680448897112c0224215842a0112107c20f0089062e0c58044843b0874022411182220112243c34707250c1e18380890a9105060a080448017046c2c581090af61474270850700161f1a233c0db07a5113e25986368017002c012403d807a1442111c223008908ae1158044888f192c022444587160e4a030c39300c214aa21fc33704c709f413143b185d60ba41d8442d8e8e1066044856887e30f1425243e9869e13121eec44700890f0e17581c28413054c32040bb869e02ea0c6c18d0412097a1dfc3ab06d6006a1d7c6d9001e19aa1d5c2eb075d0dc61b888c486c3161c361432b892210dc25142d3870e0d0446242cb8412038c1c480a309e202ba15fc4c909450a961008892851b0bac1ae835108e6231402f82c707190a2e08d80028487066c0f78892846b08d41a082a4846b1aa418e85de8387036c00d4173834208ec3ca415380c6090c32240f3891221b2044c48704fa15542b988550555018e031871d0111018e0e7862f046a018a038c18d0089018e03187370be5018e32181cf0c5e054c31e883b082a1c74079871905a6018c1678361069a18dc0f284550c6218e4244840704fa046c1fe857b0af214d4270853d0aae0aac32b83a500e2085c3cb81790bae033c12c4153824a0f8c044815306660d841ac834d11ba18c431b863907ba049e17a826b081209f4243812682a70b3c04440f78ec60112045c20900890226044863d05960f5c1218645091e223c2f981cf0c5e022c32184c109861154235846108b6162c2bc853d099a0e941a180db06a218e41c6880f05560d2431b408b8c8a223c2f9848f059618f41eb840309821154233845b0b16129c252857b100613844078557073a195c31b807104d613ea044c63d01ee190c1218645091e07442f981cf0c5e08b4165828707ae022c082804511b2108c22581e502a618b402184a50bae155c04485230a3e033c27f852f04b2162c0b98455088a11c2045c2cb045a10040e7862f03a217cc1eb82bf0c720a1c14181c30f6a1edc0bc804511b2108c22581530c5a12942eb81a10aae0dcc04483db0a4214942c080cf051a0a2c293863701160f0a0e1c2870506140428f880703850afe08d84b50342195c211804502f2041422f4243801e090a07bc0f70487073c31740f7845a18f41658287001e19141eb888f091e0a0c2f9811b099a090c022808901ee0bc40da862d034212d4227863881ef0e441928353097a0d44407844d01d5022607b8088848705e412140f788d61352044c32501120d4c1b584bd01ee0afc4074089850e0a0c116801b0112039c19581b50c7218b40d084b4864b10fc26842cb8efe18c210fc21f0089008e165832500450e5e06580d107d10c2e0b283aa832b116c0ca884885a70ffc171846f01ae018a0ffc2330371065626080c5072d0396072819500c90586249849507bd002e003800b025d037600e80dd072905461ce84a480db046c16e404587e21874313842d00da0114199833b091e106430b406d82a2127c1b983bf05a61292022c62702a207fc315806d0c3e0d3424788d90c4e0d3424783f10c3a0724308830b0be216a40f2804500ee0b22036c6270392184418585f109ca18540a883f10c3a07fc315842d093e0c7c17a81610baa15342ad84a505a601b22adc16103ca17542d483a1071e231c16a80770ffd153625485bf094e0e3c4638429098212fc2a5c0c5056d13960e7862683ff07fc31343bf82a20fc430e842d061617c41b9837f095212942ea806d02a5049e09382ab074a12fc22a86ef07ee0efc448442d8c4e07fc31382cf02a20f5c1f8861d061617c4315848f008a23640e4841903ca184402a861682a3189c0a88629059e13342ad41ff801e156a0a8c62707e2187418581cf0c2a123c38e80450392100420c88f10c2207fc0a8887487e3189c1ac854d07ae10541f8855b0c46189c18585f1001e152c31581c909ca18421f8c6270a9a1054311841906b20f5c18585f10f120fc40e78615001e18ac25288d9073a0794463845b0392130421686108ab7073c30a454d8c4e0d64247454b839207fa185c1d10c4d01b60f2854d0a96146437986270ffa188c217806d0616185a2a6c623085e079432485710a3a152e3858622837f06fc30544538f66114a22cc41d00560d7422c42df83f207dc0fd85dd0c2e1c6c346416382c60b7a13ac19b04e9150620187ea8a7f1c9c341868a856f0dac1cb42b5856e0ad4148453785ee0cfc43040db81ce036c02340bb868e0d0c25f806101760e4a114c149045114ae25f84c3017706d40b780ba82fb05f40ba83d48a1f0c74254450584ee13f6175838c88db0bac236413d827a04dc1fd42d1804205fc09842c58dca0a1c1f182c505a113c601b818285bb0b5c16e40c3845a1fea04ac0c301290b4616884fc89db0b4425244eb8aae164c3cc44e9865e1b1a14fc29f057a0a72273c4b30c6e1aec272c1bb0653209c0d142cd869e0b3419444d586aa12fa268c45b10920d4c07544c986e60e5225cc351055112ce0e486b688c710742c8416782ce118a24ec41d0322) (ReplayFast.packedGroup 6 0x139a00fc4f500fe046c204867d0b9e17fc372801f09d1008e0e48152800f001c0e48062800f001c3c08023039e084c024805900ce07440428311010e02442fd826b10ea043426882270ba60be43e14091839e084c0338087009201643c081d1010a0c44003810900ee00542dc408783ca05da042c10f0109019e0e782130046019c0e88781063e0a0404280070046012402c81cf0426133419a868d024e1832042c2c903a2103a033c4cd0d8a0d3446440598122066402c8023039e084c26686d700ce21042f34067839e084c011800700b21e0434384cd0dae108c0fb817906421364299808506e6146c26f85130ae6074c2e082d7019e01d405482590156019c05b822d005e028420684f7080e0c2c1f940858f0612942f3840b019e224c12c80fd0d7d019e02c800700461e04343833b039e084c36b842303ee1f4c1b9837f0f06179a02cc00700461e04343833b0b82073c10986570336079c02c834d032a1afc06386d703a2181c12185e706060ac403388d5071e126c11384a5064205e4217851b0a3213642a8850d0a6620ac09c813703aa096406580d107820e5c2ca830c80cf195c02c834d0d7e001c0e7821305ea066c16b80670e221f3a033c1cf0426074406386d7000e01641a686bf05ea008c0ca865700ea179c18182b111aa089c3f0856280b3195c0e78213000e008c447848f07ae181c27585570992148428a85a1099a179c36b822711b1001e080835907ae123c00380590e3a046c0e4806303321e04343828300ce1ee41f281510d7d019e080835907ae123c00380590e3a046c0e48063033219dc2e087810d0e0a0c2008023039e084c116823104662004260845500ce1afc19c827d047a204c07980810a3a141c29c829507aa041c43982530259019e1ac808702060b0444a400782020724031835907ae07443c081cf0426001c2d982df0bf60ca400540078202001c0e4806302c61e041ac83d70506123c20081cf042613d4144801100fe019c197817f045a08c411984c1010a1154279858b07e615ec28382d082c71e041ac83d705061c740e8860302a3021c390400782020d641eb81c900c61c740e887810046073c109831f032a001c271857b0a3a058c1cd815082c70d641eb800709c615ec0e48063091e10040e782130212117c270851d0e16094c3fd400780460c7c0ca835907ae001c08d81c900c60d641eb871d03a2073c10981630fc210cc240839a82c707441ac871d0f02008c0e781510425001e0e8835900460c7c0ca81c900c61c743c081cf0426001c08487e102a30544266860c82a3112c3c481511069001e0e8835907ae05bc08e827d00460ce40e4806305ae123c20081cf042612bc0038163033e0bf40c68081064e157428e8799034e0e6c0f584230f4106361ac811b07ad05de0fb84d082df046c2fc4163802609f4269816f0afe22ec2b4857302c5001e1368833102a15c4003851d0edd05be009827d0672134c0b7857f074e156427f816382c60fda0b7c41704c214ec15a410183a218040e7844f0202113c0b786570336073c10986010f021a0438e884f06660d3420386af045e098a0b7c1cf0426113c30087810d02008c0b7871d109e0d3420386af023609f407985011166108c0bc848c82df073c227860102030a5c25786b309ce0402087c8dd07ad03f61db8796818f008c0e784cd0425002e202800a804703f401181c900c6073c16783d7018e043c40084c109861154230835106a6036c02382f1071a0ac41a283410c3606ea087c0c71002008c16783d7021e101c38e81c900c60b5c08d83430982130c35f845508c20e941a8827d07fa036c158857905ca14f41c682ab06921aca063c22d00460b3c1eb810f05061c740e48063039e084c0b780c7078e05dc0bfc199034612d40f281f703f613443624177878e101c16b86bf04fa046c32c87fa82df08b40818351097e118406d839306d20e1c1c4861b0332068c35f818d0d65031e06382e50561031e08782cf07ae1c7401181c900c6073c1098177018e036c02f816f049611c432b82b103d211320bbc22d071a006c1d2834f02ee1afc158870906920cdc35941778332068c25a85e3068a0ac2087c2cf07ae1c7401181c900c6073c10985b30d0e042420284eb001607ac22a84bf09820d4411681b50346039c17881f703f207ec1c683250469008e01181d10bf5008e087802303a20b3c300848f02ee200426084c302fe11841a880db079a20d20bbc17702fe067425f801b08c2036a0cec351097a20d41a482c3071a017c238417f88d60b9425f8351106905de1f08542821f0b3c1eb40238506008c0e882cd0c05008e0e4806300460744167871d0c0d016620a841b0c0d008e20182af021e100c135833704fa0c1c044842d057614e402c80230521007e13e810905ae138c22f84390c6a15ec2ba857902fe05dc21a8431003e14742b5853d034e0fac23f819d051e0eb419140fd81fa1dfa17cc71503650abe20c8540832b0abc0ca406f85f201bc184443f90920d54192430785ea09ac183418d880e10fa022c18d00890b2e16580448293052422940eb81d60112232c46500890c961928044836306c4022445d88ba011215cc2b90089107e20f804489cb1d1402244d589f20112211c423008903d60a480f489a31d0402240bf817e01120eec1dd0089))) (q (q (ReplayFast.packedGroup 6 0x741a888011189017e00283cf01ae001c02686e108e211cc217840100be091432b808900de0184226406f800e01bc1be4089800e013437081f106a2109c06e808306e60da421580750d6d01be003804d0dc210bc030c10d0be9017e00283cf01ae11c42398007080210bc00280e90396097c30581e501e5001600381370122018400283c7068e0d3c46282e500360e4406d82c708c211c402f83e8800b001c02686e10cde07ec09b8091011a0a14044822d000a1a2c22c860b104a06ea002c08d00c2001c00288c505ca1b0c09b80910cde0b5c02686e104fa100c047844d015a15ec28e806f0096118407540ad880609f4003823f07ee182c22a818b08e101be06d844d05ca001c02686e103f60b5c385860b031611c422a83f70af214f4056806f07a60e5435b83330b5d02b61a483450d6e16840414089811a0a140cc8061000e001446282e505661b0c02686e10cde07ec09b809105ae172433d81a30c161164345827d0806023c0c5844d08e211541fb84610af615d406d851d034e1384201856b1066165c044811d033207ec16b801f0372020407f813b02c2014417d804708620d4c15f408f821a10ec3e4408d80c2001c00288c505ca0134370866f03f604dc04882e3011a023c28985190a3e137437982a9081a02b4174828d082102b626b811305ae066400386c3003e19ec345828105ce0a6c200860b10660b44209408f800e1c2c1cd860b089a1172046c007026e049a044c4e310ba135a035c091100208b4059406180c20bac0038137012212e41a8804d0dc219bc0fd85c906ba0f0c1c8846306d2182c03b86b680c3001c09b809106a2008c35b836905ee0182031c3690631008e003868b04d60224289853900c601ac03a808301c20e2404686c3066e008c1ca82db05e2023c09b80910972100c454408f811e195c051820b0305023e0d283e3000e013437080d10559008e1c4835106de02440568137043a082c011408d8716121a031c513000e013437081590cae066437888b103f6018c165866e8113001c345804d0dc202341c4808300c601d40448091011e04da044c0070d1612e4141840307a20222047c0070396182c0cc8109075102362aa808d0cae02ec07480ef0106028c1058183015a0bc4047838c81df001c02686e101de0e941c586c3055622e2077c39507260bc4199804f002e011205dc007026e024425c80bb0806022604486c2811b001c16b804d0dc2125c0cd808d026e024405d8360811b066c003804d0dc207c40d283e3011a03440d3408d800e03a40d283e3011a03463c68150811b146437980070a8212e404880d107260e2c04640d1868e023607d86c280bb1a2c2a088b8809b01341c3805d0ef203441a3804d070e01741d5872b000e023407b875901dd0346003804d070e1d6402e80f70e56023407483ab01a20e4c153838d05e20dbc08180ef81061b5410486c30d1603bc35b4103844200ec05740ef80ea040c38a8118811b017402683870eb20eac17b878880bb001c02e8137012101be17b8466809b0174048804d001e20f400283f0809b001c02684010f3e01bc0c880ef08ea1a2c17288c50482100c23b406f800e1e7c02684010c1601bc42786d508121a2c175813908ea231412e83bc80df100402e8007080a035436a82eb0b1d0136046806f009a020a037c31d0442236a026c08d000e013403781518396182a037c00708ee10f428b820909da001c35b807500ba0244084825b0cae09d428985190de6173418083ea809b023421e806f009904e617582e904a9045e289852902e503be0c883ba80df023421e8517041207bc046800708ee023421e84ed000e0824074842100de087c038825f039608b430580b383460b52037c3e30412066c00386b700ea172433d810d035a20c4289851b0a321a2c2a886f305d60eac1b283eb06e61274137827100de0c2430583df09a60bd409c80ef0d86045c13c408d800e1e7c4628341077a22dc3ac80f703ca083410d80830daa195c104810d033603a41d583d30d160bdc05986b680bb01740a98449011a056c0a880dd0792130a0adc153089201741da415380ba0fc20a8c15308fa05420a9c44902a3054402e82b106a20e1c030415180ba05441a8833d02a20c14252415182a20d7c25f8469094905460a8805d01ce0f141ca415180ba0f14295839480bb116c25f843d09da116c1e3800706a605443d6847102ce06f4023805d035e0c1416a828507b20c543b0829882a310f41aa84a4826f003c337407d80fa020a093c22d020d043e003860a820f10340484017821a005a081c07502b50406151850881fb143c041407980f2020a079c1090905038e10e808281a30e1c222400980121a62065c33f0105031e29b8082816f08141c1807505e502a613b83b109f9028607180828123001c37140858cae04240ef4083800e17aa033c41d0b45018e00382050bd5016600384ac80ab08ec0d140238aca195a003c04903a21e04003401f810607fa003c1cf000d005e21b8016800f007c0038213075e003c347860f0812015402c86bb04d6008c084808710e9016600780070d1e0d640e483d702a60a0c27a808700fe1c2c19785130d8e15cc11f40558426001c00788f6803f001c16781cf04260ebc007860f0392054c1eb8213000e003c3478283003e127c04382c500aa) (ReplayFast.packedGroup 6 0x601d80070dc2016c104820505ae005c17b860b0f1a1724002825100ca1c2c28985190a3e15cc26e804b085e10c4000811b0346101403687b706161a6405c804180ae00f2000c00500e2019408880bd08e2010409980010299012e305805b04120194102870b0a321bcc0028649003202b4038811111ad006610280f2802f00ec00386e10d6e005c0e08004802f182c104878d040a00640028065086e005c05b833300be10140a240198b920014032870b0a321bcc07f828707560bac025801901d61154005811080d7042c012403b800a02840518147019601ac0ad807d00e6029c13b838d05da0b8401d406b828e028c00386e100ca0824101860b000a028406582f7031e0e341c982bd01a201ac4624147800a0704051800500ca08240cc80070c161b8435b8203086e04ec0cc8203086e21ec1ae8145822202f209dc0650d16017c13581908147016c104800501c6028403281cf0c161b84038801d04be08b408c81330276068c01b80ad05aa051a002c0a300ca001439b40ef8222107a051c10f01de028a0a1c265032103be2f6806501de016c0bc805b086e04143e280028147028c0e4804d0dc103fe032805f0fd6039a06bc10902d1028e06b82088097012c05140f982c612a2077c0050411035e0028064807f050c0c2401b807e006a05ec2eb05d2064c00c80bc8147052c07f408381460654041804f029e0782033c17f00cd006e099810680330b1c00381db000e006409b80d701de070436a80f90411006602680070dc20da435b816f06d610bc1b981450d8602440a9801b045a082410280750366154c28d84d900fe15442cd832d066600620a2c36b0122001c1b486b705ea05bc1b5804d0dc211a400d8117041206641bd8333038503be003804d0dc210bc1b983dd02d60dac1b4816f0d6e03bc09ec1c1041103be10380750206195c37884d90b36128c248811902a5035e06b801302d5035e00980070daa0bac1638007118a10a41b9842f009a1b840e0820901de080c08686f9080211cc06b818901fe02cc0a540f9800e0da401186b681b7001c0df401b8382006a06ac04d01b9006e21482c7009a001c1e586e108d210a422a82c7085e0dcc00384b30cf6172439488c500b604dc337817906c60dac0b78207022e044424480db01fe046c00d868b01aa0ccc1a386c306ce09f404083fd0af615d4283859708f604b42518267092603e2099c13d0276011a07ac65703da0822057c7e90fca02ba06cc0d904bd03c608680750f8208043b3406782c212aa01fc2e90b4500a609f81bd000e050c02382ef00ce03ec24a8429022210bc139844301e21b5401f8209021a00a201fc2110b1a22f2014c02905de08241cd85190de60fb4132803f05420d2c14240f181ea05140788132832b00dc041419385d211b20c8c1090f1e22720c7c07901960c5a0c6c22d02a1061608b8150814b029411440af814a0e62041c0af0105060e113808282ff0c740414177868a020a0b7c389010500de01b808281bf037c041416d873e020a0b3c2170105058e112808282c30884041415b8432020a01cc0390105055e1d080828147028c0414091897e02420a9c4c3012105462608090829b1314048414b86a602420a1c24b012104fe1268090827b0924048413b848e024209cc3b7012104ae1dc809082330914048411788c20242089c45b012104461718090806b07cc01a402582120092081c1f10855040619d83f8813b068404e401f8916007a07fc35d0785019e0c9806681f7064c19840f7810e21ca077c0070fdd016e0e4805a81cf001c34540e1800e172206ec0070dc103461a88090817f001c33d40bb8106129c220845111fd021e04381f9010607dc12886ad017e1a72059c10d04061f24382832a816310bc21b856c806707040e582090066182a009c35d05d603a41df40118022004c16e409d845e06da047c4cb07a9023600386b680f70b5c24b819b106d019600386d480c703343e1853e80b7070409b866f0122016c35b807b00c6019404e82f706320d2421f88c480c7016c35b807b00c60704337809d00cb016c35b81b10e79018e17b806280b7016c111879080b7016c0e081370122023432b820f0fde023c03281b5045501961a8818f01ce0bc400d839501260db4032814f03c502b604884b90fdd023e0e08088811b1b8441486d5038204dc048866f0e520234001405b90521b540e08137012219bc394805b041e088c04e86570dc20234047405b88f2016a020c04101220bc40758475062a0b8a02dc1c1026e0244056873d02860774088815700b606d2056c8290daa070409b80910cde1ca432b88b9011a1194370408d845e068424b84cd07460f6c17a827b01190276111877a811f003c04884b90fde0b8c1ff82d501d60b94462408d87a21b0a044c5470dc101ce058808280df0ddc0b682e680c3065c2c9812a806b05340a580350279017e003868b08121b5202cc38f010500ce10187de805b075c0ec813f013a040200ec203040a07c402c8082801b07c408b82ac8003001c0cc800500e20bac345804d0dc20074048849105ae172433d835b04be01141ba81e50cae020c11d81cb0c16042438585130a32147c29484db09ae08dc3ca81d9016a01a408a829300020274039826d001a00b401983fa803b001400383cf00be0b941788047030a)) (q (ReplayFast.packedGroup 6 0x4e175847108ea11542c582e88013000400a80c7039e004400180210b9207043c6820900ca00a428985190a3e13743798017050e004c202811b004a00241f5401780ca004400181cf00420bdc0e0820901d200a428985290a3e066400b80010922081416b867b0f1a017c3458019005e0dcc1b486f9118a10c40188657047600340cb8237006703b40164031808a030c16a402f80ca00a4289859f0a52147c0cc80010922081416b800307260e341d282f10056195c11d800d032e08dc25d80ed084a00b200cc435003100ae02780448053081438540218dc2087c1d9401f80722312003c0070dc2000400785ed0006139200cc38504d20fbc2514015800e04da005c00f01b617b2001c003000b000400781c10bd9000e0038001001e17b41048005000600440058019092201940cc80b3002a0dcc35b80a900be019421b84ee80270bdc074801700260dc405e40198002019400785ed0052151200ac43700ea1cfc38288b08007001c00a80dd041200141008001001e17b400c8003041a195c008801b800201540324015841200140328003002a0042002c00700360824002820300ca10dc0088001001e17b435b800b0142032c282805f00ca0bdc0c781990285006e0038209002200141018065086e000400785ed0332131c059813b06e60eaa00cc4b70d6d001600280dc8023043c000800f0e65002e2638000800b0004007801f0bd90006005805b0412006400281cf00560824092800b000a01c400086570232022c0ee810701b2048c0a0811702e1000600d80050016019401082050e1613642cd851909ba144c294851f00020e040cc867b02120b5c1288497046e128c21884350022046c08a81270059006e005800500ca017c202801a8057002c00280e301be06642e4867b05ae0084005800504a20194038801d04be1c2c11681190266144c28c81a30cae014428f852909ba006c24b823703b2136c26b80e700be01a405a8293007a04c2010c0dd00161394002401580ea10143e38289119a144c28c80150a3e1374379806a80370444038801a8017002c001401f82c2129c02b84a8801700140e0800b000a019400f820901ce001c37080290961007e03280190016001400080070412039c070801f040200ac35b84b7041a195c0cd81a30376214c43d816504720084219831a805704341bf80f108fe00ea00fc16101be082408684b70d6e15bc00f850301a6097a00cc0050396043a005c005038201940028019050e0384003800b0c1500a62b8851d0065002e104800b08aa054400fc209045a046407a81a28033072c002c5ed006a071400c8065000200d40028041041200bc04681d1096e029445c810d03a203dc28c86f30a26147c00f80e7050622ec21784a50a5a044c0a88091045a04fc26d82b700fe228200fc1d100560d5c20e801f00520a1414e829f04ca0fb4217830f094a2314189811308de05340c381bd01820252017c003041201d41bf810d05ae07f406780f70332001c05f80e10a26146c26c80f1054a147c26f853301ce1b0c12b80ab006200bc00f86570f16027404b809902ea023a00fc41d005200fc0238152800b00d400281a5024a071c2ce400580ca0064104810d0bda001401a800107361464379801f02da01e4252842f04e603240a4401f8bda001c1cd85130a3e012c26d807f09ae1464379855501c202fc08682d7011a010c143841d0006047c08e801f0d8614fc0298117065a011e09c812b04e603ec023401f8736144c28f84db09b214cc0cc808711de0bd400f80810356134c267817d072e0962029c00702a202441d280c5037a11bc217827307ce04e41fa86c311de1d2a025c007045e195c0b3818d02261f442544043800e0172020c0070ef5006601a8001000a17b400c844b01de062c2238007024a038410484d1042a195c021808d094a0e74296811308de11c420e80408087021c24480cf06fe168403a85130a36136428f84df0a66027412b80ab0f16047c04b805303010106090804302a100d601a810e80770cec2a74035800a038405f85ed00020164067804100ca00ec082804b096e084432b81c903fa05e40f481a10ea614bc298851f0a160b5429684a5013610bc13986c302f60d8c00f8034809700142f6803b00b207f400080cf00820194046837f000e04140bc806d0222041c048822d04b214bc298855502021a2c174804b00c604e416c4063822202441d28107018a001c3618063066a122c3a588bd04f601bc127406d820a05e40f487c50cae084405840638222041c2a5809080b30014020816301f2129c02bc05904e501062f6803b008207f400080cf00ca04140bc82090736146426c84dd0a661edc093825880830104104404b82220ba44724041800a17b402084a902ce195c03281290a26147c16b828b0139010600280650bda00ec0ab8059000e09cc46284a70736059c289851f008100ee01d8005011a112c18784a5073a001c0af40418cae155c16a403b80b617b4002800100ca082401d80d70a3615443e180cd01ce018c070808705fe001c361807708960ba413f80af094900ee0028019830602ea002c001000e0222000c04d0002072c002401786920f4a008c01109ae04b409782390081000600080070dc2005c01d82f7000a04f41038065086e182c002819910f6044405e805f0031) (ReplayFast.packedGroup 4 0x2480070002131c00180090119000e000800f0bda073c0018001001e17b4074800500160034370801100b608240328071008a00ac00e822d006e0bc40d1802701ca0b540118093118a05dc1c6400d811605fc033808309a9002e001805b00221e34000800f0bda082403280750f8e144c28c84d90ae61bcc2cd800b09221cfc03880ff085e004a005c0030002003c2f680050dc2002c15c82d28017000400785ed0006022c25440058006000400785ed000a038c02d865700221e34104819b093219ec032823b002a1b840f882ad001a006c289851909b204d428f85290de6166c22b81a900e2002c251842f013e0b540aa8363003d002e03286570006016c10480150dc207c400080110f1a0ab428c86f30352144c28f84570a5208ec002819b093219ec00785ed06e60de41d5800b027500560018001001e17b400280148017128404f400580ca195c00580d5070607d4002820900ea021408180bf0a2610c421a81a1000208ec24284990006147c2948237032e0454016400b80ca005c1c1800b041201d40ac81030a2610c421a852900f60062005c00b0001005e000800f0bda013400b4019833607bc0008499000608ec030817302ba00ca00bc60d039a1b8200ac0e301f9)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h27 h58 h60 h64 h66 h73 h76 h92 h113 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1517,Z2647,Z3990⟩,⟨(R u27 Z509 27),(R Z1813 u97 97),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4105⟩,⟨Z875,Z2119,Z3508,Z875⟩,⟨(R Z1205 u56 56),Z2345,Z3823,(R Z1205 u56 56)⟩⟩,⟨⟨Z160,Z1542,Z2700,Z4010⟩,⟨(R Z625 u5 5),Z1870,Z3178,Z4123⟩,⟨(R Z964 u91 91),Z2185,Z3574,(R Z964 u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2375,Z3881,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1581,Z2788,(R Z4031 u60 60)⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4142⟩,⟨Z1051,(R u76 Z2253 76),Z3665,Z1051⟩,⟨(R u92 (R u76 Z1432 76) 92),(R u64 Z2451 64),Z3927,(R u92 (R u76 Z1432 76) 92)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2841 120),Z4068⟩,⟨(R u76 Z797 76),Z2048,Z3339,(R Z4165 u60 60)⟩,⟨(R u7 Z1146 7),(R u76 Z2269 76),Z3756,(R u7 Z1146 7)⟩,⟨(R Z1497 u125 125),(R u121 (R u113 Z2532 113) 121),Z3971,(R Z1497 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1528,Z2663,Z3994⟩,⟨(R u92 (R u76 Z578 76) 92),Z1822,(R u57 (R u27 Z3014 27) 57),Z4109⟩,⟨Z879,(R Z2140 u58 58),Z3524,Z879⟩,⟨(R u120 Z1217 120),Z2358,Z3835,(R u120 Z1217 120)⟩⟩,⟨⟨Z186,Z1547,(R u101 Z2729 101),Z4015⟩,⟨Z675,(R u101 Z1892 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4129⟩,⟨Z977,(R (R Z2217 u105 105) u123 123),Z3589,Z977⟩,⟨(R (R Z1311 u28 28) u58 58),Z2388,Z3901,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z1589,(R u120 Z2793 120),Z4053⟩,⟨Z761,(R u101 Z1940 101),(R u64 Z3268 64),Z4147⟩,⟨Z1076,Z2257,Z3707,Z1076⟩,⟨(R u92 (R u76 Z1436 76) 92),Z2470,(R Z3933 u60 60),(R u92 (R u76 Z1436 76) 92)⟩⟩,⟨⟨(R u1 Z398 1),Z1724,(R u120 Z2888 120),Z4072⟩,⟨(R u76 Z803 76),(R u120 Z2053 120),Z3384,(R u76 Z803 76)⟩,⟨(R u71 Z1165 71),Z2299,Z3775,(R u71 Z1165 71)⟩,⟨Z1502,(R Z2564 u49 49),Z3975,Z1502⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1533,(R u120 Z2680 120),Z3999⟩,⟨(R u92 (R u76 Z589 76) 92),Z1839,(R u57 Z3106 57),Z4114⟩,⟨Z895,Z2154,Z3550,Z895⟩,⟨(R u120 Z1226 120),Z2366,Z3861,(R u120 Z1226 120)⟩⟩,⟨⟨Z264,(R u27 Z1558 27),Z2758,Z4022⟩,⟨Z704,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u64 Z3215 64),Z4133⟩,⟨(R Z996 u28 28),(R (R Z2222 u105 105) u123 123),Z3615,(R Z996 u28 28)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2411,Z3910,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z334,Z1606,Z2799,Z4058⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),Z3321,Z4152⟩,⟨Z1123,Z2261,Z3713,Z1123⟩,⟨(R u92 (R u76 Z1440 76) 92),(R Z2485 u128 128),Z3938,(R u92 (R u76 Z1440 76) 92)⟩⟩,⟨⟨Z450,Z1732,(R (R u120 Z2909 120) u128 128),Z4077⟩,⟨(R u65 Z843 65),(R u120 Z2057 120),Z3390,(R u65 Z843 65)⟩,⟨Z1177,(R (R Z2325 u105 105) u125 125),Z3783,Z1177⟩,⟨Z1507,(R Z2593 u122 122),Z3980,Z1507⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1538,(R u120 Z2690 120),Z4006⟩,⟨Z605,Z1866,(R u57 Z3118 57),Z4119⟩,⟨(R u27 Z922 27),(R (R Z2166 u105 105) u122 122),Z3568,(R u27 Z922 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2370,Z3875,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z293,(R u27 Z1565 27),Z2772,Z4026⟩,⟨(R u7 Z722 7),(R u37 Z1912 37),Z3226,Z4138⟩,⟨Z1028,Z2228,Z3652,Z1028⟩,⟨(R (R u27 Z1364 27) u28 28),Z2427,Z3922,(R (R u27 Z1364 27) u28 28)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1627 u28 28),(R u120 Z2833 120),Z4063⟩,⟨(R u76 Z790 76),(R u101 (R u71 Z2000 71) 101),Z3333,Z4157⟩,⟨Z1128,(R u76 Z2265 76),Z3721,Z1128⟩,⟨Z1470,(R u121 (R u113 Z2519 113) 121),Z3964,Z1470⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z1763 u66 66) u97 97),(R u57 Z2922 57),Z4093⟩,⟨Z865,(R u57 Z2074 57),Z3449,Z865⟩,⟨Z1193,Z2335,Z3791,Z1193⟩,⟨Z1512,(R Z2616 u49 49),Z3985,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1518,Z2650,Z3991⟩,⟨(R u27 Z512 27),(R Z1814 u97 97),(R u57 Z3011 57),Z4106⟩,⟨Z876,Z2126,Z3509,Z876⟩,⟨(R Z1206 u56 56),Z2348,Z3824,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z162 u12 12),Z1544,(R u37 Z2710 37),Z4011⟩,⟨Z635,(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58),(R Z4126 u60 60)⟩,⟨(R Z967 u91 91),Z2191,Z3577,(R Z967 u91 91)⟩,⟨(R u57 Z1254 57),Z2377,Z3882,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1582,(R u120 Z2790 120),Z4032⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4144 u60 60)⟩,⟨Z1054,Z2254,Z3668,Z1054⟩,⟨(R u92 Z1433 92),Z2457,Z3928,(R u92 Z1433 92)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1677 1) 37),Z2847,Z4069⟩,⟨Z800,(R u120 Z2049 120),Z3353,(R Z4166 u60 60)⟩,⟨(R u7 Z1148 7),Z2276,Z3759,(R u7 Z1148 7)⟩,⟨(R (R Z1498 u89 89) u125 125),Z2541,Z3972,(R (R Z1498 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1529,Z2675,(R Z3996 u60 60)⟩,⟨(R u92 (R u76 Z584 76) 92),Z1825,(R u57 (R u27 Z3015 27) 57),(R Z4111 u60 60)⟩,⟨Z880,(R Z2141 u58 58),Z3528,Z880⟩,⟨(R u120 Z1221 120),Z2359,Z3839,(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z187 76),Z1552,(R u113 (R u101 Z2732 101) 113),Z4016⟩,⟨Z678,(R u101 Z1895 101),(R (R Z3208 u125 125) u128 128),Z4130⟩,⟨(R Z991 u28 28),(R Z2218 u105 105),Z3591,(R Z991 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2389,Z3902,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z1594,(R u120 Z2794 120),Z4055⟩,⟨Z768,(R u37 (R u7 Z1962 7) 37),(R u64 Z3274 64),Z4148⟩,⟨Z1098,(R u76 Z2258 76),Z3708,Z1098⟩,⟨(R u92 (R u76 Z1437 76) 92),Z2472,(R Z3934 u60 60),(R u92 (R u76 Z1437 76) 92)⟩⟩,⟨⟨Z440,Z1726,(R u120 Z2891 120),Z4073⟩,⟨Z804,(R u120 Z2054 120),Z3385,Z804⟩,⟨(R u71 Z1167 71),(R u101 Z2304 101),Z3776,(R u71 Z1167 71)⟩,⟨Z1504,(R (R Z2565 u49 49) u58 58),(R Z3977 u60 60),Z1504⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1534,Z2681,Z4001⟩,⟨(R u92 (R u76 Z592 76) 92),Z1842,(R u57 Z3110 57),Z4115⟩,⟨Z917,Z2161,Z3563,Z917⟩,⟨(R u120 Z1227 120),Z2367,Z3866,(R u120 Z1227 120)⟩⟩,⟨⟨Z265,(R u27 Z1559 27),Z2760,Z4023⟩,⟨(R u7 Z707 7),Z1905,(R u64 Z3219 64),Z4134⟩,⟨Z1019,Z2223,Z3616,Z1019⟩,⟨(R u27 Z1358 27),Z2414,Z3915,(R u27 Z1358 27)⟩⟩,⟨⟨(R u7 Z337 7),Z1608,Z2804,Z4059⟩,⟨(R Z779 u12 12),(R u101 (R u71 Z1988 71) 101),Z3322,Z4153⟩,⟨Z1124,(R u76 Z2262 76),Z3715,Z1124⟩,⟨Z1447,(R Z2486 u128 128),Z3960,Z1447⟩⟩,⟨⟨Z457,Z1752,(R (R u120 Z2910 120) u128 128),Z4078⟩,⟨(R u113 (R u65 Z847 65) 113),Z2059,Z3427,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1182,Z2329,Z3784,Z1182⟩,⟨Z1508,Z2594,Z3981,Z1508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1539,(R u120 Z2691 120),Z4007⟩,⟨Z606,Z1867,(R u57 Z3123 57),Z4120⟩,⟨(R u27 Z926 27),(R (R Z2167 u105 105) u122 122),Z3569,(R u27 Z926 27)⟩,⟨(R u57 Z1242 57),Z2371,Z3876,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u27 Z1566 27),(R u120 Z2780 120),Z4027⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),Z3237,Z4139⟩,⟨Z1030,Z2234,Z3653,Z1030⟩,⟨(R (R u27 Z1365 27) u28 28),Z2430,Z3924,(R (R u27 Z1365 27) u28 28)⟩⟩,⟨⟨(R u71 Z363 71),(R u92 Z1637 92),(R u120 Z2834 120),Z4064⟩,⟨(R u76 Z791 76),Z2011,Z3334,(R Z4159 u60 60)⟩,⟨(R u7 Z1137 7),Z2266,Z3722,(R u7 Z1137 7)⟩,⟨Z1476,(R u121 (R u113 Z2523 113) 121),Z3965,Z1476⟩⟩,⟨⟨(R u76 Z482 76),Z1765,(R u57 Z2924 57),(R Z4097 u60 60)⟩,⟨Z866,(R u57 Z2076 57),Z3456,Z866⟩,⟨Z1194,Z2336,Z3792,Z1194⟩,⟨Z1513,(R Z2618 u49 49),Z3987,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1519,Z2651,Z3992⟩,⟨(R Z515 u12 12),(R Z1817 u97 97),(R u57 (R u27 Z3012 27) 57),Z4107⟩,⟨Z877,Z2135,Z3512,Z877⟩,⟨(R u120 Z1212 120),Z2349,Z3830,(R u120 Z1212 120)⟩⟩,⟨⟨(R Z163 u12 12),Z1545,(R u37 Z2716 37),Z4012⟩,⟨Z652,(R u101 Z1889 101),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4127 u60 60)⟩,⟨Z970,Z2193,Z3578,Z970⟩,⟨Z1288,Z2382,Z3898,Z1288⟩⟩,⟨⟨(R u71 Z322 71),Z1583,(R u120 Z2791 120),Z4033⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),(R (R Z3262 u123 123) u128 128),Z4145⟩,⟨(R Z1072 u69 69),Z2255,Z3670,(R Z1072 u69 69)⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2462,Z3929,(R u92 (R u76 Z1434 76) 92)⟩⟩,⟨⟨Z386,Z1712,Z2858,Z4070⟩,⟨(R u76 Z801 76),(R u120 Z2051 120),Z3359,Z4167⟩,⟨(R u7 Z1149 7),(R u37 Z2278 37),Z3762,(R u7 Z1149 7)⟩,⟨Z1500,(R (R Z2562 u49 49) u58 58),Z3973,Z1500⟩⟩⟩,⟨⟨⟨Z61,Z1530,(R u120 Z2678 120),Z3997⟩,⟨(R u92 (R u76 Z586 76) 92),Z1827,(R u92 Z3098 92),Z4112⟩,⟨Z882,(R Z2142 u58 58),Z3531,Z882⟩,⟨(R u120 Z1223 120),Z2361,Z3841,(R u120 Z1223 120)⟩⟩,⟨⟨Z258,Z1553,(R u101 Z2742 101),Z4018⟩,⟨Z701,(R u101 Z1896 101),(R (R Z3209 u122 122) u125 125),Z4131⟩,⟨(R Z992 u28 28),(R (R Z2219 u105 105) u123 123),Z3613,(R Z992 u28 28)⟩,⟨(R Z1313 u58 58),Z2395,Z3904,(R Z1313 u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z1595,(R u120 Z2795 120),Z4056⟩,⟨Z772,(R u37 (R u7 Z1971 7) 37),(R u64 Z3280 64),(R Z4150 u60 60)⟩,⟨Z1102,(R u76 Z2259 76),Z3710,Z1102⟩,⟨(R u92 Z1438 92),(R Z2482 u128 128),Z3936,(R u92 Z1438 92)⟩⟩,⟨⟨Z446,Z1728,(R (R u120 Z2906 120) u128 128),Z4074⟩,⟨(R u1 Z823 1),Z2055,Z3386,(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),(R u101 Z2311 101),Z3780,(R u71 Z1172 71)⟩,⟨Z1505,(R (R Z2566 u49 49) u58 58),Z3978,Z1505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1535,(R u120 Z2684 120),Z4002⟩,⟨(R u76 Z594 76),Z1843,(R u57 Z3111 57),Z4116⟩,⟨(R u27 Z919 27),(R (R Z2164 u105 105) u122 122),Z3564,(R u27 Z919 27)⟩,⟨(R u120 Z1228 120),Z2368,Z3868,(R u120 Z1228 120)⟩⟩,⟨⟨Z267,(R u27 Z1560 27),Z2770,Z4024⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R u64 Z3220 64),Z4135⟩,⟨Z1023,Z2224,Z3619,Z1023⟩,⟨(R (R u27 Z1362 27) u28 28),Z2418,Z3916,(R (R u27 Z1362 27) u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R u64 Z1610 64),Z2806,Z4060⟩,⟨(R Z780 u12 12),(R u101 (R u71 Z1997 71) 101),Z3325,(R Z4155 u60 60)⟩,⟨Z1126,Z2263,Z3716,Z1126⟩,⟨Z1462,(R Z2487 u128 128),Z3961,Z1462⟩⟩,⟨⟨Z459,(R (R Z1760 u66 66) u97 97),(R (R u120 Z2911 120) u128 128),Z4089⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),Z3445,(R u65 Z849 65)⟩,⟨Z1184,Z2330,Z3786,Z1184⟩,⟨Z1510,Z2604,Z3983,Z1510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1540,(R u120 Z2692 120),Z4008⟩,⟨Z609,Z1868,(R u57 Z3124 57),Z4121⟩,⟨(R u27 Z932 27),(R (R Z2168 u105 105) u122 122),Z3570,(R u27 Z932 27)⟩,⟨(R u57 Z1244 57),Z2372,Z3877,(R u57 Z1244 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u27 Z1571 27),(R u120 Z2781 120),Z4028⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z3257,Z4140⟩,⟨Z1032,Z2250,Z3656,Z1032⟩,⟨(R (R u27 Z1366 27) u28 28),Z2435,Z3925,(R (R u27 Z1366 27) u28 28)⟩⟩,⟨⟨(R u71 Z366 71),(R u92 Z1643 92),(R u120 Z2837 120),Z4065⟩,⟨Z794,Z2029,Z3335,Z4160⟩,⟨(R u7 Z1141 7),(R u76 Z2267 76),Z3724,(R u7 Z1141 7)⟩,⟨(R (R Z1495 u89 89) u125 125),(R u121 (R u113 Z2525 113) 121),Z3968,(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z485,Z1773,(R u57 Z2925 57),Z4101⟩,⟨Z868,(R u57 Z2080 57),Z3469,Z868⟩,⟨Z1196,Z2340,Z3806,Z1196⟩,⟨Z1514,Z2619,Z3988,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1520,Z2657,Z3993⟩,⟨(R u92 (R u76 Z575 76) 92),Z1818,(R u57 Z3013 57),Z4108⟩,⟨Z878,(R Z2138 u58 58),Z3515,Z878⟩,⟨(R u120 Z1215 120),Z2356,Z3833,(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z185 76),Z1546,(R Z2722 u49 49),(R Z4014 u60 60)⟩,⟨Z653,(R u101 Z1891 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4128⟩,⟨Z973,Z2194,Z3579,Z973⟩,⟨(R (R Z1310 u28 28) u58 58),Z2383,Z3900,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z1588,(R u120 Z2792 120),Z4050⟩,⟨Z758,(R u101 Z1939 101),(R u64 Z3267 64),Z4146⟩,⟨(R Z1075 u69 69),(R u76 Z2256 76),Z3696,(R Z1075 u69 69)⟩,⟨(R u92 Z1435 92),Z2463,Z3930,(R u92 Z1435 92)⟩⟩,⟨⟨(R u1 Z389 1),Z1723,(R u120 Z2886 120),Z4071⟩,⟨(R u76 Z802 76),Z2052,Z3382,(R u76 Z802 76)⟩,⟨(R u71 Z1163 71),(R u37 Z2294 37),Z3763,(R u71 Z1163 71)⟩,⟨Z1501,(R (R Z2563 u49 49) u58 58),Z3974,Z1501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1531,(R u120 Z2679 120),Z3998⟩,⟨(R u92 (R u76 Z588 76) 92),Z1833,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4113⟩,⟨Z884,(R Z2143 u58 58),Z3545,Z884⟩,⟨(R u120 Z1224 120),Z2365,Z3854,(R u120 Z1224 120)⟩⟩,⟨⟨Z261,(R u27 Z1554 27),Z2753,Z4019⟩,⟨Z702,(R u101 Z1901 101),Z3211,Z4132⟩,⟨(R Z994 u28 28),(R (R Z2220 u105 105) u123 123),Z3614,(R Z994 u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2409,Z3909,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1600 u91 91),Z2797,Z4057⟩,⟨Z774,(R u37 (R u7 Z1973 7) 37),Z3319,Z4151⟩,⟨Z1112,Z2260,Z3712,Z1112⟩,⟨(R u92 (R u76 Z1439 76) 92),(R Z2484 u128 128),Z3937,(R u92 (R u76 Z1439 76) 92)⟩⟩,⟨⟨Z447,Z1729,(R (R u120 Z2907 120) u128 128),(R Z4076 u60 60)⟩,⟨(R Z833 u49 49),(R u120 Z2056 120),Z3388,(R Z833 u49 49)⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3782,(R u71 Z1175 71)⟩,⟨Z1506,(R Z2567 u58 58),Z3979,Z1506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1536,Z2687,Z4005⟩,⟨Z602,Z1865,(R u57 Z3112 57),Z4118⟩,⟨Z921,(R Z2165 u105 105),Z3566,Z921⟩,⟨Z1229,Z2369,Z3874,Z1229⟩⟩,⟨⟨Z287,(R u27 Z1564 27),Z2771,Z4025⟩,⟨(R u7 Z719 7),(R u37 Z1911 37),Z3225,(R Z4137 u60 60)⟩,⟨Z1025,Z2225,Z3620,Z1025⟩,⟨(R (R u27 Z1363 27) u28 28),Z2420,Z3920,(R (R u27 Z1363 27) u28 28)⟩⟩,⟨⟨(R u7 Z340 7),(R u64 Z1621 64),(R Z2830 u56 56),(R Z4062 u60 60)⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),Z3328,Z4156⟩,⟨Z1127,(R u76 Z2264 76),Z3718,Z1127⟩,⟨Z1469,(R u121 (R u113 Z2516 113) 121),Z3962,Z1469⟩⟩,⟨⟨Z460,(R (R Z1761 u66 66) u97 97),(R u57 Z2921 57),Z4091⟩,⟨Z864,(R u57 Z2070 57),Z3446,Z864⟩,⟨Z1187,Z2333,Z3789,Z1187⟩,⟨Z1511,(R Z2615 u49 49),Z3984,Z1511⟩⟩⟩,⟨⟨⟨Z157,Z1541,Z2697,Z4009⟩,⟨(R Z621 u5 5),Z1869,Z3158,Z4122⟩,⟨(R u27 Z935 27),Z2170,Z3572,(R u27 Z935 27)⟩,⟨(R u57 Z1245 57),Z2374,Z3880,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1572 27),(R u120 Z2783 120),Z4029⟩,⟨(R u71 Z745 71),(R u101 Z1933 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4141⟩,⟨(R Z1046 u5 5),Z2252,Z3663,(R Z1046 u5 5)⟩,⟨(R u92 Z1431 92),Z2437,Z3926,(R u92 Z1431 92)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1656 u128 128),(R u120 Z2839 120),Z4067⟩,⟨(R u76 Z796 76),(R Z2035 u56 56),Z3337,Z4161⟩,⟨(R u7 Z1145 7),(R u76 Z2268 76),Z3733,(R u7 Z1145 7)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2529 113) 121),Z3970,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z493,Z1799,(R u57 Z2928 57),Z4103⟩,⟨Z873,Z2117,Z3477,Z873⟩,⟨Z1199,Z2342,Z3821,Z1199⟩,⟨Z1515,(R Z2645 u123 123),Z3989,Z1515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
