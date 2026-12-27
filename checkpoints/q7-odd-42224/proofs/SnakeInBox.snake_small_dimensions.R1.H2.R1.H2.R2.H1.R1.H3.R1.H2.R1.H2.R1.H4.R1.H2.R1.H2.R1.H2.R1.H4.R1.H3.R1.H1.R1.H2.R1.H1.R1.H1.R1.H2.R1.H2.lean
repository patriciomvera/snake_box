import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2364248 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 12148056227) (lf 117111747289221) (lf 1144045712428351662)) (node (node (lf 1433735) (lf 13423296570) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 941365585509941392) (lf 9445872513900345131228)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 1098977826827436180) (lf 68725987057693) (lf 3244321)) (node (lf 990879889489035404) (lf 35738356211759) (lf 1859683) (lf 3424627))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 936859236700815496) (lf 2023651)) (node (node (lf 14027202705) (lf 123158187999296) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 134705007206549) (lf 140203773386943)) (node (lf 7896026205551422750854) (lf 9076653868811560468630) (lf 139103322218653) (lf 3424565)) (node (lf 12819095703) (lf 140200686117039) (lf 131407143526599) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 139649520484396) (lf 84122371432581) (lf 84122371432581)) (lf 12416589989) (lf 1925339) (lf 17114783975)) (node (node (lf 1220629) (lf 1884227) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 1108007568553951382) (lf 3162371)) (node (lf 828750302635262088) (lf 105015911211163) (lf 123710025195735) (lf 3440961)) (node (lf 106113677910173) (lf 35738356162593) (lf 16846282987) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 8707854109071898083468) (lf 16980599019)) (node (node (lf 117110136283283) (lf 14362001487) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 14967087323) (lf 3260687)) (node (lf 51129505521691) (lf 68723570860077) (lf 6510321697) (lf 3277149)) (node (lf 8264866511433774596240) (lf 1153027619828400288) (lf 139104127590573) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 125906229436579) (lf 8412634141899923931268) (lf 892977)) (node (node (lf 2214731789) (lf 117660227125306) (lf 2214731789) (lf 2214731789)) (lf 1062946280693907620) (lf 14698586323) (lf 1139548161054703836)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711958) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 4228128799) (lf 69823350956063) (lf 15369789603) (lf 3187075))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (lf 15503515811) (lf 647245) (lf 2056403)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 1098995421161226388) (lf 9445881521099197104318)) (node (lf 2214797335) (lf 12953526455) (lf 139103053652125) (lf 3359031)) (node (lf 1318945) (lf 140200551866551) (lf 1071983720075411622) (lf 10469212167))) (node (node (node (lf 110511187370117) (lf 12080144436) (lf 110511187370117) (lf 110511187370117)) (lf 101166211170440) (lf 7315628109) (lf 16577781943)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 712789) (lf 3285391)) (node (lf 10404369013426501148690) (lf 1126004372998078634) (lf 123710025162911) (lf 3342661)) (node (lf 123708011454623) (lf 1441187618913386528) (lf 9224444023324234498218) (lf 14362001415))) (node (node (node (lf 918820095555379332) (lf 13423263798) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064422562) (lf 909391) (lf 17114816731)) (node (node (lf 99516071190661) (lf 1867855) (lf 99516071190661) (lf 99516071190661)) (lf 12550824099) (lf 14967070931) (lf 3227927)) (node (lf 88521223397517) (lf 68723839311925) (lf 123710025212065) (lf 3514795)) (node (lf 2885984291) (lf 1630403) (lf 1067481769849749676) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 13423050780) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 8486430125394151096454) (lf 679987)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (lf 1062946280693858444) (lf 14698569875) (lf 1720444884832075838)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 139103053766869) (lf 3244331)) (node (lf 6375596055) (lf 69823216672815) (lf 125909316706469) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 11543371820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 12013707411) (lf 14227767363) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 6376054867) (lf 141304359002305)) (node (lf 101715094462613) (lf 106115288703129) (lf 9298167940976811278492) (lf 3522871)) (node (lf 35736342732825) (lf 140200551833759) (lf 7449976939) (lf 12080701492))) (node (node (node (lf 13490069641) (lf 13893009460) (lf 13490069641) (lf 13490069641)) (lf 10994736874783114616866) (lf 14832771277) (lf 8523849851)) (node (node (lf 46732801187861) (lf 14362935382) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 794709) (lf 3350935)) (node (lf 120409073885339) (lf 9224227823600260169882) (lf 140202699579551) (lf 3293515)) (node (lf 106113677893777) (lf 141300197695665) (lf 8389501005) (lf 1867783))) (node (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 1958095) (lf 9372081034554964132026)) (node (node (lf 117108525670533) (lf 16913129596) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136125476) (lf 16846119067) (lf 3522841)) (node (lf 88521223348365) (lf 33538661785629) (lf 123709890896033) (lf 3285391)) (node (lf 12013838499) (lf 1459212463387459588) (lf 8523735087) (lf 10201194520)))) (node (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 114912455614601) (lf 2007267)) (node (node (lf 11879456905) (lf 12885549120) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 5704933397) (lf 141304358953151)) (node (node (lf 118209782210711) (lf 17047519358) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651925158) (lf 139103322218709) (lf 3457325)) (node (lf 14966595743) (lf 140200686117051) (lf 1062975421309026468) (lf 3359103))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 11208532105) (lf 1925325) (lf 16980549813)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 122609976533143) (lf 141304291885248)) (node (lf 720660063086346376) (lf 1531963) (lf 69825498701915) (lf 3522875)) (node (lf 53330676293657) (lf 9371810785588751483038) (lf 15906726115) (lf 12886007872))) (node (node (node (lf 42334217805837) (lf 15302295604) (lf 42334217805837) (lf 42334217805837)) (lf 129204227498147) (lf 13758931085) (lf 8523833451)) (node (node (lf 99516071190675) (lf 16913072252) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 1794139) (lf 3244301)) (node (lf 837756402579759250) (lf 68723839311931) (lf 1843297) (lf 3424597)) (node (lf 123705863905425) (lf 1153027620231119024) (lf 139104127639781) (lf 16912449543))) (node (node (node (lf 1187975) (lf 138550679928886) (lf 1187975) (lf 1187975)) (lf 97318390292645) (lf 123709085556937) (lf 1711436586065559612)) (node (node (lf 7822122132367603810436) (lf 123159530176596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 828761849185206420) (lf 68725718605909) (lf 3326235)) (node (lf 8117288054694580748428) (lf 1564735) (lf 1153045214564941984) (lf 3457393)) (node (lf 29140078338083) (lf 125908377215173) (lf 140203773485231) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281699) (lf 125907840311429) (lf 909421)) (node (node (lf 1433759) (lf 12482895930) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 1008921229322190992) (lf 1153060609606975724)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 1098979476296204436) (lf 68725718556749) (lf 3277089)) (node (lf 1302559) (lf 35738356211743) (lf 1594332548849745954) (lf 3539315))) (node (node (node (lf 13221568645) (lf 98967589650476) (lf 13221568645) (lf 13221568645)) (lf 1324083581831888902) (lf 110514207752328) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 15302393920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 1098999269653364932) (lf 9445881521099734106334)) (node (lf 1253401) (lf 106115288719541) (lf 139103053717709) (lf 3473717)) (node (lf 14966579351) (lf 140200686117023) (lf 131407143297191) (lf 3539327))) (node (node (node (lf 9731907717) (lf 100067638165556) (lf 9731907717) (lf 9731907717)) (lf 828759099600830600) (lf 1053962173398220994) (lf 17114783959)) (node (node (lf 29138736029715) (lf 1884355) (lf 29138736029715) (lf 29138736029715)) (lf 12953460911) (lf 1108003719927611542) (lf 3195139)) (node (lf 1269787) (lf 138001528610971) (lf 140202833862875) (lf 3473729)) (node (lf 123705863954589) (lf 1441187619047702576) (lf 16040943787) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (lf 837765199746654370) (lf 663631) (lf 16980599003)) (node (node (lf 86321931657349) (lf 14362992726) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 14832853203) (lf 3326223)) (node (lf 18143888187405) (lf 68723570860061) (lf 6510223393) (lf 3293535)) (node (lf 8265006124671624773776) (lf 565315) (lf 130307497500845) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 12148121765) (lf 8412670172895966150788) (lf 1657385143260282928)) (node (node (lf 3288473613) (lf 123157785346106) (lf 3288473613) (lf 3288473613)) (lf 8707655931444491223180) (lf 14295916691) (lf 1153060609204256988)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 1396146124410372118) (lf 123709890978005) (lf 3227943)) (node (lf 6375612447) (lf 69823216705591) (lf 15772475619) (lf 3219847))) (node (node (node (lf 11074183301) (lf 11543273516) (lf 11074183301) (lf 11074183301)) (lf 12282355879) (lf 876621) (lf 2056371)) (node (node (lf 1812127763) (lf 1638467) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 9003002017000365523092) (lf 9445881518900173848766)) (node (lf 2214797333) (lf 106115288719513) (lf 9298167940976811344076) (lf 3408183)) (node (lf 35736342749213) (lf 140200551866543) (lf 1108012517094375590) (lf 10470088732))) (node (node (node (lf 13490004101) (lf 13087703092) (lf 13490004101) (lf 13490004101)) (lf 101166882275464) (lf 6241755149) (lf 16577650871)) (node (node (lf 29138736029701) (lf 1638479) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 5839167513) (lf 3293443)) (node (lf 102815008792731) (lf 1126004372998078618) (lf 140202833862815) (lf 3195211)) (node (lf 88521223381137) (lf 106115691389105) (lf 1941613) (lf 14362402902))) (node (node (node (lf 918828891648401540) (lf 12214460470) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 1712335) (lf 17114816699)) (node (node (lf 117108257235077) (lf 1867983) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 16846151899) (lf 3277079)) (node (lf 121506840682651) (lf 35738221912093) (lf 141302345490641) (lf 3309923)) (node (lf 2886000675) (lf 1728707) (lf 1135037413930401964) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 10469629980) (lf 1597587) (lf 1597587)) (lf 15369412773) (lf 8486466157489704943750) (lf 1666398938913718322)) (node (node (lf 10805715085) (lf 139650460008506) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 8043744303020015894674) (lf 1720444884831944766)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 121510733455517) (lf 3309867)) (node (lf 10805829787) (lf 106115691405495) (lf 130307497435301) (lf 3441021))) (node (node (node (lf 188423) (lf 13892943916) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 1695949) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 14228676692) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 6376054807) (lf 141304358772929)) (node (lf 88520954929289) (lf 12416622745) (lf 9298154428528259072156) (lf 3359035)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 7315742763) (lf 12214255623))) (node (node (node (lf 13490135177) (lf 116560312827956) (lf 13490135177) (lf 13490135177)) (lf 10994736881380318601250) (lf 15906513101) (lf 8389615723)) (node (node (lf 46732801122309) (lf 15034024032) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 696345) (lf 3449251)) (node (lf 102815008776339) (lf 35738222026805) (lf 8265145767599913156766) (lf 3342667)) (node (lf 123705863938193) (lf 141300197695649) (lf 8389500973) (lf 1867911))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 90673421238059478307651620) (lf 1712209) (lf 2072701)) (node (node (lf 117110136348821) (lf 17046683727) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 3195163)) (node (lf 121506840682645) (lf 68723570810925) (lf 141302345474209) (lf 3309935)) (node (lf 11476983971) (lf 117111747322053) (lf 13503584176538449985582) (lf 13892780056)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 114912455598217) (lf 2007251)) (node (node (lf 14026940553) (lf 13893107776) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 6241820693) (lf 141304358887647)) (node (node (lf 6715326495144419672198) (lf 16913318012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651925142) (lf 123709890928797) (lf 3522861)) (node (lf 10671579287) (lf 106115691372719) (lf 1099004218327990436) (lf 3383707))) (node (node (node (lf 1368199) (lf 15302230060) (lf 1368199) (lf 1368199)) (lf 12416589991) (lf 1794255) (lf 16443547861)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 4362477613) (lf 135804653068439) (lf 1157564759124213952)) (node (lf 828750302635278484) (lf 94905178124558541550665770) (lf 69825498701911) (lf 3350935)) (node (lf 53330676293649) (lf 9371810785588483047582) (lf 16846266603) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 15436513332) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167038635) (lf 15906611405) (lf 8523833435)) (node (node (lf 117108257235091) (lf 17047289982) (lf 117108257235091) (lf 117108257235091)) (lf 12282405043) (lf 6376104027) (lf 3162383)) (node (lf 981871590655615122) (lf 33539064504365) (lf 6510338141) (lf 3490133)) (node (lf 123708011454617) (lf 1153027620231119008) (lf 130307900350637) (lf 16912539772))) (node (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 97318390292621) (lf 114912724066449) (lf 1711436585126035516)) (node (node (lf 7822230218758660702340) (lf 15302557780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1098979476296319140) (lf 68725718605853) (lf 3391773)) (node (lf 990879889489084564) (lf 35738356244535) (lf 9445746397716005126304) (lf 3482023)) (node (lf 29140078338053) (lf 117111478853765) (lf 140203773452463) (lf 15302066200))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 99517413499043) (lf 125908377182341) (lf 909393)) (node (node (lf 927837191354318982) (lf 13893058618) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 1728595) (lf 1153060609606975708)) (node (node (lf 47832447049751) (lf 15302574166) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 68725718556701) (lf 3178789)) (node (lf 2214846491) (lf 69823350956087) (lf 15504023779) (lf 3252619))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (lf 11745419427) (lf 114362699792520) (lf 2023603)) (node (node (lf 1204243) (lf 15436611648) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 990909030104334484) (lf 9445881521099734106302)) (node (lf 18143619768341) (lf 12416639157) (lf 121510330736797) (lf 3506485)) (node (lf 14966841503) (lf 105015911309487) (lf 1108016365720846534) (lf 10200743943))) (node (node (node (lf 110510650499205) (lf 102266661453876) (lf 110510650499205) (lf 110510650499205)) (lf 101166882275492) (lf 6241787981) (lf 17114783927)) (node (node (lf 29139004465171) (lf 16912449603) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 1108007568553853078) (lf 3227907)) (node (lf 32437539397651) (lf 102816351084699) (lf 123710025195679) (lf 3522881)) (node (lf 106113677910169) (lf 1441187619047702560) (lf 15772442795) (lf 14227767303))) (node (node (node (lf 112710479093893) (lf 12214362166) (lf 112710479093893) (lf 112710479093893)) (lf 1053937981860438178) (lf 647239) (lf 16980598971)) (node (node (lf 99516339658901) (lf 15033172047) (lf 99516339658901) (lf 99516339658901)) (lf 12282388643) (lf 16846135515) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 35738221977645) (lf 123710025212113) (lf 3318163)) (node (lf 1335331) (lf 811075) (lf 139104127393965) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 127008023060679) (lf 1007699)) (node (node (lf 3288604689) (lf 15302344762) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907596) (lf 14698602707) (lf 2089087)) (node (node (lf 100615582834835) (lf 15302656096) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036613654) (lf 139103322218715) (lf 3309863)) (node (lf 2080595991) (lf 69823216705583) (lf 15504007331) (lf 3375485))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (lf 15503581351) (lf 745551) (lf 1859795)) (node (node (lf 10134659219) (lf 1638595) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 1098999269653250196) (lf 9408965512754617893054)) (node (lf 10330320810210796666888) (lf 12416639129) (lf 8265136760400524181660) (lf 3424567)) (node (lf 35736342749209) (lf 140200551866527) (lf 1108016365720617126) (lf 11543085063))) (node (node (node (lf 10268844169) (lf 13423247412) (lf 10268844169) (lf 10268844169)) (lf 101166882259080) (lf 100344827939109294114897932) (lf 1144050110474928310)) (node (node (lf 46732801155093) (lf 1695944) (lf 46732801155093) (lf 46732801155093)) (lf 864788446912544912) (lf 794711) (lf 3318163)) (node (lf 102814874558611) (lf 1126004372998013082) (lf 140202699612375) (lf 3244363)) (node (lf 106113677893785) (lf 141300197744825) (lf 8389501035) (lf 15033171975))) (node (node (node (lf 918828892453707908) (lf 13893025846) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926672416811) (lf 1695943) (lf 16846250171)) (node (node (lf 117110136316053) (lf 1884239) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 14967070875) (lf 3293463)) (node (lf 121506572230805) (lf 68723839311917) (lf 141302345490593) (lf 3342691)) (node (lf 11208532131) (lf 1859779) (lf 1957999) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 15369281669) (lf 114912455614661) (lf 2023669)) (node (node (lf 11879456909) (lf 13087801408) (lf 11879456909) (lf 11879456909)) (lf 4228259887) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 118209782161559) (lf 1884388) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 139103053766813) (lf 3391789)) (node (lf 10805829783) (lf 106115691405487) (lf 1099008066820260036) (lf 3473789))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 1679555) (lf 16980549861)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 12617996332616565440534) (lf 141304224555201)) (node (lf 101715094446217) (lf 12953526425) (lf 9298167940976408625308) (lf 3391803)) (node (lf 53330676293661) (lf 9371810785588751548590) (lf 7449960491) (lf 12214919222))) (node (node (node (lf 7379382255801213173892) (lf 117659824472116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 14832738501) (lf 8389615707)) (node (node (lf 83418980732527781374738436) (lf 1867976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187619) (lf 794649) (lf 3514795)) (node (lf 120409073901723) (lf 35738222026797) (lf 9371954918371161129118) (lf 3457357)) (node (lf 123708011454621) (lf 141300197630113) (lf 7315497005) (lf 1884167))) (node (node (node (lf 647215) (lf 15302311990) (lf 647215) (lf 647215)) (lf 90673421238059478307651596) (lf 6510223437) (lf 1711436586065690716)) (node (node (lf 117110136283269) (lf 17047347326) (lf 117110136283269) (lf 117110136283269)) (lf 11363464594523139899412) (lf 1810525) (lf 3244315)) (node (lf 121506572181645) (lf 68723570810909) (lf 1153045214564942032) (lf 3408241)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 140203773485287) (lf 116558433779736)))) (node (node (node (node (lf 9463472261) (lf 15302098972) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 114362699792580) (lf 2007219)) (node (node (lf 11879587985) (lf 116561118134336) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 12544200348022960848916) (lf 141304358887615)) (node (node (lf 7895918115861830975622) (lf 17047535742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076626847213796245654) (lf 139103322218701) (lf 3375413)) (node (lf 12819095707) (lf 106115691372703) (lf 9003074083391570215076) (lf 3408255))) (node (node (node (lf 1630343) (lf 15436447788) (lf 1630343) (lf 1630343)) (lf 11879637129) (lf 1794243) (lf 16443547829)) (node (node (lf 14161240211) (lf 1867843) (lf 14161240211) (lf 14161240211)) (lf 4362477585) (lf 1108007568553951430) (lf 141304291655872)) (node (lf 828746454143238280) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3375425)) (node (lf 87046200935750735069642768) (lf 9371806279240076607646) (lf 15906726059) (lf 1638407))) (node (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 14832738445) (lf 8523833403)) (node (node (lf 99516339626131) (lf 14227767375) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 6241869851) (lf 3211535)) (node (lf 981886983952621714) (lf 33539064504349) (lf 6510338129) (lf 3490135)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 139104127639725) (lf 17046757502))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 130304007577771) (lf 123709085524113) (lf 139105067180253)) (node (node (lf 7822230220957683957892) (lf 15436775508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1098979476296319124) (lf 68725987057749) (lf 3522845)) (node (lf 990879889489084556) (lf 35738356244511) (lf 1153045214564843680) (lf 3539313)) (node (lf 1315075282931302404) (lf 125907571875973) (lf 1076488969238724782) (lf 15436283928))))) (node (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 7822338331541218279556) (lf 909361)) (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 14430150867) (lf 1153060609606910172)) (node (node (lf 84023517438318590189256710) (lf 15436791894) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036711974) (lf 68725718491165) (lf 3195173)) (node (lf 2214846487) (lf 69823350956079) (lf 15772459235) (lf 3449251))) (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (lf 12282290339) (lf 114362699776136) (lf 2056419)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 1098999269653364884) (lf 9445881521099733975230)) (node (lf 1677910037) (lf 101717107974297) (lf 139103053717661) (lf 3522869)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 1108016365720846502) (lf 10201653272))) (node (node (node (lf 10268778629) (lf 105565196386356) (lf 10268778629) (lf 10268778629)) (lf 96768164659336) (lf 5167947789) (lf 16577781975)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 9076798001593970114710) (lf 3252619)) (node (lf 10404368998033204142098) (lf 855786745484361882) (lf 140202833862871) (lf 3547567)) (node (lf 123705863954585) (lf 1441187619047604256) (lf 16846250155) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430763) (lf 778319) (lf 17114816747)) (node (node (lf 117108525703317) (lf 15034081376) (lf 117108525703317) (lf 117108525703317)) (lf 12282388627) (lf 14832853147) (lf 3211543)) (node (lf 85837127663781805736230924) (lf 35738221977629) (lf 141302345490653) (lf 3342687)) (node (lf 2617548835) (lf 1614019) (lf 1135037413930598604) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 7896134315035445444742) (lf 1007667)) (node (node (lf 5436088337) (lf 15436562490) (lf 5436088337) (lf 5436088337)) (lf 1062944631225090188) (lf 14430134419) (lf 1720444884832075870)) (node (node (lf 118207768879251) (lf 15436873824) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 123709890977949) (lf 3195179)) (node (lf 6375596059) (lf 69823216705567) (lf 15772442787) (lf 3391869))) (node (node (node (lf 13221798021) (lf 13423181868) (lf 13221798021) (lf 13221798021)) (lf 15503646887) (lf 876623) (lf 1859763)) (node (node (lf 10403094675) (lf 1597519) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1761367) (lf 141304359002337)) (node (lf 88520954929301) (lf 12953526453) (lf 9298167940976811344028) (lf 3473719)) (node (lf 53330676293663) (lf 140200551833775) (lf 9076870067985174806694) (lf 11543830572))) (node (node (node (lf 110511187435657) (lf 12080242740) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 14027432133) (lf 2056315)) (node (node (lf 29139004465157) (lf 14228717652) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 712729) (lf 3326211)) (node (lf 120407060603027) (lf 1126002723126591642) (lf 140202699612319) (lf 3260747)) (node (lf 123705863938201) (lf 141300197744801) (lf 68726792478765) (lf 15033491552))) (node (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 26941055082509) (lf 1827023) (lf 16846119099)) (node (node (lf 99516339626117) (lf 16912449615) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 14698569883) (lf 3408153)) (node (lf 121506572230797) (lf 68723839311901) (lf 141302345474257) (lf 3244399)) (node (lf 11476967587) (lf 1613893) (lf 8523735147) (lf 13423018008)))) (node (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 110514274869385) (lf 2056437)) (node (node (lf 10805715081) (lf 13423345728) (lf 10805715081) (lf 10805715081)) (lf 3154468903) (lf 6241820755) (lf 141304358985967)) (node (node (lf 118209782145171) (lf 16913301628) (lf 118209782145171) (lf 118209782145171)) (lf 7010591510958326464662) (lf 123709890928845) (lf 3440941)) (node (lf 12819112095) (lf 106115691405471) (lf 1099008066820260004) (lf 3539325))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 11879637157) (lf 1794253) (lf 16980549845)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 4362477615) (lf 122609976631447) (lf 141304291885280)) (node (lf 6789122479188201341064) (lf 864792845495992472) (lf 1826911) (lf 3440955)) (node (lf 35736342700049) (lf 9371810785588751548574) (lf 16040960235) (lf 12483354682))) (node (node (node (lf 1155085) (lf 123157382692916) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 15906480325) (lf 8389615675)) (node (node (lf 86321931657363) (lf 1884360) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 1549291054145634328) (lf 3547567)) (node (lf 120409073868947) (lf 35738222026781) (lf 9371950412022486253726) (lf 3244369)) (node (lf 106113677861009) (lf 869299194036617376) (lf 68726792233005) (lf 1884295))) (node (node (node (lf 9961593105864873607174) (lf 15436529718) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307602444) (lf 12396644407632502292496) (lf 1711436586065690684)) (node (node (lf 6641530511650192507012) (lf 117661971955796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 68725987057755) (lf 3293467)) (node (lf 720662262378037388) (lf 68723570745373) (lf 1013431976714698912) (lf 3441009)) (node (lf 1351717) (lf 112713432342661) (lf 131407411994799) (lf 117657945423896)))) (node (node (node (node (lf 10000343173) (lf 15436316700) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 936859236700815496) (lf 2056439)) (node (node (lf 14027071633) (lf 117660629778496) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 121510330671253) (lf 141304358756543)) (node (node (lf 7896026205551489900678) (lf 139654889193596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9076653869361651826838) (lf 123709890863261) (lf 3391797)) (node (lf 14966579355) (lf 140200686117047) (lf 1099008066820014244) (lf 3441023))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (lf 12416508041) (lf 1925315) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 1867971) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702701) (lf 999917328870719638) (lf 141304157438144)) (node (lf 828750302635278472) (lf 105015911276699) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 88521357631641) (lf 1581121) (lf 16040943843) (lf 1638535))) (node (node (node (lf 95117487743109) (lf 139650057355316) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 15906480269) (lf 17114833147)) (node (node (lf 117108525670547) (lf 14228774996) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 6376087579) (lf 3244303)) (node (lf 1286173) (lf 68723570860085) (lf 6510338081) (lf 3342681)) (node (lf 7084274890716363292816) (lf 9445602264933327044768) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 1302663) (lf 13087752250) (lf 1302663) (lf 1302663)) (lf 95119232770189) (lf 1008921229322191048) (lf 141304224653533)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 9002839869819446395028) (lf 68725987057741) (lf 3178785)) (node (lf 990878240020267148) (lf 69823350956091) (lf 1153045214430625952) (lf 3359091)) (node (lf 11611185315) (lf 125908377247941) (lf 1144045712696787118) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p2364248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a72566caad042a09242cb859b08ae008c2034969838e25a2565c115063a04ec09f801f130d2b2608a831c94e3161453843038576174c56342f985f218741814ac78cae0dec33b8ac592ae0f0a561c033006a0c2a560c6490c9623f455fc4c9120d253e1688365129d2af60dc89990ced2abe2888aae95770b8c1c9834a95730dcc1784ab783ae0b2c19a83de956b0b7417d46e5842a092206ac00301aa1b043c486e49567086c103801695630ffc2514aaf891212aa54aca9510212ab631d8215080a166a555c11309812a5654a89ec954f18d432f85850bea17642d386a50b92165c114822d0732083c13149ed9036207c4f68aa710312aa62a0848d09792a9e323840d102a203c3d5881d0b0a16ac114822d154e205c26987df00a61094211847d07fa021400b8549091e12f2553c48712e618ec1fc84a30aca10724f6c81f101e1eac26784c90fbe205c40e85850c760fe44f682150b352a96088808495470e141e1497192e21cca550c95f15192a7e24484a2953b080c2cb4a9b8b0e165254cc22f0b552a56408881f09a2135426688170fbe2a5440c4a9781d612a254ac487101e1eac2068647142a043c54980170b1a08a42d54a9380920fec21144b9804a00a409c841f8972107a548c115081a130a547c2d306a60bc2546c6510ced2a2e4af867695131e1c3c94a878b6e17fc15782a906912a162068a150c5a16aa541c19f09da1552507c65d06751d6e30786928e4b07340e788a08dab1e1c3ac46d38e421c9436986d50f261d6c5074a61858a2982505c38b06111a2e0ed8a0a8d0f1a1c30b868a9503183c33c4a7f94de021453ec14b074e0d2a537c25514dd298e12a8a6294f70b0c1eb82ab049529e61fc859494ef192c18d44c7881a131a53ac5890b2d1d2e3a5843094e70b641bd833c94e3103432385aa94df0e941a44a6d86aa2242535c91106da20e2534c3ab075a0212533c6af14cb151c32186a6930f0b944c34a6382960212530c1ff0485297e35e868494bb095c1a74a5b81ce2966293863714af121c2534a55839e04e24ffc39513fd28de1a5834f032e28da529c2bf0109294631684a6949f11e42bf4a4d8cc2198c2214a4b8c6e2672524c36506a6209a523c9910f1929161d083a30109290e12581ed049929061c9831a947f08ac0424a3d86ca0da441f4a3b839e04fa51cc2eb05d2005a51bc2a7010928d61018248946716142ca4a31840a0c02517c219145b17842cb4a2b8c7228a610282fa8df71e4437d4a278792273417b4a2587f216142cd4a238bc21fea510c45708aa1a0250fc22f0491287631c82fa9437197c3404a1993de108c21283f50905285e32584c0942b103432384c293db0fe431d89ed0406005c509c0db091612a24f6c63b13d9284632b8678941f12743068678941b083c3fd479584ee1e5433b4a0b8d6a0f82504c2291149281e31d83f90b35281611382e50639280e00b8a0187ce0fa421149ff872e02124f9c22b13e60e6c4fec625063d27ee00b89f9844e0b9418b49f7854227d60cb808493e70e6c18b49f1858608ac12549ef88d611b421246fd8dae1bf23cac7950e331dec38c49ed87f226f42cd49eb8586021210fc24d049607b410f49e984020bea4f3c3990695279616f82fa8ddb122425346cd8d9a1bb2205c4250846113c20549bd8c7618b42c489bd0951278e206842493c3190c26049df8c76165a4eec40d0b55276e373878b0de51c563c887148e2f1c5c39049bb81c226ea4ecc63905f9275e17089d581b20bf238bc7870e2d274e162820b065e090a4e8c6350bc21a0a4e7c20f048d273649c873e9397036c09e49c98f161c3a4e3c62d0b352716105883a93870ccc19a884693830fe421148b39166005a4c9c993109926fe3e388df010926f606d80169377122c05f49b990fe1edc00b49b79146076c48649b583b604fa4d9c0ed027926c631c863f11fd26be1998213049126b63cc86909357163c31949a9833e056a4d3c38b0d25269603b84310dba1e2c3a549a3888214c24d0c319063a068408e499f8a36129a4cec5270d09266e28c84a69333255c1e4494f870a253c1e14997890e130a4cac2e101c20bf24bdc97b0f31264e10988d48e631b5c39849918f361e624c7c6650c6526362c285a69317066c05a811a931314dc347498785ce005a4c2c4870981260e293868893031e7c396c7870e5925fe16d822f063216ac2d6858b055e17fa4bec19d09e525ee3cd873c92f3147c287844292ef133c46849758dae1c9a4b9c48709791c7e38f87910ddd25c63cd878c92df036c24584a692db141433c496b83ee09324b4c1d90109259e3bf86128dc703cc18046d180ee1b443714965809a1fba4b1c1f3046925860e481dd010909b619d867704da0f0a4afc93d0f25257616982f292b70a4414681ef04d125661e289578e7e25563c8878e92a70cbc1ec4951892218ca4a7c307129b1cf44a5c79b0e511b1e00186c58d8e1b124a4c2d105e51d1636b8744928f143428e8442928b01ec03e83b29287000c21886c50f0a1d324a0c5190d0124fe2208532927b1b4c390493b8cae19da49cc7910e3d24de1a0828c926b199c33484429267074c0e18084926307541ee492f887e005a496c8d3125713344684929899a13543fb492791ee133447c492587f2128a491c871099a21ca490c2bb0785) (ReplayFast.packedGroup 6 0x14ec4444b8593022cda5c1c06102ed2e0626988010fca2dfe32882d1168d2df6051845d00c214ca5bdc39907b92de643f897910112dde336844296eb018c0b78a39069d2dce1bc834896e3043c2604b63841e16142cc45658aca2d8a5b7c7b91136225426884c909a6228444f87e900a6159445242f5915a1efc521824d03ee0bd446a4b6d88aa116c2cc42f5842a0bd400b80c1151128fe18d8319022228fa544c10d026d1e3e3288a888ae307340ed852e872315c426984f50f1e235c1b985d30cf61e5c3a387270f1a1e6c39484c909a2236c44b87ef0f7e22b43de88ab11a2234c0ed8335159621a41688b0105e607ec0fc80c1018e000c09d86c301fe1e2c184830b0e120e441114acb8c8e2b2a3c7c4c90f1d2dae0d080848f1f1e3c339849513c613444818b638c8e10345b1852b16d3138c27084bc96cf08bc53887fa93c71344487478f8ae2134c4f1878f114a134c2b889e30f1e014c3dc889b112a15945b0c4c9113d1596323840d15522d8c2128b030886159423e85f716c213124f1c4f506e6174c33d878d0f361e6439487ed10021fcc32884c90fee1ff4323840d16ce2d8c07f89e316052d9e3f987ed0c8e10345548b631606110c2df85ab044208bc58c87e496c71154228841c96bf191c20685850b4a278e26289898bda26223c7c4950f1e13244f14b5b80a605024f1c4f506e6174c33d81db16b22adc3cb87470e4e09ac33982ef00a60cd40a0813f015a278c49f80fd005a00ac21384510bd6167c48249e380a6076c19a813f028202b406088b706e6147c287816d01c6110c00b895d05e62224167866d04c20d3a3c7cb5913c61e3a5acc05313dd2d560718140956f00e401b83351369278e0298a008f1f076c27a83730ba619ec3cb87470e4e1e3c3c887750f1a1e6c3cc857100a60cd40a080c112920cd402989b5022a076c2e9887b0ca22adc3488b550c1621dc23989e296ab0de415983d6890b103421184bd07de121424e4ab78bda21dc323840d160611542114a19873a0e6c04249358d66190c2a3857d08a211f449a8b588d430f9c1f4841c8ae3286426985710c8a2d5435087e90f4e1fcc1cf8329156e1a9c3158319045625841ed4ab78ad2152c1ef89eb859627aa350c32d0d42076c1cf8ab707be0b0c5ae856516b52d7632286a90d4e11c431585c1063208bc2fe4b49875e0ec404246a18f72226c44a832d0c8a09ac45188a5112e16141178b4900a62d2c2d3824b12d21a84166847d0af92d563598b550fd12d5e08a813e96ab0cb43dc889b112a191445188a50b0a08bc5a4869d0b4d2b2e1178aca8ae3286426985710d6615bc5ab87e88ae32d542288a190aca15c423584d309922d7c5b1889f0f96234419a847d16b92d8e22885650ae211ac1b984f50c862d8c44a87b910c6225c49a85d305a2014c23e86a70d4619ec1578797010a1d1c089872702722d9606082f296c715c419a8535066a11442b8846b16a612041618053136a00e45b0c11301092d7e23587ed0fd21e9c3f787f7126a11f43218b59948a1a9a5aaca1909a60dcc27a8b550fd21f942e982d10cf61e5c26487470fee1c9c2a382f30afa03440ea8a9496ab28645ab81db16aa0b2c1618b5896bb29141ed4b5b8afa11bc2a58085007200dc09f4b59899215f423785470a961f2c0424b578992225c44f88a500a6278a5aac1db16a51aae02680a28d531aac30f86a896a70cd41f0493f887224fa5a8c39907bd28662688a188b3f167c30c8598969f014c1244b4d886a10f42954b4b845a17ec2d34a1989a6228450c87f88a6b0b2c1f0452f8a6a10dc2974b49845e161418c831f0b56261c08a840f0dcb012c3724a198f9e22ec24a86730992234c481890f081a243419a8053084a286422882cb161214d25a3ca8905e52d1607f84c096871edc0424a898e422a2433c4b4181fe14dc2604b3f8b86099259ec1ff04ae0a1a59dc25703e92ce6028824a9533185430c8a98966f19443494b3580c2072c0c04b33845e2cc6029824a965f185430c85a4965b19042c6863293e70ca44f94b2b898613142468554965311740344b278cae2c96280867896470cbc17c47538ea610c2590c48709511c7e179871f02592c7e4a683c4963b0b741804b1b85a60d4c1794b1985a20c2a58bc62309452c5629384a6962714442794b118a3612924fac31d06360aac4fa4b0f86be2842586c359127512b631f82ff0c6212a2252c4a50c3612b2585c61f06312c2602981cd0282290c583c0e301ae005a582c05308452c0e2068aa90b4a162c2214af18c7a2bc2580c2d115712b1e1ac8ac692bb0d7c4ae4aff8cda19bc22149a1844e268257ec10106111bc616482c101091b5e36b86f095f71b7403b4af981da0bf257bc37907bd067e0cf815c95eb043c05f4af3845e0c62578c213065e0bea577c21906012bb608b831c95d70d5c574474d8e9a10c2574c1b107892b9e08a84c295ab02d456a4ae585760f22571c6270c2e165a570c11515bf0cb418d4a4d87ea165247ac65f119223d45268adf0bbe246256fc65f1232197c46488f5149a2b7c1fa88da95bf189c30b859495bb177c2cb4761844e0c623a7c7610d9310c4364874e95b7019c1484ad98c52185c1f984a295af0a940f9826895ab066c0ae49478c6a189c2c389470d012b4e1fe859a95a3096c1474acf8b0a)) (q (ReplayFast.packedGroup 6 0x273c4514001892a19cc1c8843b05ea20a441687af1066000411e84d30fc215c419582cb058615cc042898702221666023813e8ae720a419588330f5e0b2c36e8a3e847b20cc3d782cb143100060008673092a14bc41987af047a15bc2b98b950652166450c83d68dbb192441e4599809a1aac0a0845d004a01b211ec4950ce62e542b8832b07c100065ca85990dba0f441ea84f502be000441987af105a0b2c161823d010a035c071811113f51b765ca84f502be000424a86730ae20cac1eb4599972a13d40af8001092a19cc2b888e2847b0cac16582c3010a044409b8047047a261c18b400190661ebc41887ad06f20e7c1c98a191082209c043865105a60d7c587878d0f361ccc3cc8a0f067a1a4459b85b50536063c26f80770dba1e2c379870f028e000412842f5887616643db82c505e925e626484d30fed24fe32581190635238e19583da90ff139427086a6890b257c17b4433956e25e217ac2f5086619cc24a852f06520f5c2b983d888670e4c1cf83790ce61254219893f0a5e13d443f878d0f261e6c3c387990eb22d0c59b853711c6132426987ef0fee1f7c028864b01a212143fe48e3873a0e6c1c98ab711c52d0e55b889285eb19cc24a857106560f5c17784950ce615c41958b4308660bd450c4b43801a00e4002803701fa04da17ac39317020e7c1958673092a15c4219893f0a5e0bbc0268b5310fe1e5c3a3872711020b4c17a4acb8c962d823dbcb6f112d166621d8b870b320b143db48e3910a2d0a3dbc1d5173e0de40ea84f50f6e0b4c32b835f161e1e343cb879b0e8e1ccc393833d12ba050c06080cd02ee018447187f30f4e2862471c32b028204ec01b81151432132447147b787261edc4bcc4d30fcd1ede1c988850f6e286424a867305de2d4c440459988762e1c44d889512f22b2c5ba82a1058e1ee444d8085034a06842648897113e166425f4a3b8992225c44f8053022a28ea5bacb87113622544bc843b16ea2b2e5658ba110f92b2e27a8b0f0f2e1d1c393895d019a1fa40e787b9112a10ec26488a5113e0cb45654ba185c62e3e336825b06912dd65c38379113622544bc8b750bb6228a5bac7b91136225427a8b7510fa0b4c32b835f161e1e343cb879b0e8e1ccc393833b05e2093c0fb8288970f2e741628b8f173a19cc24a8b87087613445c58b8d17320454392832b07ae04fc0278a18973f0ca41eb4b9d89a222825cdc257002d166620688a488770e4421d8599105d1bfe33685b70b7a1bfc3524b8186ea0d7c40446ff8c4a0d222ccc59908761bfa583c2d117011bfe26987ee8b3310ec4348673092a1bfc2b88b9b087613d416888cd115a2c1c440865706be2c3c55b878d0f2e147c28789790f361d1c3bf872712ba0bc4060849903ee184c2c088d50bb616642038063004605dc5becad502712c1e26488d105a219cc24a857109ea2c1c4088b470c9e19445be88da960f22b43df88cd173a0b0416489ff160d2e7646688ad12f21efc5ba85db11a92dd64bc825b0cda2dd41464b9b88762e6236dc6db00ed2e6626888d2969b17b42d746ff8876225a36dc6db0f121bfa350c647131910ee1c88b6f169a10ec3508b9589a61f82350c4f50d422adc26987e505a21f9c5c0c4c909a61fdc3ef837501a22d1c5c0864f16fb1acc1cc8a648d431a8449ac4d30fc91a8616286a109a61e9a498c07d00f60ef2350c1d50a1e147c27a84950ce624d458486a1172a24c435984c909a620043f687f70fce1944587838b16f92e561bc8a450992134c40087ed0fee1f9c3288b0f16fb1e343cd87990d2217b438387fc9613134c3f946a18a1e075449a89ff126215bc350897904b619b41a3834902de28e41068286926b11f40288b7c887713d424a86730ae210ec41687af106620941688b0910062d1c2648651106e24d44204b09972a2c225cbc5f50d492e5641987af05860b2c19a8053010a26d40898b93899220da584c7af105a2c2221dc2c508752d1e1ba80d1168d2e460898549097d2de62a484bc960711bc235857c956f2c3c3cb87470e4e2a54068895c887719cc24a857108761dc225fc4bf0c46131221dc673092a15c41778b5308762adc0068039000a00dc07e8138956f19cc24a8433127e29144ff887f0f2e1d1c3938a9506ea0344179895d05a2218243fc4f5161e2de444983750acb194433c443b956e147c26482ef0ce612545a9837909ea10ec2b2886710da21c44308a450cae2c3c43d878d0f361e6434885ed10ee1c1e3238b028acb13241bc84f5092a19cc1688b910f1a1e5c3cd87470e521ccc39383071586159432b835f0676257417881e9052e034c11181fd0e121e2c3834565910a21fc444888f00a615925c8cb0f10fe2c2619a8b0896b3191c20684c488770bbc3398b5316b227fa219c433087614ca5a9c57108fa013c0518b7d00c2017c270857d079a26d40a080ad01f92d365c68391169a134441c4b4d96de0b145a64b07810a052c1a3825704f62c1c0bb4b4d96de19cc24a8b4d0ae21dc619a83d68dc31dc43704b4d858a2d345a98b8f89a21f3a5a9c673092a15c45c38a450d6e2d4a5a6c673092a14bc2b88b4d00f20b2402780610146114429584e702ee035c0718017069b0cd45214347869a18ac1a34b8d89a2134c3fc4b8b89a213244814b8994c60a325c3c433087614aa29dc88b1126) (ReplayFast.packedGroup 6 0x2adc21988851116222439388930ca21c1416782d110c2192c1958115063604fc0268a188e4f1acc1cdc5470af109a60008727047a09a41cd80fb047a134c5c687df0fca141458347078c8e10342d2439b847a0e6c195839307ad0e6e07d839b0ca21324383880710e221a41ba850501a21c1433c86110f261e1c3ac849d10ee0fbc390c40d16091c1e268865105a21c144f688108dc31b8403b47058a0a2d1a1cdc23d01f6125433982ef09920cd41eb872113fe0e6402688db121604fc0a0847d021e03f401280a2869b17b435640fb869a2c2407d42418c8a19ac35640fb84820d3411e8001092a0bbc3828b9f07360e7407d8a188e0b090411e826987262e7a120c241069a2c22120c34d126a0b44120876d069a08f4000826907ba1acc26988010fce19441af838b0e0e1c142e5895d0ff61c74107879b05121ccc1278a0e856308b415846c38d86000a134c49505de1dfc52283a3074203ee030817d030202bc0ae80fb0882002410682688eff0de416884d310021f9c32887070e0a257438e85738f36180c4d64241869a08f4000849505de15cc24a84d30fda2834120476d869a2e32134c269050d1ce602182428ae715cc4ff4729849e172c144434d80020d34393c46b08de13442bb88e68e430f841eb870f87321ada1a6c23d000219cc1a6832b07ae0e4c1cd839d1432018459a817d01ae038c0ae8437088210f44ad80170bce2acc14381f3009a29821a6c23d069a1dc2383c38b0e0d0d3611e800106991c1e169865706be19dc3cb87470e4e2574382c35f0182126c0bd83bd961e050c3cb833d07231d1c39c434d87220d34522833507c21c1c3828673077a019c3908085034a0684387813e8e430cd41538289041e29ec02988d48e0b19cc1de8067050a1c1404281a5049a1c3e02984810aed1c161558244877b05f40c08705033a02bc1de815d054e10dc220843d050e2acc2f347078ce61ada382c17d051a067415383bc869b0e4403d8061166a05f406b80e302ba10f41a680168deb1c7421fc79b0e650d36026834c872319cc4ff8061166a0e440be80d701c624dc3558b3d041e114c00b843f0bcd1b0604e89f68d330b1c52944c58b1207d2145c0c102f508f611e869884830904262828a8ae701841c8818102fa00ac0a680fa83fb000c0fe86c10f121c1211ec57310fa08f44058505156d08f626888a1047a0cb451d45738ae608f417187b911362b2c26884c91142227c0ec8115065a27d22b9c23d15960b8c00086730992227c08a8adf09a222843dc889b07520e941d386b90ae6021211ec863047a202c06882d106ea0bcc39087870f26141433d86d30b960fbc45186dd841e167a11ec23d0d33134c3f444c580ce1a62145c4c5030205f41438151029a16f407d8443003e114c051424185122b6c148825704b6018c00b844314720534337834a847b218c11e8241051621f436e84d10e491b762648897113e1b7458787970e8e1c9c4ae80c1114622940298141047629c236ec89706be195c24d895d0e421e1c3c986770b96228c45282c716c60fd438345718f36259a145c89511361ee41208571051602740df8a528ae3019c13d80630ae10a2e44d87b9112a0004339818102fa1bd40a8866b0cda1ae42218b9d149e225a120c2d1048221f426888a10dba0a2c03384c9112e227c3838b0f0f1a1e5c3cd87470e521c9c4ae80c1114622940298a5514e203fc110830a8e0f132444f889709a222841af865705a21ee444d88950936125c4ae871d0e421e6c3c3877f0f26184c33b85810b96228c452820f0e0e29c420686470b2e0ab430d8b7901091bce00185830d9e1cec3b6428b90fa134439288a10002132444b889f05162c3c3cb87470e4e257406088a500a605e452a840d0c8e2aa456a428b8992227c44b887d06be195c168849b092e257438e87210f361e1c3bf87930c2619dc2c085cb11462294107859714e210341458b2f045a08a42e182688dbb134439288a100c2225c23e804f014515ce2bf847d112d09063dc889b112a09040e581bf010a09541a38169029a15cc14342418f72226c44a80010ce61bcc12086b90cd61bd459a8181050a1b7237ac0d701c6005c51c827f84ae0d22120c2410dea1c3c033806304fe15c2387cb8902f91bd60308b35051a035c0718b9a8de7134445080010de51b7626280670db91bce3dc889b112a15fc44b88a3041e11e423e86dd8482131434cc063050615c651c8347069205445bb44c582fa298c14342418522018412044198cda0d22120c29105122b6c031825504ae096c51c8085002e110c0a580d70216124405f423d847a0a843dc889b112a00042b883b50766065c0d281a109a2228426485790aee225c44f869908f22784262862d0c62123c2468419088604e409f80e3048208ec00b86c584b207d22b8c2a10f72226c44a85710d770b1c0424571832e06740be806704f6018c51c8aff069d0ede00186c50de908f644d8895000208f42b883b50d3e1a7426884c9112e2284392889f076e15da2b8c23d0f72226c3398571039e072c53486ba8ae308f43dc889b112a00042b88a6900c22cd41c880d70ae72acc45145718ce61ae21dbc8a508f21c1a1dac3b701060ed221dc47d0aed0e460be82f586820a1a11ec00109a2228439287b9113615e42bf8897034a014c23e80850556))) (q (q (ReplayFast.packedGroup 6 0x207c07780dc97c3045c2478a1497bf1244170863297bb234c206890281bb207c06e876a97b722345388880901b0df440683c497b303bc06e8790901b061419e47a98f5220344d24bd78c92163411885a697670bec17c82e105be2eca5eac63d04320bea5e9c35906be211a5e8c38b0d212f3e0db83c88e9f17bc34845098e9e14225e6c18d06792f2e40d80dd01de005a33ac5030ba219d25e4c2e10f052b0e56187b2978f16142cb4bc591d222f43e889a4978723d43424bc1891a18ca263c647098d2efe2c4859c977b018c0184bbb8c7a245a478c8f1002a002c0098786977306e41e247c191be1f0256dc6630cc21fcc0058ada976f0b6c19182fa976b03745d9c0ef13712ec6388825295b71fcc330866315b52ebe169835306792eb61ab8bab836a0f125d4c0dd01de1e125d3c3eb07da18ca5d2c5e10c6a1a225bcc65d03222de25d1c18903161a4a5cec65d0a7a2de25cdc65d071a17c43484b8b8bda169a5a6c22116992e2610b82f896eb0d4c5ba4b8786fe1a4a4bdc97b07892e061bc83d696f30e3c3494b778cc217643444b2f939a0bc23e0c00b0f812bae1bf8aea9137226c5974b7596360dfc5ba4acd80162b325bac9cd07892d8e5b184c2967f177c2ec885190a22cfa5b7c1b90362206a436c86d002a002c009878296c7046423784bc96a702e43194b47843a2b4a5a1c5a50b560ab42ff4ad180162b4257fc00b15fd2cfe00a801300161dea597c0150026002c3c04b1393021a4256ac88515a92c1606682f28517050c1454a2985be28a256acb0515a92c26429877f0f222c1e17080dd05f91c4e07f8810800716d4001871304a12c1634286870cc2198c2f2800a8a7714ec3ad4aff802600543ae49db828e276c0834af5881a169456fc62d09792b6e00a80130f092b5634286870cc2198c2f28ad1802a004c4dc4acd802a004c3b447c1802a1f0255bcab710060d544044acb8b36165c22b8406956f0d5c1b58826956719042fa85a4955f066c05a8120954f01841434a878c2e18a42534135848e04d41224a85856e17344d24a8384420c2c07f823f827208fc09d47678da21d9a53fc5f50b161722528c61914a129ee2bf869f0aed29be244854313ed298e171825703fe089c0fa8621063a0c6408883a5010a0134163824294c30e4c3b8c2c50ee1294e202802f0bce0a4251fc2570832005251dc2eb171e004a51cc785099e1de2518c873145713543f24a25802e13543c24a0d9252282e48184cf0ff12806168880f05e627ee49c872a93ef19bc27949f1922627b6266890a92ef25dc3f749e791a6273e26a87ee937b12fc2608647082126be31d89ad8b0e18ca4bfc41f0aed249e17582e90879249631d89249193036c57a48c785aa0b5c36348c388b6115c25548bf8cde1f1c1a548bb8cd60d2245bc66b13cd0b0616082c9115922ce31d859c915f0bac245810b02a602fa456c9ff010a052c1a348958cf619dc27d85070ca61d322d6c4e70cde16b4433c2e9069d212e30b8629095120b630e86310955203e16883088fdb0b4418345ad8cde10f43e382eb069d16a62d486210b591f1e0ab843c8f87237c12b825b00161f0600987908f770f9c25547af805201a23d5c64912fd005e3e780168f0f1f6c3c347858f4e1e123c1c7b50f051e063dc87808ef71ec43bd47918f8e22ca3bcc7cb0ef11dae3eb876a8ed31eac3b447658fa61d923b1c7dd0ec51d763d7875c8eab1efc3aa478b8cc6249a221c7c308851cee3e0873a87d300f41f4475980761d62209c46d0825103e236840e882311b420844438f76110a00ac0150885002e00584428027004c22140179176005a3c3c8c7002d1e163f680168f07219c00b4781912a005a3bdc84b002d1de645b80168ed7230c00b4769901e005a3b2c8bf002d1d8e46480168ebb20b400b4755915a005a39dc8af002d10f621e801687d30fa400b43eb87d6005a21ac435002d0f9e1f3801687db0fb400b46cf8e761b3a37cc73b0df110c63b2843080071d9400146f78eca1bda3a5c7650ec51c2e3c2870a8dd31e1437447478f161d2a361c78b0d851c6e3a3871a8d971e1c36547358f221cd23a8c7690eb911363bd844c8dbf1dec3bc46138f06184a365c7810c25160e3b58582889b1d5422644318ea210c203bc6df00ed000e36580028d9f1b3c001497f864a25fa4cac32d147d12e600e84b89317002c56649878c822a9a4b3c2e314fd11c62388a8686070db4181496387da26f2205ca010815251e1f6894692b7191c54249378c822d2a493c4891625239e2ee8ad091c70b8c537489385be28c2408c2d914151ede19489f08f37014c4d74223806a088a2c1c3e50b0517ce23485f28a7f119c29f43f187c60fc223bc46308ed04260198108820f00cc0834241875209023ccc63b14491e2631b8aae8eff0b7c515476d8c7e2652203c3e7080d015601b8054890311ac240448388d6120a23fc46b08fd047601c811c824300e4090411b8072046a08fc039023d1d6615289628bfb11c42fe4235807608d22aacb8b124d11be237855489270fac249440987ce10222ffc4710bfd180623886008aaf11bc2ab455388de154a209c3e90825103e1f4840e88230fa4208443385522cfa134c46f150508f601c898a81f708f400080fb04d210ca399c47d01091c9e35983de886713442648a950a0a) (ReplayFast.packedGroup 6 0x308a203c009080d204e31d8c0a8f53204c3d44a638c962d8a51fc32d14c527d61748a3e931733344fa46e58dca262a4d0c00f13411ede19487b6964f0d8c5934bb386c22eca5fbc2d317ed261e358898682af19bc0ab4739858e1ce2664c63b19d9266e31b899a97e319146644ae78c962b9a5ecc2e917e12ea62c28a4c94df142c53748c9891e2322576c64b15d92dde31a8b7695ff03cc5ec4ad181ca2ea253fc66714fd2ace2c58ab2906720cc57f4885910a2b42457c0db115d324e3368c9293730b744dc47af88b21eba209c03d0825104601e841099f709541a44cf981d2084417f4cf7990a048267ac25b069d33c61a98cf099e70fe42544cf186f62802653c09f08492c7e58f87ec88c3172c33d427980f60134090813e82d7142c28b801480bf113c240400780be001c017802104f20a041a580a308c205ac0ad48bf834a13a4237415782ae0bac0088007088222fc653834e99df023c046860a99d308bc3248c1499430b2c6504739841a1ce265cc649045e103465c85ab05960b0c6744cb9845e27743178621045e32e2676c3f91535308e66f8c23143133ae2ec868299d318bc49f47b78f6e08ac1618ce900420912207c03d081d33a603e80550f6d24fe50c893f0109339e64c805504913396171822b074a0c62671c4a3094e00b405683ec99c30b2c021824c99bf0f641ed82c318ed007e004801f189a00b4126859b053e161411a4cdd8b1a08a42d349a18022268266dc14d02fd336618e81a10631335e33583a90d4914b621c852c99ab01740bb4cd38916334431882fe99a3080410883ea999f12a425384550811333601c803b0639332e1228c990599332611583af0631331e12280210495268617289a08ec30b943b04cc5891602b42554cc3845e0c7265fccbf10ba33061ad883e997f0d7c1b08822997b07e43634cbb8ba62a320cdc0b5033532e665283190496014450c4c4b845e169c18c831d0342312a4c4c40d0e0e262425e4cb7809632d610a824c9967114c24149e985be27a2296c4410a5927f633289fc9963227c15d8836995f227415d8834995b229415d883c995710342114ca9894e128c07083e6994f0a9c1324ca5806e00ec1254ca380a60932650c0510499066e0cd811c993f150c33486a6993b0b94118831c99370b941f44c99848a02641244c9781a203243fa46bb85421aea64ac37506ce229a592c65116492bb61738aec959b161410a820307d216aa4fec2dd0695205640a8acc862f27f418b4c938cca19bc47842ab854e0aac0fa4bc18cd2190c5e049e58c7a08244f249d585c20cc44ea4c918886004c00a83eb07d232043bc4c8b802a322a647c491015e13ca646c013001603da645c0130016110c1768ba68dc718fc371431f866a0b2c1618a19010a044418f4c61821a272a1dbc1150c96265a0a4c3b7029113ee27d8c608d170cd4162868a954b19245524a1f865a287a644c221048d321e1968111027d32160a081950279320e3858076928318dc4a04c818a8e190c25e4c7f8b0a31f631a859498ef074463b4bdb845e2f6a639c8850a2a31ca63dc239084131e65ed888898ef07040424bb386e62ecc31e884497670dcc1bb884510120cbc1098bb298eb18d43424c738a522b4253cc63b14f131c616882f098df194c2e786768b6306e41e444db85a219440808afd14021cac39680c912aa1e7c5468679166e1a4426d84490b621422636c07d00a92a1615e85d1150931ae0d1811a98bb0bcc62e867898d3151c25e84bf0c52123c08d81a10d4d26e616f82e1137112d60808afd0c2212d2633c0f3133d2c4e2d585a5044217b458987ec98cb039c2524c63839a039c09d4c618caa19e262fc3c3079230241c081bb134931760608c5b89ea129a62cc2f705e2032c4634c5795f601dc36188c701860bca62ac3f90f3212940fb80c105ed31461c38389134917362e68c5098a70adc54289a518a3194c33b4c4f8be217bc4d24c4d803e00ac1244c4b8d3a0abc1dc4c49890e2492623c4f50cf1311610b89b898872a341c2895898830db41e14c3f85ca19241188320880f16242cd85970bbe101a61ec4c3097a068c056811a987727345514b2b897e130c5958631034a24fa61cc20b143930b66168594986b196461a4c37890e128a61ac65b134930ce07282fc986314442534c2f87f62a5a616c02f080d30ae1e38c29929a203a613c663184b14443424ad595aa209a611c1d10a6927ee4fd830a98430abc2fe4c1f819a280260ec0b10c65306e22a859e9833084410089b8982f081c10d892e98170bfc25682e105be302a60ac5850b55304e07f85371379304631884a6981f084c5914c0d8956164c3444c0b880a0f9a604c383035e0f12603c36906b221125dac3591769300e1528c0284ff0ba413f4c0585d605341a54c0383e60992600c2d1070a0c2255ac20b156929061718a4097ff065408d4bfd894e00b42044bfb816e0482399c5790afe152c3994bf9909611545434bf781920d741794bf58c1e1a42552c32b14320c6418d823315492fce16d832706392fc613081f497df0b9417383e697db18ec1fc8be90b352fae2a3897297d3186431684a897cf266433d4bb586d20db41b78845104e20245d98217040a26e45da82e105f92f964af8b0e8df30cf4055833b067a16cc0a386f90ea52f8e10e875c81bb)) (q (ReplayFast.packedGroup 6 0x142c0b54adf881a2b7c2d5487d85de377c5e9836910f9377e6ef88a69bb337641b383531011377e1a988909bbb22741b488fe9bb722741a988869bb321f41ae880a9baf17642ce4cc78c5e08bc2d58cc71935375631d88d49ba716145568dcd0c6537462918dc09b9f0ea417183209b9b08bc64d8c1494c712546b58d6c93bb298c4ee4d19890e34626e5c48f0c65326e1738c9a9b9318d4688416b8a2e05ac005801307d225ca6e3cc8d095137166df8c3693df10344f74db38c6a14746d94dc38016004c00a87789b83004c0058015002d1086538803b081a1614246848f07d61f041fe8ba908a6166c01084209b7f10141ff8dbd888636ee009801507cd36e600980151b6f002c3b54db58c76148c6d9c5df143536c6358899c9b5f16243194dad87fe178c2cf4d878a4a361a6d5c5190d0936a628c8c489b4f02b407b4da587f612926d1c66b1b3d368600a87549b3f0b8c3194d9d87f603c42524d9b830611ba6ccc039007a130a6cbc03900760c5a6cac5150f81364e2c2820f0b35364605d84f28b630aec2d84c6b98d612f26c7c62d0b96165a2e3c5c703e92cf628d8c4888d711ac59e486788d6219a142c46b050902662358098995311ac65449eb88d627aa68ec46b1a390aae23582aa82d711ac0b54d2188d6348235dc46b0d750c7e235831e99bf11ac66f4c8d88d63232648c46b1921322e2358c8a927f11ac49f4b6388d62d8a595c46b165531de2358c76954b11ac552400b88d6002a009c46b002528ee2358a3a8de311ac3784a3f88d628fa160c46b058122b623588ac802b11ac00a4a1988d62862360c46b0d812d262358b4894d311ac5344a4588d629124cac46b1329262e235898a928f11ac4a3496988d625a24b0c46b12c128de2358a3692cf11ac4b349ff88d627fa3d5c46b0f5502162358084926711ac4994d8d92360da44524cab80960fdc6554d8b86e6247a6c4c1770302139c0ae4d85947a229c1b9882888f7178c6c24045808a0fdc23d84269b0f03c420084a49b0b086c201859e992b325441083691015360e56682449533103454c4d81894600b42534d7f8b0a2b343728ce69afb16145bb8b429af702c417487829af313ac319478f8f1e0bc26bbc50f091a32e26bac63b094d35ce43c886f0a4e201a597cb2f079135c641a8ba511f535be48285e1106d35b647f88210a4a144c4784d6b8a4e144429188149acf0dfc6b34d6985c60c72531c58d0c5a103450a897314c600e42708c229acf0d4c1e24d658576358e1aa8d6186f60f0a6afc333186535760688b1a95c3192c1718ae09ab70d944904d5983760af41e44d5786e225226aac1cd0ee1307e1088d3c91d70b1407d41018202307a235c46b11d5233630483c288d711ac4664d538ba219ea6a8c0ef1a9f018c0bf4d4d8ba2141c33d4aef8c7a2bba6a5c5d30ced35261988af89a8f0cac0e683d69a17342c17b4d458c72039469c4d4380c6038c0c04d418412087469fc48b07d534f607482f89a77043418e4d3985b60c9c17e4bad86f62eb25d5c367175534de31e8219163934d656f85ae9a6706ec3684d0f84162c8a634c2d91a1d27be3218c6891bf255c62047f386d22a32236c2b9134911ae236846b13de014c3f984d311bd328e1998ca29a630b441c2830691bf237c1fc841c9a5f0c9417d4d279546255c5464b3d8a52145400a4a5d865e18e44f4486799b23394042469986da13f45f3428590ce003c12b828514ba2cf436081ff0d320a3c0a58d269a3727344a44a5d84ae0a1468d834690cf003c0048a5d002a0a1412b8d1b10cd34b607282f89a57000444e4d298b1a08c432485aa987f19241188c3f02620c62693c45b02f92d065a086929a4307fc007800914ba095c1428d21051e347448b49f58a4a0602142c00f00122974033828513e9347e1148b3a8d77095c007800914ba1aec4fa834700ce346e0a58699801e1a6459e46bb850a003c68f8d1b033a1aec59e4d1f801e1b0468f4d258cca292a691c51b0aed348610382ab051d346e12b800f001229740be88670a4a0052155c5db1a350a1612b800f00122974174806700c200544ff8a690b1e219c336819d12ce0eec15582af050a172268fc257001e002452e82e903fe2cf45538067002a163c43382ab033a021268ec5e50bba005268dc5e3002934661f985250945345e1fd80f10951345653c88d29a2703240d88a269a231a0c22d86849a1f0e2c1834a819272255454082f29a1b0b7417e49a38872268a436c5110a4621b2685c0cf118d29760a8866f124e297245dc399117534261ca83469a0f09844334d0582a205f25e4c2df1791340e1ca825f0691219e33688669a0309541434b718cde05441a544198b7a10625b5c1d100ba060204cc03707c20f6c150809916d51bae2a386e1891e2dc2084c6e10dd6042267fc919070a21d262cc36918b133f627f867a99db336418c81f5054e0ee2338cba7125e10f433846db8db606f259dc2e90b1a07fc59d4b8b84422e2a671c15102fd32e60a889f697d318ec5f4859498a729e41fc8be894a710045294c238c32308a203c635080d28fe0078a3e9523192c5484157801a055a4cdc48713352f662c78bd8989f0af462949898c8e2622529c02914a530362348c4e960718d4606473396061cca654c3291971308e3168ce2981718fc6544b638652) (ReplayFast.packedGroup 6 0x257c4a44b41929626445a0880e9827304c34946bb8d7618c4314848909160fac1a48d8704b6002a737c3491cde0d3a741c83316ee20ea740c2df07cd39fe2c682e91ca139f60da836f078939ee26688549cf3252c4c8830918262cda73bc1b50a0237a2186ca15081a0c3273ac83f06b2209a739c63b09520fe44344e7187fa167a737c19d02b52e260748b889303197463489810d252546175895098670b746194e6d8cca035c175814d180a0d3c12d825517e605dc0bd80670a2a004a735c2eb029a33d40094e698cca2e9428a852900c6086c473800a97eb2fd41834e5d9a360f120ddc1bb05720f1a5a2c6251689395e205802f084538b64c8894b1c592d161678631168a0c22716c40d16b20c3607f830c9a6b085c1804b4d841208743b548bf8fda2d3434a430d8c8e0c3418482210c1e1d6c34885370bda34d2134cb59142a09a431888be9a9f038c6a7431d80920c724f6c0e505ba383c4f683009c1f035c05f4dd18a223742517c6390b0a28ba6f4c36f1bd134ce0688948835f06bc6994de992b215926b4c033006a0c32667c0e90efe1da24f6c20913d932760148408817f0bac05f49d985ba276205fc10f017d2fce0cb83ba977b0544716408f811e1b6a4c7c2dd131d2cae2f08e1693db08743c1498b870a0dfc43040bf891e02fa1f6cccf005e12a2027c04f12261f7448e8e6913d90c761fe821b1779092e16d832d139a092c40c404f809e0b6c196831d006e011c026898b0c9208bc4ca8bf319b2219c08680851c1e0fb24e6c053008e00dc076863f05fe08041098d3f199d262e02787ab922a0b6c19682130c7a0bea18ec04f05b60cb41258819063a1eac50f820104220fa240cc0ed0c7e04f417f8cf90072080466883e709510c76196804f05b6235c18e86150c96104c67c832d0496108c205832d0f3628d41fe803b07cd0c7646b832d009e092c18e8413065a1ee61258de8863b0cb408a8e571656281472e424b81b2043409e404f865a013c1258649045e0c744c587b9021a20624c5c32d1cc62066513890c8f7335a409f431d845e19243e7832d008e013418e810d0222005c04288190ec10c763248c9d063a0b9c00b424b921e013e3dc832d1cd619241dc8e6904961554324832d01ce262c08884cd125a2154029804f143e050404281f7035233944e688889cd739ac26689069be7014c46b498b81ce0cb409e813b1be6011c4c5861d0c622fbc2544e6b865a192c08a8e571656281420880531cb2272e4e580eb07d11ee63dc88a51cd238ae266889e944f08bc3248acd143d092e266824a90331634715424b845e19241968e43103221540da892d00a6287c12581f705662734513888901820b8c433809d028139a61178649065a04545958aed1c1228146f083e89ccf014c4e04de9922a108c51a83fd0ed52c560738b149ad335a46f483169ccb134447d43b9807200ec03f80811b2e35a41dc4e63821a035c09e4e61878a1cf439f899112721d6c1784b2b822a2caa72fc0d91cbb03a41f44e5b849e07d2249c4ef0925396626888fc917f22fc1a54e31829638c272bc64b022a2cac72a813d1cae1042717c3571c5d395e0248c9a9cab192c08a813d0276025c4c54e538c6e149c54386889ca3199431b863299e718ec6794e4f8abe0f12726c63119362b9a725c6350b3539266498a36939b27346b34e4783fe090c15f8e45858e02126f4c1971bd20ee2721c85506ce2062720c22b048538fe1008211002d38f607180d7002d38ee10082110f2138e610082110ef138de19686391a7227a406c80e90ef138d633286bd13391eee1f587ba9be701340e58136837f06fc6f94e338cba2e1a57cc63f15f138c60df81768aa314542a84de7806e379a5c1c00d029a2e0c0424e2f9bb22112716c51502f536266c4819d02ed0fb61f68e2b855e169a714c917041208743c34b3b865a08bc324836b06ae208c4228b3b05c635a46668867021a1ce43bd4e2781c61dea712c0a701a9388e0d581b300ed342e68582f09c43039c7094c9d8c92327251eca3d10ba0db44114e1f949221141aa88229c3b14a403281809c371af43414e19980e21f442e4e178cca1a0a4e6c9cd151d385606b80e30f0d384e06b80e30f212f362448cb88807100c01846f9979a1be2708c63f05fe08446674e0f864a08bc16d858d040233b252cc0f314b1383607080f5174d02fe0a680be9b9b1874317822f0dca3732705c02d0b3537ee00580151bf52a461a4834b04aa052c04245518a52002a022c115081a2a445f08a7116b22acc246803b046608c42a883eb010a01140054a978c762a5a6f1c32d045e378c60a8c9b06393826196822f062d2a5e2028a96863f08bc18f4b978cce2e5a703c22f063e092a702c66b1809380e202821b116538060eb81c5010937fe0118cce948304545204dfd821e04f25dec0e3177928b631a820f145937ee00987849bf304ec0a08113009a02126fbc381056e0f0a6fac3fd091e0faa6f9c1cb010937c60058013002a1d9253fc25b14fd32460058c909bdf149c632434d869a182a6f6cccd1692265251ac227146937ae10a805d006137a603e81e29bcb26bc6df404f809e37926f3c04f010937960e581409bc7011c196822f062e0c746638c4d0d8204da6f0c0470b3204f4360802b0485377e32f86af0d452f4e26988ce82d7)))) (q (q (q (ReplayFast.packedGroup 6 0x9c648888f9070a2e642aa80530ac6215c19982710da2206c2828de90aca06a43cb81410e8a03640748aa3002e0acc52146d1870a03940a081a9078a2dfc4874271866624441b7827101ca206a2b1cb99070a0da42b18991166e14dc716890e8ac71c743c6894909361592138c27114d5156e0ff8229048d04ce2ad8133017e2434029863707f2109c4878799146608541018cb30bb2005c04f8dd101b6331409c455b817e234a099c0bf11f22284027855b10ae21cc1c2813311162e642b1881b06ae243402982d90666084c3cd824d04420acc183894d1ac1158e199863901ca275c71f82f882670ccc31c81328ab702fc027855b121a228443986350aaa158c41c8a2d0bc2189c70d45638576253c487855f844229c22adc0bf173223e229ec2e101b20bfa0ddc5871bad04ce16e89e913ae33e400b40bf837602fc099863f02930ccc60f4133809e02fc43181bb108e04cc26681490c76228a0a4c89f090e225c4058148826702fc0998e2a8293052425441e38c6e12246184133837602fc0f1813301b603ac3c0889700a614f450482488a7b080c45141e3817e06ec24381330262225c50a88a4826702fc0dd84870c6e12a4099814987f2228a034c5dd04b6239c14482c700d104ce44b80bf8376013c09980bf030603b419981e3124605241c283330c7e03b4496855f00a626cc2b2803909ea14ec25341e38c7e078c17c876d13d208443c3453b8c7e334a0f1cd0d1769060e19980ed0c7e121c25482f905fa1db44f482110c4a36641f340bf826606ec02780bf1cf6248c1c28183099a24b44848e770abe2a54546890501ce172c629418386d205262668908817f013c0dd8133029221744218651070a158c42e83851cee20140738487180e28f405f82850ef62a5c42c41498376013c099814903c60e1424384af0a76014c29e8e77118a1f640c1453d870a14f432885628a7b14f431d89168a7b2a54073848709520fe448b453b870a14ec73b88d88a770e1454a80e711b2157c2b288d509ea35d20f1c369192a361443e80e7050a02fc3c38047041a018c01883fb11b1052624387b510d221d431d8e7307f22a5c06d89631d0e166a099c55b037603b419989d90266013c0a4853d0da20e140f180531366050407f81a9078a1cf44a589910612204429d41e38ab606ec4968133866603b431b848714b612a425385110dce1d243ad879f0c4a0b7c2608d9907ce04cc10881e304991e7e19989cd10311d6e0068e888e93066423746fb85fe084c70846e7866603b40a0813b006e011c4e6810f1d011b4649183330c6e121c4348053136630bc0878bc91031156e02781bb029214f442183850da220140da84cd078a215439e848712962644426830d10b514f631b853d01da0ccc17c82fd041618c416e8b15156d14f631b855b100a38bc1b586651046297c28885230a7a2142368c1bb0292156e35e852701ce18dc4ce86870c5618a433186611186357c428453997fa30da0a4c539029206ec266892d0f9222d40298183152a37bc1fc89048a7306ec52d84870a7205241c28637152a06d45d58b1f0e7a1cfc01a894b132224e4638894903ce030406280cf094e14442ad88ab061a23022adc38517561cf44a58c0101fe06ec24384af0246060c361803700a61b9c4de8d9b020d14e617781bb06ce0d941a9855b14b6133429c455b8c6e200c6ec866514be35ac29ec5dd0d7a385a29cc6371c8638d444442d58b12281a0a4c04f1246013c0dd84950c6e1b442438a5b100e21a4617814906f2262c332879f01b635ec3c1834904c221b452f414990d22eac39e873f132224e43cf80c105e605242ad875a82932eac39f893905e60b5c16a81b516ea0bdc37d873d132221943d987490a7214f40b38165003205223cfc4870c6e12a41fc88748e9339843ad81f705e603045f688748da30d4c368866510c11b4633983671ae6297a0ddc04f03761344437889d070a23fc73b88170da20da41b6885304de20d2368c651070a158e2af86790ab615844bd8b3683c70504642809d03c5157e3c6879713221d147278b36889b18f441d43f185a21c12138c20b05f109be1998269841634b20ddc67309a23a3c26888cf00a6133444e8e8b11621f1442981bb03070e14091815f036a0d9c5d58b1f0e7a1cfc110894b12723004638894901fe029c0fb801b03ce030409c86c3048e1b9c04e81070306078a0ddc4d110a6233c02984cd113a3a2c1c28123102e06ec4438ddb13b61c7439e8a8f1ace35840fb855f056632244c041bb89a2214c4678555113a3a2c1c288dd11621f14707826901fe203c395872f12961cb449c873d0f3e384c41a8365037631c460483c5078607ec138826f0abe15842b182b50d261b4461a874907e21132709c0530ce634843c88e13041a018c01888e707ee1f046a7c1510a2a353a134c66504d223f25cec5870bb2165a4edc3530cba0b441c2894b087e2644600833d173a1a4c05584df13b53a460fb8c709d1f26c471dc33313d2275c3c88e3b1a79307e4f489d7183e1e026afc6391abd3a36199821305f511a623484670d293a1e10a8e869d17013c268886e9d130ccc06c848f021e04f402989bc9a030afc6804e8784061e0a374c6e9020d2dfe1c2873d13222cdc29b8e2d1731202e45380e716fe14044054b7f8182039c64a8b7e9d0b) (ReplayFast.packedGroup 6 0x2602099c63b026500160028de09a4319246e94ccd8c7e3832433cccd10cd344e1b38d12803f085400f4269866609a2007c00f1c8d34361968dec863f192418f4cc78c4a331a67cc63b1b89010e0218dea95bf191c56f4b1f864e2c7a667c5851c95329631e8e8c94fb0b8c53e4c9d82be38ba61fc33319f1308e332834a97b718946e64a41865629025dac6451b452e5e31b8db097230b9461f46eb8c861baa59fc03918452cae31a8b2a967703945da4a098c9628220c1c559030529d631e8a74952314646e841bb8c6a06ea4b3c6af1b65238e3228dce8c0319045cb445988b23272006c6650ce618042908d21174a00344b38b3501ae34f2006c00d167d180633288e305c62a4440e851d0a1a18d42f0881504b6161c1a78e6f0b9202f430086490c6528fe31c8d45064e34e44eb8cce874f062c1d3836706d62e445ed8b3b10b50e9e17187b503161d2424a83bf16ce0cb461880d1199628fc1e1873f1ad62b0449c83a7074a333417b808512d207dc0268d0d193128fe1968665056632946ba8a3f16662e942f0820f0a3a14342cf87dd0016004c1f34b33865a245459988d49aeb0acc1968cad166620ba665c32d05c612541df826b1ab61cfc6b58ac112720e9c1d28ccd05ee02144b481f7009a332c686c315027d33fe4118c4b90b2311642d8c338b0a28b2618c32d05c61d2424a84c91ad62b041d383a5199a02144b4804d027e045471b885497fb01341214bdb8c720c9c5fe8a5e97231f8c49687e0967f00143b24ad19d0620ec40cc63510312a4640e8ba51005262e31a8b3f0d11031e06382d785ae0bca3dac38513161e0e3f287b50e92132443a887710e21e0c4344a1d899222245ed888e8eff1dfc50e89d71889271628e8d0c823300e408c80848fb70af40d9c1b30791062e269818b0fb5233626489088fb71ffc3a4891b099224243ed891711b21e0e0298a71081a10941168b911715062e328818b06d21e0c6b988cc900f0afc042478389a60e141bf837903160da4328868d1316218443588650f661ed43c187f312da2eac33a85cd0aca172c403882509f221dc67f820f18a2161404385970c3a185c5484783870a262c3f286510f1a2644264887510ee21c4434872114e22d7c1fe8229021e1e0a4c5c37f06f2262c3f3888f111a0cb43248dcd15e5262e1bc8d6a8da31ff436887fa9013084c4e2418b89a6062a347c6490631062e328898b1aea062c5628ad1101235cc3474809877e0d6470c8e7504de2022568cac50e9235d456887b1100a208c42c884d039e0a14029831d176a280c6188c4a958b0db45624ad1866609a431e8c33156a200a562c2bb158a2eaa0c5c7490ab2262c6ba86510f4a1fc456887e706b2062c347c68f0ced2b464c58d750fbe1f8c16e87fd0ff61fbc2c2863d04262f1c180859b15a20fd41148d1f17b217aa6bac65106de25b46b9c78d0f2e26443a289ed8d22181c1e1498b8e920de41bf8385131613246b988750fca2184403884310e218f44f64d739ad62d9c422880911020cb4604c0531811262e1c2837f06f219444b684c90f1a26446b9888f13162f6c4444d7389921a346b5887710ea1f943da884310e221a4323840d0c7a16145388b5f05ba0ccc0878b4319f208a44974d6b899212541718ac116ce0cb45708319045e241a5b3c7fd12f22d9c3f748cd8fe61a3e46685738ae61cf2301c6030d1d2b263258ac8928f17844a38a2c9acf143c65c4d418bc6176c4284d3d81c61d9258ac1ad162934b62ef88329a3b004c0058da09a1b14346fd4d058a42202a66dccdb00ce307a669c34102ed32ce19d8c8983d6088a0c5c6510f1a1e5c4c887450d222cdc1e183c50be2062c15e86da98970a140c0817b00c605343bd4c35829a30c40bd447788ee182a618c50f0a3e307e735866d00252d560248b54981b31346734c09839e03940a04c0780a610342058e571a792bd63238af497fb275c5bf4bc9809a05025dac0d71c4d1ee61df868d15ce235c20980530f71263e31c8665131e39bc277834e95cf0b6c32581151caa2b9c5028e5e95cf0b6c32581151caa2b9c1dc8a0501d203641f54269903a09a441d4bab86da32ea4b6c36f12d92e6627c867895e719245794b8b88fa02125bfc20b040208443ae4b1f85b604344eb861506352c560db8afa82db05b46834563929626442b18c6894eb082453a4ad582ea14542358d1d04b20a3a52fc2dd14391d2634683bf0e91042601981089413123c08b84c093e3084417c48198a5220624edc2e10eb927362e28264933b0b6c19282fc92f71a143328ad4925b0b6c1928c38924719bc0a88927069523162e88c0c90db16146e68c4a9033177c344480b8cca1a12236cc6f08d91f762ee825b05111f6628a8d048f9f161c2cb479f8a521d6e2f286888e93013c5c646d18c9208bc4c64271971a23e20c1c4d5171a1fd2027c183009e09c431d891884e324643ee89f1090e236c54b83f912c612a42cd80db04061d8a0c1c04f12261344480413387f21e646a084a8817f03ac4b1404f817e09c4027885703060ccc3e780ed0a7618fc49684a907f22432027c271017e04cc48888a1009e21cc1b4890f0da21cf43c68aa30dcf18243f946d185a20e143e7894b1322203c59b80ff0da212cc48146d1890e285473c4271817e04cc450804f04e221ca2b1cb8b0d21)) (q (ReplayFast.packedGroup 6 0x360425183f31b792dd641e8285183e1daa5b3c62d0b1a22fa59dc0c112912b4673f8ad095cf16f41a746cb8c52198433186ca95a33944561c2eb07d12b0616e86e28ea713dc2e7c5d70b9e1d4a53bc66d135d28fe0308cd3154d0bd617a8176943b03d4070801693db19bc6df49c5836203245ba49b9850a2bfc69b499f836203241b38e5c903b2074253498b81e206024a3c0df01e2005a496c991129619746098810917f3604605486d8a36267c40ec4a31b02037c1f347b9870a39da05fc3f9140e02fc5f647b58cca1a223d8c66517491e0e0e38c868ecf03ac6d24749880a03ac25246f7805e0f9a366c6290cda19bc365cdbf09451756168865106d21c743c68c7118ba1fcc0fb8d8e8abf14942898c1e864303d40708784831b192411783208213063405581088933134c0064493864a2bca1d3c3250c92330a186c325061a192c17d82fd13d2365c08b802b174d0a2e33282dd069227f431c832505160bec17e89e91b2e00ac057892e861b0c9453b428b925a0c946018316828f082c58e40bd817a124a083c00b002a2e9a034ce0b159500360c587b500d200340a3873d129610fc4c88a9509920e9c145830d0baa34c4110840706a6041a203cc79111d0c36186842b06aa041a145c7e712f21fec3f787fd0abe31a20a3c00d00d21d242ac87b503162a542908407028e073c1d3842b19fe0b443b3865d06a61b2c6fb84990f461c741c8828a8d9719741a989ec89332644234894b1ad20f0c1e282bd09321b6a215cd5f01ca0ccc1708b7f05f1051e0c587b5001a01a454a8147080f09ac15d83c306aa387c3f3863901ca0ccc4eb8c1905f10036034800d0f6a062c3a4868d092a0efc33283a70d9a1b2c39e873f1296264449c8a950992073c290842b0baa203c07f840706ca1ee47368285174a1e0c3b2440785a231c417981f7018205ec09c814d008e014c46a84070ea91b2e366868d0e92062c3da800d0cca0efc37b81cf0a421ec436587b98cca20f441d882f15a220640298bbd0fb2055c07187b90eb91ec629081cf0cca09ac6ad87b110b62164426898b1032014c5de87d91676038c3dcc203045201ac04a82468f630b746af4783808e038c52a477f8c6a18e442c46f78d9a062c3da80690dee200c40f8c3310391bde6ad880505ba18e41998c3f13ae27a43b446cd8d1a1d240c580690fbe14844bc87fb0fde1ff45bb840d0b0a191c5a146cb9cda0a145d28d430ec912660c38ba30c1e0c22034c7b5031601a41d386cb0dee1cf44a5843f132213240838889111a2204447830d0c8e1614716840d108a14dc45f410785b219744088b9b0cb62de438686cd067a02ac083430d8fce22244468881111e1e6c186872100761262365c35706d61b2c64e46f7874e01a43da818b07860f146fb82bb0dee1d9e3dc88268def06ac1d387b505b2197426486070d221e8c398839110220cf432d80ab0e1a1b3408346cb8fce209c199820b18720be407489b88cb70b6432e8cb318d101a63da818b0d1a01a439e873f1296264449c84c9074e10ac2ea815581a205522eac7e30f62216442a884d10b629c41868721093308a46fa442b8cca0b7431c842b12f21fbc3fe87fb042616145e384710e0d10ae24a83b9194a241446a8333180d0ee66528914874f00343c1415586ce252202cc42b0baa0164129827480d300343da806901a20d9c1e183c5035605543d1897512921e0a0aac2b7057a0d9c068800d0e9215643da84690c0e1a54348860f0cb60bcc38e84c9129614fc5618766828f1ff43fd8c330fc101a603483b906d60e9c0c5406983161f8c31c82dd07720dac3f0866502be00343a4868d077e051c10582bf163a01a44e286890bca09f46fd834f069205541dd406991ce009403443b98f6a0f0c15982bb028e062c15d83a799fe0b7431c8333187e2ad44eb89e90eb9051e0c586650e921f8c3f0820b0fba27145d287fa801b1ed45b383a7001a0ee439e873f0e8210fc4c889390efe051c1a98a1c828f031c50e865d05a62a3c58d84990d261a4419d833d0d9617bc0f4818f09be051c37b85828eff062c54a8a1d0992351432e86930a6e21b21dcc00d03160ee43bf8a4906a61ee64478c3311191dfe3da83b91ab62d9c196818b077e0f0c1598b331aea083c516824d0b0a37ca145cb1b05160cf21dcc00d16ce0e9c0c583b90efe312c70f43b9874e2d9c3da818b07860acc15d8a951a8a2ccc6228822801b2d9c19683a70f6a062c3a4868d092a0efc3328a95039e29f40068c3115820d9466583b919ca03045e48084801b0cb4006883b105e200c41e80531cc6289a3bfcd45147e2ada1d3cb670f6a0e9c3bf873d0e7e264449c84c9143a197434985370f723574436c85510b6213408a8b588f730cb434683bf15ce1ee44688905045e1e6a3bfcb67065a062c1d3877f0f6a1d241df83c305660aec5998d75041e251c126886d1be51dfe0af8357156e327419382db0c721dfa236c2b508d9001e21b800690db19244364421890e1082231c64908c5348631d8d209a7319246f1486785c6219a686c6451a1932761df8c9c9483192c5204b978cbe2e5a26dc45108a61a1a236c36d08d9040608084da800f01ec0034ced85ca33b24c7c2dd131d1bee31f86fa8843186c21044638652381a047c463011d2b9e1938ae680d310e403449818716) (ReplayFast.packedGroup 6 0x121c2a389e1047a0c341bc837b05760f040d8812b0ba606a41bd864317d6151c2578a950a36348c239840703be1df44ba89490b432e9c42644078cd619a43338cf911190f06243854713c208f407f8643095e0f2439e873f0e86252c4aa86df0ba619dc5f3860f0c9e13d418586ad044217b4203860b08e615dc0ca811b002202dc2198350861b121c31f8c67061a0d360d88a94861b151c572873f12aa18fc24386431b320aec2e9867717ce193c27a84f3117e30dc16f8b2d1bca24520efc37907820d320d6c1ad03be135448841df835a048c51881ad03be048c50641df835a1114091848703be28f426a89e71072215c15d85d313de16fc33d4129861a04a40958a00861b0c341e281271a35077e0d68445024613544f3883914d6168415d830318820f240ef837916de2b047028e3e8b43121c39f89550b42222c32b86790b7f13d4492890c8b43121c3218d9905ba188448641e985ba200c3198ac10402354c0a68e05069e0eac4e641df89aa222a0d6c445035a20fc43c81e910ba077c243854713c203fc614837906f6332c53241e9835a11141df81230b42077e2678908835b11140ef8717147a17f42df812591be133c0db81ad077e1f2465888e1116a21544f7812503d20e0432948df877e048c2678977196221542e983c917ce2414483873f09ea24e462a48c7918e07ec62c4717888a077c27f85fd899e20da27fc4ff0b7f133c43844ff89fe133c16e8303111113fe09184cf12ee1f2c310890487370b641bd8afc855f0e0415a8c4083bf0efc09185a1147a077c4128823055e0de41bd8a650cd6209a157c547090e278407f899f061a200c0d4851b0735077e09184ff03be06a41cd84f50ba619ea0efc3bf0a8e121c3218d990576174c5f3867709ea193c1cd81df14ca1a8c157893289ff048c3cb87450b7e146c27f45bf8a8e121c4f0839b035206541e2811b06f202b45438a648b43151c24389e10c8636645f5863f18ce16840ef816b0cce2994351894503420abc04241df8a8e121c4f0839b0aea06540ef45a18a8e190c33582dd14ca1a8c31983ab0b7e16842fe44ff8f2e1d1454a81b115c9111626983bf11fe13fc35f84d3088a21bc6cd84d30a8e2f4c5ae88fc888b134c41a836d11621f1446e83bf0246135447c8caf0606133c47b88df10a627bc0f4873f1272252464b812b024e111461541e986060db46fb8d5b07922c541c181b71392315c38b81e893df1e5c3a28975079204ac4a448df89a60c0c44382dd0cd6151c46f8bd315ea23f246fc5470c86134c5e988fb11fa18f42c28adf0bea08a4210863289ff134c6cd89ef09a623fc41a88b10f8a237446f8853174613fc47c4ba38a8e23f44678b5d845e2b7a46fc9ef09a623fc41a836d064a368c443865711be23e45d18d4a91bf134c47f832505b62fc46d188870cae20d41b683bf0a8e2d7465785d306f2237c33b4ba385b6134c3cb874517720de45d14da385b6191433583a90d4a0c64659834893df134c26a89ef11f1366e26788f693df134c09184cf17a623dc4f788fc9b2f03246b54ce38a26338a529c0630062294c12d82869b1f12240834d7b8bb61f3a51fc20d147d06ee10781ba963b082c31f866b05ba2c7468f8ccc9aeb03244a448079932201c1224b2786f62c9c4ab8e7c9ad72c3c4af895c83bf027c0ef4bb188b617aa55ec5250a263702463c8c71ad513fe1b685d3057616c455e873f0c1e195449c895505e6032c27f44458ba60db42698be70792111439f829d0e2a24e44aa86770b9a183c32a82f31572142406580c303f2112c3638bb104e911165f383c90e7e1d0c4aa86df0cee17343058655088a142227fcc6f0cee19ec30784ff0e9a35ae17980c3182535a60f381fc9a5f13d462446538e7e24e462b425389ea34ba092cc291ab6049468d41e998de174c33d86770ca6112c13a827703d2094a62bcb0103f2315a136c65706da1cac4a5873512aa1cf41364c57960207ec62b4c299852356a186cc290789066e31c82e306960c340cd4d67842624326afc5431acd28fe0428933058e28fa6aec17f012605ea6a9ce2906da2dfa6a1c48d0a9a130269ec4e90aad34d648d863910b52eee48a863d10b51dfe3bf8bbb10b934c642a8639121134be4ab867a979f2f3c1e24a678c86299c2a3839b032e377c15783b290c30b44169886099ff065c1d9495992b219da669c2db19a533d65bf82fa99a7082c69746bd8ab21af2410c20104221d92021c3fd0085170e2e182a90bf9041e2218013020d0a2e410851f1221066e0cd828a9997197c3358890979f2a0439f46538caa194c5e7450391c2140a34cc5d30d312f3e4d28c4f179d26a627689a8998703bc69a45d784160c02281c8b50f92269202dc5030bad006613a82730032016a659c5c3180511de037829d08ed175e2eb867a993b140c6a94b998caa2e62112c22503e92b9e3368ae698f319b467a4c5d82fe05ec03380611c912c7e1b78b1e94db39d41b68a6c985b30b42cb4c4b850a1daa622c2e90a1e00543368c3984c20d22618cc131833034c0fd82f698271b1c46381f91571302610183ea980f0ccc6044ba790b6103442a4b1f86ce21724ecc49911f5056e1938d971a8a18e44ec89fd163e27a407487c7051604440ad4ba3892623f2310c3f90c76084c2cd8bed0c42189c2c48e0c96f3))) (q (q (ReplayFast.packedGroup 6 0x134c3fe832705b6308461f8d0d071e1dac1138c989853129c254850b1b7d308648e88a5168a301e24c88fc968b0b6c3eb896d91ae188448a47ab89520fe448a47478f561c2626a87fc871f30fc100876a84db23b446087d505b20dec1ac8657052e19d42c184d104da134c3cb890f107a1ff44b6838f103d19d632b835906f60b642c187970cf219dc22482970e56252c39a873d067a0cec1e284dd0b6615840b08508852f195c1ac85830f2e19dc33c844906f60b6418386130e7a10fc19e833b09ba0a5c0f585b30e8e1c2411146138cae0d6433b86091ac1160e1bd82d90e8a1cc41c88d61078a0c1c19d880d052602346418c88871f0d640918c0710b6126448e865705b223b446084c9120e235c2a386eb122a083c18e876b03ca16242c18731168a0e3a2c1c6570f2e2c3c5cc86750b9a125c21885830c25301e3fe8c0711ad302647e8bff89a61ff206ec2f905f60b7c06e4971867a25c433b42d7922a0b5c46b4bd192360dcc1ba835f1b1a20f440f888f03aa146c142898b0ed6037c61a498b80c6262a5e7c4cf120d2f0e46f817c8e2f193c3148617127a1e4c38b867889cb13944478ba10baa18a430b86270b2a116c5dc44e589ca0ffc31486170c4e128c5d1c45b0b2913965d184e51b722efe66488d689cb18a42728bb9924a235a5d1c64f0c52185c2e585bb0cee36e43cb84e512ea257406084a6974319bc3368db8970b39645aec3f91bdd015e02b8274967f2ddc202878900152cde1fc88d6965b178c2ed82ab00161b8c3b542ab85562efa58bc28507520b8c5d08e0516e236da3a9c6790ea619da58ac7d711ae245410780be96231354267890f120e28166d488d69397134c47e82ef1396207c4e2888f140a0e1443b8b0385c618ec09184cf120e235c325848718920fe453b85170a16371a502c1b10192134c47e8bcf099e13d44838c4911ad272e26988fd07e7133c4838b3d11ad0ede29283f318c90b5e1fc8b108187030c16b413d80a60cb43258115076e28144e5813c80b731bc02d8b990e992aa624684bd15521534027419f89da067a57ec2d30cba15c257bc48f021e130a57ac5010a0d2b961f083d903ae27fa56fc15102fe3174031892688db11b43fe40038536006c1c5881118d2283c34880a703ce000a2e1c6430a8e0d242e186ac958327ac57b49a59bee35340d98383139106ce2e684fb1a9a269462781b294db185458b412f825e02b45ff4a6b90c20bc251ec3fb07e636ea510c0bf1cce2ab410183e893db21741b1880483db07b42d349cd91ea27344f685190c6e2464492862d14f217642ef84428333146431b8a21149e11e42518c37033127b628c86370d5e1a124eec62d0b1e2de24e6c519091224944e686af1231273628c86371785110e22180150016004c1f383eb0945266e3118106925b18a433186610956230c00584088fbf0e2c49647a78cba2f423cec38b140102be057834a8da3065c6c445d58cda27b2283c5d306ee19ea249c66d0c6511b64e689dd133627344ee87ff08da1f8c249851b0da21f7a249c7ef139a1e9c51e446d8baa27344ee846d0fbe03cc28d8a6a88db175416d846d06f2124a236c36f0ca217544e687f10fd61e9453686910f461e743a2895507860f1427d8565056606ac27a850714d611b4192822f048a03845bf4a6d939a0dbc32885d50bda2f5c1908a6b09ea35cc33c4a6b8c7e1e9c25383250a7527be32384870c660b7c45f45d58baa1f8c3fd89cd0f4e1fbc099879904120c824cdc7a70a321fec51887ee8bab1f944ee89cd0f4e266c3fb897713de175251ec7fb146316143cc8925155a080c69f45d585a227343ff8a310baa18ec3fd4a31870a252c4c8830909662cda2eac7ff139a17543fd49ef93de18b424587fb0f322ab460441998aea066469e49ef8a3224943fd499b93ba191c4cd840d0fdd266e4e684870fca0e144cb8c3d12e603fc4cd853718022e143ff49dd939a1a344f787e3146227743f28385141a191c2438997187a25cc0d1846f023613840f18011167e1ffc3288b1293bb1fbc4e6868d045e27745064a318fde103450649ef8fde273434687a70c7e28343238487081a28544b981a308de13ac27088bf16ce0b7c31949dd8c922772368c367139a13d428585190a2e1ffc6fd86510cf21fec4e68d730fde0e1466487e50b6e1b424e6c4990fe91a3e171868e871f0b641c88731060e0cec1108e5a857b185c30e839519f5063e1c7833d031e1a4a15bc2bd056e1b6a3bec77d1842327a4e4c4fb07860f140d58c4e9267096c160828c91bf31dc12a8d088f0306d41b583c88efb150c6ef438d86be330214dc38d06760a6c348471789ea128a371c5e30bb6004a015c02b1146080c3c080ad0166036c3f484cf114a225c50a889e8ca702bc0588c788b7f10dc22085e889ff14642514473844e003a203ccf702790f0637180f30c7e20645bb8d8f16050c3633c8657111908763cc8209043a0fa20f4c66909e506b61b9896b05e104ae243830c824b111409284d510e621a426788710c862fac2068876824b04ac2fe812b088a0db427f8124825711143218487025629b451e836d06de19ac31f81e8825711140d683bf02561afc3218beb105e103441e430d8c7e319a095c445035a0efc35f84870c8612bc091854717d6278411e830d025604a42d0412b8246) (ReplayFast.packedGroup 6 0x12c2c487c714dd05ae107863b0c86151c5f58411189235ec0b54125914a037442d8021121e2f4448d87fd13962474272812505c60ea41dc85c3120d0b5e1f9891b0cae037442d82d3181200844878bd10ffa117406080c905ae207a1f9c52d1811087e6048021121e037442d83f3043e2f4431b851918a9087e1f98021121e1f5c10f82c50a56223c1f083d903ba27fa295c0dd10b61ff4010890f07e6087c162852b103e032460484cf120e235c296891b122a34bc6b5452b83aa0f8210fcc0901ba216c3fe8021121e14ac06080c9103e075428d83f318121ff4010890f01ba1f5c26784a50afe15e448388d707f20fec20d854913d6087a295cc0901ba216c3fe8021121e14ac179893d099e1e4c48388d70a5a246c48a864f188e3122296c7fd16222452295c3f301ba216c16882d310ee223c1c983db01ba216c169888f05a221dc3fe8021121e1f5c4b08ce50c962f3a1f9cc0901ba216c3fe8021121e1ad4359891b17a22474328891507e6207c064845d05a20b4c43b8b03111d117606e885b0ffa0bcc49e84cf0f26241c61088d687e7302448a87fd00420fcc48742f586e632ea140c053022a2d5c4f98e00825719740014021922a008448d8b371cb214442918db90bb22efa010ce5901ba216c010888f166e13d4587879712ea278c0fb8280804304ac01088d709aa1ff426884cd122a23f448383f90c76039c5904021966e19cc2ac89a30a5e2ec406e885b004213543fe8b3709ea1f5c46b8281122a07dc1fc846118a50a0626a87fd0fae08d617a88d6825719cc26a87fd166e15643eb8281009e1174295845b0256268c2978bbb0bcd04ae59b845b04d61f5c1428c4b02562c5c6808e31046a0214163804d048d14ae140845d09aa1ff42ac804f04d61f5c2958c4b025634047188e45052114ae26a87fd11ae19cc59b85590fae14bc17ac0bf12290a0633984d50ffa0a0417a845d841e245217ac2c5066a2cdc2ac87d705220bd4144845d0a6209545d084e71c022aec3b8875917fa27fa140c2c509aa1ff419a80dd10b619cc0108b3709ea15642e5845b0cf62e8414082f50a62139c55d887705a2248a17ac2c5039a3554625864d05e90a0659b845b0ab21f5c140820f041a07fc2f385ad0ed6307c4d1402189aa1ff406e885b0a5a363448d8c4f166e0dd440f81cd06be223c1b9883d0c9a05dc2738e31050a05343b5802108b63302010c7d70de2193459b855914ce0a34148852b04aa008422880a3010914b659b852d0a463962296ccf709aa1ff459b80dd10b62e140af837106ba20f4447852d1b72144472c452d966e1564296825b0bba0cd416287dd051a009c0ff8b290ed6075c02680db05d604dc05a8c78970b207c26a87fd122a2e1446b4cf781ba216c59b88a506ce207c2938e58998336e42ed89148c9b0a143eb864c966f2cdc48a4cb5839a32c619a8b5a97e308346804b3789a223f459b84d111fa2fc42524c9f9cce235a644c1f71775320e609805a98b3014c19a824c97e32fc472c4c5787c20f6c16489fe98ab037442d868510161a1c5a6888f0bca0d6c41e4a419482241a627c0dd10b60d7c1b98375111e20f440f8c4b81ae038c6254bf18fae13543fe80db01d61dac48a8203177702fc46b4b758c6e1ed2533c2850fae157c29285130ed636e4031893293c70b4c1af82f09307052c611496d866a2b92491c0dd10b61e5c4ba82f103ee37cc12647ab8abe05ea3a3c3931a8d1c260238cb48c9b0184031806713fe1dac5d08c0488c318ec06080eb05ee258c49e85950f261182310c63713050f064ba8e90825720f43eb806300c2019c5ba8a69124503761e088fd13c62fc445283c111fa134c24c891d0ffa1eac06e891b0cca0bbc69a82dd02561abc4058d110d0614346dc85bd1cde0ccc4eb43c181ba246c3848621121d0e3e074830082571eac06e891b0cca0bbc69a8bf1114a0e3c16e8d050a421abc48e849911fa04ac32683c1122903763d582dd0fae03744b688fc8773133c3fe40dd97e2229424c891d09a61ff424a83b9121e19cc3d582dd05de1f5c19980dd02be132448a88d71776241c55a82130f36014c61f85470dd609343b5829f0b1225a4166859b178210ec1fa853281bb134c3fe833301b90ee61dc87fd09a623f4384c7090e8d0ee63d582dd07711c2619987088f57245444787ab121e31541778bf1114a0e3c43b826d1a6a246c62b891d0d5e313c3d5890f17e222941c78877111e09b462a8c5711fa299c55f4c5797e2301c4524a6792362fc41c7891d11ea1abc5334c5597e222941c7887704da246c310c9150a321f5c46b89250c6218823d5c2ef17e222941c78877111e09b469a84d5099a13443fe890711ae1eac47e49bb85c226ea5f8c32f17e1269e32e89a686c30d846a54c4f8a3a14345a68ceb1b7130ae2ec8db88c9f193c3288b45123a1acc5324c218cf234bc48a47ab890e03b43d54bf1922a084c48a89e505de2eec17c82fb0c5e0b84705876a80d30be417d862f00d12d3633186611b712d1632b8651111e0e6448e4b078c861a923a3c76d0c7e27a43b5821101ea0be206ec2ef1776207c06e8b070e8d2a261f083db073a27aa1c7c38f05b62bc448a4747969a24521c7c2ef17762d1447e84d30ffa0c9c6108747121e0b6c3eb8bf11a1a25a4026838f01b22a221c7cb4511fa)) (q (ReplayFast.packedGroup 6 0x12c0ed8281123a194403d805711fa1f5c1b0879712ea0cd40d6887714321e0c088804703bf04ec4fc80db0ed502fe010890f0086229402581db0502247402b88fd123604f41cb88af017e20f42e98a8d0f2e0cd44ba81ad10ee1e0c088804713f21daa0d6c0dd10b6012c3eb8235160102fe010890f0096010c45281db0ee1015e48d8021121e012c02188a503b6037442d800103be223c0d68253050224743288057107a298405f887707e2207a02bc021121e010c452804b03b6037442d8001035a094c140891d0ca201ec04182b3027a1f5c2e98a8d0f2e1c6c136881f029622b40be824f00ad0a06359854b0af1094e02188a50fae27aa0d6c021121e012c02188a503b60cd40d6891d0d662d420d6c021121e012c02188a503b6037442d87d701f620f42e9833504a61e5c4ba865104da207c3a383d710ee27fc168804d035909b602188a50096037442d83f10992290443b4253827a0084487804b008622940ed8677151a2d14393891c843f132446b8281120d077e0ef883d0cae037442d82d3027a0084487804b008622940ed83610f2e25d446b833500a62d940a041df81ba216c010890f0096010c45281db0fae23aa09ec021121e037442d813d12362f440ef88fc827b00844878043114a1ad409e41df8086037442d800106e60dd41af883d103e02fc447413d8096010c45283350042243c0ed80dd10b61f5c1f083db13d60b141cb883d06b6223a098c33515ca0f6c16589fe8217031c64140bf8042243c0258043114a076c625864d0301010e48a821f1236037442d8043111e195c16980bf103e1c1447e826d10ee012c46b813d021502fe021888f043e246c13688770042243c02581cf11ae014c085832d16ad010e10f891b05ae20f42e983bf0042243c02580bf039e037442d8d8d0fae245446b810b167a23f424c891d0a8e010c1bc8a691ab6094c21d40438042243c05f891511ae042c59e88fd09322474335804314c9042e0258413120e399c26488fc808719ac3ea80dd10b600840258123043e246c1df8d8d017e057c16b883d195a235c029890f122a174c0e780430216030407388fd026204fc196887712921c8c49e84c90dbe1d044838d5b055e0f2432185470706023c0ef41318096035c071876b04060ba43358053026210441248a35155e1d641a8410b8096014c010890f039e29540a0832d021610442098aaf02421094211807b0ade11e422e44118042243c02581cf0a8e35dc6dc851f08f20fd44bf410b8042243c0258e0f0172104c6af842508f236e2021c66b0042012c05f88d700a6243c3eb804301ae053470782eb14aa104c1a8810b084a097c5c54043887219ac010804b017e0b5c46b8053121e24540e7841114aa010c03d814b0226104c21284230ade11761fe806b02f1104602580e30ed60fce1748c38808710e43358021009602fc46b8053121e073c3eb8a5502820cb409080430c86151c3b586ad188a17e421d80848087012c010890f0fae010c02380850bf2245446b82150b0e0ff42cd84270c2a15ac35643b98706023a021c9150086235a16bc021121e012c05f81cf0fae312c1428c350ed6018c0c0851b0a1e147c47e84991742002c48e825b07e6159c16b83490c4a1ab42db83b887e702fc010890f0096073c6258285186a1dac03181810a3e146c47e8499123a143c005825b0fae0b5c37f83b9851e305c48a42d7817e0084487804b039e312c1428c350ed6018c0c0851b11fa126448e8e310fae0eac51f427385ae23f205fc81f01ba216c10f891b077e363402583b9107a02fc47e850501a22a04264873f120e356c28383790f2e2b844ba8d3310ed02fe40f83b9107a09cc02587d7122a235c1f98203017d09ce20883bf01ba216c10f8d8d1236012c010890f0fae13d428b8ba108ba21dc1718349049e174c15d85070f2e1c6c139823583ee08d222ec4f501ba216c10f891b122a0efc6c6804b11da23043eb87d50ba60aec28384e517ce1e5c1c08e2312ea235c68581f7017d10463eb837908222474534845d09ea037442d821f123613966ad89570a0d1176010890f0096076453d847d11ad104610f8ac512350ee640f82d711fa126448e866b07710fce025863b0e9225bc3b543b9877209fc0258021121e23f424c891d0992235c48386eb0b8624543b5862f0c3a083c56943b9843e246c06e885b077e363447688c10faa0b5c47e84990a0a034448e8a8107521cfc43b89a512be34ca16bcb1500950666010890f1282176428c8199124a12246dc421f8042243c16b821f077223f424c891d0c862afa1dcc61f0c2a36aa16bc04b0042243c357891d122a301c5028413193d087e10f89150042243c31a868311ea2d34603851d0d95087e010890f043e0b5c48a896718550b5e220877c843f0084487891d180e146448a85df0bb236e42448bb882d72c5441e404b80960fcc48d404b82d6012c06e833717fe23f442d87fd0042243c48a88d7099e18ec1fc8907090e2cf461b84a9160613d40608d6b111d05ae5ff88fd0096037442d87fd0042243c194887705a20fcc48d8bd1122a235c267863b07f2241c243864f0952030422e41258cae0d82025c91505ae223c10f88a507e6246c06e885b181200844878bd10ffa272c48e812511ae0084487816b0826083c31d87d707f22704503859f165a) (ReplayFast.packedGroup 6 0x1552085c2d106fa20e43958939157207ec0fb890d12aa0df41b988e511721f34085825314d223e21cbc81b0dae07441cb8395050a01844d2817717060d0400b820d154d269640d828506fa1b5c0e883bf1796251c42b80fb11f10b06129863284f70b04378827b0296269253dc3750a0a19ea538c35f12750e3e00f82df05c2005a10bc217071d29be2068af694d3281c4694a67911e279a532c5d90e8d298631b8a9116f129562ec8cc8949f013409f4a4585ae012c17286329483083c4864a3f8ad6243251ec64519ad2446332862086fb28841be89109473243451bc45d11a528d644788d286fb2434129837d1a2928ce469888f12190df648685d911a62a4444741ab86fa06ac1e24a318dae0d2a50dc6350bb2286a517c63519d5289e46086a6944323e45108b8c944b0ca41c982e30fa92886486858591a623e426485550b0a010c375807f15ee0ff41148016943f0cb43ea4a198c3a186401e822f065a0c6434e8078942b0cb41178b4e940b04440424a03845a02124ffc375164927e604e8084844b0ba412e822493df0b2c35549eb8022095c1428e6e9397121c0218632937f18fc6a44037806e2a22098c037026126f601b8c5692db00dc4b64461806e11824d2c037178524ce01b8932911f00dc44749a3806e2b7a46fc03711bd216e01b885a932b00dc51e41bf806e06fa3efc0370fbd1bde01b86f6931b00dc5104989806e2b92475c03711d5201e01b8806907b00dc41e4987806e317240ec03710391ff601b87fc917f00dc45f46bb806e1aea099c037026514ee01b853a8f7700dc3dd431f806e0c7a4bfc0371c0125a601b8df888c700dc231464f806e193a4b1c0371999170e01b85c292c300dc4f54671806e19c24adc03719bd250601b8cd0927f00dc6054937806e24fa497c03716c5249e01b8c76924700dc5f7491d806e305a399c0370e65163601b858c902700dc409491b806e249a378c0370de10f9e01b83e6887b00dc21e4915806e280a487c037125d0fae01b83ea858300dc1604435806e10d2456c0371159241e01b89bc81f700dc07d48fd806e2862360c0370d8123b601b8b4891af00dc53448c1806e2912436c03713291da601b89688dfb00dc51b46d7806e27fa0b3c03712c5021601b808482cb08a41404109806e1254497876914c638843dd4057806e022c3c283bf086a10f4497868d009e015c31b88c08117048c04584ff0f0d022e01b84d30f2221b43bd863f02460fac39d83e7099e289446b8c0b09521d54633876309ea03043b4865103620dbc33c87970e8a1b5c37e83c9078a05940b38295070a022c0848a03007e04b2436c2ef09a61e440918a2510da1d9246bc03707d60fa45128c81147123062ac8a91088521b601b892f07d618ec614886d01ed22de06488a586ea2522347cc6b098513fe01b878507ce0fac2698a250f2218dc27f40218d1e0082447ca31004121de5a5802083db07b4010485b93de008210ec21d004120f658e8020903f2b4401046a18d4200822b1c56300411ff65b38020831b063401047d799ba00821d3c3a700411f5657980208fa730cc0104133826600823e5cccf0041156e2ad80208f8f289c01047bf945e008218fc31f0041011602280208f332634010478397b600823beca7f00411dae66380208eb33824010442188420082300c60100411d1e51980208e4f348401047219b260082383cd2900411bae390802088c7118c010464f9a720082326ccab0041192654c80208c8f2e44010464196b200822fdcd83004117de6be80208beb35fc01045c3995200822d7cd1f004116b64c480208b57305401045a9959a00822d3cb130041169638380208b472d0c010459f98fe00822ccca1f0041163655280208b172f84010458597ba00822b7cba9004115ae5e380208a5f2f5c010452d95660082158c2b1004114ae49b802089cb2d7c01044c7959e008222ec799004110ee4c38020846708cc010422d845a0082209c5a3004108a61148020846308c4010440d881a0082208c5fb00410d862fa8020865717dc01042d78b1a0082117c22f00410a062d4802084e71694010426d8b160082129c585004108d61cc866b160d087e16e88b683bf0b141ee41ad866a0f6a0ccc6190c2a05ae2d58020827b16bc0104081898e008203fca71004101e62d38020807b1904010403b890e00e650a8020806f01e4040807f007226fc3df803d006e108c1fc87d2807300ec01c84c90f961efc06ec95b004102fe674802080af12643c8404b8c920082021c6470043008443b819902d623f402188a500961f5c10f4021833202fc06080dd02d623f4010890f0086229402b86b5027a012c0ed885b0fae132446b890700a604fc07f8113158228020ccc043114a0cd402540bf8086229402583350086229401080bf121d05ae010890f0086229402b86b50096076c28c88d7139a293c3468b4d0332245205fc04b03b637cc0a04057817e094c02b88fd008622940258021121e235c48a833518b2399c0298cb70406104c4da810f0ed502fe02b88fd0042243c0258043114a076c3eb807b017e21dc1958a19022216640ef40bf80ae23f4010890f017e146c40f84f501ba216c48d804b0fae0b440b5883d0a0e1e5c48a897519122ae20b5c05704e502fe02b88fd009605ac05f888f123600844878043114a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2634291851114ca004a234c8cb1132100400b88e9111e134446e440191d2232c20086af08d1100647488cb080211a647984690a32223a234c49911b91006474825311961a344b3852b139a237426987f10ed21ccc28684c911c210342968c9087a70054009800b0e750f0635a88cb00a60cd40ed868b0b0a21ac4da8141026220c407f80c111060d6c3ce43978c5219843318a608727010c206816a871f0dcc545437d870a11a2158c5dd0ef90a3e13985a30b6e1d1a137c2850d7620720f0c38b0ac5067607886291926149420084aa832311b43f4416787f2059a0b4c653123a35ea08cc3591ac101161b4849a807f0b1c15f8084802f2434469837d002e206c01f888b0cae011408c88a1041e05a442b82d30e0a0f020b4c045041e343c1978bd50c7a2edc1c74101858a254a01fc119114200fc42b82dd15e2243201fc03f02322894450403f820204644508045058a0df4339803f12da25fc1e782550562104435b403f820221cc1be801710360dd43fc80c905a206a426989e7141a23e42438039081a03fc0ca871f03c200fc653410182322284022801710360b141be88b90f9a05a44b68b7b07ba1fe4489837907261b5c0648873010e04020b4c37d002e206c1ba81191142011416280fb11f205a43b883d70ff20ca4064887312920b4438e8a0d13ce252c24380430072103407f823d0d1e0c2c17582210696189c0b541718086103461e4169823222841be86730e1d040632883751292280438e893d13221e4c349869109f619dc0c888c4802f011408c88a102be04044458285002e05a40b8885682d301145e58d0e802f0114142892711be05340b48bf1002d05c61be8045050a228416280fb11f2251c0938017041a018c4c5828704b62af2093c14d0f550406022811911420b140b8812707ba249c0808913033a190c11684110f3224320cec26f1415040608c88a102e20114093895b065e215c4978873058a0f74493826f0ff20df445c88e507160d7c0808903045a243403f89e6824f0114520837d033a0e5c42b8379023222840228171125e21cc16c826f0ff20b1414485cb14e21e343cb894b12ea0c24093895c833b0de408c88a1008a05c4497887305b20df432b82c5049e0a9c49383e1065e215c1af833b0e6e24f44ae80c1033905c602281191142057c0b888571a1e0cbc1474397808a0464450832f1a1e057c147cbcb13ca24320b8c045023222841628171051e0f3c0ce428f85a60df41af826f0ff20e5c538879712ea2c1447c828f12190e5e13787f9008a172c1cb80cd11f224341dec20f0c7615aa1cbc17106fa09bc022811911420b146b584f5072e0f5c0bd8329047a03ec50689e7007623e21cbc0450232228416285cb124e0f4c486820f05120a94122417186fa011408c88a1058a03044ae8d6b127a13d43c98a710b960e5c0b88a4105210e5e1be826f008a046445082c501f628344f388f918922432137c045023222840af82c506fa1c941378d5510ae0de41cb888b0cae0d7c169819d018238f44ae81ff0e3a24f421f879306761ca4538419d85a60df41af865706f2011413588b90f9a0ef403088c111fa244c439800309ea05ec0a1819d12e20cf404285cb0e6e0a9c49e828903ee278a001c2d306be195c5878d6b0f1e1e344a5843f1322000a1dec2d306be195c0c0817709ea0ef233acd5d0dfa05ea0c2c657158e25c44ac8185056d046637781188937195c2c182970cea1e5c39586791272126c4ae4119921a046443f87f8900f18f42b546ef94820112307c2e71a750466486811909a623e4147c8d30c76011410783f90b3635ec3168589157a251c255412d84b6176c14741199036201c42b80c906fa0dbc47288b90f9a0464439899f12920e0c1c0893d0e821e4c0d94119808a08bc096860f14820462307c4d311f218ec486412d8246283406e89e6823308bc091804501fe04b401f8247058e0afc08c8a0c825b206c403885701920df41b78b6f0e3e04b430786ef12aa20f433b480789a623e41df8045041618fc4038a1d10e60b6c192804b045e20e455a82d719d92876403891309a623e431f804504160df440d836f16de310c41ec5cb147d201e1be84d311f2011447288b90f9a00f441e888b100e19d44394807807a011410582db064a08bc66c880684e30b7c100832f05fd011613880451ace215a41cc63f143a0bfa138c8d3121a117413843c188ba23e209ec5ed0279042e1148b4e809f075c5e4404582160f040228873009e234c2c2c05308c501161e0810b10e616140868045121a02fc3e38053081d161648683c10216193c4394045921a011446943c190722e3447c89e7141a0df41b985850ba60f044864585890e0df41b9890d07f218ec25480c105ee07dc22e455592ea2c02138c58504e1042e08587f906fa20e42e982d106e624341e08b01160a07dc51c88f887830df43fc893d0f2619ec26984f514ce23e2085c90d1072042c1e088390aaa28d42c2487f946e16122aac37d0ba60dcc27a80010cf623e43cb8975160207dc51b43c186fa174c1bc83730ce60efc35f804f04a6180401e855509ea21fc33d8dc10f2e0f045b6455594662882085c839021615543f649a5866a2cc22aac22106fa0dcc2e989a5160224f43c9867b09ea2434469807f111e15524d2c22103ee2434469807f08ba) (ReplayFast.packedGroup 6 0xd3c03e86c1012e01ac1328c0303de091a035c85311fe18e4035400981de20d41aa888706da23fc332836510a60b7431c800900d710e42208ae70d1213c447d400981de20d41aa888706da23fc332836510a60b741a782a70c720994601846b001207bc3da845f00d60254048824681df0efc0778285051a214c1b48ddd0cca175c63c834f0a5209540b983b500c605d403080670f2202143e181a5191d05ce332826b02e635c21dac7d9076a05f22ebc28505d61e4473488fa8a5331e44c38515076b14a43e0428d81de0a1416e8aff0f3a175a102c63513b103be1df88871bb60d6442988ff13620a340778aff1612081456a832504d60efc1da865f1ae10a361df88930f421e446a880631986145429486d102ee0b6c3e083b30d821774153828c8f430b8457788fa8baf26c42eb479d86da20d41ac888706d2214c69b88fa8dcb094c109863d0f361b94565476983aa0f723a9c2a701091d4632185470d4d1d361ba85010f1d19d64de83d903ba1b5a2aac04b0aa912fe33781510ce908ce286851d09d107ce08a807f081a12fc11981f2895b0fe428d8c6487db03b431f833107da05046ff84ac8e77122428589248e670b6c02586328e53190c392c66713591c7e0388b771032004a33ec043090e0f0212cc2590bba0a22281c7fd10b513c6429863d0f820b740b68213060105b60b68afe896b01c431a8db50a32286c08342d78d8e01da038c07105ae140c31a86610cc623d4274856f112d01c647a82d709e212d403882130932214a038c8f509e212d433281f70cfa0dfc1a98a8f093224f43a0820f195e0f0a022c0710089061603881848e1f01c43a9458380e2160a14bc071052d0ade03882b680b701c402d41b380e206ca329c0710ca5173e03885ce8e0f01c44a146f980e231420d7c071035d1b6e03886da8ddf01c462f46cb80e21be2284c0710a1110c603884308d9301c436446bb80e22bea35bc0710e9901de03880768d6b01c4542468b80e2225233ec499110d14e60ed857885af0b5c29c45f7817e08bc576840e8aab08bc3cc45398a0613c433186610c4e18d400980150dee165216bc503096a189c16b8c7d07ea233a16bc50309a211a416b45038cbe198c330861f0bbe19f4009801500160fa42fb44f18c4e18d456e86630cc2189c31a8013002a002c277c3e70b3513a644d8013002a002c02b44b58cc2198c6df86270c6a31f433e86ca885f13a46bc442d89de13c4319415d89e2057220ec2cb19422594126401788fa077400b407180e223a203ac40d083901c6465807111ba01d426987f080eb01d4470807109922372214c2130a7907ce2a480851bce11f42124075808601fc53782290dd60ff439d4073845e1e6a038c8e911960fe40f9842f085a10a403a807300e2133426a85030dd61fc2233c68d0d711196243853883e723a40f9884f11960f4e109845c83e707cc477842f085a10a403a807300e2232c5e2888f04a6117453c8aad09ea145c285851b03ee083c10183d30f5220c439d85bb0a0e122c39387970aaa21aa1fbc25314f10f0620684bc86fb15e404f857485af1474343421d842203a459141f3919607cc1e0884e83e707cc345889908ce1194021803d00962384479886b06fa0e1426487a30f4223743988751096a1adc3f841f387ee1aec46e86b507ee1aec46e868b113203cc07a80e100ae07cc10e88e883e70b5c233870702d621ac11081f31302263c44146bf83c6129c23785188d771a2c24c88988d670b5c114839287ef1acc46e84d30fe223cc217842d085201d403980710d761afc17082df0e7601242648503081a12f429684230a9a0fdc1e946bf91e61acc46e86bb0cbe18e4319825311d11aee217842d085201d403980710992140c206848d0a5a0f4c24d88e88d671acc35bc0ed0d6b04cc47446b3885e10b4214807500e601c43f884d50a32223c5e246af872e1a3e28c868483e307c437b468b8782213c31c842f085a10a403a807300e22f14578821314ba094c1708ad30e75196e0ed857e8ca70dbc4e444778716196a14ac29508ed0a6e32e829a831f19740c7419b877e23aa0adc15b033506ae1ab81aa809f0cd4027458583ae27ba01bc329006d15662898bcc8a631564298457d8ab21afa241c559090511fe2ac847e88df156423745538ab2154a00bc57d002d15de2bb80168af715ec00b45798af2005a2bac575002d15fe2bf801683b3076400b41dd83ba005a0e1c1c3002d071e0e380168393072400b45418a82005a287c50f002d143628680168a17142c00b41db83b6005a23ec47d002d15a62b480168a93152400b456d8ada005a2a5c54b002d15162a280168a87150c00b45478a8e005a2b3c567002d145e28b80168a3f147c00b451d8a3a005a23cc479002d146e28d8016839f073c00b41d383a6005a290c521002d146628c80168ac71abc00b45258d66005a0eac1d5002d11a635a80168877116c60d4401881a14b21e0c8cb11d20f04200888f11b9100620088cb11d2126c1e08b7707a6198c31a84d1002e1ad434243c1919623a424d840108d223742b183d3087623cc26987f1078214922b1c8cb11d211a446e850d0a4b134400b449b8c6a177c2b744698c6a094c22e83f9155a148c288820314ca004c39d440191d218d412988cb1132100400b84d50fe211a426888dd07f2)) (q (ReplayFast.packedGroup 6 0x1c4c4134899866a2262450c3610d5922660e680e70282014c41748318c6a20c244ac70b00ed222e2c482e90c65220e2448541120e08f44fb487f85be276a439c61d182120f628b850b10651f1e2f98cee89cb20bc272883a80d318f403447258c7a20242b5461f80e231d22c8c0710581113607f8080822f11344178117073b08bc1ce4463890e20f2226c117009608bc41d83290f060c62132c2e51b5d0906234868e831b133c26a88370a4a1d4208bc83b10e62e5441a87e1022e121c2fe411790e62e5441a863b089a0b8c42d81170d1a11340c683a50bfe15520c6c873172a20d431d844d05c60904313861f0cde1754419822f031a1d1c2cd88c3015a16a2120c873172a1c9c41a411790e62e5441a863b0fc211341718829108219141d4866b0f8e21fc10a808b09162ed439285910692300c13282a911c6020c1208a3d022e3314231856690ff11344398b95106a2104335872710e62e5441a862d140e20ba3e3c63b0b12080c5da8a07090e1f1a43bc2150eb9219e196804b045e183c43385a919311136226883510e62e52226c44d0fc221ce41d87c3105d113622684d50a3220ec2678837189220ba226c44d107e21cc4178827107617f41fc8487189212a427a80c11ad521ce31d883a90d7121c24586230c7e0b6c192894105fe03b44d08962907308245f1444d889a20d441c882290b7012c2494839864a18fc4f48839133911364118b95089a0c9c16d89d719e9215e293881c858318d4160483d881a00e441e8972892709b4249484f905e04ce0798133107520f60d1846e90731db407a875c906301c434186850a2a206e2ec8d2c902f03a43ae48078a222a7a3fcc95f0cf51fc60e7851b0af11f366c08da7094d171e2c785c70c650e76194839d11fa258459c476b885a13ca3acc5630d090c462ef85d900250456117804b065a3434476862f062e21dc50240058ed60cb43e687590ed604541968311000a39323e6c22f15911d663b581150eb10e9e16d83a68f8f103c05f476b920a1f0c468458d8cba0dfc5d742bf857e3902124c22704020922270c053027d118e2708552863f00b449141d9863e0cb4231804d0ed616320e3c1d9038e02123e1c0530a79158624583ea80b725542b0805a8d1f18dc34747ab88fa02123d4c47d11a90ad615c82b500ed1e8633580d7180a235c1d583ad03962e0a3cec3671ae91a8611085ed0d4119061c98641044203fc58c40dd81ba2352102c63704091e6e28c896e8ec70b0c4bf475384a62ab40b2843c804b05ec012817c815f02c4057474b842a2b4a39ac8530c762162386cc2f11a91c26350840e85930b846e5415385d628c40a980848513096c2ed863b0b0e04b4144859d05921eba368c91b1461004631f8011117d173e2e789010c7e246446d821307f2094c2cd464f84262e722e7c5cf09a620022ebc9610596052c51845cf923218f4214821311b61e6c129822915a61d8a2d9c94b052d10a631e8333085115860638c308a7f18dc28c86808847109422784228a530dbc1b68359102e20d44dc888683e7024444381f31202024442985290fea14fc1bc837b10de0cb450f878311f514fe1df87c51162233c47d805304a614f4295886f008a23fc51688351ab61cf439f894b12721fb44078a8f1636088407f81f7018204e4123809d059914a6048885306a614fc437837b025107ce443885306fe07cc294886f0a7f23ec46780bf081a366a294c353025107ce4ec82530fea14a432e837f06a61f1445888cf00a607cc47b853d10de01142c188ff0f4628b434988350966356c4a68c008a7b193c08687c683e7094c02181f3081a169c4374529899a060c47b89d9119e010c26fc253072629bc375822907fa1e4214fcd9b0fe9074e0e980848123233c14f88fb04a618f40488213076a05d42b5859b0fea115c26f89010a5201c457885d904661a12294c2530bd616dc2d28d9a89bf23ec31e82130ad6094c2cd8457076a1fd40ba84df1b3513c60388cea89bf10345e0852d0f810a7e47d88cf076a060a011c63d04a6084c2cd8023005a0ccc38486e50282321414f89f888d7173c67e43b584a618f4109833315a62d3c29e82290f210cee70b8886851b1474340420b91fa077401b41e185b2197423b833d0e1a137c3a5853e82db0cbc1ec83db03922582048c0910b9605b20b0c2d90cae0d641bd82970b061cac4a587970e6a1cf433c833b067a0f1422484dd0b6615840b08508832f0a441448093032d0246048816c832f065c3a9416d91f6082c4034091812223fc2f088fa812323ec048886f0c7a334a048c8cf11f6178c2ed87c1012205b40f087f5043205d465241e1843218f4443865702ea0a3433b84cf0f1a23dc12981e117822402146c35915e222720bac63d0c5e0b8416f8ad30f2105b631288fb02da32943fa416d8086366a04ac043081a2da2048c091113a0cbc16e8094812305b447f80910cc6274447d416d82da240447d86510c7a08644dc881706de334c2b58e3b10de172c3fa8385036225620b9c36f15d105b647d82dd0cd618f410c8d37119e00f412985af15a618cc059879081df07240ee8084812b2f5447d409191fe199447f89b10d0634442ee87c080d70e14094400982a22dc4337800900d61bf43ec406b801203bc41a836d06ca23fc429806b02ee0ed40b6817c80d7) (ReplayFast.packedGroup 6 0x209c2a4847908fa02146818832822f134c3f0802300ea20a408b882502be0fc41b18823104e0cc473782fb05fa07bc40b421f812a20d45ca821f1006008c03a882904a2209c1ae82f9104509460668075105208d64b687630261087e06687aa826701d441481cd12c20f8204ac0cd012a04cc52586370cc2198c11a41338046025409982ef197e209c10f86170cde19b411acd191065087e0118095022e01d4414889902660bbc65f8827019a121c10f825116e209841a4834b0c2a052c11e84c10bae0f743b4892708de0aa411a42518046025403a882911321f8409982ef197e209c06686d703a2135423e851b0afd087e011813305de18ac2118a4b197e209a04ac0cd0046200c21280950bfa208c1ba835d107e209c40582511c2d0256401848700460254413836306ba20fc41184610e2d02564018425043e0252212c0230c7e18dc4118375107d087e2438023022e1994337866d107e20cc1ba8bf90b66208a04ac803090e033403a8829092e208c2308425043e0d3c518809503ba11f400b857f107a341c2e2875d0c6612ec4dd409588c602542814497819a008c1ba883f101609443414425890e045c03a8829137e08f401c4261890e108c5b88d171a3220cc3368c05069209843ae44238c3a0ba41758d170eb90be631c82f8819b033421184d50fc1108e359840d008601d441486eb14de014c19a875d0dee108c2128ce1090506364b0824c819b01d441484690a4a1034021883f004601d4414883b04a601fc2d285a3045a32cc2db8725104632fc1ba8827100622b423e80510849008e08b8825031a20d4011882305a214e4389883f0ca220bc2648837019a252438e893d129626443c98565092e15c42c084e50b5a12dc320481b845a2692066c0cd105d1c4e08b88250046208c4178713019a2522389c71d129601d4414818d106a134426987e103b611a44178539022e209419a81310e26138229cc18d106a2e4c4208539107e23d44178075105214e441f86b1031a20d426887ac819b008c411818d106a01d441480c101a203344018cb50fc11eb62a38751002e230229cc0231046063441a80751052000426884d30a4a151c29c87e08047063441a84c9106e134c3f0882f008629bc41d80230d661d723d5c831107507ae03a882908d207ac038868285f327545bf82f88f4f076c0a042f980ea20a4198863905f20bec074887e831b0634417471780ea20a452e832f0eda1d72385c48702e2078c231468188d21aba2fec63108c221fa0c6c18d11c117be28b84a28b6703b40b844618c7e1182256c3f90e8d11861fd80f5095109462888250880303bc2bc857f0a961eaa0c6c82f080221040c6883f10760fe432f86370b3e00f422e8253103621dc2448c1d0f11063641d882f0802210408b882505a201d441483f9119607dc178893d0e2e1e4c25684f5161e19ec41385cb07322fa40c684610fc112b6492848b10ed1006200883f105e20ec1fc859f10361cec28884cd189220da231c04308c5100641d8117104a0b44417825308ba29e40fb85cb15420bc203ac075107506e62438043168101d64178075172a20d43f085ef0802200c28d81b8880301d45ca88350fc21a040dccc490bf901d62d981b9095a20d4264882f106e062c4208075080220ca03ac4ad106a132441b85ef105e11e41fa8074895b20bc2f7863b095a200c340892512de18b44c6468187f218ec2f785b30a2e20cc54d84f5037220fc1b78117104a172c33d879712ea237c22e8e91104517be2d981b909a220d431d84d5099a20bc3f0883707f2121c6248c2f0952059c0738ba30a6116ce220843703720efc2f58253105e29e441a8b95031613244208837007a103455441eb9036143430f41b98b6607ac24c88410372209c264883b106e20bc31a825310361d2c48d8bc08b6707ac24c88410372209c33285b30ac6237441d45b389a207aa23bc383061107ae41a883b03d6094c4178a790cfe223a0f5c83b0372209c33281eb0c6e1a0441785110a46332441941eb83d6094640d883a83d706e441386370cca30920dcc7ad1056045c41281b9085620fc19c81eb1c3e18e455b8a49107601c412888410eb213444624251867207ac55b8a49093223120f5c117104a06e41bd82d90e7a252c1838991087e16cc42087a70536283c2f781eb04a21c4438584768b67045c41281b91076094c3d6882b085620fc31a837b05b21cf44a5830704420c2407f803d11a616cc03c882f149a0d8441948d3807a16cc40d48cb88ba20ba2d9cd43105e20dc26684c90e7620d2215c5b30e7906e60dc8823085620ec1e9882e907303b41998b5a885720ec41a84c9106e2e5424c88410c8613442a386e1105e06e4411842b056620e465141b9822e20940dc883f10561eb402241b9822e20941bd88d3175a200c47288cb06a60f140dc87e1105e2d7441d48e591a6134441a48d391a6143428e8519106620d424c88411076158c471c661145d237631a868291a7234c42088dd105d238641188df87a620ea46ec499106a223c41d48d38ac6187c41d442b822e209408c883f0672358470f8a49156e10ac465c495118910ae41a842b17291d662908758918b23144174877840621da462c835026704cc411484f904623144278834918b075441184d30fc203941988b5a91732ef4071891a8e27))) (q (q (ReplayFast.packedGroup 6 0xb161628022859b09ac166426784d6099a033c0670045178e2f180228bcb179401142918522008a2f0c5e100450836106802283ff07fc011421b8436008a163c2c700450fb619780ed10721b1429d83ec8d8b084c409458f8b1e1b123a6c0f100ca27d239ac0ff0226203c4b08b808337066c011445588aa008a0e2c335010607144b4425584aa008a38fc487186e25bc6c083e68e2f134443784cd10e221a426a87130fc90a1e14380228e27014c20680430d6629bc54989148e1f0f9c25446598cb21d3a385caaf024201ec518426f84de008a377c1690fc51ba637883dc8da31fc40e7889d000215e209fc13f015a0502137c51b04dd059e31d862d185e059a340c09110a50aae15580228cc7242446c8c4911fd12d62b184b48c3f0be448245a3881a168a309c40d008605ac2d282210bda2fd2095c94b087e2644095413d929626446348691044204f21cec329073917162e2856308d20644400441f8a8215e21cec39d083d17162e287fa8bfb190c2a383610d4517d651180228b8b187c47185c48bdf18dc40345d7887e1e3430945c58a1a14746fd42198432008a2d9c63f139516865d2802285ab121c2458561081e16a416a43bd877a008a2c0c793036515c648d86328a731464344420f841e3162299c0f101be1d92272c2850a36262c3b280df19b5136e6f889950bdd0a2e287828a8977103448244b785a21d32012c66f03aa143c0a8817d004a0184368438f8ba60e3c55c4281881e0a02058c0b101ed081e103802287d30054005801307d112b62e983730ff22c0224bcbe513c5005e29286690a86005a235c4d30ff5118e1b68c6f0e1e195423586ee88bf1fdc26988f688ab01c44e84425841e008a145c4250a3a0a2a212c8f10a42205220fc7830fa9106631b885687b32134423841f099a0f641b684550f2e1d140b484c90fc6214c21285170a16214415d83030786211442c825306f212b44c682eb08311156423841f06da132442985d30cf613d4212c88f10b1108e37482b4883f21541ec804302d21f8c42c884d04a61d2c3598a6f0ef50f6642386730c2a186c39a818b10be0f6426485a1097a21521f9c5ed19dd0f6639a84d10a8e0cc6264885482d3135426784d310aa214c42681690a320cc21c6c6370a3230dc52b8397090e12f44cb8c3d0a821f3418f8a611356215a17cc6370a3230dc32185470ac625cc20a857482d321342698853099e215426a82f9108e05a442f85250f5a199c33488510a2e2b620b4c85d09a6214c2678855090e213426a865102d2216439d892509ea145c2b288510f1a161c4c885ac82d3134c42984cf10aa213426a8169108a0e344f6416990ba134c42984cf10aa121c42684d510b218ec1fc873b124a12a428d8517100a21441bb816900450ede243803902e208f4543887306950be626a84cf10aa134c429884d05f220141c6c51b06610be642684d310a6133c42a8331163e0e3442f885d09a6214c2678855090e135427a850b0a2e159442887970e8a05cc5758385108a210c171866d0c960be21c6c4d310a6133c42a884d09aa190c2a38ba712e50d7633588d70d590cc6624885885f326bc42c42e58bee08bc2fa428f84a60a3a152c66b07321a92132c4d30fc506d658f85010369098e1d58348836b06d45f34017802e289a0f5c33503d625fc1d082c307b107be1ed83e112620684150808483db10cc13182a500f107ae1ed83e1074625820e9c4870fbd070e5fb888c822f01c42908ba48143070c0e9409584ca149c04a8897014223540388b771032045c0f781e31b7d045e07389ce814311a40ea82411a4a07ac31486610cc603c406f80a11b41025613281ed012a228c1cb80950a4e1cec08b41ed84ca149c0f6838d114507b617c826506ba0edc0f686370a4e0cc20f6c3b701ce28ac0f684d515b507b606f80f10c4217a42dc85b70b7a243c172804b046207b40fa43b787f207bc078852716ba2ddc5cb8a2b00e218dc02582530b46326c6c782c086bb0994293835d071b2d74624892886bb09945cb84cd120a0c1452d870a8663295c17ec4cd12090be613282f90c6e346444f83b7099e1fa217cc3b70c6e3464494809484cb099412888fa84cb227423488cf099a060c47b8cb50d663882130c4cd11ed0946038861f1032238c6ca421f8c9609920f7c527167e2ddc31b878909561c7c00a83ea83d718dc293861f0d0e24b452541338cca01c4446411790322ddc44d40a18a4e1a1c31b84db1186117c2bd80df033e05f2011c023105d0266336851b03aa03c40bd818116d6052c0148085105a340a03ac66d07e5008e03a8837099a028441a8099107e008c41d83d310460dd440180cd8a36223a050c0751725026603a8837099a20ec31a81ea812b18dc3404075804601d441480cd012a20d410f883f09a2134c3f08117008610345378039097a044c2a0809901420dd4401833502650286419883f106a13440f788270cda01d441484d30fc2076c411884f06620b744d48533131228c4050857e83df008c03a882906c60d7c42788028133033404a8835043e20fc0218117081a12f401c80751052134426987e103b611e42bf800108aa208c20f83310131045e03a8829012a20d410f883f09a2134c3f081db019a008c318861b0c52123424787ad1082194408b8803109e00041c685790afe) (ReplayFast.packedGroup 6 0x38c70e800b001a12e631586250907154445041cf877e003401880e30c56189430e862f0dfe120c0e780cc8907276424c8552839f15440e7400d8c3a18c40068c2f11aa18c454b400d85c6038c018800d05d612e424188fa89730b8c006803105d6187431784b90aa71d2c46744b981c6120e26885470a960484264813900a62342006c00d04bf0b8c16e85e9077e06fc1ec82e90c621874128c0cd03170efc3fb818b185e1a0c38b8385158a23620c5c2bb03160efc47288ff0ba6349a00ec385158900362f480e3006222e470e800b0c621874091801d019a0034128817b16ee052c35f89d884a303341df85210a4e01f635e825113b10076071803111723874005862b0c5e15442be869b00fa00740c081770cfe0d142e4401d8062017400e808480fb038c018855111723874005857d0d36187431587590c5e01f4041825f0906154c2e4867f0bb2060425c88d48bd300c407186990bd10cfe19f86d6803b038c0d18e31003a04e237fc6310c3a30bc54b88d48d330cd444c46838a3620722f4c5e9112d15f6315861d0af917a630e862f0e96228a2bec6ff0d05154646b833f867e3352201c8471a56229a0e7c57d0d4d06fe031803101c605dc1a28e31008f00fc1068286806306fc4758047039a228c0188047039e06a415d84030d32245a201c6310c3a1c3447d4047806223a430e80e3008e085420182150bd615aa201c065080500c60e6861d0c5e00c4451874b112d00c630e88e90aa218ac344880303520b7416785e9103200c22f4c8e90aa2038c317800b02a205fc01380291c96187431588e90aa21a242f4880280630aec02380e30bd2019422b803103ee21641b28b2e900718ac30e88030f3e002a42ec5e30f810f6642183d910b923ae031882491d306fc31788e90c4a08b403c4825841a2092474c32b037d2396431849910dd157e0798a94897f157c25f48db890e33ca155c3f90e760aaa42fc5050a0d209e0e78a9484f3013409f8278805f21f40178c94900327fc54a479d89ea1404252865381ce2a522c0c56110390a863a08793036737dc6a681b30706194a137c79d133e24f41c183810e821602017c51b050a09bc40e856101e2018c41984a5014200bc150472781e2209a2e7c5dd00250336472880109a62464066890104a6236c2128a06819b240406685cf10be0b44393891f1b16174c474893d0f2619ec27a88ea8e4f2404393851911d7223c46d48e985e225240fb80c117da236a393c8e50e4d239e286841e86e30d941b848e59232236c12988a91202132448588e190f60ff437548a98c760fe4509898c90f7010c462437186e2025454a472789aa2002308c4cd00090336308880109aa033216ac0bf045e094c0258727155a0b52066c8db0c2221ec48c80cd11c20e7445448e1952a200448c85cf10be134c480845d03ee109415d8d12819b1844400891909a6033448047c38a362a52308c87b12321f0c46d460d838e050409d804d14091426308860d15160bca225c44b0a11237e1698657071d237603885270b41234e22a81178d7a045a465c1d51529231e1b18a108b1f0d8c49d43cf86f21b5c1e7880f01fe0cd4527425985be36ba11dc2590476163a461c6db06da01da3e3c5630a7d0c8631f81470b5e038607680e101ea022c190420f858a083a3b9c3990cd6149407786a711862dea381c7030ee606f403787c6918b014c3598a6f1229230e2a586f09133011c0a048938c72202a155c207055511de1018229048d118e31b853886db0db44634105820a11da0d7c1af08c521fe3ff887789a623fa42bcbd30fdd004e00a801290a324d443748299052275c41fc83f0ec9210623588fa8ce303d407086708027004c00586e981161e12153c0ed06410a8615382a1050d12fe25f884089cb18b40598e0b07d5116e22b845b0945008e3748022841f083c011426b89ca008a012c025004507b613581ec909f350401145bf84d616fa04ac26b01290afe15f8022822f045c0114147828e008a3d0c7a100451d6e3ad80228ceb19d401142898512008a12cc2590045211670180229083336c0114197832e008a222c26b088904b6096802285630ac4011427b84f6008a10bc217004520fe5c48022907b27ac011483b84d632ba01fc03f0045049e09380228203040401147218e42008a36ec6dd004520de5c78022906b28a4011455b8ab6008a2d7c5af00451df63be80228f7f1efc01141df83be008a419c98b004520c64de8022905f24cc01142bd857a008a415c9a3004511ce23980228dc71b8c011458f8b1e008a414c8930045209e5298022904b3404011455f8abe008a0ddc1bb0045208e6698022902f35ec0114815930e008a409cc790045201e1358cb28f631ec401148059656008a3e9c7d300451e7e3cf80228fbb1f7401148039a9e008a18ec31d0045003e00780228ff3307c01147f784d636123f8cdad00450a1614280228fc334dc011447b88f6008a13fc27f0045001e00380228e731ce4011415784d6055a3d5c26b18051e0e48e80228ee328ec01147698ee2008a378c6f1004503ee07d8022886709ac2194763966a008a3aec8e700451d3e4e9802280c3018401142838506008a13ec27d004501b6135806c84b7096c01145eb84d617aa2eec5dd0045176e2ed80228bd309ac2f4406380c6008a12bc2570045)) (q (ReplayFast.packedGroup 6 0x13d4285851b1a3a2a543368881118e1e5c3a2897515d62fdc44b86ef03a70c8c37d4017802e048c4348015019a2f4c26a846911b20a740e98a94853b185c243851b150e030407986ef04be220436688d484bf25743ef871c83a7135400b846911b20054066861717a6121c09188d503aa097c27a850b1a3a19b42e081a111021e340e9855510d1097e26a8bd3090e185c0918015002e11a446a81d502be236406680431b021b34440825d1a3a150426087cd127e082412f878d03a621a419182e484bf163c2e5856a84bb135400b846911b20054066825d04bd075628b8ab0802f185c5e9848709aa005c28b84a307fe235200bc015019a185c5e9848709aa048c00b8a8708ca030436680711102236414e8a9503aa207407985790dde150468e895d0b821c740e9852f10d10a7600b84d5053a34742a0837d090215d214ec15f002a033400b8bd3024609b412e825f05333754058c16d090e295c6c080b11395097e0918bd302be194424386170cda16ec23288810b1e097c37787cd17ee241c38e85371322180a12fcd8114ea24fa12ec26d17a61e5c4ba825d0c2e19b42dd8465110215ac5fb899284bb1e5c4ba8bd3024601d40b686ef17ee03244408949144a21a20b6c63f0a05005e5e98015019a135409184f50a16146428d8d1d11b22a541368651002e14dc2a4856903421e343cb899112ea1a4c1bc816d12c201d41ef8329065e21a46ba86ee834309b42b288c700ea19b4440401789aa2f4c2858d1d04da146c54a851911b213d40218487002a0334260801704ba06841ca825f110106860218bd3090e0684260425f8086231c3c681d304be21a212ec015019a23641368bd3090e1354091816d00ea15943c6879712ea0974167861d052b0a5437782dd0e6622043ef8868852b07d4179416d91b21354091866d1102231c3cb897517ee05b4377428f8452171a0d0c01504da010c09181a1010a046c12e866d1262097e18a80788237068418980b7023509760218bd3090e07c64d788d480eb0dd41b186ef11020b742d940178a1634742e085b711aa18ec4d7856b0e8e02dc0f8401589aa149403a8547002a2f4c00b825d0a16145c68e425d8a4a0df42bc88c101de104435440178cce17f200ac4d500ea151c32180150a4a134c12f80170c2e18a432f8667097a097427a83e90a2e147c47f8681110e365c54a425d8aea11e422187c080eb062c091897700ea223c0da4075824601d437784cf002a22240c584d509ea146c28c8a951b2e242203ac4cf024625dc0c583d31209005626a8525099e048c1cc866b0ea2062c4bb829511760a3c03a825d0802142c00a42958a4a19ac1cc87510c3a189431882e905d6005c3bc8d810a2e18046e1428f917600f429282a5055210cc3b940158a2e0052145c4cf031618ec482427b8a8e0f0212fc5250f59094631d892518920aac316848b108a1de20fac0c101921f0c52b41cf80861034296828e837f133c26a84d30246221c4468881111218ec39d83f9189213d428c851b0a2e224454a801306de06c42c385950b96176c15d8be6837b235435981b5899e24120cac917111e23620c5c4d31b350626429886f06e225220b7c54512f904be11481f4823f06540978a57023d031e3eb81650086103a03bc1c712d101be4ec88a280cb186c30a85491555017628c86370885016e0f9889c8083143428e8dc280331ffc2e982bb0fd61e943fb82ef00621cfc3ba8c4107920624020879712ea1c6c60c80c718261b6402d81b51ab201dc14c829d003211d4305405b80821e5c4ba8c190fd61e940638c130eae1c043c986d50e360aec018873f18820f240c487750ba6125402d81bd00ee141464b82990a12127413a84470529016e020879712ea30643f587a5018e304c3b7871b057600c439f83c90eea174c24c806f19de022413a85b50be5010615d87a50fd600c439f8c41079206243ba85d30932173433d8c9d173229ec364843109fa1c0a018c93900b5009e44f84c91139003617582e9001a187401386310d061e44264877907ce1bac3aa4029877e000413d80fa804f0bac174800d07ce18c430e84d10f223884254400d81c600c434c8041004e00a401888b901c63874005800d00ba238c451405d8c56189424186bc8083009c01480311172038c70e800b0c3a14844058b7708d2228a014c25f01c600c402e8553001a15640df80270c3a18c461782e90d06225c3a6800b067e18ac31286a70d5a10cc2fc847f068e22b40b78041005101760718031001a0174032802705ba100c19a818a835b057c14540658c6232e40c080650015017602e80310317038c44c405d81c600c400684b900ba0cd435c405d80620b74006802701c6017442388a7113a1344368405d867e06b2014c14107a2028a013c1cf004e143c28f800b077e0b8c16e81bf0aa20f6430e863105d2003401880e30c5618940c5857c804f0b8c16e83bf037e15441ec861d0c620ba40e78683001a00c407186250c5e32e40c08065004e00a402e800b0bd216742db835d04a117a63188cb903020194005862b0c4a27642bec4830199154630e863105d2073c341803101c618ac45c8e1d0a421d640058b7713b203320e7c03101c6073c2a885270aa720b401481808aa300c40e788b901c6387400583bf0aa203344ec86bd11c5154601881cf1172) (ReplayFast.packedGroup 6 0x1a445cd85ed0fa6155415d88e507860b6439e894b087e20440c7807483e3151c066412991ee21bc20680be811704a4091884106d2022a094c12310820dfc0f880cc81170efc045812910e9022e26a81b5037a235428d858b1b3a022a0f8c4d503df06d446a81eb8a8e19f2094c1291145070e32b873d0f1a0f141e1867914e20adc27b86b4831b134447d8131899a2354389890480cb009419a821d00ca2c8c10087650eda3992032c21d066a03643b2820102162352012c335077e26dc01283ed11f6087409880d90eca08044f484c9120a23540328053031904c61df89b7066a074a012c3bf136e21640e18131122e0dcc1af83750336223454a88fb004a09aa098c3bf136e0cd4234813107c222341ad82c483870efc4db81d9066a070c0ea868d122e11a409881ef09c223520eac8d503aa2a540e181e180a619440ec887510b20b4438288fb066a0efc0f089b712fe12dc161896a83c3014c0ec887505a20cd45ad813f018203ac3b282f3148624f416287931975075619a81cd11aa014c5ad8b5501ce23ec20584c90975070e0e180cc83a72d6c46a41c391aa07ac29284d111f6070c07580db0eca1334359890483870cd45ad83d50343206c4bf418180a608443b280d91bf905ce3158b0a82cb0b1414341538912142c253413d84ae0d3a095c1811529049e2e98373090a2a3208dcd0302a503ce2178a088163010c2d140ad821a1d92052c975118502662898a9480bb1d3c1628ad7050d00a629f85df0bb2017200bc6230c5a197409e4003909a00543f7800306e60cd417a878d0f2e252c4ba89490182005c46784d10992076c46887350275005e00a87ef05a20dcc17a879712ea0bc40fc81f71292006c060878d1296235431d8017087615ac24a80c10ce600543f788ab0f7a17ac22085870b6e2ab40148755014a0354367815f0ebe14c426b81db095e2a0c140402984521c240b240178c762944252874912de1eec52b86ed0b2e36fc20785b702c9000e42680150fde005c01488cf000624f43c9809903b607344004099802a1fbc19a8029119e000c49e87930e3a264421f894b013227fc2668a9511a21cd46314099858a0cd41688095110219d41e78768812b0e2c408818f0536269c03ac4b303c100a600a87ef09a2076c0cd400385a20bc40fb8949018222ac3de80291102000c27a8a5100ea04ac3c64075951a172c4ef88d480530b441788949003622ac3de802903ca0a1454a80c503f900a63f782d105e207dc03a894901821d5401481cd024d00a63f782d105e207dc03a875505d615844a480c10052235431d87f1094e347428584e7099a2324468407591aa18ec54b8405138d00a614488d4802f21341ba835f152a22040e682850052388446781270eaa361c0318ce3001620bc2ed88d4802b048c26a8bd312ee121c0ea809511b2005c27a850b0a36347454a8099112e005406680750dde03241ba8d6b0aca22043cb866d12ea22941798869059e192c0f8407583aa13545e980170a16347403a85870c76026444b832f04261b1424f859a80eb048c4bb80430132225c00a80cd09aa2f4c00b851b152a13d404a88d9024625dc24380750c7e128437780c906ea074c2b28e8510d101d603a8099112e005406684d517a6005c28d8a9503aa142c68e84f5012a23640918977090e0684249879712ea070c377832f0df619c4100828e80eb18ac30e82cf0c5e025446c8099112e005406684d517a6005c28d8a9503aa142c68e84f5024625dc243807503421e343cb89750529026626a8bd3002e146c54a81d50a16347427a809511b2048c4bb88d506de121c09180ad019a159404c879710d21d143258aeb11020b8c53b40ad8c76121c321854713c2199c394811b114102661b783850aca255c0b94017812a23640ea812312ee2f4c24380ad10d202c4066865101321bbc31f80f308ca22fc54a8017112e0e140d8836f12b2172c53a401797a6048c4bb80990dde02b400b816c813307545e984d5015a048c4bb809511b221a405880cd03d2225c0fa88811106347400b84870086082404c82e903e107d6243825f1baa07d2104c26d17a6025446c8123015a21a405880cd03d2225c4bb80170531026640e863b013210243aa80df094907a61b4806a8163048c0568869012a23640ea897717a6121c26a80150c86151c4f08897047a07a468e8667114205b41bc86ef06d204a2056cbd3024625dc05886ef0c7e075423280ad0412295c0918325044e3032058c09511b202b4091897717a6121c26a88d50c76162410f84a303ea1754440895d127a1e4c53885cb153902b65e98dd5024625dc32581d517a6121c26a846514ae360425188bf103a0c7c3aa86ef152a28242a38541019a34746f2885b04ba22044e28896812b13545e9812312ee075428c863708ca02542438d8114ae02c427f80ad120e15045bb8d1c816301c428c863702461624058409580e22f4c31b812312ee121c26984d50832296446e86ef012a0dc410f886900d604a406683790ac61d420eac12312ee2f4c24384d503aa2352079c63f01e6295a0eac63b03a9074e14e87ef09aa13d428585171a3a074c44b836f0aca1e5c3a28aeb0549074e3f784d50a16145c68e84f5053a074c152c88105c607c20e9c7ef118e1e5c4ba8bf70dde0b6c0e9429d8fde13543158a8717f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc0c587f500ea014c0e3886f0542029c396813901fe2abc4078379069502ce01e827a8163233c47d8009019a00f426a87f5099a23dc37583fd1189016e46780b111f601cc31a88ff0c7a214c3e288b1110e011443783bf00b60024066844514321fd2058c8fb00e618d400480cd007a11143fa84df11f601cc31e88530c6a002406684450fea219c43782d100a6094c29588ff00fa1874048803d11621f141df88f704c2071c41d807f0f3217b40588105016624f44a48b01018207dc0fc8139048e03fc166880f1632021c1c08895044502ce2e987410eee0a841e482af011e182a058c5d30e5e252c39686df0e7a0a843058d5b07920abc1dc407f8ba60b44110822900fe0de4053823f15062abc395872d06a21c544aa82a1049e173433b867b04ea195422540a7818238844a48a95127a0a82040c2d10e7a1cfc4a5893916762a0a03fcd5b129a1fb2039c09111f6002406688cf0102214c039807f04a600f416e863304321f8405384e5085a04f203fc009019a23ec04888cf0102214c340807300fe11141da87f480ff094c01e82dd0c661efc24d807f017a27f41a7869d00f2193c3d540738102214c467809111f6002406683bf110e01cc47f87bf093620ec03f88f701621cf44a58213076a05d43fa839b02060bea058c35500120334340856310a616c43c08d650fea2a546a2886e80ff094c5a3803d081a0b2429687910f82123412c4073910e020447d8253119e214c5a3809111621f1403e80b10f1a252c14b886f00e61ccc47b848f00fe08c43c84073899e01cc3fa40b18cae19dc09285cb0e49029e053821b040e1e44371856f0efa1f02053c56b102e2172040c8fb119e02441298009019a00f43a580d501021f0405387d70f2212442b880f8810323ec0408425102d020647d8009019a020447b80b3016213c2059c8cf11f6094c3a58009019a00f41b087d70f221554437852b010222c43e288ff088a098402287f5038e221c02982eb092602e4059813881ab23ec4678009019a126c2b783f50bc6114c22287f500a6109a053c009019a00f447d80a70b56233c129874b0a56020447b8091077e035448d8633085e124427185a90f22166c2d78417082a11dc166809d099a15da06ac009019a00f447d80a70b560d8446782530e9614ac04088f7077e221c02d80f90b521e442b5859b082e11dc06a886f19361314133827c81ab002406688b10f8a035207cc3bf00b6221c04088f7012223ec1298009019a00f445887c5092218cc17380d510dd029e00480cd06c2233c47d82530e96020447b8091007a22c43e283bf082608a4117879110de029c3e084910c660bac443805b01ab011447f80b1899a158a053c2530ade0fd42298c7b0b35020647d88cf0122094c00480cd007a0efc20685a50a5a1d2c3598791084218cc17580b700b61a6c0404091801203341df866b00b61a5c47d807111fe199c33487c1110e185c467856f0b96178c586883b0f2e1d146b1855510dd023612a826280eb00f4196822f022a183c03d804d0e7211cc3c8400991f6002403a808d03d2133c0948bd2811b0024339868d077e1ae4340407d86d214a4429407580ea11b200dc3850e8a25d43988aa3078a2524638880f0fda0234053801b030e0a4c0f382d680eb0efc00486730d1a1ae4340836903e61944433886f070a016430386090d22291c3f94059870a194455185731a4d00261df8075110e0164058883b0012214c1b2807d08da2764433886f070a253c55182210c0a1cf44678253129626441c9880f022e1a5203ec0b10012214c1b288fb099e2f4c0358128801323fc03a88871362056c71d846d11f6084c52f832510de002439e894b13222f4c0c582530c25002647f8075110e23ec1df807d136202445bb87b50bbe13a471d846d02b60b74058883b078e00241a640b1816201d444388ff00fa19941df88fb1ae2109406a8233058e06ec3d7812c816301d444388ff00fa19942908d70801301d444388ff00122dc41bc83c280fb23fc05883bf0d1a01f2058c075110e135423689d901622a5426a89d901f20efc34688ff00ea221c236816f0f021cf44c8805910a613342ae800511ee21bc1c2894f0d421a520b7c6bd1009056e47f8075110e19941bc838502b621ba081c32510dd016602c89d901f30acc47f8075110e0efc41d80d58d1a20143d884250fba1af411940b185ba329202cc8fb11fe01d444386650d1a0efc31a818f0bc2177c2ec87c104a6233c3a580b1123623dc10484cd046601644298213076a055c238830101f21e445b882250fae0eec311816e80b31a3403a888711fe199431a818f0bb2177c3e088cf04a61d2c48d820910de0e1405888f709b217842e588b10f8a0bbc1b884cf154607d439e873f0e8607ec0fc894b13221c5449c86df101e19640c4860b02061c1c06a85f10d8e1c4402c420984a6155402585ff085a0aa41d28350831f23fc31a8075110e19940c788530ad61f4c263859f119e07dc1b886f705d607d443781290aaa012c2578433058202f41a741f5987631c20c7c8ff0c6a01d444383bf0f6a38ec0c1809184260244119867f0f9d045e25988f680eb01d41aa8357152a0efc19c805b11fe23ec346811680eb0efc19c805b0d1a1af447f89d906fe01d43d1874507860aec3e9407593b20efc1bf865d170e) (ReplayFast.packedGroup 6 0x35a2041c50501a2001c0aa893d0da60f8c150407581422a52035c5430199011602284d30012048c00383bf09aa133c00a8083057601d403585d3011613d428d834d17cd022e447800880eb1cec1fc8519124a29b4316863114f212d42ec85df09d20332035c4d509a6002402280150246133c39d83f90c760bbc33189090a36145c46d81cf1919011626a84cf00ea01ac45e87d1008a2a542698009120a022c48b88d5011a029c066408d800e2b145d580b1070e0e243cb81b70149022e48284870a36223431b813308321a2422d82e90b7e11944ee89ca80d701d40228a9509a60024091800705de135426788d50a36241404580cd06fe01ac43a864b158a0654206838c8117133c48288d509aa134c053407589aa022c03a89168117134c0048123001a0e5c46a4075808a2a5426980090a36022c44682850a6602443b2806310662094050404589a600240918007008a01d4066806b09aa133c00a8905013e027404684eb0cf901d602284d30012048c05984d500e902ce26980090246197c006404589a6002402280b3019a1354267861f002902ce2698009008a18dc0af8123000e0bbc26a806b099e005428c8875120a30dc52b83fb0b1603da022c8bd0fa206c406484d3000e245c26a84cf002a241405380cd008a1e5c5468c6f09f6159422486b706da24f43a083c507920ae437c4045800e1d144ba83c507920bdc061838903f60112058cbab05762662053c1eb0011027e4828637122e22f43e8800704de21d43248014811b020c177808d0912142c2538d81013e03dc64785411209027e0de881c811b020c046809d152a36740de8580813b27144828875111a121c32582e30926136a046c51b0a2e2a5400989c504da241443a888d090e192c6cf40838e76020c046825080eb0054267807503de094439d808d8a2e33240094075802a01d40f780838bc6176c0094075886e110439d85e6801b003428880750106023426a84cf002a0be46b7408d80ea1354066800d0a2201d404185e1091218dc04681e30a6606d446a8a4502e102362f08511091218dc00382ef00d6133c3e688751ade150450b40838c422dd404640758bea0272006c00d00ea020c00985e5011a02761de87fa811b2a5426a87c7011a0332041c075001a2a5404180cd08da02364e281be810717743e384d50fde29543fd40758c6e016c00985dd0a72385c1df82b10d79016e31b85230eb5003631b808d0c41001e1b2836906ce2a54003800d00b618dc29380750cca2444041808d8f3e173a03ac075077e001c1b38a9506ca0d4c469888c80eb001c1b28367152a00341a98369199601d42f085dd0bca004c28a805b111a020e142882b01be03c421e40758c42016e00484d3006a1712006c00706ce2a541a98365001a01840e5808d0fb2016c21c85dd0eba1fe4488878313b20ac4066405b86ce2a5400681cb06ca01840038353011a1f6433283bf0106001c1b2835306ce2a54006808d0cca0da403a8a6301ce016a03ac367152a001c03a80350a4101d61b2835306ce2a54003800d011a199403a408d8396018403d808d18e61d8c0be80d701ce05740cf80350b42276406685630af100360038367152a0d4c1b283bf001a0234639809d019a234c10289d912f6039c35e81531ca61794442409d800e0d4c1b38a95001a0d940468c7306d2332c2d0888c811b19842ee8621001200d429084990d0e01f62b180cc801b001c1b38a9506ca0efc006807d106e177446b8911019a234c4ec407d86ce2a5400680070cca0d941df807d02a2052c042808d01070334102879f09d101f61b38a95001a001c3328365050a0da41df8c23069e1bf446b8255019a234c042820513b222bc53188330211001e1b38a9506d20d941df887d050a001c70a800d00fa020c04e881514c600d40d6409d850a05340a58787010a018c12a804681070a1470a8061009a1d8c0e582c702ee028c0a8845111e101f61df887d06ce2a54003800d06d20d9414284390882096c40987f902960272003c367152a0d941df887d050a0da443f849500fa02443c380630162001c6b6825b013e020c03d814b14fa0d1c0bb88d717e5027e1b283bf10fa0da443f849506ce001c6b6825b152a0a1403e8091013b1e1c0318046800f0d941b38a95077e21f4142836910fe01f4048878700c620cc0bf80b3012e027c04e80a7050a01f404887870162018c671825b068a0d0447880070e4d029e1b38a9506ca0efc43e828506d221fc03e80910f0e20cc059809d00c6029c14340b3850a21fc03e80910f0e018c0bf88330326209404240b18c2e0672053c36906ce2a541b283bf10fa0a1443f807d012208343c3409185d612fa03ec0f101be1e1a01ac4d1001100ce019803516321eca02dc00d011a1d8c02d40758b4222344208285001a02342d0888d1082003444688410f42016c3b280e30ec501ce1bd830680b7021446b8982808b32f415a400980fa2a54467805b11f601cc31e88530c6a23fc00480cd11621f1403a886f008a221c14280910f420c743c840918c361fd40c180b3051501d603a8649053d01f6467805b11f601cc31e88530c6a23fc30d8009019a22c43e280b100fa221c0598045031621bc03a87f480fb02c447d88cf00b601cc31e88530c6a23fc03e861b0c3a02441298009019a22c43e2852b0b5e)) (q (ReplayFast.packedGroup 6 0x7c433e40e580221fec0d8809f0a32245c02d836b0161027e04f80d989aa1fea04fc63f01da027c06c899d10e9036619980ed0c7e00442668b27120a223416e82ff027a08040c0409f922e14442918df1001a23d419980ed0c7e23541258053007a1c4c13689b3190a027a008c10d108218fc06c80e50602208408687fb108213543e18010821b03641998af900120ccc07284d1104e074a06cc0e5052a1fec19982df05c227c43b2405b81b218fc404805b01ca09a418082950ff5016e086888d01b2016c45e87d10366057443a41b38c7e208a0aec65706de10ac0d985830f2d043619080d99082016c45e87d101b222341ac810d10ea0dec21588d5078620241598ca2821b0efc0378841064e059c086815d0ec10436086815d877e01bc0db8841007e2cca086c3bf00de059c16d8841064e0c6c086883e81b3210406c86150c3603a61df806f0012134426488d501d224120a3c16503960a6205cc165039e02e2074c40d03e212f206cc2dd042e05743b280d9028d016e177877f0536016c42080e901b21d940aec3331069016e14d8917001a23d4177877f01da016c07087fb05be20d40ae8df1044e135403e429b85de1dfc14d87fb052a2024180429b85de1dfc199882881cb03942af88408533052c1a5429783e6258214ac63102460efc26980a1052a0b8416f86e908c2005214ac04502d10a4e17582e90ef507d6129803d0ad617ac0f5817504e60a2c207415b80c6038c09540b984aa0d2202bc91711b202e43ff8057099e2424206815b10ed079630d848f0e960faa0adc45d0472270205cc8d9122e027447f88e1119902a6029853d10f20cd410781db0f4e138409f80c101fe02a4110822916321e1c39580e31272355a054cb4f189a080c3c34057922e094c46c83931212133c3ff400d922e003446a403b85260962006c0b90076003442c89d90a320efc02281910ece02cc02b85af02b60304054415b93b214641df804503221d9c0598057000e16bc11482bb0c6e078c25384a50c4626543eb8bd9065607dc09981f510e902a615d83bf008a064400389d90ca602a449e87411ab62a8c1bc864710e902a66ab82f710ea07dc50a400d801a21644ec8519077e01140c887d1111a02cc3b3837f00ae356c0f2873d0e7e21ec21f8991127224142c68e330cb22a3c58d80a9096207ec0ad8afc801b27641cb85190fa221644468007001a0dfc32e82d301661d9c02b805303fe156c2cc82b310ea0f0c2c1873d0f46252c21f8094807702e401d846d008a216201dc2fd13b20efc01d840d00862aa20b6c10d074d02e605c88d481af0dac49040b9922e02e44ec80d7099a241438981a281af2764125846d09aa02e64ec863f0a320e5c06b816d01721cca0b6c9d9072e14640b68905052a133c2364295866603b402980b3080d0a4e22c812a851f000c434428b83e205bc104428983e205bc4b9428789a60642142c04d037b06fc0de80848503004c44d424982ce065c1034243807a189c0bb817507d209ca01dc03b049219f2113c637184d044619a81cd07c1003e1138053001e090c0888c870d820c5a13ec16f03e2261213dc1f10af109de030817c84eb14dc226426f8ca61f0c253426b8ca6295a131c975116d097e2e585d3084a165a12ec0990dd9096632987c30949095e4af88a484a3095c0848151069d068e243803b0cfa05c40d1821b83c6086a127c4c30493068c10d40498092038c0a040a380a211f403080a2847711f40514233881a05c425e85670ada05ea118c1f30109057e0af853081fb057c07e406d82be01b20acc15f02b105f60be8a9482f305e454a417b82f62a52112c5211529088e28f8a94843f143c54a41c183822a52030c0611529018e0318a9481c7038c54a40f181e22a520e8c1d1152907360e68a9481bf037c54a40e581ca2a52033c067152905460a88a948297052c54a414f829e2a520a6c14d1529087634686bc84371a3423742158d1a17fa108c68d0aad033635680cc84131a8c06642078d4e0332102c6a5019907ce2a580cc83df149406641eb86c203320f4c54f0199073e1d580cc83970eb406641bf874603320dec3a1019906ee1d780cc836f0ec406641af8a9a03320d6c411019906761cc80cc832f0e7c06641958d3e03320c7c69b0199061e1d480cc82ff1ac4066403d807a03320bbc669019905d633380cc82df190c06641678c8a03320b2c66b019903ce17380f280630dcc018415d83fe08ea0adc3e50de500be3fb802e82ab022c172413d8a761bea014c071005104ce196860c8023122c008412986661b92090c66f12a1045e4048164822b18f412c410985d220f2081c253168d03e6192824881ef1b040cb40e78c6e1aba06bc6190ff903560038c70817b07643db40b98c5221aa059c6370f3502ae0218a6e814f085473840a589320022050c0091139027e0908bfb16a502760b388a881230b44022800703f2356c39e873f129624e401883091c4a2522039c2d1008a001c1bd865700e61cf40e183c5101a061c39b872d061101ce32b837b05a2001c4a5843f00e60c240558a728113001c638893d0e8237dc3c987230e320b4402282bb1ab609dc5978383011206bc36d408d800e31c449e87930e3a10fc4a582d106f6195c24b8a73161a0c2426e85d10d95022e00280bf095e103a039c0730606) (ReplayFast.packedGroup 6 0x4442c800d122e001c1b981d5001a245c00e88a2801300243fd84d50ff621040088859008a228c3e188cb03de23542bf857908fa07cc0de896107b900260048131000e21d400480231146003448b86530f8621cc5438a5104b2209c24a801110b20dcc45e87d10576174c044830311aa07ec446803d0e26024403f837900f205ac065818f082a15da011c18d039a194c0f787c304b215fc19a804f16b6017a004c8fb1cca002407184c9120a21ec46a4009801223ec008885910ea0b440068917000e22f43e8882700621324395890511aa2a0c0b780e90c5a0e4a004c01110b2003448b800706e6008a003c009000e13540d5402583aa1fea011c1d51145002647d84d1000f00340118025077e119c0088859004a01143fd80090ca61f0c43984950072223441380230076001c0b38047865a2f24436400790ea0dec003403b8022216402287fb104e0de40ca8577000e06dc0dd8085013604e41878140800f004442c82d3000e01140068917117a1f4443a81610309002601c888d004a030c00440398022216401280450ff6209c01c87c300e500e60088859004a01143fd83bf00de02ac02340258046228c46580e111f600ec012803910ea0b145cf4025804a228a039c653150e21cc069403b81c223ec3e1800d122e008c45181ef0ca2232c008885906f20f34046888d05a60d7c01d803910ea01cc47e40398ff60c142678905090e010c46a8039047a08ca01dc7c30ca6096401d8141027605ec20d80b5033e15da046c6d7011a0d0c13b40e19146232c0784023802221640068917117a1f440118045000e1fec41380e10f86194c12c85790afe21cc5438537089e034c44682d30cae0424072887502860dfc08c414380d637c40b3812b83d60812072c01110b2008c02287fb104e03843e1865310e62a1c069888d06f60392084c00d122e004442c8023008a1fec41380e10f86194c4398a8701a6223432b82d30af214dc2bf8007117a1f441bc80e510ea042408cce330f4626443a28391101a070a084c1a5104e01ac0dd808500c2026c5be817881cb003448b801110b2008c02287fb104e03843e1865310e62a1c069888d0cae0b4c00388bd0fa210ac08c83c50bae203415b40d384a2034a070c01110b2008c02287fb077e002403780ab008e2234061c0c310ea004442c80450ff602be2648004808f209c0b2827f015e011c06940af815e038c3b240d382f604ac0a680e08197235401e85790afe0814035847901c9011e10f82231be21dc412d8765068e018c0a5804681570efc03780ab111a030c43a81b7037602140088859008a1fec1638b32818700240088859001a245c45e87d100cd02ae1df806f0022216402287fb104e072c0e7808500c20b1c3d486aa8047228c46581df1146008c105887480771f0c329803a8047004442c800d122e228c4658023111a042447d87c301a60de41af865705a622f43e880ab0ff6133c48281b90af21c7429b895d05e2030c4c080cb1ad102ae3e1865304b215e40bd812b034a067c276845901560842084c8a301e3003448b801103362162069c379001a245c008885906be195c16981bd00e7018413b812b0286030419e86f505e5008e45188cb004601cc47d87c3011a1b5c0ef408d80c209dc0958151029a03c4084876480e7228c418800d122e004442c81df079603ea033c37b008a0d7c32b82d3011a061403985d101a62c6c6788d6b0e3a13e421f86ca8047232c337866d1be2019c111817d0686052c01140e7840e0f740f986f0810300f400381eb04da081403c8379039e356c0e38080801b039c4518011001a00d642c8035008a06ae09887fa801b19cc07388a3001a23d403e81ab0d1e23ea0d5c67301ce228c006807d002223d442c80450ff62354264803d120a0a2c43d840d03d61934554800a828b01ac2bc40e781ce11a426a80e7028a11a20ccc40d0086186430e81990b4a169c4038b72835316e42db85a483030ba4128416d82a209dc0be86d705060d1a073c0e709aa05160c687fa827b1034021816b04e608b42db821481cf00943fd84d311f6039c46a40f983e21902056c71311a9019626a81d90ff5004605687fb0022019445140ad8022228c19780ac81eb059401e820681cb07ac6f840e180c61d9206ec5c31209035e518814b010902b60918011114611ac47d863f0eda27a4410876501ea2c8a04fc1dd0a69016e16581bc8023027c00484c90fa2016c008809f001202b448b80d7111a14141b5830d0f1a252c21f87970e8a037443a80051081037632b84d306d60dec16c84c914e635840d58309028a108a06bc3bf013e01bc00484c9120a05bc16e884101d2186c46a8c3f10f502b604f8841015a223431c833314be275c41040ad813e0024008805b015a21d41bd82d901ae1cf44a583070612132411080ff01ba2412056c639077e027c037884105b6059c1938c3f015a027c1df884105b618e461f806f037606dc042804d01f205b43b240ad86361d84056409f827a1fec072809f0c7e005426784d5120a295c13e828903e230dc0708417082a03e408f8576827b027c076863f0279039604f863f01ca1fec076813d866614ec25340e580b60034008836b036202c204fc0e5013e146448b84f500b600441b582bb0ba623545f381a91071039604f87fb01ca00542678905021b))) (q (q (ReplayFast.packedGroup 6 0x120eac4250009074e1ce8004839f083c00241cb8fa600120e4c4550009070e36e800483770ef400241b98fe200120dbc925000906d639080048207040c00241b3909e00120d8c311000906ae4458004834b164400241a187ee00120cfc8e3000901c60388004832f155400241958e7600120c6c753000906262148004830f14f4002412982520012096c12d000906163a5800483030f4c002417d8bee00120bcc49b000905d63cc8004817f02fc002417384a600120b7c59f000901a6034800482d3131c00241679b9200120b0c56b000905762d5800482ab1174002414d8f9600120a5cc7d0009029e0538004828f205c0024143985a00120a0c749000904ee743800482732a5c00241339b7e0012098c47b000904ae4f28004823f16a4002401f803e001208ecbb3000904666078004822f2ddc002411191660012086caf1000904265568004820b2b8c00241018bb6001207bc5d9000903d62cd800481e3080c00240eb8bc60012074c5df000903961ff800481c7164c00240e18b2a001206ec63d0009036631a800481af0fe400240d38c760012067c2130009030e002863b015b0014025839d06520552006c0ad019e034c006804f800a03b4129863b155a0ccc10984290b36013c17f400d83221fa4061800504a618ec5568213001a166c170804e8187064406140d3819e02b406a80050426117406940d5800a03b4129863b155a084c214827109dd034e00282530c762ab4109832f19ce08a4153878505c20bfa067c0ad0fc6001404e884c8197001402183350ca607340e2813b12d22584087822d0bf502e60028425058a0cd4126828507bd003600282530c76084c05c859b08ba103c1ff800d0b650316002863b02ee01ac28584890ed502be00282530c7602ba061c005043200f4129863b155a1c843f88817050205dc2448bdf022a0f9a05cc005007a094c31d82130ad6166c13983ff03d617aa05ac5d306ee2a32057c59b07fe07d2056c00502d20f4c00a4025833a0092016c855005a2132055c61d0c2e0af406b409b890215ea04bc24f097902560428255068d00b64e186eb10f600b403740938552085200bc40d1322252c1c589a71022005c13a408d813213b40bd408382de05dc0d7820680ff06f41ed405d90120b14197810107c206740de80f70126025c08b85bd00b901e601e826d03d601e2039c2c5022101be0298141190a25840d04065992e062202dc1d903ae00d202cc1cd066a05fc1ed805b0221013e16f83e6808f1f940228842807f18dc3c4882d133612aa01bc96103e6081a012c1ef006e0a5c012403b858a009201cc1770a1612240a98c8f02b213ca01bc1ef01e900d619a8278804b232c1ee4023807a05d4095402188fa196a00ec1f104fa047c2bc40138ce634c442a88890666297c4eb8e3880231324468400f904e051c05c803f010a018423e86aa801b05dc0ba8012801317143ff400782ca0602002c0090022003448b8859000e0dd400284d5004900264518011006a0016004801d001e00240088859114601143fd832d000a003448b8ac5045e0de41bf80211119003e46a80090022216445180450ff60cb4002806f00a6003a004c00510ea0024008885905a2003448b8651000e0dd401183f111f600dc3fd88b70e3a24f4267894b087e26443c98905012a159444684f503720de41db4037800a003448b801110b2001c1ba81e08047008c00a87fa804721d40088859001a245c00280390013003448b801110b2001c1ba88bd0fa2228c00d80590f2e1b9a002c009000a228c0f78037032e07bc19481d902ce0724077822b13e60c640b982e7049207c408e400591aa0024002800d122e004442c80450ff60cb41178a1503ee237c44681870041001646a80090022216402287fb065a014c00284c911f6003e6308023001e0afc3b280eb0265008e0ff820d0ec9002646a802310ea0024451800d122e004442c8039800e0dd40ea40238ff6134c0da810d11f50026008885905a2003448b800706ea22f43e880450ff600241508083127a1cb447d803d114a035401c815d11aa030406280cf111a014c0fe816503ce0c2c3f680ff06f204e42b681c7035a0332004c00911f6008c01cc01110b201143fd800d122e0b440038375117a1f442e982a1015a24f43968905114a2c0408280c5019e07e436386c30d161e5c3a287db1bee1aea011c01110b201143fd800d122e0b440038375117a1f44150893d0e5a00f445280d502ba235406080c5019e223402981fd02ca079c18587ed01fe0de409c8205035a071a004c01110b2003448b80070fa2020a003c0070012008c03288a280470024003801110b2011430887fa8013001c004801d83b21fec26780dd0029002600e800700222164451806f008a1fec413832d00110076003801d00ca004442c88a3000e01143fd8005099a007600381670022216401188a3003a01143e187fb104e194c43981330376011a011c16703de232c0cb832907be25840f982070c561f5200ec8fb000e02bc4204007800e007406c40098ca6074a003c00910ea001c00e87fb00721f0c0088859001a245c328837300461e343cb899112ea252406081b5090e005452885ac8073004442c801d0ff6001c004887505a2003448b837311f62c1449e87930047004442c800d05ea245a00ec00910ea) (ReplayFast.packedGroup 6 0x3c4022404d800a0274069817302c205a40a586f7125600e600280db008600e2022c7d7045200fe10a82a3026900e637081c504350036001807104820034017800502e602740848235081e00e407480f70cfe11fc01f806d0b0a1b5c02284cd1b8501160b98109005e000c0388157123606340498348807f01c432981cd007e0234099403982e60424038800501a605a4344814b0a220f9c099805b05d6046a006c00502e6010c243807b02720032017c1cb000500360b98043103e025a001c03300ae000c022807f009a003401c8005013a034c0178861013e21a401e8005160202640fb81c7018e02be1168174813f24f43c98125110102660b98109000a027401e80d316020bcc0fb80c1018e02bc07a81750fae103c1f3810f047d01fe0018045000a076c0f78335013e01fa026c03900060132022c0390006011402b800d0fee01340618717112e0c0c440404d82ca00f406981730212013406381eb01e21584319891b05d604cc21a85eb01c101360b98273000a034c04e81090fae0134207404580ae00e4001803d008a026400640c3800a035c0d081550f3a172c0fb867b12be29aa04cc0050246027419a809915ea14043cb897510d212b46ab84cd03ee030446880c7083a071450181748133001419a809d10c205cc32981cd0196103c0ae82730442031c0fb8239026e03fc43489fb1601011601c8003007a0674006800501a605cc04e804515ea14043cb897510d212b46ab84cd03ee030446880f500f6295c072815e808b001419a809d02e6073406583d7081e05741398237018d00e602b8003008a00e203dc0d30912048406f8139087900e6002803d01a605cc04e81d5018606e40a381f9091205dc035850b007213cc03d8193090215da022c003008a00ac062800501a605cc0ea81470e2e133444b888111a22c9c04c826a818b00f4061c0d302e604240ea81b50b5e051c09083e6816f01ac285857880f307bc0b2819d01cd013656189ca808b00f400280d302e60cd408481d5058a051c1268245091205dc026822d045218cc0de808512fe10f405d80b703d2069a019c0330009000e00280030067022c015c09d0009000e0018005013a22aa00ec0e901ee041a002c0050066003401580450ffe0074002819703b2059406387e703ee237a022c0c5003a00140b9822f03b2075403c817702210076002801d006701c40ec401d800a034c00e802b801a0014022804b018608bc0cb81e7017e076408f85c1005600cc071884a8067012c069817303420384019840e818b030c002403381e604ca00ec0ad0321001600e800500e200cc03e868e816305fc0e44005800a015a00ec1f5003a171400a80558a32034c0d0819502f203dc2214047822e04ca00ec1f5139e068c4944005803a219402a8047000a02c44244047808e0072058c1811155015600e81d5008f0554455401d8ce60034177800300aa00cc00e8005008e1f94431837303ee02c417b8a6b01920092058c93d0f2605cc08480f10ac2006c0db84f50a0e1f0a002c1f716020dcc49e879302e6034c08480f1000a158433d84f5036e006a02ac1d5003b00cc001800d05de007402a833702aa00f40b980d30212339c07a822901ca15841f380af081e104c13e8243016e18ca057c03d02e6031c1394055803a00cc00181ef02aa02ba00ec033001a000c177801d066e055401e81730212339c0a3822902ee1224062850b00d6364421e401d803a07bc01e81730212051c0bb8489018a142c035891b040e13cc0df80bb02b100760f78155007a05cc06987c3003a103c08481b500aa05ac11483e6806724a400d848702e2075a00dc0150fdd000e02b81f5001a000c069814f005e006c0bd803303ee218c328813b0ba602c415d812702c61e5209dc0d304de122c09d417b83aa00ce0bd801b85a206ac0dd80d302aa05842e58a8d0f1a1e5c4a580330036225a0d5c2d102e6034c0d581f9028e05840a985cb0182095c54641f982e6034c3298153028d053e38b81f5001a000c168814f03f206ee0fb81ba83f30b44328815503f20e3c0fd88970f7a0e14048414f83aa05540a781f98f72225a0fac00d000605cc0698191008a218c45382d103ea1fdc08481e703ee00ac078878f0ac2316a0fac19103aa079e0aa80148007000c02b40c782e6034c0b080f50b6e03942f54003818e000c04e886882f705544344003818e0034168800302f607dc0dd81ab83ee034c0ff820d0ac209bc1ba878f09ea25bc1f384a280070034168800303ee06ec0ea4003801a0554001414f82e6053c0a3c0d301ea051c099414f8ca6034c12e40c7818e015a046c48902a202344fb40c7818e00340d581f7029d06ee328838e829f06ec3f28127029e030426781d710e106ee32882d1071d06ae006817b82aa053e177828e818f031c02b40df8cde06aa063c1d5001a079c0b980d3021206ec16281b5028e172c06383e700aa0dd454687970fde098c43440c7818e156c636821480ab037c02a400385de000c38b405581a606d40a38133058a05cc0848099029e05ec0e081d100aa0214116824683cf034c06b81b483cb02140f980cc822304cc14080eb0221001612f800483c3079400241df91c20012054c0a9000907760fa8004805300a4002408b811600120ecc2d50009027604e800483af236c0024115822a)) (q (ReplayFast.packedGroup 6 0xbc000800d000e028401980dd02e6033c07a84570992117c00782810352215a007c003007a05dc2468115009a215a003c03301ba05cc06780f508ae07bc197805d03ba328400385ea801b000400180a501ba033c0b980f5001a132400f8035050d003600f80a080030044006800100ae00bc007800310de13242698871008a1f92007c375001e34cc00c83751a6624f43c9885e803324f43c9850501a20dd43698a7b07de172c0e1400f807e000c0b980a103de03bc00788cf0032229438e893d12961e4c07c8507031613d43fa8021046215e200cc0c11962325a007c003014200fc07781ef007a003c05c8887192e1fd46b584f504f6062a008c0570006003405280010ca2004405083f110c5004600680010022005432883f110d1005600188ce802300340008003002202d43cb8975002a355c43784c909a621c40ef87e4802b000c0608029192d004632881cf00220fc449a40118006325c328817310de00b43fa88a50b5e062c38e81e11322013a006c00d1099003e0778078801b000c0218852800f06f40114001805e001c0068001002a048c426800f0fee236400180a10022059400c40118006028401e889710d20aec2e987bd11560044018808903e21cfc3ba81fb01220abc1e4837907061b6c1f980cc801f015c001884d0142003c00cc89710d21ef444088ab00cd003e2d781d5007e01d400180a1007a132446881f10dc21d54031813102b604b410f8d1c800300bc006803f000e000c0f78025000201cc426805710c20cd408e88cf013e0bcc060807700210006017800d007e01d40038003109a015c0f783bf0002003a006c007001a000c0528896802b001c00d400f802a1fd2006c007051e015a003c02f001a00ec0248007001e077c02b80030142015400180a116c213243e488b500ce2222007c00310a221fc00180a109a61fa43f587a500ce1f9a003c049007e05cc0b2801903be001c3fb805700060284013800f00ab1324438400f8576174c091803d09921f2445a8089006207ec39f877501220abc1e483790706023c36d860b010e17b40f2400780a6001c007861d05d6061448a40198092000c050805509a600643f44055800602840038979009b00f40b981f1081a078425e404980060284021c4d30fc6077c198403b805e003401f807500060efc0f7804900ae009401d86ef0002010c4374001800209ec4bc4043800605cc44387f5024a062c3c6894b01f100ee0f782c50076028c0de400d80060034052801d03be009a00ec003050e0282006c003005e232c024800d003a010c428400d805e0124001800d10a10126465833500a604fc024891501e2042a021c02d00ae19440cd83730ba6134c4bc86770fce005c3c6402d800605cc47f88870fea19441c584cf11ee010c20685a6803b000c0168852801b00bc006804d00aa172c02c82d1003a00a405480c106e62a84179401d803a25e202cc055005e0034026801d06610156017800d009a015c2e9865100aa0b441b9838f151a07dc3cb8161020a25d40cc894912f203040144055805e232c37780a705260cd402981df09c204fc385877b01e20412027c1730b590136001817311fe214c3288373009a172c33b878d0f2e26444ba8949018200a43fa818b0d6607842d6404d85a20dcc32880030ba60e3c54681f70f2e05840828975033225240c580c10fea00a619a806e801b232c1df8003001a0b14075810100ae00a40d980fb0f8100a610f8028808f0ccc094818904520f9c0818068803f0cbc06e810d023204ac170801f07cd00b626987e30006214c1df84c9005901160ef8868807f00f40d680ae80730364197810d14ba046406782e1003e0f9c0a64035913e077c44b403381ba033c0b0402f800600cc01581df005d00ce2688260805f000c26888ce8057000c0c1400d83aa0b14006829100c202aa014c15102da07440e086d7012900760b9813c801b07540b040038066000a002c0710039000e002804f001a000c0158029081e00f403880d302e604240ae8273045207ac2b081a5005e04cc0b780e9006a322a017c00d007a000c0b98109005200ac207815d045215840d2827300e2034c288843d01761e2c0c786848053003401e800300e200140698173090e04e401480ed059204543874029800a000c0b9800d007a00a401584870272034c03889cb005e00d401c8523191603dc0f585c902e605a40f6403981a6011c61b403585d20bac3aa4029890e034c28881af00f609ac4b780390f150036006800300520154022840f000a14640a080b301a605cc01f803502c205a437b814a807f0014069844102a610f40c6822901e200fa022c005000602cc28c807101a605cc0218487139609ac38f82e908c600d42a084f3007313040898158806b03a407b84e88053000c0068071043a059c113819f09d100360018005001a05fc01a81db016e00a201ac00d006a000c0bf803d005e01c400280d302e6035404e8109046a0164207816702d601b4139847f055a16140f581bd010a322c0f48206806b003400284870272000c06a817f007a00bc03880d3013a08d402c816708fe01b42c281bd0106008c645400d80060014006851900aa11a40ed80290afe107c2f7803500bd00360068003000a027402680e901ee24ac00280d500e2034c0b98043139600e464582ed03c6) (q (ReplayFast.packedGroup 4 0x99c006801107ce040c005850d00d6081c4a28cff0135004603880d917be06c2006c0cf02e60b7c097400581b20b74449850d000900260178001000e00e400180a1093203640a484d30b89001e01780010012001c03e800d007a01c406c803f002200541d98cff03e608240f58c8b0a1a15e2008c07d007e000c00680d902e6004c0a180f70142003442b8d1d0992071c0084013800602840078055001e0ce400180a10026132401f8003039601f400b81c7001a01c444f8081008205146e1401781421714265845e8027000c05082650992004a006c07101b203a41464007805e00040048007016201f401e807101b2000c0b9803f02ce03bc0068015037e06f44b08017028603dc645850d0d09005e0c2806d00a208ea00ac07d007a01c406c8207004601ac645400f8d660132006c07d00e2067401b83dc801300bc000800d0006028424c88970006028424c80d90ce605cc0c284d30012132443d889e801b00bc000800708d2000c03880d902e6059c00681db066a003c0a180f703b611a400a84c91a3a004647388d0801f000c0b9818500a62d6c09f80fc801b00bc00080030b8a2f4c00385c508d2072c269800301b205cc437885300ca1c740c5813d002e0cea003c46900e2036411286848003000406e800302e6033c07a80470006) (ReplayFast.packedGroup 2 0x2000c0458053030d000e0018857000a002401580030142003c4bc4005800200140034009803a001400d4007809608bc05f80ad017a0ca4207861d126e05f408f8c98800b074c000c02f0002001c01c807101b205cc0e580cf0066053407480f7001200f403e803f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364248 : (runProg 6 (evenMask 217) (s2364248,get4 s2364248 0) p2364248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h60 h64 h84 h94
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2364248 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z892 84),Z1756,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z328 71),(R Z4053 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R Z2060 u120 120),Z3205⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,(R Z1339 u94 94),Z2345,Z3471⟩,⟨(R Z704 u94 94),Z1558,Z2488,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3978,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R Z1867 u116 116),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z370 71),Z4072,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2162,Z3257⟩,⟨Z545,Z1393,Z2371,Z3566⟩,⟨(R u71 Z748 71),Z1588,Z2632,Z3885⟩⟩,⟨⟨⟨Z178,Z4016,Z178,Z178⟩,(R u84 Z1007 84),(R u101 Z1901 101),(R u121 Z3036 121)⟩,⟨⟨Z440,(R Z4093 u51 51),Z440,Z440⟩,Z1210,(R Z2219 u108 108),Z3317⟩,⟨(R Z598 u108 108),Z1487,Z2409,Z3616⟩,⟨Z787,Z1614,(R u101 Z2740 101),Z3919⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z1067,Z1957,(R u121 Z3136 121)⟩,⟨⟨Z476,Z4116,Z476,Z476⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3386⟩,⟨Z656,Z1509,(R u44 Z2448 44),Z3746⟩,⟨Z806,(R Z1658 u94 94),Z2797,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,Z1761,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u7 Z336 7),Z4057,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R Z3209 u94 94)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,(R (R Z1364 u28 28) u59 59),Z2351,Z3500⟩,⟨(R u7 Z713 7),Z1563,(R u121 Z2523 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z947 84),(R u37 Z1873 37),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),Z4078,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R Z2167 u108 108),Z3261⟩,⟨(R u44 Z553 44),(R u84 Z1425 84),Z2375,Z3572⟩,⟨Z758,Z1592,(R Z2643 u116 116),Z3897⟩⟩,⟨⟨⟨Z182,Z4020,Z182,Z182⟩,(R (R u84 Z1020 84) u116 116),(R u37 Z1913 37),(R u121 Z3040 121)⟩,⟨⟨Z452,Z4102,Z452,Z452⟩,Z1222,(R u60 (R u44 Z2226 44) 60),Z3324⟩,⟨(R Z625 u5 5),(R Z1495 u94 94),Z2415,Z3641⟩,⟨Z794,(R (R Z1632 u28 28) u64 64),Z2748,Z3923⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4038 u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R u121 Z3143 121)⟩,⟨⟨Z480,(R Z4120 u50 50),Z480,Z480⟩,(R u121 Z1279 121),(R u101 Z2313 101),Z3425⟩,⟨Z680,Z1513,Z2465,Z3763⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R Z2802 u120 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3968 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z904 84),Z1814,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z361 71),Z4063,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1378,Z2361,Z3521⟩,⟨(R u7 Z723 7),Z1571,Z2577,Z3875⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),Z4085,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1177,(R u44 Z2171 44),Z3294⟩,⟨Z575,Z1432,Z2379,Z3579⟩,⟨Z770,Z1598,(R u37 Z2703 37),Z3904⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4024,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1046 u5 5),(R u101 Z1933 101),(R u57 Z3106 57)⟩,⟨⟨Z459,(R Z4106 u36 36),Z459,Z459⟩,(R u57 Z1239 57),(R u60 (R u44 Z2235 44) 60),Z3328⟩,⟨Z635,Z1499,Z2427,Z3668⟩,⟨Z798,Z1650,(R u56 Z2767 56),(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,(R u101 (R u71 Z2000 71) 101),Z3155⟩,⟨⟨Z484,Z4129,Z484,Z484⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2322 101),Z3439⟩,⟨Z689,Z1517,Z2476,Z3823⟩,⟨(R u65 Z845 65),(R (R Z1736 u36 36) u50 50),(R u56 Z2815 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3972,(R u1 Z41 1),(R u1 Z41 1)⟩,Z908,Z1851,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z366 71),Z4068,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),(R u44 Z2121 44),Z3244⟩,⟨⟨Z538,(R Z4157 u50 50),Z538,Z538⟩,Z1389,Z2367,Z3531⟩,⟨(R u71 Z740 71),Z1583,(R Z2590 u116 116),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z999 84),(R u101 Z1892 101),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z428 65),Z4089,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1196,Z2214,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z594 u108 108),Z1447,Z2385,Z3596⟩,⟨Z777,Z1603,(R u101 Z2732 101),Z3910⟩⟩,⟨⟨⟨Z267,(R Z4028 u50 50),Z267,Z267⟩,Z1056,(R u101 Z1938 101),(R u57 Z3116 57)⟩,⟨⟨Z469,(R Z4112 u36 36),Z469,Z469⟩,(R u57 Z1248 57),Z2276,Z3375⟩,⟨(R Z646 u69 69),Z1504,Z2435,Z3710⟩,⟨Z802,(R Z1654 u94 94),Z2784,Z3935⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4048,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1103,Z2048,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,(R Z1335 u94 94),Z2335,Z3449⟩,⟨Z700,Z1553,(R Z2484 u108 108),Z3829⟩,⟨Z869,Z1752,Z2847,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z894 84),Z1757,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,(R Z2061 u120 120),(R Z3206 u94 94)⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,(R Z1340 u94 94),Z2346,Z3472⟩,⟨Z705,Z1559,(R (R Z2511 u50 50) u51 51),Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3999,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z940 u20 20) u51 51),(R (R Z1868 u108 108) u116 116),(R u121 Z2937 121)⟩,⟨⟨Z386,(R Z4073 u50 50),Z386,Z386⟩,(R u71 Z1165 71),(R Z2164 u108 108),Z3258⟩,⟨Z546,Z1421,Z2372,Z3568⟩,⟨(R u71 Z749 71),Z1589,Z2639,Z3886⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4017,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1017 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121)⟩,⟨⟨Z443,(R Z4094 u51 51),Z443,Z443⟩,(R u84 Z1213 84),(R Z2220 u108 108),Z3319⟩,⟨Z599,Z1489,Z2411,Z3617⟩,⟨Z788,(R (R Z1628 u28 28) u64 64),(R u101 Z2742 101),Z3920⟩⟩,⟨⟨⟨Z290,Z4035,Z290,Z290⟩,(R Z1070 u69 69),(R u37 (R u7 Z1962 7) 37),(R u121 Z3137 121)⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3390⟩,⟨Z663,Z1510,(R u44 Z2453 44),Z3755⟩,⟨Z808,(R u37 (R u1 Z1666 1) 37),Z2798,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z901 84),Z1763,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4058,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1125,(R u121 Z2100 121),(R Z3210 u94 94)⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,(R (R Z1365 u28 28) u59 59),Z2356,Z3501⟩,⟨(R u7 Z714 7),Z1566,(R u121 Z2525 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z948 84),(R u37 Z1876 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),(R Z4079 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2168,Z3262⟩,⟨(R u44 Z559 44),Z1426,Z2376,Z3574⟩,⟨Z761,Z1594,(R Z2644 u116 116),Z3898⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4021,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1021 84) u116 116),(R u37 Z1914 37),(R u121 Z3041 121)⟩,⟨⟨Z454,(R Z4103 u36 36),Z454,Z454⟩,(R u84 Z1225 84),(R u44 Z2227 44),Z3325⟩,⟨Z628,(R Z1496 u94 94),Z2418,Z3663⟩,⟨Z795,Z1637,Z2753,Z3924⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u101 (R u71 Z1988 71) 101),(R u121 Z3144 121)⟩,⟨⟨Z481,(R Z4121 u50 50),Z481,Z481⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3427⟩,⟨Z682,Z1514,Z2469,Z3773⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),(R Z2803 u120 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z905 84),Z1817,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z362 71),Z4064,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2112,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,Z1379,Z2362,Z3524⟩,⟨(R u71 Z733 71),Z1580,Z2586,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u101 Z1889 101),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z422 65),Z4086,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,(R u44 Z2177 44),Z3300⟩,⟨Z577,(R u84 Z1434 84),Z2380,Z3589⟩,⟨Z772,Z1600,(R u37 Z2710 37),Z3905⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4025,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u57 Z3110 57)⟩,⟨⟨Z460,(R Z4107 u36 36),Z460,Z460⟩,(R u57 Z1242 57),(R u60 (R u44 Z2239 44) 60),Z3333⟩,⟨Z637,Z1501,Z2430,Z3670⟩,⟨Z799,Z1651,(R u56 Z2768 56),(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4043,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1098,Z2011,Z3158⟩,⟨⟨Z485,Z4130,Z485,Z485⟩,(R (R Z1311 u28 28) u58 58),Z2325,Z3443⟩,⟨Z691,Z1518,Z2477,Z3824⟩,⟨(R u65 Z849 65),Z1749,(R Z2832 u51 51),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,Z1857,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z367 71),Z4069,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),(R u44 Z2130 44),Z3245⟩,⟨⟨Z540,(R Z4160 u51 51),Z540,Z540⟩,Z1390,Z2368,Z3534⟩,⟨(R u71 Z742 71),Z1584,(R Z2591 u116 116),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4011 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1001 84),(R u101 Z1895 101),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z430 65),Z4090,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u56 Z1197 56),Z2215,(R Z3313 u124 124)⟩,⟨(R Z595 u108 108),Z1469,Z2388,Z3613⟩,⟨Z778,Z1604,(R u101 Z2734 101),Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4029 u51 51),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1058,(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨⟨Z470,(R Z4113 u36 36),Z470,Z470⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3382⟩,⟨(R Z647 u69 69),Z1505,(R u44 Z2436 44),Z3713⟩,⟨Z803,(R Z1655 u94 94),Z2786,Z3936⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1105,Z2050,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z490,(R Z4134 u50 50),Z490,Z490⟩,(R Z1336 u94 94),Z2339,Z3452⟩,⟨(R Z701 u94 94),Z1554,Z2485,Z3830⟩,⟨Z881,Z1753,Z2850,(R Z3954 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,Z895,Z1758,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4055,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,Z2064,(R Z3207 u94 94)⟩,⟨⟨Z512,(R Z4141 u50 50),Z512,Z512⟩,Z1341,Z2348,Z3488⟩,⟨(R u7 Z707 7),Z1560,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z944 84),(R (R Z1869 u108 108) u116 116),(R u121 Z2938 121)⟩,⟨⟨Z387,(R Z4074 u51 51),Z387,Z387⟩,(R u71 Z1167 71),(R Z2165 u108 108),Z3259⟩,⟨Z547,(R u84 Z1422 84),Z2373,Z3569⟩,⟨(R u71 Z751 71),Z1590,(R Z2641 u116 116),Z3895⟩⟩,⟨⟨⟨Z180,Z4018,Z180,Z180⟩,(R (R u84 Z1018 84) u116 116),(R u37 Z1907 37),(R u121 Z3038 121)⟩,⟨⟨Z446,Z4099,Z446,Z446⟩,(R u84 Z1219 84),(R Z2221 u108 108),Z3321⟩,⟨Z605,Z1490,Z2412,Z3619⟩,⟨Z790,(R (R Z1629 u28 28) u64 64),(R u101 Z2745 101),Z3921⟩⟩,⟨⟨⟨Z291,Z4036,Z291,Z291⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u121 Z3138 121)⟩,⟨⟨Z478,Z4118,Z478,Z478⟩,(R u121 Z1276 121),(R u101 Z2310 101),Z3412⟩,⟨Z675,Z1511,Z2463,Z3756⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z2799,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),Z1799,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),(R Z4059 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1126 u94 94),(R u121 Z2102 121),Z3211⟩,⟨⟨Z522,(R Z4147 u50 50),Z522,Z522⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3505⟩,⟨(R u7 Z716 7),Z1568,(R u121 Z2529 121),Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z950 84),(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),(R Z4080 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R Z2169 u108 108),Z3263⟩,⟨(R Z567 u28 28),(R u84 Z1428 84),Z2377,Z3575⟩,⟨Z764,Z1595,(R Z2645 u116 116),Z3901⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4022 u36 36),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1022 84) u116 116),Z1931,(R Z3050 u124 124)⟩,⟨⟨Z456,(R Z4104 u36 36),Z456,Z456⟩,(R Z1232 u120 120),(R u60 (R u44 Z2229 44) 60),Z3326⟩,⟨Z631,(R Z1497 u94 94),Z2420,Z3665⟩,⟨Z796,Z1639,(R u56 Z2755 56),Z3925⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1080,(R u101 (R u71 Z1997 71) 101),(R u121 Z3149 121)⟩,⟨⟨Z482,(R Z4122 u51 51),Z482,Z482⟩,Z1282,(R u101 Z2317 101),Z3428⟩,⟨Z685,Z1515,Z2471,Z3774⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),Z2806,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z906 84),Z1845,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z363 71),Z4066,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1137 7),Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z529,(R (R Z4153 u50 50) u51 51),Z529,Z529⟩,Z1384,Z2365,Z3528⟩,⟨(R u71 Z736 71),Z1581,(R Z2588 u116 116),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u101 Z1890 101),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z424 65),Z4087,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,(R Z2196 u59 59),Z3306⟩,⟨Z586,(R u84 Z1437 84),Z2381,Z3591⟩,⟨Z774,Z1601,(R u37 Z2716 37),Z3906⟩⟩,⟨⟨⟨Z189,Z4026,Z189,Z189⟩,Z1051,(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨Z462,(R (R Z4108 u36 36) u50 50),Z462,Z462⟩,(R u57 Z1244 57),(R u60 (R u44 Z2242 44) 60),Z3337⟩,⟨Z641,Z1502,Z2432,Z3675⟩,⟨Z800,Z1652,(R u56 Z2769 56),(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4044 u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1100,(R u56 Z2025 56),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,(R Z1313 u58 58),Z2329,Z3445⟩,⟨Z696,Z1519,(R Z2482 u108 108),Z3827⟩,⟨Z859,Z1750,Z2843,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3974 u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,(R (R Z1865 u108 108) u116 116),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z368 71),Z4070,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),(R Z2142 u58 58),Z3246⟩,⟨⟨Z541,(R Z4161 u51 51),Z541,Z541⟩,Z1391,Z2369,Z3563⟩,⟨(R u71 Z745 71),Z1585,Z2592,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4012 u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1002 84),(R u101 Z1898 101),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z431 65),(R Z4091 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u56 Z1202 56),(R Z2217 u108 108),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z596 u108 108),Z1470,Z2392,Z3614⟩,⟨Z780,Z1605,(R u101 Z2736 101),(R Z3915 u36 36)⟩⟩,⟨⟨⟨Z284,Z4032,Z284,Z284⟩,Z1060,(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3384⟩,⟨(R Z651 u69 69),Z1506,(R u44 Z2440 44),Z3722⟩,⟨Z804,(R Z1656 u94 94),Z2788,Z3938⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1106,Z2055,Z3192⟩,⟨⟨Z491,(R Z4135 u51 51),Z491,Z491⟩,(R Z1337 u94 94),Z2341,Z3458⟩,⟨(R Z702 u94 94),Z1556,(R Z2486 u108 108),Z3832⟩,⟨(R (R Z887 u20 20) u50 50),Z1754,(R Z2855 u120 120),(R Z3955 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,Z1760,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,(R Z1123 u94 94),(R u121 Z2093 121),(R Z3208 u94 94)⟩,⟨⟨Z515,(R Z4142 u51 51),Z515,Z515⟩,(R (R Z1363 u28 28) u59 59),Z2349,Z3489⟩,⟨(R u7 Z710 7),Z1562,(R u121 Z2519 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z945 84),(R (R Z1870 u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4077,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),(R Z2166 u108 108),Z3260⟩,⟨(R u44 Z550 44),Z1423,Z2374,Z3570⟩,⟨Z754,Z1591,(R Z2642 u116 116),Z3896⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4019,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1019 84) u116 116),(R u37 Z1912 37),(R u121 Z3039 121)⟩,⟨⟨Z450,Z4100,Z450,Z450⟩,(R u84 Z1220 84),Z2222,Z3322⟩,⟨(R Z621 u5 5),(R Z1494 u94 94),Z2414,Z3620⟩,⟨Z791,(R (R Z1631 u28 28) u64 64),(R u101 Z2746 101),Z3922⟩⟩,⟨⟨⟨Z293,Z4037,Z293,Z293⟩,(R Z1073 u69 69),(R u37 (R u7 Z1973 7) 37),(R u121 Z3142 121)⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,(R u121 Z1277 121),(R u101 Z2311 101),Z3424⟩,⟨Z678,Z1512,Z2464,Z3757⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R Z2800 u120 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z903 84),Z1813,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z343 7),(R Z4060 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z523,(R Z4148 u51 51),Z523,Z523⟩,Z1373,Z2359,Z3519⟩,⟨(R u7 Z720 7),Z1569,(R u121 Z2532 121),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4005 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z952 84),(R u37 Z1880 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),Z4083,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),Z2170,Z3293⟩,⟨Z573,(R u84 Z1431 84),Z2378,Z3577⟩,⟨Z768,Z1597,Z2646,Z3902⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,Z1023,(R u101 Z1932 101),Z3105⟩,⟨⟨Z457,(R Z4105 u36 36),Z457,Z457⟩,Z1235,(R u60 (R u44 Z2233 44) 60),Z3327⟩,⟨Z632,(R Z1498 u94 94),Z2424,Z3666⟩,⟨Z797,Z1642,Z2762,Z3926⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4041,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1088,(R u101 (R u71 Z1999 71) 101),(R u121 Z3150 121)⟩,⟨⟨Z483,Z4128,Z483,Z483⟩,Z1288,(R u101 Z2320 101),Z3433⟩,⟨Z687,Z1516,Z2475,Z3821⟩,⟨(R u65 Z843 65),Z1712,(R u56 Z2808 56),(R Z3948 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3971,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z907,Z1848,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z365 71),(R Z4067 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1141 7),(R u44 Z2118 44),Z3239⟩,⟨⟨Z535,(R Z4156 u50 50),Z535,Z535⟩,Z1388,Z2366,Z3530⟩,⟨(R u71 Z739 71),Z1582,(R Z2589 u116 116),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z997 84),(R u101 Z1891 101),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z427 65),Z4088,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1191 56),Z2209,(R (R Z3311 u120 120) u124 124)⟩,⟨Z593,(R Z1443 u124 124),Z2382,Z3593⟩,⟨Z775,Z1602,(R u101 Z2729 101),Z3908⟩⟩,⟨⟨⟨Z247,Z4027,Z247,Z247⟩,Z1054,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨Z467,(R (R Z4109 u36 36) u51 51),Z467,Z467⟩,(R u57 Z1245 57),(R u44 (R Z2245 u36 36) 44),Z3339⟩,⟨Z644,Z1503,Z2434,Z3691⟩,⟨Z801,(R Z1653 u94 94),Z2773,(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4045 u51 51),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1102,(R Z2033 u36 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z487,Z4132,Z487,Z487⟩,(R (R Z1314 u28 28) u58 58),Z2332,Z3447⟩,⟨(R Z699 u94 94),Z1520,(R Z2483 u108 108),Z3828⟩,⟨Z864,Z1751,Z2845,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3975 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,Z915,(R Z1866 u108 108),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z369 71),Z4071,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2161,Z3247⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,Z1392,Z2370,Z3564⟩,⟨(R u71 Z746 71),Z1586,(R Z2593 u116 116),Z3883⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u84 Z1004 84),(R u101 Z1899 101),(R u121 Z2982 121)⟩,⟨⟨Z436,(R Z4092 u50 50),Z436,Z436⟩,(R u84 Z1209 84),(R Z2218 u108 108),(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z597 u108 108),Z1485,Z2404,Z3615⟩,⟨Z785,Z1606,(R u101 Z2738 101),(R Z3916 u36 36)⟩⟩,⟨⟨⟨Z285,Z4033,Z285,Z285⟩,Z1064,(R u101 Z1941 101),(R u121 Z3132 121)⟩,⟨⟨Z473,Z4115,Z473,Z473⟩,(R u121 Z1270 121),(R u37 Z2291 37),Z3385⟩,⟨Z652,Z1507,(R u44 Z2442 44),Z3732⟩,⟨Z805,Z1657,Z2796,Z3939⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4052,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1108,(R Z2058 u120 120),Z3198⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,Z1338,Z2343,Z3469⟩,⟨(R Z703 u94 94),Z1557,(R Z2487 u108 108),Z3833⟩,⟨(R u84 Z891 84),Z1755,(R Z2856 u120 120),Z3958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2364248 ok2364248)
