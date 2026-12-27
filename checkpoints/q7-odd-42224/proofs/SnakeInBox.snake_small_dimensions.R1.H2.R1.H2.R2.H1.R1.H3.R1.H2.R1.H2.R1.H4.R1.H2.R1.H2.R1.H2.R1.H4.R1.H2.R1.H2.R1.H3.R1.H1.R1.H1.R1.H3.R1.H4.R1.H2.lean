import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2446757 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (lf 7449468971) (lf 990910679573217428) (lf 1859763)) (node (node (lf 5435957261) (lf 139651399532616) (lf 5435957261) (lf 5435957261)) (lf 94902964506261946789871642) (lf 139103053652125) (lf 3416479)) (node (lf 121508719730829) (lf 680003) (lf 1071984270166999206) (lf 3244363)) (node (lf 1368103) (lf 1925339) (lf 68726792233005) (lf 3473789))) (node (node (node (lf 10000343173) (lf 102266661453876) (lf 10000343173) (lf 10000343173)) (lf 62125695639569) (lf 53332287234073) (lf 8523833403)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 68723570860085) (lf 53332690018385) (lf 3490073)) (node (lf 10625473221738958618640) (lf 125907840344261) (lf 62129454227497) (lf 3490133)) (node (lf 7046766629) (lf 14832738445) (lf 8855504637150434525356) (lf 15435874311))) (node (node (node (lf 79791760533807327459983364) (lf 13893058618) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16174686377) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 103916399599773) (lf 15504023779) (lf 3408169)) (node (lf 12013887651) (lf 1035941177416278210) (lf 128108474212521) (lf 3506533)) (node (lf 102816082665643) (lf 62127843385361) (lf 9372026984762366017742) (lf 15301640216))) (node (node (node (lf 112709673787525) (lf 15302418532) (lf 112709673787525) (lf 112709673787525)) (lf 11363464594523139899412) (lf 68725987057693) (lf 2089213)) (node (lf 120409073885339) (lf 12819325103) (lf 128108474179749) (lf 3326269)) (node (lf 125905692565667) (lf 8560262138234951729288) (lf 1941613) (lf 3359091)) (node (lf 90673421238059478307651620) (lf 1745107) (lf 8892402629997261095088) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 1827033) (lf 974951)) (node (node (lf 5436219409) (lf 15034081376) (lf 5436219409) (lf 5436219409)) (lf 94905178115550791936065562) (lf 9298154428528259072156) (lf 3547567)) (node (lf 8117414155484147122316) (lf 1728707) (lf 1908841) (lf 3457357)) (node (lf 11342766243) (lf 6241787981) (lf 130307900350637) (lf 3383707))) (node (node (node (lf 13221601413) (lf 12080242740) (lf 13221601413) (lf 13221601413)) (lf 11879702701) (lf 14564368585) (lf 16980599019)) (node (node (lf 46732801122323) (lf 139652204838996) (lf 46732801122323) (lf 46732801122323)) (lf 33538661785629) (lf 12986944727638820388896) (lf 3522845)) (node (lf 123156108116112) (lf 125907571875973) (lf 7584161865) (lf 3277151)) (node (lf 792726454291169416) (lf 647239) (lf 62129856929895) (lf 10469212184))) (node (node (node (lf 110512261111941) (lf 126456320278586) (lf 110512261111941) (lf 110512261111941)) (lf 3959857203) (lf 1810525) (lf 139105067180253)) (node (lf 116560313360516) (lf 12684992669) (lf 15504007331) (lf 3326251)) (node (lf 55528088969251) (lf 40136939708425) (lf 1080992018976014504) (lf 3424615)) (node (lf 129205167055019) (lf 101553901350691461298487312) (lf 9372022478413690945710) (lf 17046683672))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 99517749035156) (lf 68725718491165) (lf 2072817)) (node (lf 18143888236565) (lf 12819325103) (lf 1044961022799544484) (lf 3178821)) (node (lf 125905692598437) (lf 745549) (lf 68726792478821) (lf 3408249)) (node (lf 130303739125925) (lf 51132995625029) (lf 974899) (lf 94569274638376)))) (node (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 8781505959783715651750) (lf 1777753) (lf 206716105719896)) (node (node (lf 11879456905) (lf 15436734566) (lf 11879456905) (lf 11879456905)) (lf 9224227824150620029098) (lf 69825498701855) (lf 3178765)) (node (lf 6375596059) (lf 55530505183301) (lf 57731273498665) (lf 3260753)) (node (lf 11745419427) (lf 5167947789) (lf 132507057823917) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686383) (lf 6376104027) (lf 17114816731)) (node (node (lf 46730922074117) (lf 138553498501216) (lf 46730922074117) (lf 46730922074117)) (lf 11658617006051033448476) (lf 15101272225) (lf 3424547)) (node (lf 2886000675) (lf 125908377182341) (lf 132506789404901) (lf 3408225)) (node (lf 1044931881915941000) (lf 1695943) (lf 69826572574767) (lf 12482723864))) (node (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 68725718605909) (lf 69826438225983)) (node (lf 10330573015638421438472) (lf 139100905971885) (lf 59930162520133) (lf 3326257)) (node (lf 55528088969221) (lf 99135754527527676485877828) (lf 15906726115) (lf 3441003)) (node (lf 1053944579064422562) (lf 123709085524113) (lf 13577312605488510992464) (lf 102265050841116))) (node (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 12752142502) (lf 121510733455517) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 12819341489) (lf 108203214782563847118798918) (lf 3211591)) (node (lf 99517413499013) (lf 1695949) (lf 62129722662989) (lf 3506553)) (node (lf 8707709976289488486564) (lf 12544200349672429731908) (lf 811091) (lf 13087604776)))) (node (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 5973385289) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 16913129596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227823600260169882) (lf 17114603743) (lf 3260687)) (node (lf 53328528793629) (lf 55531042021381) (lf 7047274569) (lf 3277139)) (node (lf 1035923583082487970) (lf 14832738501) (lf 139104127590573) (lf 12080021511))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 14832853203) (lf 9372081034554964132026)) (node (node (lf 46732801122309) (lf 138553766936676) (lf 46732801122309) (lf 46732801122309)) (lf 16980091067) (lf 7181475939) (lf 3211559)) (node (lf 12013838499) (lf 1630279) (lf 132506789404841) (lf 3375461)) (node (lf 58827831877675) (lf 53331750395977) (lf 132507192090855) (lf 647192))) (node (node (node (lf 9887797112474236461060) (lf 14227767363) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550824099) (lf 68725987057749) (lf 14093884496544365527102)) (node (lf 50031738724379) (lf 69823216705583) (lf 13134568226422340206628) (lf 3522869)) (node (lf 95119098552483) (lf 99135754527527676485861384) (lf 16040943787) (lf 3408241)) (node (lf 33538393350181) (lf 1728595) (lf 16175194349) (lf 13892812828))) (node (node (node (lf 1695889) (lf 125357748158536) (lf 1695889) (lf 1695889)) (lf 335897) (lf 123709890863261) (lf 3252619)) (node (lf 121506840682651) (lf 1548465) (lf 128108608643239) (lf 3457353)) (node (lf 6641602578041397330052) (lf 1794255) (lf 62129722466349) (lf 3375485)) (node (lf 8707709976289488437388) (lf 12544200349672429617172) (lf 2056419) (lf 116559507521576))))) (node (node (node (node (node (lf 286727) (lf 138549740404776) (lf 286727) (lf 286727)) (lf 4228243495) (lf 972894631594852500) (lf 1728691)) (node (node (lf 3288473609) (lf 14227767375) (lf 3288473609) (lf 3288473609)) (lf 94905178124558541550665770) (lf 9298167940976811344076) (lf 3449251)) (node (lf 6936696433977169445004) (lf 811075) (lf 1044962122311188646) (lf 3260747)) (node (lf 10846892702916925472774) (lf 1053962173398220994) (lf 132507057873125) (lf 3506557))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 11215841098488869093392) (lf 6510288921) (lf 8255266875)) (node (node (lf 15944596496403) (lf 126458065109076) (lf 15944596496403) (lf 15944596496403)) (lf 33539064438813) (lf 12986944728738600517712) (lf 3522841)) (node (lf 10805813393) (lf 112713432342661) (lf 7047258185) (lf 3359067)) (node (lf 7046832169) (lf 8707854109071898083468) (lf 9298240007368015970476) (lf 16107044871))) (node (node (node (lf 79791760605864921497911300) (lf 116560715481146) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030800529) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 98966516703364) (lf 138554572243056) (lf 98966516703364) (lf 98966516703364)) (lf 12685058221) (lf 15772459235) (lf 3522857)) (node (lf 15235113123) (lf 1646665) (lf 132506789159081) (lf 3539301)) (node (lf 102815948431523) (lf 62128917192721) (lf 8855513644349823500462) (lf 15435874328))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 103915996881045) (lf 68725718556749) (lf 2089201)) (node (lf 14631010459) (lf 17114325179) (lf 130307497435301) (lf 3277119)) (node (lf 125906229436579) (lf 8560262142083443769480) (lf 62129722712165) (lf 3391859)) (node (lf 90673421184014633310388236) (lf 14698586323) (lf 1007735) (lf 131951865233436)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 1827027) (lf 8523800679)) (node (node (lf 82209907429036952849055752) (lf 15301640271) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124557991190806554) (lf 9298167940976408625308) (lf 3178761)) (node (lf 8117414157133615890572) (lf 1859779) (lf 62129454243941) (lf 3178833)) (node (lf 127004935774371) (lf 5436448781) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 11074183301) (lf 13893009460) (lf 11074183301) (lf 11074183301)) (lf 132503030849709) (lf 15101272265) (lf 16980599003)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 68723570810925) (lf 15101321437) (lf 3178785)) (node (lf 1335331) (lf 125908377247941) (lf 7584161833) (lf 3318163)) (node (lf 1044931881915957412) (lf 778319) (lf 69826572574827) (lf 11274616856))) (node (node (node (lf 110512261177481) (lf 131953878499386) (lf 110512261177481) (lf 110512261177481)) (lf 3959840803) (lf 53332555817045) (lf 139105067180221)) (node (lf 2214797333) (lf 16980091053) (lf 15772442787) (lf 3457325)) (node (lf 55528357404707) (lf 57729796874309) (lf 7449960491) (lf 3457383)) (node (lf 129205167022243) (lf 123709085556937) (lf 1974385) (lf 92369446043676))) (node (node (node (lf 918828892453732493) (lf 16912449603) (lf 918828892453732493) (lf 918828892453732493)) (lf 846776247694688404) (lf 123709890978005) (lf 2072801)) (node (lf 51129505521691) (lf 17114325179) (lf 1062975421309026468) (lf 3195205)) (node (lf 99517145063557) (lf 745551) (lf 59930565189677) (lf 3424633)) (node (lf 130304812884139) (lf 46734814781461) (lf 1007715) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 116559775957036) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 53332287332425) (lf 2056315)) (node (node (lf 14026940553) (lf 16107044943) (lf 14026940553) (lf 14026940553)) (lf 9224227824150620029082) (lf 12913153249393756454942) (lf 3162383)) (node (lf 6375858207) (lf 55531042054213) (lf 7584161895) (lf 3293521)) (node (lf 127005338427555) (lf 7315628109) (lf 139104396091565) (lf 196615))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 11879686313) (lf 6107586587) (lf 17114816699)) (node (node (lf 46732801155093) (lf 139653010145376) (lf 46732801155093) (lf 46732801155093)) (lf 12685107381) (lf 8302034753247350751392) (lf 3178789)) (node (lf 87650737709102135901454371) (lf 7822338331541218279556) (lf 128108608659657) (lf 3440993)) (node (lf 1400875) (lf 1827023) (lf 69826438324327) (lf 548888))) (node (node (node (lf 24740957921293) (lf 1695811) (lf 24740957921293) (lf 24740957921293)) (lf 12148170915) (lf 51133398294557) (lf 14093884496544902529118)) (node (lf 1269787) (lf 139100905971869) (lf 55531981545509) (lf 3424565)) (node (lf 55528894341157) (lf 99135164195684672269221896) (lf 16846266603) (lf 3285391)) (node (lf 1417261) (lf 132505178546321) (lf 13577312605488510992432) (lf 13087506460))) (node (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 3557105689) (lf 123709890928845) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 1564861) (lf 108203214782563847118798886) (lf 3227975)) (node (lf 125906229502117) (lf 1679555) (lf 62129722662957) (lf 3539321)) (node (lf 8707655931444491223180) (lf 12544200349672429731860) (lf 811059) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 131952938975276) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 48933972287513) (lf 8389615675)) (node (node (lf 1812111379) (lf 17046683727) (lf 1812111379) (lf 1812111379)) (lf 1548349) (lf 17114587355) (lf 3326223)) (node (lf 53328528793625) (lf 97926090784102505085681668) (lf 7047274537) (lf 3391829)) (node (lf 1384489) (lf 15906480325) (lf 130307497500845) (lf 13422362631))) (node (node (node (lf 13745036271621) (lf 13087752250) (lf 13745036271621) (lf 13745036271621)) (lf 16174686381) (lf 16846135515) (lf 2072701)) (node (node (lf 99516339626117) (lf 139653278580836) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665325) (lf 6778806307) (lf 3227943)) (node (lf 15235063971) (lf 12027628456416746422278) (lf 128108608430249) (lf 3391845)) (node (lf 10994520702001000833058) (lf 62128917192781) (lf 140203907735783) (lf 1695768))) (node (node (node (lf 9887797121271134789636) (lf 14228676692) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 53332555767837) (lf 14093884494345342271550)) (node (lf 32437673615379) (lf 69823216705567) (lf 13134550210374361710628) (lf 3359035)) (node (lf 99517145063587) (lf 8560262142083443769540) (lf 15772442795) (lf 3441009)) (node (lf 59926672416805) (lf 6107603027) (lf 16175194289) (lf 116558702215196))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 139103053717709) (lf 3285391)) (node (lf 121506572230805) (lf 104466222547104) (lf 131407277777063) (lf 3490121)) (node (lf 8412490009117514285188) (lf 1925327) (lf 68726792429645) (lf 3391869)) (node (lf 3288719399) (lf 119311307530437) (lf 2056403) (lf 123156577386536))))) (node (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 7449600047) (lf 990909030104334484) (lf 137454121795762)) (node (node (lf 5435957257) (lf 14228774996) (lf 5435957257) (lf 5435957257)) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 3514795)) (node (lf 8117414157133615939732) (lf 1614019) (lf 1071984270166769830) (lf 3293515)) (node (lf 10847144907794593103878) (lf 1679437) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 11216124826914795126824) (lf 5973286937) (lf 8255135803)) (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 68723570860077) (lf 12986944728738600517664) (lf 3195163)) (node (lf 15100813469) (lf 125908377215173) (lf 7047258153) (lf 3211615)) (node (lf 89464347790445215167578120) (lf 1695823) (lf 9298226494919463764140) (lf 16912449543))) (node (node (node (lf 92918464454789) (lf 123157785346106) (lf 92918464454789) (lf 92918464454789)) (lf 16174686353) (lf 16846119067) (lf 1711436585126035516)) (node (node (lf 116558702747780) (lf 139654083887216) (lf 116558702747780) (lf 116558702747780)) (lf 12685058205) (lf 15369789603) (lf 3195179)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 1080992019110461640) (lf 3359079)) (node (lf 129204227498147) (lf 101553310987325458780586000) (lf 9372026984762365821102) (lf 16107044888))) (node (node (node (lf 112711552868493) (lf 15436636262) (lf 112711552868493) (lf 112711552868493)) (lf 103366241173668) (lf 51132995575837) (lf 2089185)) (node (lf 14631256219) (lf 1564847) (lf 1062977070778040516) (lf 3350935)) (node (lf 99517413531813) (lf 8560262142083443753096) (lf 68727060930667) (lf 3252619)) (node (lf 90673421238059478307602444) (lf 1794259) (lf 974947) (lf 138548935098396)))) (node (node (node (node (lf 1597603) (lf 109962706092076) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 1827015) (lf 974937)) (node (node (lf 10805715085) (lf 15302516836) (lf 10805715085) (lf 10805715085)) (lf 105015911211163) (lf 1826911) (lf 3211529)) (node (lf 4228128799) (lf 1613893) (lf 7047274597) (lf 3211601)) (node (lf 11745435815) (lf 6241755205) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 11879702697) (lf 123709622493385) (lf 16980598971)) (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 68723570810909) (lf 15101305049) (lf 3277089)) (node (lf 2617548835) (lf 117111747289221) (lf 62129453998121) (lf 3342687)) (node (lf 1044928033423917192) (lf 909391) (lf 69826572574823) (lf 11543085080))) (node (node (node (lf 92368641532036) (lf 138550948364346) (lf 92368641532036) (lf 92368641532036)) (lf 3959840787) (lf 68725987057755) (lf 1139548160517701820)) (node (lf 1677893641) (lf 16980091037) (lf 8634112179769926238370) (lf 3522861)) (node (lf 55528357437477) (lf 48933703852041) (lf 109412288176133265261609002) (lf 3359083)) (node (lf 1053937981860438178) (lf 114912724066449) (lf 62129856946257) (lf 94568469331996))) (node (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241058964) (lf 123709890977949) (lf 1974497)) (node (lf 51131384569883) (lf 140200551866543) (lf 1062977070777794724) (lf 3227973)) (node (lf 125906229469349) (lf 876623) (lf 68726792478765) (lf 3449251)) (node (lf 97318390243469) (lf 51133264076869) (lf 1007699) (lf 102265856147496)))) (node (node (node (node (lf 4630618117) (lf 123156845821996) (lf 4630618117) (lf 4630618117)) (lf 26941189365801) (lf 6510288981) (lf 8523849851)) (node (node (lf 14027071633) (lf 16107823216) (lf 14027071633) (lf 14027071633)) (lf 9224227824150619963546) (lf 12913288357382577569822) (lf 3211535)) (node (lf 1318945) (lf 55530236715013) (lf 62129454243913) (lf 3342673)) (node (lf 15503515811) (lf 100344827939109294114897932) (lf 132507057627309) (lf 10469212167))) (node (node (node (lf 319495) (lf 131953475846196) (lf 319495) (lf 319495)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 16846250171)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 12685107373) (lf 1859683) (lf 3227941)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 128108608659625) (lf 3490145)) (node (lf 32438747504683) (lf 1958095) (lf 69826438291503) (lf 1597464))) (node (node (node (lf 24740957888517) (lf 1597519) (lf 24740957888517) (lf 24740957888517)) (lf 1532083) (lf 68725718605853) (lf 14093884496544902529086)) (node (lf 32437673631771) (lf 139100905906333) (lf 57731139018789) (lf 3473717)) (node (lf 55528357404677) (lf 99135754527523827993837576) (lf 15906726059) (lf 3309935)) (node (lf 26941055131685) (lf 8855378520966094717072) (lf 13577312605488242360368) (lf 109961632350236))) (node (node (node (lf 9961593105864873607174) (lf 116561655005256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 434217) (lf 139103322218709) (lf 3195139)) (node (lf 88521223397525) (lf 1564849) (lf 108203214755541699262988326) (lf 3293511)) (node (lf 125905692565637) (lf 1794253) (lf 68727060930637) (lf 3187075)) (node (lf 8707709976289488486540) (lf 12544182333624451366932) (lf 679987) (lf 11274936360)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138550008840236) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695672361) (lf 5973385241) (lf 8523833451)) (node (node (lf 5570207763) (lf 17047347326) (lf 5570207763) (lf 5570207763)) (lf 33539064504365) (lf 1144037465621479630) (lf 3440913)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 7584161893) (lf 3424597)) (node (lf 7046766631) (lf 13758931085) (lf 139104127393965) (lf 15033171975))) (node (node (node (lf 40133852209157) (lf 109963645616186) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833297) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 131956831289446) (lf 117108525670533) (lf 117108525670533)) (lf 103916399665309) (lf 7181492323) (lf 3309863)) (node (lf 11476983971) (lf 12027736546106338197510) (lf 132506789388489) (lf 3424613)) (node (lf 10994736874783114616866) (lf 62128917192777) (lf 131407411994799) (lf 14227767320))) (node (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 3557072917) (lf 68725987057741) (lf 17114816735)) (node (lf 10404224882845128286226) (lf 1432179320012783646) (lf 13134568224772871192612) (lf 3244349)) (node (lf 125905424130211) (lf 7969930299079227113608) (lf 16846250155) (lf 3457393)) (node (lf 59927477755949) (lf 5704933395) (lf 16175177961) (lf 123155772080156))) (node (node (node (lf 13825851536) (lf 131954818023496) (lf 13825851536) (lf 13825851536)) (lf 34638710399027) (lf 121510330736797) (lf 3326211)) (node (lf 121506840682645) (lf 565315) (lf 131407143526567) (lf 3162443)) (node (lf 8412526037914533249156) (lf 1794243) (lf 68726792429613) (lf 3416479)) (node (lf 4228259887) (lf 119311307415701) (lf 2056371) (lf 125355600674856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967589650476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 990910679573102740) (lf 1040503)) (node (node (lf 5436088337) (lf 15033172047) (lf 5436088337) (lf 5436088337)) (lf 94905178124558541550600218) (lf 9298167940976811278492) (lf 3522821)) (node (lf 8117414157133615939724) (lf 1630403) (lf 1071983720075411622) (lf 3342667)) (node (lf 96218610196643) (lf 5436448837) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 10000375941) (lf 109963242962996) (lf 10000375941) (lf 10000375941)) (lf 97318524526761) (lf 15101272277) (lf 17114833147)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (lf 68723570860061) (lf 12986944728738332016672) (lf 3277083)) (node (lf 15100813457) (lf 117111478853765) (lf 57731139051561) (lf 3244383)) (node (lf 128104447402149) (lf 663631) (lf 1957999) (lf 17046683655))) (node (node (node (lf 110510650499205) (lf 125356808634426) (lf 110510650499205) (lf 110510650499205)) (lf 8855234388183685070992) (lf 9224371956933029675162) (lf 16980599021)) (node (node (lf 116560313417877) (lf 139654889193596) (lf 116560313417877) (lf 116560313417877)) (lf 16980091061) (lf 15772475619) (lf 3309867)) (node (lf 1351717) (lf 48933166964805) (lf 1080992019110232232) (lf 3408231)) (node (lf 129205167038635) (lf 101553901283135817486237712) (lf 9372026984762097385646) (lf 16912449560))) (node (node (node (lf 95118293049477) (lf 16107044931) (lf 95118293049477) (lf 95118293049477)) (lf 103366241173652) (lf 68725718556701) (lf 16980517089)) (node (lf 1286173) (lf 2089151) (lf 1062977070778040484) (lf 3547567)) (node (lf 95119098552453) (lf 647245) (lf 62129722712109) (lf 3375481)) (node (lf 130304007577771) (lf 1744981) (lf 974931) (lf 139648446742556)))) (node (node (node (node (lf 13020446852) (lf 11543371820) (lf 13020446852) (lf 13020446852)) (lf 16040583343) (lf 122060287918278) (lf 860249)) (node (node (lf 10805715081) (lf 15435874383) (lf 10805715081) (lf 10805715081)) (lf 7010609527555859234970) (lf 69825498701915) (lf 3227913)) (node (lf 6375612447) (lf 46734412161093) (lf 57731273498697) (lf 3244369)) (node (lf 15503532199) (lf 7315497029) (lf 132507057823949) (lf 3473791))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 123159866671304) (lf 17114816747)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 68723570745373) (lf 15101304993) (lf 3326241)) (node (lf 2885984291) (lf 125907840311429) (lf 7047028777) (lf 3375457)) (node (lf 1044931881915957384) (lf 1712335) (lf 62129856897071) (lf 12080021528))) (node (node (node (lf 109960827576452) (lf 139650460008506) (lf 109960827576452) (lf 109960827576452)) (lf 1482931) (lf 53332555816989) (lf 2089087)) (node (lf 2214797321) (lf 103915996946589) (lf 1876069) (lf 3178801)) (node (lf 55528894308389) (lf 57729796874249) (lf 16040960235) (lf 3391851)) (node (lf 1053944579064430763) (lf 132506252353737) (lf 62129856716849) (lf 98966515908636))) (node (node (node (lf 647185) (lf 17047249022) (lf 647185) (lf 647185)) (lf 1564839) (lf 139103053766869) (lf 139654890127584)) (node (lf 85835946946058649289785356) (lf 17114325167) (lf 1892455) (lf 3293509)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 68727060930661) (lf 3473785)) (node (lf 6936768500368374268044) (lf 51132995510293) (lf 1007667) (lf 11274838056)))) (node (node (node (node (lf 2483200005) (lf 125355869110316) (lf 2483200005) (lf 2483200005)) (lf 62125695688749) (lf 53332287332377) (lf 8389615723)) (node (node (lf 14027202705) (lf 16912449615) (lf 14027202705) (lf 14027202705)) (lf 9224218816401005428890) (lf 15101321435) (lf 3244303)) (node (lf 18144022470681) (lf 55531042086981) (lf 62129454243881) (lf 3227987)) (node (lf 15503581351) (lf 14832771277) (lf 139104127590605) (lf 11274616839))) (node (node (node (lf 581639) (lf 138550545711156) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 14967087323) (lf 16846119099)) (node (node (lf 46732801187861) (lf 131956697071716) (lf 46732801187861) (lf 46732801187861)) (lf 12685107357) (lf 6913040483) (lf 3326245)) (node (lf 11476967587) (lf 8412670172895966150788) (lf 132506789404873) (lf 3514795)) (node (lf 32438613270563) (lf 1712209) (lf 110621361574202983892762670) (lf 13422362648))) (node (node (node (lf 42334217805837) (lf 1695939) (lf 42334217805837) (lf 42334217805837)) (lf 1466531) (lf 53332555767885) (lf 14093884496544902398014)) (node (lf 32437539397651) (lf 1564735) (lf 13134568226422340206660) (lf 3506485)) (node (lf 88253503491431971867082756) (lf 99135754527527676485877768) (lf 16040943843) (lf 3375473)) (node (lf 33538393350187) (lf 8855446076609906966672) (lf 13577312604388730732592) (lf 10469629980))) (node (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 434201) (lf 123709890928797) (lf 3227907)) (node (lf 88521223397517) (lf 1564833) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 125906229436549) (lf 1925325) (lf 68727060930605) (lf 3219847)) (node (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 13651140118577370775602) (lf 13892911144)))) (node (node (node (node (lf 9463472261) (lf 139649520484396) (lf 9463472261) (lf 9463472261)) (lf 62125695672337) (lf 6510288969) (lf 8523833435)) (node (node (lf 5570256915) (lf 123159530176596) (lf 5570256915) (lf 5570256915)) (lf 33539064504349) (lf 1843297) (lf 3408153)) (node (lf 53328528744465) (lf 117111747322053) (lf 62129454227529) (lf 3473749)) (node (lf 3288670245) (lf 15906611405) (lf 9298240007368016167116) (lf 15301640199))) (node (node (node (lf 40133852274697) (lf 12482895930) (lf 40133852274697) (lf 40133852274697)) (lf 11879653521) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 117110136348821) (lf 138553901154406) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021045) (lf 6913024035) (lf 3326247)) (node (lf 15235080355) (lf 15503794375) (lf 132506789388457) (lf 3457381)) (node (lf 10994736881380318601250) (lf 53331750363153) (lf 140203773452463) (lf 15033171992))) (node (node (node (lf 95117487743109) (lf 15301640259) (lf 95117487743109) (lf 95117487743109)) (lf 33538661720085) (lf 53332555702301) (lf 1148555359906676926)) (node (lf 10404369013426501148690) (lf 1564859) (lf 13134568226422339960868) (lf 3277117)) (node (lf 99517413499043) (lf 8560226109437932765320) (lf 9224444023324234498218) (lf 3482023)) (node (lf 59927477723173) (lf 12470404363979179180050) (lf 16175177937) (lf 125354795368476))) (node (node (node (lf 1187857) (lf 138551887888456) (lf 1187857) (lf 1187857)) (lf 34638710399019) (lf 139103053717661) (lf 3350935)) (node (lf 121506840682637) (lf 581699) (lf 1071984270166999238) (lf 3195211)) (node (lf 8412526040113556504708) (lf 1925315) (lf 59930162339885) (lf 3441021)) (node (lf 7449485359) (lf 990910679573217476) (lf 1859795) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2446757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe641cb835a9207169c4814a558a760cfc1b0840f061a0f641fb4a5385ca01f2528ca510a5e14643ff4a518fe6146c43d4a4f84ee293613a87aa936719944d94943847e250a369c3770da526ce331863b07ce074c51e8a3f089228e420a827504ee0aac3e287ab0aee19143bd877f0efa1db43b4871d0e7a097452587c11366142429a86110c121f0a525c51d149313642f286109367105452283f1061a26cc2764a458bce184428985290f8628d43db425d8efe1db438e8415028e054c52287c10a1213b4186825d07f1251e12a82b705251c8639089470c89291e3b587690eda1df43bf871b0c8217b41f84a458efe1db438e877b0efa1da4308825d0bce0fca521c23f00f929062be8577116d28fe1b9837d090528f61cf85a30702120a51dc3bd0bad28e613b87be946f130427f448b8a7a1392242c48b06ea12124cfc049133d28d60c789b09467130450f4a3182de139a517c159038607ba516c1c3028928ae1218a29809606ba513c24905420982512c6150cad19c63ba8671000d1bb63b286ec944714743084a218ed61db43ad468f8eca1a3a50fc5bb09fd023e0478021009d287623f8a1b87c2101250cc61b142f118432047078e0e0dba50ac42911a5284e1f08a1188521002507c2a112a12836201860304d5282e134860308052826162826c940f0b7c1384a058e7e1362501c45907e5280619f83e509fe131c1c149ff8bda0fca4fec31313a927ee1de835893f30c342b084ea93ef190c4fac98507e527ce31f89f19222175a4f7c2fb13db08e4114807c91a3088c468807493d71cfc26b494f823a12a239fc94f0e7d276621089d893d30b0c13246a1928e1a82351c56f0c7d1a2634486a28d2b1a5403a49e7896e13c246fc8df04c1279605f826693c7063c13849e18c221cec4c549df805603124eec5fd13b705b413249d9877a12a24e0c9d910091c06380836e919f189c4e0886f13b6233c4e089dd058e27024edc62713b620124eec5fd04c9276e31389d984f21f224ebc86f119d275625b84d693a70c4c28f84de93a3116c4e549cf8ae613624e6c4db0be20fd24e5c41306260fe24e4c2d704e1270631389c11071271e30488c0938b14d427349c381ca04124e0c627137f09dc3e44703831209c233dc36f0cf61c0a4dec18109e926ee2fd831f08520ffa4dcc209027a07424dbc32909d126562608535132926d64cb816f035a139c274839b004a0cca4d9c16f127526c6260833f0a66140a4d7c535035526b626c85eb0c7d1bf61dd83c306de016437e87750d21266e237899a9357095416f829293530e7c2aa8382934f10f407149a58566094413246e38d321d4c37149a38a3a15bc30889a191aa18fa4cfc16f0359267619583fe93370f8c202499989820c9429984e8932f05bc19884e887cb125c1f2840e932b0574273422f845e01f24c9c5831323130c272498f831e140a4c6c5bb031e1402122c40d06b908c6122823100f919ce33986fd06dd262e25b84d893130f0c2eb48e98c2a18fa32dc24905420984474863e86ab0d5404283508cb3196c2f18658930f188414149858efe260e3b6871c92db08cc4b6498180fa25d60e0897492ff070403e497d864a13924bdc5ad0ba125e62fc864c92ef131427346ff8dfe0dba4bac2e905210cde42b833692e718b4319866e92e323ec130496f84ae003a4b6c159035125ae0e1829691a711fc1f08400866f234c2a0833692d30b8403e4967921a1de24b2c4590951246e48d874492c7070c0f84961846e05a40d8495f84b2003a4aec15f12ad16362c684e692b7059411b81b092b3182419f87c292af0b44132433786e20ebc1d8833706b91a0634089558ed218424a9c6150afa18fa4a8c61b0c811b2e0f286cb0c7d253e3af8780929b08cc0b281b092970c942744949896e143426d49478e6e1e0a4a2c22d031a06ba469c3af07620d8a354c6890d511b2e3c0875f0d951cee469873a928708b403e49418bae137c49fc759127b1df439d493b82ba003a49cc15b04c924de15782a3109924d6129826492670cfc281493188b610541fc46a58eee1a92497c2c704cd244e489871a925b08cc0b281a8925708cc120881a8d8b1ddc362492991b61da2493c165102d216e42d800e924b1db439e49239076003a490c8310a7a20d248fc3e50c092476127826492371e243ab491980ea0dbc34a87770dfd0fee2ff83fb09d11cd639b8734922f129448ac77b12271df4398491191ca1d62487c757121b1e243c347498e921db43c6490b8c5a1812484c76d0ed5241e26085350a012416471876692071234329490187c2181247fc47f0c9923f623c846d070523ee34486d891f30f8420748f788ce19023b0c7610bed1a2e03a80430d261dd434548f5817e09aa479c06303f123c637b867f80ea19fc34d48ef88c21292476c12300f923ae2c8817309cd23a6341877e8d0b1a1439048e783f207d409b81d091cb1df43bd48e38f121d12470c0f301e2015406b80d50cf3001c03a86750eee1a5233bc0070cf219da46fc6d511bb1d7c39f48db8efa1c6a46cc00706de19dc3b287008da70e0424446838d061b4a46bc61b0c7d23563bd88d38efa1da2468c6930eea1b3a467c15b02d6003a466c539031e06ba1bfc37f001d232e1dd845f0951232619283fe917b22f445a8513116d22f628e850d1179) (q (ReplayFast.packedGroup 6 0x262a36dc25512e91b6629f8960830b00d40c24183806a060a1efc30107bd0f1e1d383c6863b0bf418e45b7875a16da24ac3ab0929124e1d5849286370bf418d40438066010a020c03300810cf601b833c867700dc19d43c5874e0f121e4c3a707911a6617586988b93094c4ae4333860a0cca1eac3af07a90f5e1d783d68b870ed42e1449d8766127219ac305066917061da85c08b8b0ed42e245c7876a171a266c30b0999152e1da85c886830c1c1a044d587660ebc4d4410183a604045308a5b04ee135420c84150c1a183c3dd8a4f0f521ed44af87b10f6e119c05b86650492283c4df87790f0a1e2437386db0e8a1e1c36c8a27028e152c16b866d0f8a28040d881a90a8214ec0c087c10ed61f0a2a5c61b05060a1451286550a9604bc10080d501b20eac0de8493149a1b223b5c5ad0e3b12dc27944d584ee296c5318467016e1c6c3b586110a12293c3d88a0f0f0a1dfc373876d0db21c7451383f307f2051c26a830d0f82291452e87c48ed7178c2f380fc8e371dac3b4876d0efa1dfc38d8a6593fe1902531c2770f51298615a82df05f528fe19f84fe887b10f403a410181a60f9c12d82c904ee0bec3dd8101147d1a66319865e85bb1a6416e4a3f85920b945298063020e042c06480e5001200ac1c08a3e94b311040724a558366261a33ac675000d28fe0e881ee92d301140d44101859204044b449a9896622224b7c5250a5622da49dc5d10bae16ac1108918838b07140f848fd8ede237426f483b8f121b6a3bdc4c5028904060318101021600ac06447618a321842369c7890ec112be0e18290890b18d4148428d921a1d9a080c2c1020e0a340f740d38202034c08143e5891a103a081c2770f59034e1f3863b01a612244f6810284530e7c1d081f4820718ec1f384890da6121447e864f095e296c41d82770ef21dec3c2877f0f521ec43c4877d0dce1db405b82490e8a1da436c871d04c2051c13b82750f561ed430382290c760f9c2448485089219b43e281030832183c3db8a0107ca06c40d487c30a8206042d684f3096e1f02257c2290c760f9c24282b5095d23f631d83e7090a19944df465b8bfa09c2257c4af05f508a652782df05ce0b5c31d83e709121b4c242844910761de43bd877f0f121df43b687870ed21c744df86150c0e1954512848d14a619b40818411083210743db87a90f8a012c05b85ad14aa1f0a081c6070c2209dc3d487c5016e14741f98a450f8103f64fa864081a703f40698233045208e403e82750fed034e164812505f60b24092844905ae09dc49d82490c360a8450787790f121b6c142828301a606cc47e861b020607d40f780a10ac2051c32d493b85be1ec247ec0630f76294a21bc255058210da2efc255086f18d40e3829081ff235431e40fd81fa08e4114863b07ce23f403e40fd84ea09dc07e85cb059218ec1f388fd147e257c2ef82fb01fe048c33787ab00fa063413885fd12de059c0fc81ef1352082c21b865e81fb09d407e823b0466200207ec95f0c760f9c13b80fd04ea0b2447e8a3f0892177c17d81230f621f143d5807d0542283c331818d0ef626fc3be860712761da452c85430c221f0c0d5850d02d21f022efc63b07ce09dc07e8275059223f417382e514a6048c031866f0bbe02643d887ab0f920a84025893a8bbf0e5c2ef84830702239a07ec2c905be03f417d4a5f8c12144c308423d844e08d403e422b847a08ac03e4a5d8b2213b252dc2ad05421f4214ac31309ad097612e83f081fb048c07e8294949b1b943964a3d80ea048434987750d5526ce2c8816909d925fe46a864090771124507883b109e0ab4371c6150c8112261b8837909111a663718074887b1d4c34c4295890a0b2447e843d01f201f40e0828f852a17f4147495f882a10743df443d947e121421e895f073e120a4afc8fd147e121421e8483074225fc0fa443d887a0a4c081806712bd0a4e21d843d052523f61b88379090520ee41d88fd0fa10fae073848884bb17c41f584da820309dc4d9825d02021f2452682ab138e24ee3db84490c2a1904303877b0efa1da430885090a32148c12087b50f861f040c788cd0356008c49d49b1876a0ec428246818d021dea080c9b102020aac224876b0eda1dfc32086150f91040633687bb0f6a0f9c31d87bf082a09d430887ab0a1228f4120848500fa048c51583d304de040252cc241119a063c025804912de295e5298270947b0b94500894482030bec0808a01128a026403e4a018096012403e896f0e7b0634138425d84ee1f144d982770892097439e89c788321eda39ec73d1363181c3e4473d855615dc322877b0efa1da430885290f6d1a6e16b85578b4e195212ec2770d36097420a87be84bb09dc34d87bf089209dc4d9869b0c760f9c2ab81d3147a097221cc439086e103a12ec275055615dc322877b0efa1da43bf876d0e7a1eac12e8a4b110f063c4d887c08aaf0d0c15585770c8a1dec3be87690eb21de43c48787131e155c20a86110a261f0a2abc5770f3a221c45988ad0c2a155a4c7c607138d1a6e4d98277093e0d0c22482ab0aee19143bd877d0eb21de43c487870f921e4c3dc861504ea1eac2ab83e50f85155e30385ad0a26194c32a85d10ba6044c044821700ea1a6c372872d0e2a124c1b483c487cb10ac3dd87b50a760cfc1f28a5714020e0c2ab898e94af) (ReplayFast.packedGroup 6 0x412683dd01b60fd4369893b1232022404283c10ba60c742d684d3030a069256bcac90f81036e12682db01b60a2a552c2a70f520a6c3b488e50ece243430d85650c7a11643df86650f92181c2d58aa50ca907b60f6810a95ab0f6c1f841ed80c6294c0f64ad3884a21d2568c5ab0ca92b3e16282c30f992b363ee80bb0ea107b650481ed05f52b2e23185750c792b261278265158f05dc0b981630e252aa61d383ab09452a8e18082fd07e1217e1d383ad0ba11e7e25d8aa886ab222c42f879f12310b4e1aa87ed0f56200c16982770fd60b1c1278265058e2a640158669100214743fe87ef82c61c5a169c7f90f56107440182770fd60b1c330866b0cd2093c40287fb10020b4c30386110ece1da448688db127a2a045368a99049e099401587f70fde01fc5298aa30e2d1fbe3fc8a6f153200ac3cb87f50d2a03143f787f5049e2a6413280bb028e1c5c53f81630ff92b162d484f091e723cc5294ac3898a0c2a560c4c509d50d561aa8abf84f21f1a55ec60909e129fe5388a7f0ae21baa55dc24f15730b9c1384ab791320034005874e86ab0d5455ac2790f792176442885c8d5718ac31487bb00161aaa559ca4f0f5d164e2c9859d15632254006800b001d2abe0c084f2955b16ec51f4aab8c5218ac4a3435586aa29aa554c14909b12a9e05d892294d709e43d8435584f22a84303866b0cd2257c3df87c50a5618443b488db04ea1ebc163824f15320994050802b14de0d54434c0e701891aae3dd86290c5621a22e7c2c715310d56163866b0f7e181c4af86690f8a14ac3088767121a29b4540876f0df21dc439a86fb0c421ee43c987b30f522a9432b86550b8a16ac1aa89810442173c03a89610d56115c4e1c12109510d5616385610c9a18ac1aa8a9f13850d5616385610c9a18ac31487c30cd21f1433587bf0f761ee43c987b3099200341c2870112c21bcc19e85c90f5a15cc3e0816312f229ac18683550f6d26062eb898107861a52552c2d7049e2a641328a9f154704d41384aa18cc21f2254fc0bb0e992a7622584a4953705340f24a99849e099a54bc3a7075a17521c4c389070e0fe254ac309061618123afc7070ce6001c374824b0ebe0c72549c3a70756129a548c66111352a1e1ed80d908a62a1c21a4a8d858e2a32547ca8709252a3607389df849e099c4ef826495170c0417e83f4951316643264a8787b610c41f94a8587b6112c2478434821b0434087865695070eb41d5865294db18842488a6c9303175c2e983bb13012a0631082d90b62195253fca7109be0c5c375497992f213aa53ec0f307f20144186803094f71fdc53d42d3814202bc13382d30f9529ee005800d0e2d29e640e82c3123a05c40af874e947714b451d4a77891a29d62d6860b0ca51c161e287050d7929ce064810a94e3158c25c84d894df0f6c22583f294db0b6c32b448b8642122a535c3210a661392534c06511cd299e48785d294c318a42c3864c90bb002c42e4a5b85ae1712526c507112121860058860948b12dc28884d88e170f1c339870a8e871d0c26d4a2b8b2e161c4a3c82b128d289e0a684d8940305c44ab493f927e174a4dac417015e116c1f945c58c4225d2106c4ff0a0608342e24941843a15cc1de894093530c4c26d498b877e0ee44b049818b561baa4bac60b0b5a1952432c00b10c9258624784911231086e10d805303c9251e006800b0e9523c6129815f04c921be1dd891890db0cfc27f85ff081d1b2636481bc90d300343a64865801a248a430c00d0e552176006885a90af243431086550b4e141c25a86d28cf306d433c4855843a175a428c3a911e20cf2412c2c100c607ba242c1c3090a0032405c88908461eea3f8c873083e22223e9c75108461d32223c637088d1ed63e4842511011e263be87bf084a21da3bec423083e1eda122c24509651dde12c837c8eeb038431b89468edb0e7c1cd84048ecb09543b1c2eb0c660a423afc4bb0da51d762fd84028ea7180c202468b860a10120bec1f503de16142c8800d001605f21c1c2c10d150d061d88340867b0ea419e433b87520cea19ec2ff06790cee17f833a801b00341c1400b80160e0a007c869001d1d4642e800e8e9f21b4007474d8f6a003a3a5c825001d1cde432800e8e571f4c007472390c2003a38cc86f001d1c5e3f8800e8e27202c007471190a2003a384c857001d1b9642a800e86fb0df40074307860e003a184c309001d0dce1b9800e860b0c14007430b8616003a003c6e5000d1b8637286e08da31b9436846c98dca1b2235fc6e50d7d1ade37286b68d5f1b94357436f8e560dba377c72b0ddd1c1639587128deb1cac37a46ff8ea61c421efc76507bd1aee3b286ba8d6b1d9435a46f38eca1bca375c7770dfd19d63bb86748dcf1ddc37540758eea01d200ec6e700391b0e37386c28d9b1b9c36641338eda04ca2fbc77d0bed1a4e3be86928df71cdc37d43958ebe0e5237cc75f0eb91ac63af874a8d3b1d7c37c46978f121a5a21ac789086917de3b185f68a9b1d442a646978e9a1532349c74f0a9910d6391843487bf1c5c1ef46878e320f7a1cac70907290dbe382836e82671ac4099408b8d3a022a03ac69300e919f634b8074803b1a1c00e40078cfa001a470c2a311c11bf61d386fc92bb002c4da468b84aa2602019c0330d15251e16f89468f0f150c51547458a1a))) (q (ReplayFast.packedGroup 6 0x2d660ad816b0e9924e6129893896af02ec5a84b558ade2a92390c0af08ce1c841f94b53815e119c07e4b5182d609b22c6c16d0b192d3e15b88ed05f51b5e36b8260969b00e40684b4b8ade2d2625b850b09b12d1e471876b8c161daa350c6a101a12d1625b850b09e52d0e02581b08daf1b5c34186850efe29925a0c257060d2cfe3df82730ff52cf60d5809103590a5e0718296815b02dc05687bc9677118448b4a178c2a285a59cc4c102de0574183850290c31f6443049139226128a59bc84f054e1f9a48fc631123d24d60b18934966b0a8c1424a0d864e2832599c9ff0c790b3e16788f49663185c2b4863e965f0fd4596c5f109ad2cae227848f09492ca61de84a2848b12e41224b2784ee1ec2502ca0512a52c96227848f094519c633886e906351cee39d84d883f707fc0fd84f2964716e42638a3e810b09040d5405185360aac15788210fa205b40284083810602142eb4a338a6228ca590c6170ada18fa0a4c56902922362533ca670ca92b762b78adc963f02845754b1d843a27c64f886449637135c58cc5eb0c7925661278958962f159430b863e962b16c42d58918922f245c3204b13804200ac0d64b11877a14544bd48ef823a23ba587c16d09cd04ce0998358961b24343294b0b922a1912584c63d122a128a583c50b0c1616b44f3476b8a161daa582c5e50bd603fe07f861096071cfc3224b0186ba0c3426b4aff8b5a2a9257ec2c31239255e1de84a680eb05944ab405980ea1a4402c491392260fc257dc3e107fd2be64b0885115ef0c441a84af5898e1812579c46f0801291630f865290df0f0c43744dd8be213720a7c14f14890b460b282d11239246e48d84f095e30cc401584ec95df10a44644aed858e276a575c1470339248e0b5815b12452ba60b0817506fd2b9e260850295cb05b41364ae38a7e1632570c26b0c02094c275833106092b7e057846713ea0f0233ac16d09d112be2f383dd09ea19d4378833a839b08240e6424384b212ba0e6c13d039908be121822e95bb24fc26b4adb849e09c256cc3ff080200b419a46c98ad61b2256bc25706091a3618d86e70d192af61928abd09d12b2624c88f8957b17fc2014aad858a1f42553c653121e1742552c8e9153f24442e94a9b93d215f4535c8dd0f0218fa4f9c63f12221742479c0af08ce23cc1e049e98afa289a4acc2c504cd24ee26b85f107e124c62bb821d13e523ae3e782c9100d1766133826d04a605cc0bb871285a7247454c81770189068e5678ac883431f8405d8736833b093c13441338d3a1c7a08bc0d5022e03c205ac4171405000653586bf156a176414d80010a560b4c13c87c5058a1ea405a866d0f7d02d61e0877f13061e143668779121a119c29587c50a4a1f04284851b0f86130447587ad0a5e1edc3dc87930f66186c20a8aad0f92181c536819d0342068c49d89590ac216042b684e50e020c3449883f1016a17d42f880a70cee06dc09949598c360784365821b036a06e402b89189277036454248f7815e119c1e0830d11e71dfc4c183f88bb32ad4169861b000214ac28d852f0a4a142413c87c10f6e1f0c3e284c111d61eb415284c10cda257c3df84590c821dfc4c18a9901420fe418684e50bb228fa42bc3dd07e91b2625c8a268d7f09e4559460d8176216a2fbc24b097617da269c24d07ba17da1e0c61b054e23da17cc4b909ad091e1d683a9096a130455e888e848b1c0425d86768003000453541ed8e021bcc19d40db89920654280405184ca09b41298aa680030b4c13c87bd1566186c000824f03da1f1406d80510ade15dc103c7c10f5a067e0b989e880a307b43e2824f0f7618fc3c2877f0f021b344c186f9033e0be417982c505861ea43d68467043a27cc2e983b700a2104420c895f0f6e19943e482710b5a1f0c0ca81970e9a01f4023809900520912028c3b703da1f1410e87bb0c22297c2f386070f8609c41f887c9032a065c18686650e9a01f43df83bd0f6e2564023835f013214cc0288a9b0f81067e31f87810df21dfc49289830ef224340f687c5049e1eec0cf84110832257c30687b70cca1f241e082fb04e227bc109820713e6174c12383b70b5a02443e18245032a0c14016802f04d9067e0f687c5049e18442f285e70c0e1f24332819f0f7e280c050874d04da051c0bb84d90f81036e00081ed0f8a0a6c1528ac90f8215bc06d41ed8cda198c4af87c90c0e184206dc29b0002093c15287ad054e1ea43dd81ed153e2b243e0861b0c76172c0cf87c90cde181c308841108321edc06d878b13de0f0616b8a530cae0f4424684b281b710643db8607049e186c49e88e5078218f42f985f1096e036c3e18757067e065413882d710ad0f0649e88e509ae0fb431e419f8cca0b9c4af827114be06543e140018c361da447280010c7e190423384590f521efc162866d0f8a15bc2bb8ad680031eec14d82a5054e1eb43d48ac90f8207b40508a9f0256057c00085610ade1f1411d88f305f5000614d82a5054e2b243e087a90ede1be43b488e5127a1dcc3618767121a1ee43c987b30c3618f422c845108c61efc33686650f8a1f2455280db0c0e2a0438386c90001036e20c83ed0f6e135c26f84b5096e051c0cf87c304da174c19f8a9f0b4e065428340018e0e236c0008007127a236c18c81511399000633986e90e0e1afc4868a811076) (q (ReplayFast.packedGroup 6 0x7162c481c483f708d40fd450f8a1e27f250ec54116cd267e2a08b5c932b187c542448b8b1e122a428c03710a1108613c8420932314dc59148eb959e23aa306c0bf0c19164e2c5859290cb210443241c582c207124bcc3db07ba001c4bc4199827a06624bcc6f70e0e0cec562496981260132499c32508051cfe39f86428deb11ac239800c8daf09dc04a444f847e2d0a1fac23f12d10f0e18983f4825b0b7c09641fb82ce25a2096c25504e1032e4a186d6812b09e42108829104620ac2118607012a209c227812d0ac2032c41683c3106214744ca85730ae2158c30888070ece1da411988e3121a236c37a81ed160e07ea36bc18f0a761b5c49946f59056194c32c86130bda188416b89b510420bec3e786db11d907b624781ec8787158422786070846150451a88330a261bd452f818103121d9c47184f3096a28c43a5412d904e113c30384230f32208c414812d106228d4419851314be1d9c3b788e3121a1be437a85d10ba606041dd83c309e617ac25e86530caa07f44b046f58d7a1504415874b16d6057459e8a528d7b15044cf412d904e113c303882b0a3a18443b786f90ba6084c09681fb9066063c29d8b6116da095c3a5412d8a3a181c308876f0df2174c3b4893d0ece238c25b8b4509e21d140fd812d03061af437a833a8daf18040c7853b16c1113e41585ad0dae20cc300818f0a76113a36bc5a70b5a20cc0c7853b0a01113e13886d716c1046e472863c8197108c24f811b0f9e047409980cb05720b2c4108807089e2644418444f8c42181c3cc8823105214744ca89790c22113c22f87670ede243437c8a6d1502260410f8b15123212e45c940cb932220c40658978932315041928b6912f9032e22480ca92f7150427249798c0e147430887670ee2238c39a84a5091a10a447c8339067e2c1c419475b8ae6085c2e943a3864a15044c84133893e172c327866e8237172c327866f059a11fc065c64d13762aaa04ac423105609e4210849f0b96193c1a180cb105a025408d811d019e047c3e7813309de290c1d1856112f20b3423f875b0c9a20c42a28629155615cc1168807046601a447349798b9619ba3adc2cd08fe1934555832b143a25e405e815d0e950e8e29483bd12f61d6c187c90914bd04ce41587991486208429483bd0c0e18443b38771121a1bec540885106ad0256294860708461e644118829012a295c1d188310c2226540998339061d26562b78573173e20da1d1c833068626542b083a294af127c2e5864f0cde108c04a8833031e14a41de83430c0e20ac24f85cb074615844ca88310ae61844403877104661cd425484490c9a17f44b98629155609c452982e514d126560c78535098226544ae874a874714a430384230f32208c414813306721844187c3bd0ee21dbc37d87350df20d5c1a884a9094e174401f838d091e124458a41339066063c29483bd0c0e20ac3cc882310522b9c41886110ee21dbc37d87350df2129c2e884910b4e16ac2d8850715f2180403f8a56812b14a41de8343012a297a066c33109d625e4261846f08f6002a04ac5ad0c0e1d9c3b8876f121a1cd437c84a9094e25ec2ea8393091e12442b08213012a033441b857708c223aa066c799104620a415c82cb1042201c540821f0ace246204ac449093e03343e78461106e19343098aab12ea0b5c5b582fb0e9604a41968061012a0e8a066c4ef1056172c3278a431042171416b8b6b05f61d2c476866f017a08b450e83310a89032e29483bd0686181c21182790842127c1f3842f0c221da43b8876f11b624f437d87350df20334277897b0682158406589650952129c41b844908b612343e7840f059a17ec32640cb877a108c29486070c221dbc37c827908421da446d893d0ee21bec39a80cd0b5a1754109897b0ece24344158799104620a408a811b023a033c065811f0f9e0d645378a43061e208454085c512320b5c2b388eb05f50336419818f077a208c4148b4f06720cf43788ae710620c4c099835908ae112c06686eb0ac62cba573c53515cd2d3e1ab835100720c4c4188535169d108613b87ea8267108409984a897470bd40d5422d928a06341168ba3004606aa5d1c077009e25120d6cb3d009e06b2174c255031a0ba41384ba1817a1d2a557caaf04e12e7e1658806973b09c4301840e9737054c5ccc5731691011611f804503612e5e05789d092cf259c2e24b958992062c28045db831e14142ed81aa972706e434b4b9182d61d424d4c50f096e26a25c7c311062a2362099c313019e032c0994b8d8c2a194a5c5c7df01761c8a2a6c5a903721532099c13313952e2601281a8970f056c5c2c16b0e9d237e2b9815311be2d225c1c2ab02a609825c0c0c10e99246e48d85d096ff2df4301826896fb056c0b5830896f709bc32f4b798806100418684491606135a5bbc40308020e6419a4b75877a10845854b7382b605ac0074b0b823a118458584a896e30634177827096df15bc5358b4a96db06ac01181ae96d7095c3814b6989da17e4300813b02de2a525b3c04906520d7a059c417049202ca5b2cb65106e0a7440e4b6585420a944034b638aee23a236bc23f14a502ce05984590dad2d8613881af0096294a5a7cb390359290e12a82df04e206345218b4e96bf15bc22c85d3122218f2481c33f147e240c2074b5d809205bc0d84b5b84da) (ReplayFast.packedGroup 6 0x53c1d883b50442171c4484349910a01ec02885cb0c9e18ec337849f029e1354244844901a61b8c415829b06f504de49c8136844301442d686070f760864442841d0a5218443b488db0ee61a243b388e30b96193c31d866f022a04943ec80af08ce0fe41f980d10be20d24278407b80f608820e8c233020101ee446822b029e014428e856f0b96193c31d866f093e181c30a86110ed2236c49e88e503a218f4442844908ce1f6409284d500f628240508b2f062610ac439437b926a04dc57243798ade147458a42198bba22341bc821900a10de61f0864f0c76053c1bc837b02da269431c824f0c0a09a426280c1061517761f0860700a2053c1d883b30a3a177441581d10efe242451686108bbb014412d821984321eec36b888880f7053c0ad807a829f053c3fb45db82da06722e0c14f0b821fda2e3c535146d17060c785351361169605f8ae086e30b9c32f42e386f60de41b8886507660ed451882e30cbd16762bb863e845708ac3dd459582c605dc1844593862615bc1f881e7930a18f2028c051112a0ebc1da81e70bc21eec13c82410fed120e15f826684330ec41d9842711f1079e44a814f0fee14fc29c8543111a224443986090cc619b4334889d1112079c44c876911b624f447282191056120c0e8888508b20c4c4e589490b1702840a3826c895f059c543448582ce009c0fc41d189060e1449c81d089070a6c161895310210e16136893900f50b860b2826c859f0ec41da85f90a0d0b0605f895884570ec41d98411083a08aa139c2c713bd01460a7805080f3059448e4051912a01443fb80790bba08dc0d58165044108ae47c888480f31fdc44a80510bba01e44158165049e06244ad826900421c2203cc8950fee08a40288591111a01e40c788910a1a1844336880a8453182411540798ed2239449e889500a2164444683790b2612bc3fb823700f215841bd83710cc62274474829b05420ab44328861031e0b7c44882fb051e12dc28680f7059d01463fb889504521774408856107620dec1b886690cc619b444c85a5113a181c10c882b02da269402888e90efe242416081e704e50b061d883af143a062438442738bb62242115c18f112108a644a822906f60dc42d2853f048208aa11ec53f02da0212115c1ab02da0882114c669112907ae127893904ca01ee0b5870880f30de403d837b00f2164c0f581ce82830afc1324079912a0dec03c814103d7073409641e9883a1eea0f3c8730fe21d820a0c141112a01e444c8561038607a42c881eb111a198c336889d11121854305850d162a22140f382219056086613b87ba83cf094413581d181821c220a0c89500f20dec1b88891028216940f481eb0bba07443fb825504ca09d441541d1831e26c20a0c37b0b2214c40e689b0826f02ec384407983660ec403d837b076a21040e881cf0012050409b813d0286079c0f58a4d0b2201e4132882a829f09e43dd407991320a84124888d0c36158403c87f7029e1ce441d8a6904e101e603c81a90356150c027420f841e171a07dc2e900f9025604a80fa83eb25bc40040fb8582070c3b2859d043207d41bb85c101f5084637e8b4883eb08ac2ca81f481f70b7c0e182c10b3a27b40f7815f026a086411480fb001208444768a728433002411082c105be12120c9c0a11509032636a868311ba1dfc4d6409581f616740e1800904420b044f681ef02be025416f8485019208a4085417d812a0b040048221038627b42ce81ef02be03ec2c5863b14e608a424140958582002411081c313da08f42ce81ef02be05f45b080fb032609643b1858b024a23b41708211048612142d38613070a25cc04a8b3f105d025604a88050dae1eaa04ac1ef028e07d42b080950f261f043e487bd0f66148422c8b5f0c7a1de43bf890d124a29c416782190bca194a04ac273012a20e2516c411081d162e0048221145a162c0e182c10b3a27b40f7815f106e28bc51a43e591c624345838a7506720f92516c1c30b3a0b045914973906a200413987c4847b062c51640fb8582002411082df090a01a407d823d145d0b3e0fa81ef0ac2051c26c40fb83860b0414780090442121403482430bf6096416789ed03ea05f44b9839b084e03ea5b0c16103ee2d762c48b5c8b3b0024110806900c6003431a83828b1716742c5800c82fb07d42ca817c859f057c1674b5d8b3600325a7c6350c092ce641a8975106503ee1ff80fb08052c8e4f681f4904b0c7c23e83fe832704d409e8193104a01f24b5c327017a100a49fc02f06091dde128826684430b0407086370eee25aa10cc2210432257237ec5ad127d078e37e81e285ff0c4c17f4b1588b2105407f4af985ae2892562c523156f0c4c20c8b2e955711641fc46cb8afa05343654a8780ce07e2102c657040a194a0e4c2e103920a42542c8db11ca2cca2c1c58309cd29a616b828280bb048c02e810a8913122426a4a57952a0dfc1be8638945b09642648159145928d640182730f8d250637d8350895f16542c28ab6888f03842234301860212ba17fc14d128107b617f81ec946318cc317863110c91d7e17e875e895f17c425749418a5a250250cc2fd171d262e1d5898a92c30eb458a486f874e21ba312c625150d25761d5896083db0eac0f6467185fa19c2242c25909091af635e895c93fb14d459c4235854e2862028c2a500a1)))) (q (q (ReplayFast.packedGroup 6 0x6043b54a2d81821d3a513c3ff03fa0c1215ec251057a279250ec0c1001d283e136826504a61832502c57d1409160e26185828ab70ed41ff4037817a1d3201ac037006a13d2266c57b09ad050e2ad8143099925e6393868f0085248e005800d15291a0e1f380c487ef248c13640ab862e15c41fb401d81560072108c21d0421159e20986828a9b159c2a643c195520f0218ac5e712f1007618a801c92ef066c4bb4245860609122a6c6230a9902ce15080b28003066c000484185762102448c49f112127f6163893885c30b0c17049ef8a561eaa443c5290f86221c3db490f88c615ec31e485390a61f322cdc59b0b12251a1d2c00b07492186314862b10c10bf617e830309ad1d0e541890f152d084628b8210803b01540aa803d003a1d0a117c543045e27b40c681aa93db150c1178b4300f9279e0c6807c93bf06240d541ad962606b21fbcb2d07ed26c609d830a851b25d41468a5e92ef051c4768b9916e525ce20c86108e3f01243a644838e3e0504241802b0611258e2d6850b16a9257e2bb8afe842305342b982108fdf1f2c0b5872a8a2305b43f74433896e144451340418082069206fc43307ba037a476c8ed12b705940ad816b0e2523b63f4817111d9250e0b18976921724e444ec89d0fc905061288140920b00a4199486591b60a6c43283f891db057c38b489d81761d3a240c4811139234e01080c486b324e4136816b02ca1c4a19ec35306b2146419e471582ee1d321e0c67f12ba1c541e0489d8b2e1932077c05301dd1cb6396849291330c5c1fc48958986139a1c9c61f091e195a1c6c38d0726137a448c42312be1ef2446c595080522261f18af2910b09b449c8b8489ab09a40b684d48b1b14e42c64873898a252a26ec925130613741f84865814209b22c6c4c10b19215e28689e6815302a442b46598cb2195c30f896090a7057c395484182be258a415c1511055120e12884828e3f094448541e98e3e17ac0f4482b8632136a3f7c1770fdd1a7634e876e904b2414308481183660512405c4b70a2227a2402c3250a7a0d6a3fbc48f15391fc634086408fb306340d447bb82b62e423bac50d0d011c960ad816b10b51c2639a87708d170c24345419984aa0a44138820903311b6e29286108d7b0a6c1364683862624f446d825d1395111e1f1844689ab09a40b58b76886f02fc469437181822a520bec2770c121f0c3928665086e1c9413b85e3149e063c17382710d06032c30085fd0f7e1f1c3e087b706e2198c0be87c50ade0ef44f985a70e110dc628483710b811226300818f0d7a135221bc6610e49086623d876482fb0b9c14d82a1055a0aac3d887a90f5a18cc3ba817d086e1b6c3b2874d043208c40a7810109121ef23b2c00b001a1d323b1c62f0c6200323b0c0930bc11c9630389be8e13141c206865e82eb0cc40ba84ea8dfb002c00687228deb0c9c20146d58bce0c4c20983f08d7b14d435e4683831e032c0f345dd883a2b4a282c5390b7614122e3c601031e140c5b68b408b4b14d426089970b4917062e088b70a4621f22e0c5290a3a21e22d2c60509ab063c5a08ae689630f842148824891302f423e805c82f3002c0bc43c1878e128a1dac33106560ece0068304876300340058736875f0c9c18243858c660e121d2c00d0e210e1612a8604870714bc295887c816b116405a437b9156143c45643718b7614021a4c00d06110cde2ae814481f70f84577405180a203ea04ac051012905f6028817c8197014406542e380a22d72167c0510de9033602880cc852b0144521423180a223b2117c051045d08ae02889ee80170144005400d80a20032114c05114a508860288230843301441c1407d80a201f20f3c53503cd07f61ff802d080107ae028894283d3237426b41e7898227f435e81ac816b079c05a41bb8bca06ea0ebc52109b106ee2b98521144d053e02889ec826f11fc237847b10c101463dd827700a220aa098c24f15d901ee017833480a3053c0288899058e07aa028c07b00a206ea03dc07b113a053c1d983b50452182444882cf06e10146098813700a21eea09bc07b05c62272098c76911ca04dc444807b113a1f6411a82e280a31da4472822b02622214028814f0c36075c4d1863f111a15842bb881102d20b242d282771055075e0988885029e0a6c150882b017e0e120ddc22b00a2297c30888910a3a1704446413780f6199444e413183d201ec44e82e3026e1dfc48480510262297c448413180f62274028814f05c604dc3bf892512121704446851d026208a430841378c3601440a783c10fb206ec31e8a0f0c8215dc415829b1022059409b826c837701ec44e84590cca2222098c0510a3a15bc0a783b1076a26c4283853b096a0a54439407b8762053c03d83af026228743dd8219110a107402885cb0c9e18ec337842b0b820cdc448803914be1dcc3b4868911ca0d2408a812501a202bc3ec41318f760864442841d00f601442e5864f0c7619bc24f86070c2a214c1d288730a5218443b387690ede238c48688e50df22b2c11084b106f611442e088910b5a25d453a811309261c9436286eb162e159425e85d30d2e13cc0fe827f03ae04c40dd4137826e053a1bdc07b0c2a01440a786e30c7a0a6c2b08577102208cc080882b15ca24e424287088443086402886070f76221420e85290c221da4472834900f6) (q (ReplayFast.packedGroup 6 0x4fa0cbc197027d062e0c5813e832b065409f433f867e04fa27dc4fb027d16fe2df813e8b7316e409f45bd8b7a04fa264c4c9027d063e0c7813e8a7314e409f45358a6a04fa29dc53b027d14ce299813e8a6f14dc09f45078a0e04fa280c501027d140e281813e89ff13fc09f45bb89de22f22c9c5bb027d13f627e813e89f313e409f44c7898e04fa260c4c1027d152e277854a8a8b13bc2a2434189de0d022a3c8cd027d14c6298813e882713bc2a341e98626104c22c859303d20fc2431c4511539212608f84a89067119c3f848198a5225ca3e1c61b059d157e1558b62827f04fc41982770f85083e1c082970c02157c10789a7051d1d0616f82550521075e3c1874103ad1ffe22c895085ab0b5447f40ab88ae02aa12fc17d0c221da4472893d11b611642b787e11722097c32247e188b215bc59947a185962a2239bc1eb05f5046622d81188e07186451a459d8aee2c722aec4c50aa7095c30244db84b20b7c381443f83122b221d8c24905110d3e29e897c866b15dc42a42cf854a16720dbc25113b506d6060826c8233046425241a188b6253a09fc7c3027e228c20e824f111e218c3d081a1153209a44ac829b05660b1c16187e1109222fc40c8467036a0b5c1738229118201fc371827915be23cc3bc87ff0bea20ec0b681b7116a0c6406a41b58342093c13487c302721cdc0b58ba88343068442482df134a00ac09c873683431f0c0da81a1059e247414d82c7117e2ea430d813f1146119c3e1841d15be179c3f88509066a2b6c0c68737008a01f219ac229008a1cda167c1b500561cda0dac7c3027e002406282c5036904fe3e1824f059e212409f88bf058e099c06081b50e6d0b3e12782df134a0acc09c826701821cda09fc13f084e22b416087e108c21f0c08e84290822186c15382350f0a1e0c344873509520b3c3f8898f04f20b9c3ff8b6b0e6e0cae0608a96859f21ec2918a51069e22d406880a10bb504fe09f8bab01821cdc3e181b592722ea209fcbab01821cdc05082c10fc20f843e1824f05360acc16382c304c6212445f881906562bec09f898f036a22d42628ac10c0a0e7c21d8553076106d60da88ad059e132c302855d028a06245d441b58c3604ac44788630f42108c0da8b170ffe14240c481eb035504fe06087370256028416087e107c21f0c127888f10c61e841738adb16d604fc3ff8605174e0e7c23984eb115a22d40dac14d03690cae16388bf0566212430d82c310322eac131829b01821cdc16087e10f86093c1868335063e0cac1a0887b116a23e42128523091a295446084db115a047459d43359756030439b83e1049e0cd446082e7174e2b6c09f8604866b0c341618819058e22fc15988491756098c14d80c10e6e1f0c127843f116a0cd452a88bd0a4a08bc3ff443f8c9e0f8426283250c0a0d0447c8279087e1ffc31c8189066d29562be89530ef21dfc13c883b124a1ffc26b818916d612d42f9814505ae29525d5c3e10f86093c1348403127e056c5d4c2790ffd2e9e318862f07612e9653083311336002a171c2e3158126b6472893d029a26b25cfc56f0a3e135a5cec25302b623d25ccc8d50c892e4658284d8938b13044e2473f82fa092431086d28cf305bc02245c78a72171c4f1428588c22da206ac621050a261c06a80d70cf1149e293857d0e7d0ece19383b2971f20dc15387ce970b00340058b77860a0c241ff43918afe07941c884de8d0b119c31e8783015e1a141fc44af8ac212ba439c53d10e518de31a863693d727ac31e4b698aee0abc32246178c2e15a431e46ed8dda1c3a532c8db11ca2992306c60d0fb52d9e04a87ac96c30f843028253144d195e49a8b8082230b6c14281110cad2d7e01b840496bb28843084b55858e2aca2adc4110832156c3de41db83b6175210cc46f04312d26163891c968711fc07d41cb83960a42470c2d90506080432a421b8056030a10ac375070216820dac11d08c20a8c2be861b0c861e1435486cd043623840da821503c12cfe23a83fe965b108c36d4b2391c624343b58b0712ea29d40c0833905ae12345ce45278a4e27a258bc4610fe1287e0c4896c931b14e44c649b191da24724d6c57d1359248e1f0876c8ec700bc4d846fd8a122bcc491800b001a1bf42fc83070a3a287c3b14af59332058c0bb830695e718bc57a4aef82da14fc0d8497f92fe297a09cc135027209c2511c41d14452b9e05080af14121f92572c18f13c6180428148958b12225256acad5104d2b862b788a095ab15bc5ba458f876a163a282c18f0a092b4e1b88268959305740d545f796d61c4a26dc42715910fbe22b844b07de136a18ec5f7063925e658c84d883af18f42f581d6913325e406845c388ae22622acc0270189082e2ac820b0b852a761ed83f28ec718bc318800b0ec6003a54bc16b03391bfe05d87188d4f1bfc3534a879506185444b44db848a136a0dbc24b036e261a0a4ca69048a136c0a484d694e7051c4a44905873a2412534c45115a910de2148436857f18b415f864c94a70c942a0816d09d22af42fc84c506e10ece18f83b2949b16cc32a404d864a0d841ad8093009a008c0108abc948717fc2648a26946f1854351458196ae24e442d455b8bf618a4315855a8adb16042b68706946b11441ed80fc940b054c502458f8b1e1392518c0c10ea118de31b83b4945f) (ReplayFast.packedGroup 6 0x16344e288930ac21d1c41483ab075a0e9c3038529154e18840a0883e819b13040db88710e8e20a41d583ad074e0b1c33489351126120c296883f0c42181c3298aa70e861e342b0821d1212203c4b981731106033437248af8e8e20a244ac99116c1217e3348892836f19ac44f86691126217c3a388291522181c33586110ee206dc39a84491551217e3a3882906da0dac1b3807300e201bc295851d0fea0d540b689fd09822ce437241b79522181c3348893058e1d9c0db890d0ac2225432641b78c0e0db41b5836700e601c403783ab075a1d9c3b7890d0df2194c42f86210a56147441f87f5036e0d520ebc56f03ad22ae31088e082231884088458f86ea163a337c2ab1409111e2388446896714fc4d9449f893e19ba217c49f085d04a624f8128890f127c24343d7893e0f5a24ec49f0939061e2598186824f049c0c34497892e061a236c46d030d11ae2358186884f109c0c3442b8856061a1e8c3d1030d0f3e1e78186893312640c344ab8956061a239c473030d11e623c818687970f2c0c3447788ee061a336c66d030d12b6256818688eb11d40c346678cce061a332c665030d049609281868cd719ac0c3442d885a061a44fc4230f7122561d583ad0c26189c329889a8a070cfc2814877884a1ee2422c41f07560e9c29487dd0c2215843b38771121a1cd45438a830946184c3108449107e0ae4326482f8c221a741a84815898226323eec41f0a522d7442f47bf88b22aa23ddc3ab075a0e9c30a8aa68f3b15bc25b891a8f132c343b34751883a1ee23a3c2770f7117b61d483ad09e1013629e804c8013002406144ef85862a6226ecae91129061e54b81870f7e09dc41783af858601e21bdc1d3058626c20f9c9b903e50c063188604830f1efc46a8a39105e061c2f685390f76063c0c3c4dd01421efc51c882f075e227c20e85ed1162205454b8301115615f428684b706f61da446d893d09de2adc26c8acd10ee051c2a1844f010a061c03e437b860222ac28686090f7e0ebc44f841d0c210c061808a39105e2a5c2f6824109ba2bbc4ed80210ea10c0654b84dd01421efc51c882f075e227c20e85ed116220543ce829b04c60acc16288450fba186c23388af0f1213bc4fb877f0e8e17c44c1892507f222cc455837b0a1a136418c887702960c042a18181010922ce1d78a39105e0b1426e8a970bda09044698aee915f28e441782c50fba0acc42284dd04c617b43df83af113e107440a88b10ac215f4455853f11ee13b2277c8e511b60abc23384ee8f771eec042478991620a6c16287dd08ce2cca26ec7bf11aa28e441787890fba06744588a39105e0ebc44f8467102a0abc3df841d0bda051c0b688ab0afa2ccc3bf892509ba1d1418988ae8f131eec50443af947220bc1d782c10fb90ebe3df83af11aa22c440a857d115615842f68a39105e14fc4a18a30875f17b41d78789152e090429f843e8f130ebc40a88b1055e17b43df8a39105e22ac58e88b30f1223543fdc15b031614e40424789916223a43bf8909124a181c2f688150a1a202c3a286110ff6051c1178788963b198c2f64ab9832a2aea518c5ed147220bc0b6853f167a18044cb8750875f28e44178a31075e2ae445587bf147220bc13c85db0ff52ae640a88b1055e28e441787bf04f21fec58e877f124a2bac51c882f16fe17b4458874516760c34202844915722e4259dc7450bda137c55cc523115f2b9443b43af947220bc51884110f120f841d784028ddb0b144f24387870e0c6c37683c48bdb17b451c882f0f762a5a43dc5e30bd61cec30845ed957222c451c882f115e20542bb87bf16760abc59f82790ff62d8c43d8609167a227c20e84670e4217b43f84b3d946209a243dcb3f1162063c483812d05ce08a442281eb11662cf430d887b0c0e14ec455878913452d8e2848513031e2e8c4834b3f9472093c4174b3b957228e441787dd159a28e4504882e95732a5c51c882f04a622c431d8189157219ba46ac2790ff50b3e30d82cf11aa206259cc541136d2cce32288b0963b22c431f861b108a0944159826695eb1b6c4d6876895e70aac28684b714092b960c782410f0e08a42e3439787320e5c1b24ae1923e0ed21fdc325157a0fec2024ac98542235a54ec93f08050ff61fe82688ea3094c3a848b191622a5e3fd82790f7d2a263008506916328e441788b1058e1eec48e45878b0e0e8a52ac59702ba2b02517c907145e09c22a9c4c90aa5077e0ef81d90ba5294614f82609487065406d869b8d3609c205cc0a90172091251fc2ad142d02560e18095052d28d64ff8834946711ec2378ab093ff09dc3e240d5854603524f5cae111491f4e248810d09491bf6214840e8c8708742e9451f8e9a0c141848411083a1f4c59f885a89df27fc32141e988b2147c189856f03d217b42f889ea841f13bc107414389de050a105c4ef041504fe37e813e938b271409f45c78b8e04fa4f1caf5027d26364c6813e935f2bcc09f499995ca04fa282c505027d2646521813e90db21b409f498f972a04fa483c9e3027d16362c6813e833313bc0cc4903920e04fa244c489027d0dee277837a919b13bc4c745a58b4a04fa0f3c1e7027d032e065813e918313bc59c48bf920604fa45eca3f027d0836106813e916b264409f48ad946604fa06dc0db027d228e2778a50911f266409f487b935e))) (q (ReplayFast.packedGroup 6 0x92414f859708f6184427584050ee6051c0508970843718a431583b50bf6086c202847b001a002c3888541149d086e2fc86290c560ed412d830101ce0d4c10d84ea86a718a431583b50bf6165c324800b01861012180c301063f09dc3db43018c5204dc07d42f18d5608644dd41798c5618a42fc84e509d2165c2cc800d02f1091e13b86aa841b0f441ae41b7888611143024173889e1eda09fc2a70fe101161738044819f05b4493404583d6198c0678adb0312093c3048415008a2bb44ed85db0536028405587c7118622743a7811d08b6267c308887f0ee21cd44ec40ab882a116438d8610808b01bc33180cf15b606040c4824f16e2182420a86610c221d9c3b488e311b624f447280ab08b22a8c09f88b7096e185c03e84f50f8a003c5b980450a8a0d0c19d86f102e6218c54283f9071e1baa0b9c0a1015e28243f141418c8a051c35e413f88b2239449e88db082a04fc3e0872302d605045328a8505361584520826d090a205a0a0c0a1015e28243ef413f88b210544bb87e10ade028435e8644815701bc33180cf15b606040c4824f16e2182420a886b0f8e230c45c807d168a12dc4bb874f0b5213d4573804514de15141a1833b0de202ac37540cf8a12144c2868adb0312093c5b8807d0cc622dc33c800e819b01f4114818d15b501ce0ad818916d608a40f5804b035101c6127853502da276c483818f05e206aa037c0cf11061d44066836d06d60d9c039807100de0504438813f02e619b4449879106aa199444d8a870f1a24243088a5f0a1214ac0db84c10fea083445e87470a9e2c3c4144173819a04fc0678883112e1efc397890d150e226c39989090c22050443886631126297c29580cb0fe904fe0668897019e220c2f185e702fa20a40b98459027d0506123814102e7181c332889a8283091c3a38829019e220c066889706da0dac1b3807300e201bc1d3814106aa19b4449852910320c043b7817302da1be440783350fe90c06294883e848f033444b80cf11060db41b5836700e601c403787bf0e5e1ccc48689090f3a1fd4123897302822a1c40c851906aa226c40a8892848f1e743fa80cf1106033444b87bf0e62236c22c874710520db41b5836700e601c403783ab074e178c30486d516120d542b084c102da14d4273413f95521cc446d88e514061904050829b1531033e067817d0c0e1824414889b049e0b9c3dc890704f21fd2067c24707520e9c067888b027e21c43a3841f0a4620a430883530ee20c344a0413f827e18042ff85f9019e222c214830108061d1c41486e506a60dc428684c8860304fc067888b048e1ee4211879111260c0428688250bd90c062148301132104fe067888b019a225c1238675027e224c2b7851d0fba1d1c3dd848310e220a444d83270d3a247c1f089af076504fe123889f027d0c0619f88b508720eca09fc8af0cea033c44580cd112e091c1d583ad0e86142429285230a1a1fd4438831f064e1a742dc87d715521cbc4868b8d11360c0409f47d7848e033444b844908c21f5c05f8a108b730c9c1f18309076616e44c747438cea0c34067888b019a225c1d583ad07520e9c30887670ee2238c48686fb0bda2e341a8889b0e8621c233ac0cf1116091c33a88710e8e107c291882e8ceb1ee4067888b048e108c3c888930cea1d1c286882f86a620a23c8c51d16ba211233ac67511361d0e29b8593117919d60668897048e0eac1d68b8d0f221cd43dc8277084623bc41482c10fad17b628685ec819f22bc06786e506a6142433a86010d3a05dc27446758cea21c42848743018205dc2148abc8e8719d443887430a361fd42148a528e871d0c44746758a12146429784c10cea1fd2372c89f048d0d4e0668897048e0eac1d386110ee21cd4251844908c21f5c05f8a1a819f091c1d483a7061a0c941988871083e033c44d869d105e0c94438851910bd033e123832510e2107c18680cd112e0eac1d683a9074e2e343c886fb0e6a0d4c54980cf0f711a7612986e4848f033444b836d06d60d9c039807100de0eac1d683a70cca19b444d88930c2a181c54387470d3a2a9c3c788290ac215dc2b786b1101e0d54123819f02e6094c27583310dc9217e1f089af09822b8234ec36d06d60d9c039807100de14741aa87471052144c294869c908b033444b83ad074e15bc28e85d086b714dc1e7842d092e0cfc45a83b306b517b625b85ec907f0eb41d483a70c221d9c3b8876f11c61bec37c824706a227e42e8479d84f21ee23a1c1630dc91a762c688708ccf0f8456c458d8a6610b44f18325111e0d841ad816d02ee25a2296c533098225f2241c0cd112e0eb41d483a70f390afe19f86fc836f144c294833f10e103363358747105203344fe86e50e8e20a416380cd02d62472066c85f113e1fd424182bf019a1e3448481b6819b03341d58a751521120e28d80cc857f17ac2f180cd0bda238c3b3889f036f033452f885e819b0334548414188320ea41d3852306260d4434e8972819b05040db8871019a14b44498607028e16343fa84830a46181c3a388290ece1da43b8890d127a1cd454185eb0c42136441f8561057e1124333841f155116363a3882902d6056c372452d8c0e2114335448390ee1b6a066c36d00de01cc1b3836b00e203341aa41418e8e2d2441440cd828203343fa4141836e21c43a3882902da) (q (ReplayFast.packedGroup 6 0x33c3b488e50206201c4098713058e207415988090c360a6c3dc86a110361a8c40b85db018217da350c103100e204c38982c7103a0acc40480cf0ed2239416087cd046a19b2067c103100e093c0dc8103100e093c3dc89070c121eec406823f00961f5c40b80cf0d411f5e081880710261c4c163881d0566202430d824f0f72241c304829b0f5a1434308841108461994336881f10360f843df47b985e61ee23dfc6a307ca1de23ddc7ad084a1844291851900e2205a3dcc103100e204c38987b58f5a1e9e13c87e88cf7036c33d85068503063c29d8280893b10a424e479d8112151238ec1810e3a063a1a2c4b70b5a2c1c26b83450ba11e462138afa8a0714ec28144c5898a1392389c9390e262a623c6c48f0c3e1fdc10280870fa6153a3afc41d0f591d560818806893b0cfc24e88f88ea3131c5a7471381821c4a02cc2a5146e1de43c2877f0d9a249402c46a18a8206c2302c42906c917be17d849f0c95132e4b387c2866f132c19b860487df04743508a16850f109c44a402f805e2e22140c22903d628a20f9c2810bde0a1a054c0a907dd01961bb839b00ca07ca113c2270fb11d1e105865f0d3218bc4dc473b84921cea3a1c24914a10dce1bf837d06e6121c5c2473d88ce299239dc29d11bd0fee2a083fa8e671ebc15087c68e5f1ec43d48b67006d0af63de87b1057a1ea2394c24105f51c6e3f687cb057a1fe238cc2b315591c2e0608ba48e0f05bc59c4087810e1292380c5350a622002043c08709451bfe06083728d7f23c435f46fd875e1f2a377c24f0c0e18243f386eb85ce241a36ac3b50e511afe395817103691af620f86108ca3063c09645eb8c12145c25b814d0ae61cec36d455b8c2e1e7c31e85eb09ae20ac18b855a80bf08e402f81f88bd3107c29187f08a07062c264850289cb15044a540d98ca2139446380d913ae2692272c6bd04e503663f3884f166e1afc06c866d118906e6114873d00f9036612787c90b960ebc40f857701b2104420e87b51152294c1f080cb117616ec03984b716f2030438c40d98c360ebc40f87c30efe24244928779107615dc12787a714be01c448388bb05ae14744d18a4b0bd217940a58b350506135c06580d901ae06e427288808d7f1b5435f83af103d1b56462861b0f92108c36a88810dca063c29c89d701091b964668519162d1b563e484230482150c57288cd162e143445d899f087e1c6235fc7c9050a15dc3bf8b75121222042118a5f01951af6163893913ae06d438c469d927a236c28e856f165d1946162893913ae1bfc50445cd876e1734580414182822e42232c57f0ad61942229c4190a460c4c26b8ab709be0be42f884bb002e029c1f8800708a611941d646518296156a21ac8db127a24ea1c8c61b054a24c206ac2a511ad0166486883b054a18542b9814d043a14844988a9b0d9606ec364879f0722137c55285f30be2020454080150222258402c80d50d2a115432884348b6f16dc18d86ef0ea91a5606b80d90ab505960b2818f0a7208dc0d5468d956a1fe2323c64709b119fe0b8891c8cfb09e43fc467b867e152233ac3750702167a339c33f0871192e093807c8c930f8c23588c886b70f8419f835b0df9191e25a85ec8c27035c05180f08bdb093c30245b9891a0afe1f082be8b330b1c13640438d1a010a05cc6d70f5d01be03780b881ab01bc06a459780de1c2a1f7c06f07dd052603781488adb01bc2b6455b80de2362122c06f04890b7603782dc8a9f01bc51e431580de0c522a2c06f11a113960378a1880b301bc02c448380de2602222c06f1231110e037875e887b01bc53f436f80de0dba209c06f0ce50ed6037867a876701bc37543ad80de1c1a1d5c06f0cfd0ea6037843c874f01bc34a439980de1c02197c06f0cf900ce0378032826f0cbc09b838f83361afa1b6c5dd138d04de1b6813682f3063c4814137826e191c0bc88cf0c5618a430985fd0bf22174006800b14f624fc272897b0a6a14fc0d38711156210644e4828c86db05e41b6816f02ba0dca1b6c32f06d7293c3f543538a521fca197c1790a2205e40b18177048f09e43a6417986a6091c31585f91456139c0bc8535060105e61a982470c5618a44a385f9145613ac1908827026e20b4467860709ce14244b98767065e184c0bc853f06030d9c3f54179921a23040bc8412848f091c2fc859709d60e6413b83210f6e156c19788cf0c26293c57189c506021f121a9c5fd058e0992180c28d02f30b5c5b58372826f18ac31485f9076a04dc18084eb0c9605e448e8a2a860304dc314862b076a0c041a9835506d605e43f5436b8c5218ac1da830106a60d5409b817906cf09e43d7435582c60dca1a9c6290c5604dc53d82790d550c0631586290bf600ac005847b080904de314862b076a17ec2fc830109ca13a44cb864902da04dc20243018c5218ac1da85fb0bf20c0427585970c961924005840513ba04de09b8a2a860314fc0b7815d02da233c314830108ea28cc36b8218860318a431583b50bf610143a58137826e086e07380c282f305e409bca4f0c5218ac1da85fb026e10142fc821b10c2165c52a84eb00561caa10dc6290c560ed42fd8137080a17e410d84eb0b2e091a10dc0bd02ba09dc3a641798c5218ac1da825b02f2086c33586290c560ed412d81790a1218b42fd85f902fa09d43f68a7b083e) (ReplayFast.packedGroup 6 0xbfe304818f0f560d7c3db841f09821f040be87af049e05e42f385e30f7a1d0417f87c71402033a0ebc17d0f5e03042028031089211ec0a384a30f8e1cd40eb435f8c0e1f24304833f0e6e14140cb83630bf2131c27e84f916f6126c03e800b008e0c8c1af43638c12197415f86070f921cdc28283cd06c622443de817d0f5e05e42f385e30eaa1f043a086610f8d0d8e0cb833f085609bc03e865f008e0f4427d83628cbb0f34304873702fa1ebc30387c9049e05e42f385e3093224043de88910cba1f1c3a087c10eab05dc29989b68cbb181c55043cd8c121cdc28286070f9217ec31387c7079a22f429987c10cba18240be87af067e05e42f385e3057e103c3de84110e8210aa1e6c62f0c62002c1918197067e13ec03e804706bf0f341af474188b215bc31e877f130624945018b1f17211cde304817d0f5e181c3e48ab90e9914160be87af0c0e2aec3e441798c1205e43e2851d110e27ba0bcc6070f9218242c98505067e1edc291852f0f8205e43d545058c0e1f2430488ad0a0a1f0429287aa8e432e0454c4713898217b2178c62905e117262e480ce8b4b0f842d245918b22033a385c2af13591bf64d287b083ff175c0ff85d08ddf182442b46ab8f1218420b0c161019d1a6e006800b060d1326264830a8c5b21d422c887e8bdf08744af416982d2033a2dec0cb0f6d16862958b69122215322cdc2af0e4115362bb85d289bb21bc2e844bd897a1532244c489120d111e0bc818f09121a6a1adc6070eea254a0e5c5290d79030e4188523104d022643186d5151d00a6211866b084600a433288388053107441683e1084a209c2118411005220c419285671192100c23b8473128e130c13c87eb0e0e030a014c029106e107441683e10846104404481cb041f19b441a41cb8c2a1efa044c4250396209a014c8370c2a107441683e1084a209c2118411053600a44108b8f16ca11dc336812501f620d4418856f01120cfc207849701ca041c082806300d22e8403e8947099206542de8506811320b41f085ad07ca12dc28e87390eae0222014c29b0c9e20dc20e882d07c210944138423082200a44188567119211dc23987cf128e0abc31a80cf09ba166c0e3853d041e14ca014c29b106e185420e882d084a209c211841106b619b441a856f0b420abc3e780290397032c2104029824a11dc14d86070b5a17bc3298975091a0b5c22381870796251c0e580290e9517be3c5878f127a1be40ec85d28b4320dc41a856f084610744168425104e0d6c21080cb096e16b42d0878b0f1e24f437c80898e8a135c2e985d1003602241c345a1906a033c11988370c2a193c4ba82d705d217ba1adc50d06b6147441a4205840a021c1d3424594ba033a0f3c18f03cd02c622c863c814b02c40528244847708ec06742b5856a033a097c12f02ad16065d087ce8783021c10283c08ab71bcc19744e38c7a18642ad407980f2033a257c19b127212ba18ac4b706260c5c18a42938fbe0a4c3f284e30aa3298c3e744e38c36066c37e84e3054a033a271ca630f9e1bbc3d489a30822107421287db0faa0f8403986490e5512be3f781b50e550a4e0cd8a630f9e27f43f78b488413066c0678103046612ba0e6c66101b206de4df88388287095416f862d0e8209c40a18293039a130c0db41438c5a1d043288143036f095431689ab041206dc07142938f42095416f89ab04120a4c0714481884e23e20eec1dd095110de2478a4483bb10c425341d983ba07643a242bd88960fc203dc2bd0f5d0176166807b00ba10dc240431f863e209a240c31f0582209a21bc66b086e120403d84e3142914d610f8988839314740e444e3968619a451a84e30d561b5c46744e38cd202f447f85a10aa20dfc12b8900896309dc527803702bb05742624437886e01ea240c4b100f50d26416829d84ee1ef2130c5790ba1017602e807a8413082416f873684631944421407b8d1a0b343de82770b0220b202ec66b00ba293c0be866108fe033c20f866904ee1f143e483bd0a5218443b387730ed21dc448688fb127a1bec1f082950f620a74124862114da01ec2028b5f014206245b5826103d60b5c0a38153035625d429a87c080f705f433087c90cd21f1414a87b115020b34186835100f606e42fe8ad711fe0cc42b081c90f8101ee03f8123047e214452d82fa80bb0b34335866108fe19a403d805d107202e441a407b88fe08c403d8a1a846302fc180407b859a01ec4f2830080f70d0c16685fd11fe248c180823100f6283a118c13711fe11fc24080bf0e160d2427188f504a61a2a02ec23100b90d2623f8ba514c2266c1a484048393054c26f405d817e10143a98b7d11e900a631a8477024a02f4085805d005201f43a981c8839718d412c81ca8d4311844a744398872284a324c3270182100a2f8c3e1084e10022b3c42d0c91133630b863d0af60eb2118c0bf173a24fc13641498be20f7426681488443148c35e85670ed1040e2e9879d0ba1033e3d680cf0442040c403827911d9033e3af80ce84430884179891d0ea90886110875484131d0412a82310412281a110c91d0f5a093c11089070f4d0886067825b11d62d2440e82b31012186c233829b12fe206c11086091692207415988090c36033c12d88eb08ce0a6c12782790fe21fa428485190362203402581b88bef0f8454e40cf8f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc0674009816e183c13a8423083e1054208817d0f6e1ef452780cb00221f1c00487b1052a0b7c174812d0f5201f45b5846103d61d344cf87c1006e27b43e2856f0c8a1e0446e86b11736048201bc3270096095400887c702ce00ac0d380cf080e1d741b2836115e6269c14c83d3081a1d1c3e44009884600443e3841f0f6e293c06584150f7a02dc3078275082205f430d80370f52118411a87790f0a1dfc47188fb124a00243e08103019e03a409081670e9904863db80cf01d21c7c11980cb096e089c0d481b103021c742a184f50f8a0ce419d856f0b5e173437b89f100fa1b4403f822280131ea41f087b704b624cc2a080a100121d0c38f8147128a05cc03e403780221f1c30d8a4f01960f8401b80cf02061f042588932820715f40a98a6b0e8900de1f080e9006e25ac182840281d3095c0c481b9009625b205bc423016e037600887c6816f0ab415084230f62293c14a87a881371bcc35d833b030613da02ec3db091e187c1b486070d5618442d887670ed21dc4486899511b61cd43e9820514de0af402e8087094a0cbc37386a5003203a404d8677063a0372054c6070b5a144c355405d883e2ca201cc61d15a100a601487ae803f0b8c06740118cd61e4c3d9806100ba1ef444886690f8a04840a187b1003e00e40bc86110ece1da4486893d0cc21f243108a8114da111c3e0801105ae08a41c9807f087a0e9a008c0610c221d9c48684470f821da449e88db031e1e4c5b58adb01961ebc3db874d0626088400880a9139900e609081cd0cd21f14335805d11221ef452f876f0df21dcc47d8767121a2424289801f0242050c3d880610f261ecc3108a8114da16b42e28a75086e0b5c5b5874d007212f443784dd0baa15e410f895c8073050c3d88793019e0b4416587af04121ea405b8742803f04840a187b1033619ac33487c500ba1ef444880610f261ecc0a38b490f5e00e42898a5f0ece1dcc3b4876f1212243435488db0df207345408a6d0b5a171421b82d716d61d340d780cf02060b2c119856104120bec24281f90f52045400f845b016e0a7c53e41af8a2612f443781db09b900e60a38b490f5e050c3d8866b154205e4310818f028e018430887670ee2243437d84470f82054c0678233035606a429d80390f6e0c4c4fd412196aa048452787af169224d438a4041830a0102090c66916aa293c3d78b490b9e00ac33087c9065a23c43a6405d80ba06bc3e0405d80ba0b5409081cb16aa19320e5c2f10395085613a87ae824304842b082d5099e086406781cb00ba1eac03085cb042a0d7c36d8a4f082219843d782f1112a08443e4435f8432033c02e87ab0cd6072c3b4893d08662a841abc64f09390b5610c80cf00ba1eac0e5846f0cd619843e486690f8a084424e41cb82421edc0d787c100ba1eac29780610cd60ef40e5876f0df2086406782b98ae6215210cc05d16aa08643d785cf11e22e0210cc05d149d06be02e8b551566195c2e7405d80ba06bc0f381210cd601740d787b700c2072c3b786f90ece238c294841f026e050c3d886610f9218842d6828d16220f8416b85610aba1d34198816f09d612d43008aae835f161c10c80fa80bb050c3d887c10cc21f2402e87b7035e279c310822901962dac56d82710f5e180c3a68049064e0d5c3e282d508220ae4201807d019e00ac11343578482150c5b641af80ba1edc11f804b06ae063c29d81ae86af198402e87b70cd21f14025823f02861ec43e486210cd61f0403082d508222c8c39c875706ae15842b980cf0596287c3a6816700bd0d5e2d6851d0e8a17440a384a10352194c3a4871c85ab14740308611051a1d9c16b88e3145e180c21483e480bb0174090c6690f89017603086610f9219ac0a187b10f82148c20f86110ece2434536876f0df21dc439a86fb11c60f9c3c987b31502017406783570ac215c42b1812100fe0b52090c3bd0752257422286ad12ae2c9409042d584660b2c1148a2f05f617f416a812886af0ef40cd8b110206175c0c785a70a8a01fc041822906ae28bc19c8a8880bb19ac1de87930f66074c2b9805d162217442eb87a90b56087c592885107562bdc1d642b996d6104406583e10e761d3405086f482870ae40a1432d8f561f043e2851d0c0e033c0bd8573043a0844264819515b604b416b87b10c42299c2d3867a83af0a0424441798a5216f2030c6070f92018433187c480c3181c3e4817d0f5e0d7c3db806102f2123424c841f077a075c3e3832d0f7a0b041f087a9070a11843d884a3122a08d2196c3bd02fa1ebc2f385e308b207a44898b090f820c34103c5610aee2b1c27541d78c0e1f240bc806102fa1ebc313840b0bd905e630387c905ce181c3e481d70d32197c3d886270cca1f1c0be87af049e182448387ab06be1edc30387c902f20ef41c88ab9065a033a0ebc17d0f5e093c30489070f560d7c3db86070f9205e42f185a703ae0ef433087c7040e1d644728363019e15dc1c882850c7a116403d436382fa1ebc30486070f922ae4196c74d058619fa103c5d1066a15bc10342ff88321ef20ebc6070cca1f22030c17d0f5e181c3e4860900c22aec2fc84fd16f501860be87af0c0e1f2455d8609099218240c787ab0c0e1f240cb807d098e126c3b2835f0f6e12641de841f091a13043e085ff02fa1ebc03082ff01820cb40eb80230339) (q (ReplayFast.packedGroup 6 0x1caa196c6090afa143434080d4864f0c9c33287e6864f0ce433587e5058619b43f18577064e1f7c196829b11d21dfc4848a630f9e00b43ed87a9049e01c452f8411084a294c3ea4327805a1f6c53187cf099e0c9c3e5829302c10cb601687db14c61f3c19384af0f950b0e53187cf005a1f6c47582c285a7136426b8155029619c2139c17706a902ce3038a80805b1ea405987d1005a09e432887ca8167298c3e780b3005a1ea413c87cb00e20a4a062c51d127a236c4e9858b156d02ce3f180b30cc61f9a059c3270f961f8c120802d0a7219440c78ae50fa21ea43ea81ab0cda051c30382730fca11640598221018a1f3a168c8e5127a27a42be8b1883af075c0f3427d898204dc5a485950bd903160b687de808b0ac437083ac805b1ea420e8a630f9e0f9c062871904fa00b416987de805b00b413987e5008a1854304850d06b62c54308866d0ed21dbc3f1893d0df216b40ef8b4a84fb1ea406287d114c61f3c20e802d04e61f9402286150c12068c09687df0302143458a86110cda1d9c5a387e2818b298c3e7824f083a00b413987e5008a18543048795018a0b440d187df0a1a12dc30887670ed2243449e88e509a6143c26b863f0c7a243c18c83e908a21b4c221827d14990b46152835b04f21f7c4ed87ca818b298c3e7841d005a09cc3f280450c120a6c0bc88e906b61dfc3ef827912121f2c3088a5f02da142428c87e3010a1f540c6844f00f900b653187cf04e61f9406281790afa1f7c016819d02c60d7a016ca630f9e09cc3f280c502f215f43ef85770fc615841318683005a1ea4276853f065903162b08a630f9e09cc3f280c50fc615dc2b787df126a176419e872a818b158453187cf05a21f7c49a80c504da0d7e0bb872a818b298c3e783e7018a0cf6015802d04ca180427542d18ac209cc3f28a630f9e15f4168826d02e2214a168ca630f9e0f9c168823b07ce15640e540458f521f9c3328a630f9e011419643398f520cb613c87ca84e715441f38272864f09e43d441618e3212ba00fc161003d0c7605f85f0862b0ff4274430590fe18b423086ed0fa9027604e868685e3001c40042e38a7e160a170c24f07c2154c323837115d50596286851d02ca040a053c3dd014e0fca16ac17110b50b460b880c485972b1c4ad87fc852f0c6418a41d18182295a0e1c0c102e228320d8c1b103860a5a074c5fb07fe289c5c2863907360e740d881c303a1033e07480ce844f089c067406580ca033a0e9c1d316c90b261d780ce85871afc067417582ea033a02fc05f019d05960b280ce857713bc0674095812a033a14fc37b019d0a6647880ce852b12cc067428985a2033a12ec2e1019d090e24280ce838b071406742398486033a0fdc1fb019d08de57e80ce84672ba4067419f833e033a115c22b019d053e0a780ce8203040406742238bbe033a10cc96d019d082636c80ce840b253406741f9925a033a031c063019d01b60e9806c838f071c06741f783a6168a0f8c589019d019e03380ce8387070c06741ef8466033a0bdc1d302f501ae0e9806a839f074c0e741db91ce033a0e8c1f7019d01a603480ce82ff074c0bf41cd83e2033a0e5c1f9019d07062c280ce83630aec067416782ce033a0acc159019d057e0af80ce82e305c406741af846e033a0d6c239019d064e16480ce82f30b0c0674141927a064c0a0417388b2236c49e825d1555040e08187c48243155c2834103800e09e440040eb8832148c1898a4712e5001e3e2800704ee20d45b989a480eb05b44d2403d889e06e2007c841019d001e51a87c51096003c3f180070362040c46182350efe24240b98423007a184430386090dd6231201ec1b102e606bc2ed816d00e2287426281ca800f001c4ff8178800f1f140d8884b001e1f8c0cd88670f4602840e0887d084a05cc3328075118a181c31089ff106a040c1bd8121143a098c46180cf031206b428486110fe21d9c3b9876908aa11a441d890d0d1223944748b2114821dec0d98007022222ac144844501d600fc06840078362070443e81730cca27fc41a8a1d0242098c08188c3118a212c03a87c5084a181c0c481ad0a1218443b488e511d215840cd837b019e2904560830d001e1f8c31087f108d2219c22a8b2107661c34378856d0ee21bec09587a3049a001c01e833d037201fc1e441c183621f1413b883500e628720d8c1cd0c12073400787e3109622943e281c102e606bc03a88b7015e07440c081b10cc2230c0558664836312dc00787e310961f1413b8835015e1074462862103622d240a3866b08b6047430882210ece1da43b888e311b61cd427984f50b8612942d981ec8363003c0d887e283a3003c3f1884b114a1f140e08173035e09dc41a8075083a2aec462862104e606c20e6c00f109622943e281c102e609dc41a88b7120e0a0443e831304e6107400787e311e6230a0b9c1730f8907063e281c102e7093c0b941c1914a212c03a800f0fc61f1420e81c11186186c2338adf0bce09dc3f888350a1206e40b68071089e072e28c887c83831f140988172836320cc4614075801e1f8c151829f054e033c41a8075118506be2e085bb0502241a0bcc83516e60672090c939143a0482007c9ff001e20d20b9c2771069050e0e880ce82432dcc136410393fa28745b98598801f0b1449c8b57001d02de0e080ce806f) (ReplayFast.packedGroup 6 0xf8e33080d887b718c406c43d38c5e03621e7c63301b10506472814081132a2c04441af84ae290a0d3c1af034d0f3630386aa8793145c2f743b1843a16821d7c52b0c850da61278b6284bf105412f40f388b603ca15ec62306d10ae629082b883930f6c15e40438ae60722009c01300850eb630a86548343105c0d042598c0e288a04ac25901290ea6260875482eb130c0ba43a7849e241a0fac00703e9026e212809a874b1bfc3b6437586ea00b2079c0af023a03ca1cec3770b1d0e4613b882c85d70bac06c437f8ace10b419283cf0a7a0f844028993060e1a6a1bac4770f2103f613b87c080bb112c02e403384f21ff200ac615083a116432087830e6a181c3bc890d0fa61dfc4c187850d5220ec13c88f316a602bc08e85f501fa03cc45580150065042e085802c86d315ac5c942c1858200b20bac1f102e90c7613b8836850f09e43e241d18a5e074209fc88f064a130424589930eca0f8c3d781630bda2e0409f414f829e04020f3c4e904d20c340508aaa83a309e43db41b1818205ea0c5c2790f81057e1f1862b0bd904fe21d840481d311c401640bf858e1804264892f00560992059c61b08ce04fa04dc0b3073a108c2ee809b017e11ac1d280e907c210440af875104ee09e401487f309aa07440ad818a82bf108c2ee809b068212ac24040b38bfa18042ee83e104ee17b4014409b8136057c09580e910fe02fc2ee83e108461e6c208827700520c7433383ff0aba00b431b883d054e09e449a87f302f206240f380b3047a21f20afc5dd07c210440fe871081d302fc2ee83e10846104423a866703fa04dc2ae851e817f10442ee83e108460c1c43c847306ee0dd41ce80d906d221fc13b8029144e17c41ff80bf061a03a40af857d12a61dfc49282790fe6056c4d2863907220a1a0afc5dd0822108c13b802908e60f84513815f046d03a6016825310fe0abc153815f107a03a40d84369884619aa183c4731339062e0c583368007096c00183690135000e21284230006026e1ce80d88007144c30486150b5a0c1c14d81790aee17bc57f863f0136087c10b8779000612fc471890d09e229d44ba833b0226156a183c4111532030437f837f06fa0c1c1848b850956103a1b4c0290256144c3048425084609e404dc2c1005a16b430a829f0aee0abc57f89f30c7e087c10b877911c6243404d8a7512ea1c3c3938113078a0da4249439d88461992126c341081d092e2f9824d0496007433b439b84e2065c03e439782aa11921b9c0af0c490d8e208818686c307bc0b38036865f239417886a3055e0ab418ac29f0fd506de05f802c836b0a943ff4111809a24d428881b50e2d013614d8117058e05e415988030fda013417887c30efe242408887f30a520d84308860701b215dc3328b750f5504461638803009a0bc40bc82b30fda1f0c3bf89090ef2243418a81110ff20a6c1f08649036e297c3d584230e2e0d0c1788797025602cc131c66501b102ce28986090f861de448688e30aee132c05985ad15fe0b6c04d821f065d06de15f848d0e2e2ae40ca80d915b6181c57c404d836e0c5408887f904c60d8c4f1804c86c7098c12781b70a6e198c06c8607062a0acc3f682c71006186c0bc811701ce04443fc829b0ffa254c3bc890d148607440ce817b127e1924011840707c60d941cb8487079d098e0db831505661fb4163880302f2045c07381110ff219b413187fd06c60cb2131c2c7064a0a4c060826310e60dca0dbc7f30cda198c06c860705661fb416388030c36045c08887f90536107c23082350dca2c5c2f487790a121ff4486824f148607440db43918a1a275218ac1110ff20c5421343858f8614a43404315853604443fc8117058e200c15987ed0f56104430d8461023a0c9c3c18735049e10a43f989d905e20e143fe839109821c0428883148723182445187f0870b186c2f4860706f7198c06c437187c210a4499436388461eaa1b0c7f3058b10943d5401f864a159c00f4117858a00b2088c29b058e05e416282b3100600b43f687ab022219941b083430222193c057841d0c36119c08e87ff14ca1c0c48b87850d3e1aa408b80f3092a014c02a889886c302bc20e861b0fe60d8408e87ff130a03f21b0c665022302bc20e861b08ce036430386e30fe22d4c4798a650ef214241ec85f5061a1da43c5883b022222ac1b087f311460c4c3fe84c10a2213a21b0c0d90dc61e1435486070fe214241a18361085619b41788a5f117e13044d187fc86c30474079805300aa00ce01983ee86bf051c4e788ec81fb116c39e80fd0e621da42f384a90c220d2c1fc41b78a2209a20d2c1470349064e0c9802c81b303640db433988ee00b20b9c21d0aee28ea0a8c3bd0b39052649e88db08b205cc1f881510291029e0538338824b049401640d981b227021aac577055e2dd219ec9590059020e0d2808307890ce62b7846709c50c9e1538950861f0a9c46b41a78396069c2f042c3805605ea0dec1bd07610a4e446819c805b00b419c41618a4a2bd2016c02d0f51021629186bc805b0c9c53187cf005a1f6c25782c70fca05841618423010a1f8c3e182930efe0c3c0384085864e108c53187cf005a1f6c25782c70fca0584161833d0fbe15f419680d5031e14e4572877f010a1f544928909028e148c524433d848200b43ed8a630f9e176c29f80c1087e))) (q (ReplayFast.packedGroup 6 0x19143c2877f0d52249401487af16160474173865108860da441a81f50c262dd41dd8b0504a60b4a06cc1d506ce098c0ea83e3106e009c2be801d0fd6077441a81f500520b9c0c780b7120e2dac32d88210c061d2c0e9861b01aa268c3bf85e5124a13640658147104e07ac0d483f503d2008403e882d16f20fa420480d883bb0074173844283ab111c013815302fa007413182770012293c3e382e70afa0aac22181f507f90076131802708ca0f8c00e81d501462afa0eac14d04b60dec0ea880b052e249421184150efe1f143e1807a83ab1f1c46184230bd5007630480270a1a0f8c23284b704c60dec1788573092a004c21a82af0822108c20f8891090e1eaa009c5730a1a12dc3d287c710d6108c08e801314be10041de801d0ece1dc43b78147029620ec39a86f900ae26944ab81dd0a6a17442eb81ff126e21342d481d50d2a111408981f2892b098c013846507c60dec17885730c121434245849308460a5c1968147092a050438d4495822e09b40a081b7016e210a249c1170f5605043de81b716b5050622c81408917045c2b987c71006108c52f84010ed2051c13681b7113a229c062807310fd1226195874e890f1edc1f08b7900e62e02232c263004e143430483e308ca00a441b8297086a0cb40a688210fd602de15b82eb05d202da232c47d02a6002414b4199856e066214bc57d0801028e2be82af08c22c0c4054013896e14742b98423023a297c20087670ee61da43b8876f0296238c34488db127a1cd437c84d7119614d414b82d30026028c0684297852e26d2229c009080110d62be82af08c211b20a0c41502811006286860913c10ff6308887b134101be46d84150626072449e843508ae01ba1e0c31708690df637c82b883eb009c28e81f486d32c9c41042cf94b200b2165c27910050a460ce84270bed0a3e0728675039509c619c81b7080109a628e856f08d9094e157841d0b36119c2f3846c83171da446d893d08a5056e0c68270821f106418985230c2203ac432876881fb14742b78467015e10740a085e30bce27d431e40a5927a107428e856f0d3a029426b40f98626148c46d893d086a29a4231806e81ef19ac3e34037806e01f2022c8e5008a1912037c4190626148c56284df09ae0be400b84bb00de104c3598156808b239449e8b1b0c7a185c18b86190c36011207ac2df056a119405940b780fa048c11f82fa806f0f3c11c80b705220a3c07c80f701ea1d4c49f8036816707bc17d406987fa0f845098357017a18ac2a9837c80730b5c2e28280804f009c07e8830804f009c0c587fc804f093c01388b9058e056c1324027804e1f02019c3f300d2042a013c0270cda098c45b86070072043c450841d08ce0da42bb817904a602cc42382df0456192c174803284a716ec4b78268821f009c336810f05e6094c2dd848684a7009c131810f053619b40bc8a4111d21dfc48482f30c0e22dc30880030915043e24482528073045c01c82ef114100e601382630c2a19b445b841d09260b5c146803912de170414087fc8073009c167849304c6107433688b70c2a0b5c14681170c0e18443b387730ed2243434488db11ca289401c82790ffa0b2c12e818f078202840fc810f1699124e1678117004e049411542cf883a045c01381250cda22dc1318a4106d2112416782fb0426120c245c3a70065120e28985ad14be28842a642cf87ce181c30a82d705be0a344238001059e1ff4140887886d3009c13186070cda03fc13c85bb04d317043fe80c185020e9a013c489004e120c48e40278912093c13482e7004e2dac019402785ce02841bd88b70912108c5c5872308c2030401388a104f21ff41d383690c12297c3b48a85015615842bb829b03de072a244c27902b61ff2243c3a712de1ff2242c1b70eed120e08b82b3108e093c14d842308c2117c13c85090ffa06e403f823f002a11c4450832b0e45112e091807c878309b412980a111421074565808884a709b413280c104a61c8a177c1b715310bb6127844a82b705ac0ad872284e30bbc1384291879e0bb414843b98ece24343b887350fa60f0202bc3b900ad0a4605b829088ff20dc23ec2770f8d11ee1598479927228b2006c1b7001911de2a184758e9e11c60ad89de801b0ce4509400b80161a6c006830b0a0d03fe30a80fe88db2e64308446b8a72063c0d544698a32117a232c12700a1117e30386150fe105060a0895485a3149416887690db50f6e53d82790ec90e562fc83db07a61a6c27f40578afe117c02b8311072911564e889290109112e4978265005621a2223c2770021110e12085c6805b018c01644378c0e29b42928573043a2a0402e8482886702f418443cb8ac215dc0b484e684170bac1e5820b0521105e591877887970f3c17580d886cb0f8445f432387960c8c1b2412987a20262073c0e70251041e073848680db039c036406b81ce01aa071c0e701c5031e07380c6805b041c0164109821200b2082c1050059103623c802c881711b4016406380c600b2033c067005902f605e802c817702ec01640f581ea00b2091c12300590ff623f802c856f0adc01642cd859a00b2034c06900590fce23e802c81c3038401640f981f200b207bc0f700590fc6327849e87df193c2a540d98cbe0362176c2ed01b10bbe17780d887d316fc06c42e785ce03621f2c59301b1) (q (ReplayFast.packedGroup 6 0x27cc06fc4d702aa087c1c340d58c2a289432a848d0b4e21b2053c027002a142c00e85ad0ae61ce43ab87791696077c47440a3913a221204ec0cb1005005600a810280a70c4c47e8972802b19b4081801d0c0e009c04e80a7002a014c30a82af08c2285c2f4877f0f06242439a80d50146108c596835b11de1fe42dc87f28147035401382af003a285c3bc890d08c2181c30a85e90f7a028c3d5852502c22a6c20884b50f6e14dc1b240a381461eaa06ac027055e007423086070c2a17a406a842306b61fec06f8ae506561c4206fcae510e9035601382af003a118430386150bd21ef406a87fb1702035e00e87b708520d5c19f843881ab090401382af003a285c3bf892508c2181c30a85e90afa12dc286835b0e8a135c2088147061a282c3db8b810a8611c2029c0dd00a609e4058c6691005015e33488a680a7037404e8015014e014c33487fb0912229a029c11d084600743038027096e143430887670ee61dc43b788e3121a1aa439a8035165619a443588a700a6213453680b100ae21fa058c32b048211da029c2b308f61dda00ac0a7003a181c013841508b602c408e80af08aa03542be8615055e285c342859b122e2c2c3c2831709221aa407980f100a600541e386a701bd035605880a701aa035c1f3809d04f20bb440140d7804e029c00e8607016202bc22a80d70cd22b9443f40d78162007401380a7023a116c057860708aa10541f3809d0a1a18443b387690ee2238c46d817d0e6a2a8c4da8a6f034212941ec848d01ae10bc12640d7849e06e400e802700fe1e1c2cb85b30e39035601380a7003a181c05880af08aa0274163887f05960b1c2a1824f03722e1c22740b1814e116c20a801d0c0e009c06e8615055e0b442f4835b0b7a1eaa053c09d0162045c06a80a7153202740db867c814f027408b8a99013a035421180b1014e009c0db80bb10b61fec19684db1085035604e811701622a640db87bc816300740538615004e15f4303809d082a116458a80b105a2142428685230ef2243408b8a990c0e02ec0d7871715ca1c42053c09d022e029c33481ba814f029c19e809c814f029c33480dd013a22743fd82ca814f029c33480dd013a045c1368b870595029e334886b004e143400e8607096e037421186110ece238c01a8769127a236c04e80a1113a29bc053814d100601cc43f850f07860f741cb40a7813a2274013801d0c0e108c28686110ed224f44d4887f00e60b2a04ec09d0282083a04ec0a7003a181c01380d5106a027430a82af08c217a441387af005210841ad8ae4813b03540bf405780ae0394151801d0c42243441d802707320ed412586d311560f7c04e844501ae03ba072c5b305790356053803704ea0bc4013801d0552181c30a84610bd209d413b8af301c9029e00e81b1004e15f40a088350c0e1ebc0148421018618443b488e511d2035414d80a71041030e013850d15ca030a045c2e9089500fe08f803f077e022a0e1c5b30d2506c60a0817f906a19a441b417d88ae15fc1e04141803a181c01380370c2a0aac57989530ef2243413a82f1149e090429c818f035e11ac5b6817e81cb1eac57287b6816b09dc07b40a785be0ba42258728806f111c23e401d814e09e400e829f006d029e00e803702f2009c05a826301ca11840a085250f661e4c03081b10db61da446d893d11ca0c9c3d883cf05d6094411c837b0f8a15bc053817d0f7a051c5c0826a836305e4208841f11221edc0e182990e99050605a826301ca118400e8037004e0dec17881410f56256c0308269054e1bf20a0c037003a05e413187ab1122097449c8b8081cb098c05a801d006e009c07281b10ade149403081410f7a07760db82ba83630dec3e2410986260522072c263016a007401b802706f607d4178856f03d61eac3de808f836e097201bc03704f202d4131808f08c2077401b8029003a009c3f5837b106a038c1b482a701ca2b52071c3cf056a095432889ab0416110407140e5854e186c4bf80ca811f00dc13c801d016a07740f285cb032618ec3f581ef05ce02dc0d880b3024601f43a5806702ce0d840e582270aaa19d4024808f0b3e03941cf810883cb0dec41a41dd84ee00de10a8036814f11842928415014d05f6472893d12f100de05a8263004e00dc23087af055a05f40eac37b05e105f60be800904d100de05a863b003a098c01381d506f60bc43de87af0f5605f40f780370f62186c39981dc806f064c175803705f5077600489a2806f0bac0c98123006d075601380b504c607541bd82f104be1eba0eac37b03e902d60ee80b483770bbc45340b5803a02d41f1817900f2200a0d8c2e716d5036613c8010816b0f8c23f401d84c6009c00e80d9016a06c40f481bb022e0bbc0f941bb843a14842b9814d055e118414281d513e20ec43c2877f07761b3449281e103ca06ec53884df040201540a085b683e702d40138263036207a413c85210ae603643de81eb80c205020f4c0b503bb0f8c55f41d58a4a15f40a6841f10f60abc2308b050a4d06c61bd8102816b036400e8263004e0f8c0ea804d100615f41bd82f103ea1eac05a87f905ce2b6c54c891d032a06c205ac423009a11640a08b050bc6179c05880b50efe0284492835f04d9075600e80d905ce0e9a06cc1d506ce03640ea8799004e007413187eb07c620dc2be82af08c2) (ReplayFast.packedGroup 6 0x542e581f50c0e009c2b980030086004c162838501fe268c157871b058a18443b487970626114423180a50f55004e021801d0016185400a85cb03ea181c01385730026017407f89a308920a6c1578939036e2d44345405d8086004c001801d0016185400a80270822107c21280a7055e1a8c02e8b5907c2269412783a70656063c172874d0992051419b81ce8027010c001801d0016185400a85cb03ea181c013857300260e1430889a30ed2026414d80c50461004e009800280bb1dfc492877911c6002c00a801d004e12dc5838347173d010e1b58003003a002c30a80150b9607d4303802700ba01a400e800b0c2a00542e581f5004e15cc208802902a619bc15583e1019217cc3518b830efe02844928043061a100a034c003003a002c30a80150b9607d43038027002601761c286111346026415580de8027109417f4003803a002c30a80150c0e009c009805d00d2013400189a3055e0bba001c0690f56004c02687f300ba00740058615002a172c30380270822108c00183e1001a0afc324832f091a093c3c58a2504ca0b5c09c817a80d3004c02e801d001618543038015004e01a44d1829b055e02e2034c01300ba024403480d70182026a06bc01300ba024403480c10f6d029e0db8b7f04e101a61f3825b001600540728069055e0a94001807a8123004c02e801d0016185400a85cb03ea181c0138091014e10d44d18117017306dc152848507ed029e21187b701ae140c5c04091802600740058615002a172c0fa8607004e15cc2d684b7014e238c4868b070ed600d453a89750676080c24886f70756087c2418aa508460abc249405d8026007400a85cb004e15cc0fa800b017e02e43fc87ab0f2e181c20e80ff08c609643b48451014a0c3449e805d0c2a268c15287ed04a6049402687f308560cfc09682df032e0bec03e8091041902e605c8875018202e400e80150b96009c00580bf0c2a029c0348411164502e600e80150b96009c2b981f5001602fc30a860701721edc1b682531346045c09282a501b2194441e40b9801602e414d82af024a030406cc01d0016185400a85cb03ea009c2b985ad096e029c486897505ae0bec10984830a9a2b743ac83ed023502e6060801d001618543038027002a268c20884170d45004e06c836b07ce0c7c05c801301b5036606c836a81b7002c21680db05560a9406fc6511041036e29d801d0016185400a8607004e1a8c4d187790efe00a40c7828111c6249451789990086180c5a0830d1626100a05cc00b002a007406d82ab0171036e00e800b0c2a005430380271346002401440d9803a002c30a8607002a009c06d89a301b20db443a40db802a007430385cb03ea002c15582a5005220843088769127a017432840d9803a002c30a80150c0e009c4d1802915e6032a05fc63b07e1017600e800b0c2a181c0138015134607642414013801600740138af3005201a2005c015003a181c0138013001609e407b8085077a0df43b7400b8026017400a801d0b9607d4303800b10061f1c212861101320e9c5c382f31239002e33580130686017400a801d0b9607d430380270ae602141de876f01321be42e885a7001615245a485cf01b60b0a005c027002a15cc009801d0c0e02143b4805d13fa172c0fa83bd0ede1be42e885a7127a026406c80bf02be173c0c782e10dfe18a400540d9804e00542b98013003a181c042876900ba0b1c06287251691027600a801d0b9607d404e802681331dbc37c8769127a1d9c4718015003a172c0fa80270ae60d12015c18b12e5004e009802b04f203da015c013005619ac401402b80260174015887f049e030407b80d9114e0cac1f0842d04e206e40398127047e0f440258a27013211cc03640d9804e12dc00e80150b5a172c0fa857304b210743b387690ede1004471893d0df2052c3b584d70ba617443ad8183062e087c382402b8cd6004e00a801d0b96004c06c83f08027017400a80270056200c43f80c10026122a015c05d002a00742e581f50c0e009c2b980df0fe62d242e7814700561c5c09d81350f56108c308840110f61d9c4868139067e0b5c09040df802a009c2b98b4902d6051c4fe8011084610040658710813b16c43ad405d80ba027441b80df0cd503be07785f081bf208c3cc8015003a172c0fa8607004e15cc20f8085077a1d9c3b8876f121a1bec39a86f9162214d415c81ff0bae17443f582130b5619444108a6d01be0c44428835081bf25742228659094e2c9416b8115059a0bea04ec0b5004e005400e860702a6172c0fa8573083e02141de887b0ece1da43b8876f121a24f439a86f905fa010c538853503fe0c4413b83bd0f2625744ab810d0a9e2c942224069803a181c01380150b9607d4308876f0df21da449e85730b5a12dc20085d301be174202ec069106e01743354069816a017600a801d004e027410882750f32208c41b882700ba20b403483e106ae10a4237888901df07f410d405d802a0874013814d003a172c0fa86070ae6105402e86db0ece1dcc3b487710ede2434366893d02fa1cd437c84370f3e1b2426f836f075e14d415c83190d8e16c44b0895d037e04640f1409d813a209c223887e813b005400e80b9002a009c2b9815308a6111c04e40a3822e24e405140e5803a185400a80270d461dfc49285730b5a12dc2858b6f12c6)))) (q (q (ReplayFast.packedGroup 6 0x149407f857b0ad20de43c9878d0212052426683b307721344357870d03da09d43d7802f00fe08a403e8adb137a065a017c3c7138500b6000801d0c0e18540138379020500ae114807d03222b6a00dc01d0c2a0f9c0008027006a181c1bc4001805e000455a802f00021ef4017800100061fe401581250cda07d433588a713d600743038277105a0974029802d0176112442d80730bba03fa000c02b0006064c092800105be08aa000c02f003609d4001802b032619b4081802704f203dc2b7801d0c2a0494292819b0c0e00043d98449081a102c256863d008a03fc1ed87790f160db4591822b098e0cfc13782d7006e141a00dc01b0056000c0c98125007219b4178836b003a185400180b3028600a416b88230f320a340288281063d0146013856f003a181c0018419103203e43b4403980a2006e02185cb003a00e4001802b0cd60494303802700361eac12e895b01ea02ec016874d00e6112408787b6803700ac09280030cd6007401c8615004e15bc28e85cb159e096c303841d04b203fc4d187670ed211242288463127a031400d82b104f600b43f9805d159e08aa02ec0270ade147400e8607083a03fc224802b024a000c11483d1059e10ac0c3402d80062b3c0f7895b016608a4031828f0059006e01382fd0006007436e86df0d6a0ed425c8a7105f216ac34b801b025d00e6001802b0cd62b3c401890b04b900ae01c802f00562ad201cc02b005e0d24015802f0f7a00bc015866b114e19b44f588a5003a18543fc8607004e000c07a8843054e0c3c4d18779082201bc04d402b80d200e4233801d0c2a18ec013802b0a4a000c02e81790c0e00bc2b7863d01fe1de4208836d049e2c8c04182e505be0bd4040867307d60ddc1cf83a103b5020e11581270735020616f82f7000101a63368102807303dc13c802b80ba00ac233803900d21eac021800303de007430a81790c0e009c28e856f0c7a03fc3bc8411121a01ec16b82fb024e033203dc61512ea14ec06a40398056119c00e805d0c0e000c01380690f5600e43db40698056017401380fd008500e64ad810e8057017400e802701ee010c12c876711c6243401580690cd6000c00e80270072200a015c0f7003a009c02182590ed2236c057841d06260fe4013852301ee02bc20e800300ba05e400e86070cd61e94435880303de256c127866d01ea040c42682590c4200ac3b387690ac220ec47188db039a28bc1e181b305ae17d414580ed050501be59180c080d319ac43f4039849e03d44268039145d019e2b0824310d101761c78051005e010c233801d0c2a181c013851d0ade18f407f8779082210741b68b2301961eaa028c0f704ee014202cc60705b216d41d640418c6a0252017c041005e000c13c80578f5e05e415d829917010106017819b149d00be0178003062a293c017c02f000602d4028866b0081015605e874e80a7000c07a40518cd620da017c02f00060b22017c01d0c0e010c013856f0c2a000c028827703de03d43d882a104922b244d18779082220ec1f08b23031e014c12b874d02ce00bc0d480210805014e0c78003003a06e448381fb05ae1d34264898702b22042028c0270a3a0074303856f0c2a000c01480f501fe268c410844905360a9c09280b305ae08a41468063059e063c08584270b02061c0498218808f0b5c05940438cda0bc2020c17908f2097201ac003006a1eac13b8314806b0bc4001823b002a116420a801d0c2a181c0138041006a148c1898085044203ac58a8769028e0a6c2b088db11ca072c55189cb0392028400b84cd04ba1adc3d78157172e04ac033874a806b005402082f1000600d41648826806b000c11d854300862b9422c8415003a18543038027096e143458a86110ac215a42bd87670ed21dc447188db0e6a00d455183b903da1bbc2d385b50bc225741db884880871ebc4ad822e8083000c22c8415003a18543038027028609dc02085e908be1edc28680ca80830ab4150812300a21ec201bc5a707590056178805705e200dc05882f1003a181c0018027125601041a180850ed2236c33487a50f8e20dc00a8b9702f209744ad8561113a02ec0e581cd027a018c02781f88083000c49582f10cd221fc41b854304ba08140108474802b009c291893d00060bf4037401385d2002e22580b28007007401386070016000c13a801302c20abc152801507ce010c03d4015804e000c0a68015003a172c0fa86070ae6010c3de80530081010e13c80028083007400a85cb004e15cc0fa800b017e181c00180130db61dbc37c809d066a0b440a68769127a0e343cf82fd0ee61b0c108821d0f7a114421e86b90e1a06140414013802a002c0018027003a004c02082790f661e4c02c87b10dfa0acc16f81390e410106001800b002a172c00e80bf04f21ef420c8041003a00542e580270016004c05f8125022e010c1528411000608443db87b1067e04b416f8195032e0bec3a6807d0176011c04b826d127e0d72021c01500060874013814d003a002c30a85cb03ea15cc35186cb12622a6c55282790f0a0e2c0408303097212ec2d887930d9a0f1402c81e10e1a1b140df4041804e005400e8003042208740a6800b0c2a172c0fa8573055e1c2c365893115362a94360838b0102015425d85b1078a1c3c34786bb0081004e00182750051000e00e800b0c2a) (q (ReplayFast.packedGroup 6 0x3541bd8103050a1dfc48487170a5609e40308610802f003c00b801b85961f1a00bc24f01ae003c00482af00361a3423380a506da117c3368016814b093c06b82af0012003c34684670dc61de448686150c0e029406a81af048e029430a81af01aa003c38b401b849e035c15786150c0e003c00480a711222c5c50b85090ef21dfc3c1890d13061cd40d7868d01e2006c0e887ab0fe602bc350834b1555006e06a801a817301c4039c24f022e099c13280810176006e123801a80e3003c036c4211565012e060806d009604a2017c03f005d015e2bb846c805f01cc48281ca8013002401780cb01d6293a017c057001300bc0044057819603ac07383008077011405e8a1a805f003c527402b8076001a00bc38305e20e0c1a94009802e00240388abf004d002600b824f01ae00ac1738adb032a00bc1738adb032a093c0048071004e0b04028827917020a42028c383049e035c157846104f21edc0a887c4805f093c00480cd01aa0c2407e83a507a607da015c017005e185412780d705820abc0388027014e181c08480b90706042c3e287b70aee08740028931154a1de43c2877f0b4e243436189090c2210441a683e1021a01445c08057032a051419b802b134a01dc0e74051833a0144072410d80e2009c05381af0a022e040c081a50339042e0388279004d042615780a708c2285c13c87810f8a1be40b983b10f6e169c05288bc80030f2c00041059586000207ec713000103ee183800081f305d400040f386fe0002078c1e7000103b6171800080eb01d400040eb8b4a0002073c27d00010396149800081c30dc4000401f803e000206fc16900010376119800081b72b1c00040d9840e000206bc19f000103561d4800081a3057400040cd8a5a0002065c137000103262b38000818b139400040c387f60002060c707000102fe4c980008173163400040b3869e0002038c071000102c61398000814f130400040a58a66000204fc43f000102763bd80008133176c000409795de000204ac6790001024e098800081232b04000408f852a0002046c0fb0001022e11e8000810f0e8c0004085838a0002041c94b0001020649a800080ff267c000407d95e2000203cc1a3000101ce122800080df13ac000406793b60002031c9970001017e10480008007000c490405d83e2000202dc16f000101660bb800080af058c000405386520002028c4e10001011619880008083130c000403f8b22000201dc53f000100e60b68000806f0c840004035864a0002019c541000100be000824f033e0b0403880270cda00043038531055e285c3bf890904f204fc3db852f0d79009e08880008047013400ec91d003714440004017801e0c02009c449064e0ce2007c1d70001002600084c10a620f941ce8395120100162bb82af11d1000e2678001800609dc06e8a4f0002002412d801d0c0e0014013861508c20ab458b85e90a1a07d4572831e8007003c0018013105a005c5a485c905a9005e0078013000620b40bc800111221ef400e8607000a009c45383f108c208ec13c87f906b2059403380fe80270004001801d00ae004c13c829f0035004e000800300ae108c002801d0c0e004c2308279053e1fac36b8835018603fc22f86110ac20a6c153877106d21cd416f8651025a1a84059822305d20edc1f7807d011a069a009c00314f220da002c0050006003c42c81dd104609dc3d94005800a09e4011800f0ff2004c00b801d000a0004001802e8047001413c8005003a000c0ee80010026006e36b8016803306dc2c040178cd20bc2009c005001e000c00988a703ba0c72009c005001e004c33e800f002600141c88003032601e2009c00504f2001413b8003053e007430a80050002108c30380270326006c3f583f1018618443b387690ee2243439a80230026208453680590066005c07f857b0032111403f811f010e08a42548b6b13161d2c18f8167045d00660008003003a123c1c984a505ae04540594017803a181c01380050002108c3f580c30c221da43b3890d0006004c410803300b229b449e87730d1224242e5800f089a11742228413023e1a4436786e9044a005c02d803f063e0c6c539822e802f00ec0688019002e2522019c027096e239400e86150c0e15a459885b3038609fc1d6401383260b7c0094023800607bc00e8607031e14e40d78b6d0e95006e3cb808f0f310016008801d0046182c01384b70006003c00087bd0f8e185401a850d053e1eac3d783f100361ccc004861108be1d9c3b4844d08ba20ec486873f11ca016459883b506de1b1c3438005013e06f200dc1930f621cbc019808b003500ce0f78193070207040e38041039a059c3a640238022000c000801d006600d43d581ef07e2151c235802302b21d3201ac035036e085201ac00305760852019c00f0f79006e00a803300360412016c0bd0e99006e0708764802b0fcc0748764801f00041f3800f003600b400a402f85121b5a00dc02d000600bc00d88ed1691006e00e80010dae006a017c5cb00020fc400e402d84f2006e00887c7001f006c13c8001003a185422c8607082a006c01385250fe200bc15382ad000600b411d829b01fe15843d787b1001e0b7c17d80e70e9a05c402f402f803609e4000801d0c0e009c00d84150db61d9c486861508b21dc439a87d30ed2236c55188e511c6) (ReplayFast.packedGroup 6 0x24006866b0036144c2d685cb00320004092801110061eac30a809b079a12340388193024a000421383e10672007407d8187035a0f52008c1930cd600040f7801d08fa00240f78193024a000430a81010f7a026c008401d80120d0421383e1067203ec0fe8b77010a2e1424b848080370bc4006866c8017002c36a4019801a00640218009001a19ac41b861500020d0401487af0152006c24684811059006600480430002209c28c87990cd620dc00c8029001215dc30a860909060a3405480ff042e087c089843107561cb200cc66b106e185409280290012064c3f58011808e0a32006c00d07c6004200ac00905ce0052008c06d001200442e5800d00021df452f876911ca007400c847f050a038c11a8b268033002400e801100021df452f87710e6a0034304804d0032007c13b87c7070a1ec200fc009077a0b9c000834101be07bc0c982fb022a048c22584a912ae056c1138449091a180c027840f007610ba00ec009002200043be8a5f0ee21cd400682e70c1220dc41387af077a1a840268821070a037c0f7819305f60454091844b13b225941138449105a00ec0274015879e0662008c00d03ca09d40ea400d802a04cc004801100020074006831f0a3211f420a84590556117a006c01107ce01b400080070056090406f808f001a017c0d58025056a013c0328332803b002400884150c16000441b88270f5e116428c86bd08be1da4472801d055e06d413c8821009a1faa00ec0090022105400088270f5e20dc22c851908be0a6c1f38421001b0004003824100190046008801580da111c00a401980020c7a00ac7af0dae19a4003401180da04cc1a480090002182c003802b048208b404f8011002a0c7c28c86bd0ed2239413b87c7147e0aac371874d089200ea00ac00901be023c02f803f01da011402783ef0ec1004601580070482027c3a5809500c618040dc400d81be001c015802e800715dc15589f280030004001866a80170e2413040038002000c0058a8d00060004163803d0b9e009c04082791701002e000801104f2005a001c00107c6000400886d70002004403682770005000600e800d04c600540008009001a002c00c81030046006c02082af0792007c3d5401b8012119c28986150c16107414680a914be03fc08987690aca15d446d801a80471ef413c801f0ff1006e057841d01110066006866c802b0034131800d001601b40198015006e014c56b81b9047e113c09380df0ec6012a00ac00b00320ab4157801480330024019800b001a000430a8019003610ac30580c70dc625fc3bc8029121a09dc03d82d716d61d3403f809500b6012419181ef00d600c200dc00d00d10066000800b08ce0d22000c009001a10b407980c9006a002c1f0808d01f6112413180010c92041400c8023003616b428b80d900822da410e8a9e8083036c11b401b81e60a1a000c0010336293c004860b011a112401a8029106a251c28980ff0082158400d80dd00dd0006046844901c20bc400082770f5609dc3b280410182086a000c0090052251c3f586090a260104043803300020174157846c807b00e406880190bf21804569402d8012144c02b400d801a00763e3847f003e0b2a006c0090016003412780d7055e007400f802d0f7a1eac03088910a3602ac58b80a10c362a6415987b0805b09e4011401f849e00cc01c803c803b00d41f0808d01c210a432481050bda10ec08386ff073e02c4048401980720312006c06d0012003400580330c120d2400c82ad015a09dc055851301650066004860900661ebc0578015055e02ac2898083106900560f780cf01490036005806d01c2023401a8033043601f4024807f012a0e7c302824107ad002e00a800b022e01540048017001a045c48e8a9900f219b40408059020618343a6821d083a120c1314017822e0072005c47f071e005400c800b0556005c06980090c12049413186150cda0bc428985770b5a27cc47483b70ef21dfc48689090ca618442468362802f005c3fc803506e9005e13b87bd0672005c068802c80170494005801f00e3053c3fc401f806a10b419c801f080e10cc1ff40198012182400a88230f3200a43f58071003220b413186150cda0bc42898577090602a41468a5f01fe087c10b811305ba24242288463097a111200cc339002e034400c407180161faa00ac0730029015654c80811139005623f8009002a1054038805508b2029c155806d04ee00cc3d8861b12fe02ce0038241013e01fc3a640a78012005422c841500e2015441081d30c3625fc0368003800e000c04140a580fe1d2a041c24100fe027c3a5407180da002e0c9803303de037c0d5844f031a08a4005405580da013616f82b7016e0ba4225872907e1005600a804d022e2a64040860c809b0d2400ac2c1002a01b200dc5610aee02cc41a401581a2006c00a805501c1005602680d1006600d403882ab04ee00b400b80150c2a186c05b87b0802b0024224801512fe02fc003407181a200cc00c801707e603a44a3804100c61d2a026c0d1006607bc06f807f0616020a00dc4230035005e0688035002d006e01680e0802f030c202805b0611003e453887506aa1ef2004c07101ce003c00d80710172005c131800f05ce2b6c0ca804d00120dec028404d809a1c5c02c891c8013002444882e715b6065412780d7001e))) (q (ReplayFast.packedGroup 4 0x5428c86bd0ed223940128051050a0bc2012c0090a32182435e876f0df2000c12780d7002e05cc08140158012182431d800d0006093c06b8001060a21f4016829b055e0a9403380151079008e001811700a900864b9870903410076001824f037201dc03a80390126035c1f0832b0e9e062419b81cf01390036006801d07e2000c5a48059058e020412780cb1529007633487c7000619a413c88030116090404b8099031200843a7400d801200043be860b0006093c06b863b0c2a0fc400e82af08c22c5c00688a30116090404b809903120084388401d80e6000a00dc3e306f6230a00cc0a300050036234800880070034131838f0005004647280048007006c00c800d0002004400180b5001218241a08615000a1de43bf890d12120c7c13b8a751032123424087bc8007000433580030012144c304801f0c221da4472855f08f9000e00481250cd6144c213833908fa00242d686150aee0aac00188e9076e1de40c38013921a29da008c06d00220034335801b0032004c23e8001003e185400e401f81360db43de401d80120ab44bf84670539004e008800d0cd6006c00c847d0012003421383e101f600041a08615055a007404d80f511f21ec4246849714ea1d943c580f911ca086c00985f0803b002430a83e1084e25fc22480ee8023) (q (ReplayFast.packedGroup 3 0x34002866b05950006004860b000a0034001824f01ae0004049807500320264003886b10fe229c42680a10b5a145420d86210c220a341e687670ed21dbc48482db11b61be425e8a8f06e6002a008c00d0cd9003e002800d01ee19ac13c8803003a001600682630012003433680110c2a000c12780d700020d0400a800f000a104400f8779002623e200ac00d00d1004600180010582007c081800f8012000c12780d70906297c10e87690022005a006c0150012182400680230006093c06b800107c6006c3e3887f0a260ef413c8803003a0084007402387c6008a00ac00d00021df41bd80090c12000c12780d70002) (ReplayFast.packedGroup 0 0x341318005001a03dc00780110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446757 : (runProg 6 (evenMask 217) (s2446757,get4 s2446757 0) p2446757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h75 h91 h96 h107 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446757 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1145 7),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z338 7),Z4113,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1468,Z2375,Z3331⟩,⟨Z698,(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123),Z3665⟩,⟨Z917,(R u101 Z1901 101),Z2773,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1201,Z2241,(R u57 Z3118 57)⟩,⟨⟨Z440,Z4134,Z440,Z440⟩,Z1507,Z2440,Z3437⟩,⟨(R Z779 u32 32),Z1750,Z2660,Z3713⟩,⟨(R u28 Z985 28),(R u101 Z1940 101),Z2802,Z3929⟩⟩,⟨⟨⟨Z163,Z4055,Z163,Z163⟩,(R u96 Z1226 96),(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,Z1534,(R u121 Z2516 121),Z3509⟩,⟨(R u65 Z854 65),(R Z1814 u67 67),Z2689,Z3782⟩,⟨Z1051,Z2030,Z2853,(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z286,Z4092,Z286,Z286⟩,(R Z1313 u58 58),Z2345,(R u128 (R u96 Z3294 96) 128)⟩,⟨Z635,(R u96 Z1581 96),Z2583,Z3604⟩,⟨Z897,Z1868,Z2753,Z3833⟩,⟨Z1098,(R u121 (R u107 Z2093 107) 121),Z2908,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),(R u107 (R u75 Z2203 75) 107),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z344 7),Z4119,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1472,Z2380,Z3339⟩,⟨Z703,(R u101 (R u65 Z1703 65) 101),Z2647,Z3675⟩,⟨(R u91 Z945 91),(R u37 Z1907 37),Z2786,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1210 96),(R u107 Z2251 107),(R u121 Z3136 121)⟩,⟨⟨Z450,Z4139,Z450,Z450⟩,Z1517,(R Z2461 u64 64),Z3458⟩,⟨(R (R Z806 u76 76) u79 79),Z1754,(R u60 Z2664 60),Z3754⟩,⟨(R Z1017 u92 92),(R u37 (R u7 Z1971 7) 37),Z2807,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z183,Z4060,Z183,Z183⟩,(R u57 Z1242 57),Z2329,Z3192⟩,⟨(R (R Z490 u73 73) u76 76),(R u96 Z1540 96),(R u121 Z2529 121),Z3525⟩,⟨Z868,Z1822,(R Z2699 u124 124),Z3787⟩,⟨Z1064,Z2035,Z2858,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,(R (R Z1338 u92 92) u122 122),Z2349,(R u128 (R u96 Z3305 96) 128)⟩,⟨Z653,(R u91 Z1590 91),(R Z2591 u122 122),Z3632⟩,⟨Z903,(R u37 Z1875 37),Z2758,Z3859⟩,⟨Z1109,Z2122,(R u57 Z2922 57),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z1177,Z2223,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4123,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1495,Z2392,Z3372⟩,⟨(R u7 Z720 7),Z1724,Z2651,Z3692⟩,⟨(R u91 Z954 91),(R u37 Z1912 37),Z2792,Z3885⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,(R u96 Z1217 96),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R Z1521 u32 32),(R u128 Z2480 128),Z3481⟩,⟨(R u1 Z823 1),Z1758,Z2674,Z3759⟩,⟨(R Z1022 u92 92),(R u101 (R u71 Z1997 71) 101),Z2815,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z247,Z4080,Z247,Z247⟩,(R u121 Z1268 121),Z2335,Z3231⟩,⟨(R Z568 u11 11),Z1544,Z2547,Z3551⟩,⟨Z880,Z1839,(R u101 Z2732 101),Z3805⟩,⟨(R Z1075 u69 69),Z2055,(R Z2880 u64 64),Z3964⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2362,Z3317⟩,⟨Z675,(R u96 Z1634 96),Z2615,Z3644⟩,⟨Z907,(R u101 Z1889 101),Z2765,Z3863⟩,⟨Z1124,(R Z2138 u58 58),(R u57 Z2926 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,(R u60 Z2237 60),(R u57 Z3111 57)⟩,⟨⟨Z386,Z4129,Z386,Z386⟩,Z1499,(R u107 Z2414 107),Z3386⟩,⟨Z762,Z1732,(R u60 Z2655 60),Z3703⟩,⟨(R Z966 u67 67),(R u101 Z1936 101),Z2797,Z3903⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u96 Z1222 96),(R u101 Z2307 101),Z3155⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,(R u96 Z1530 96),(R u57 Z2493 57),Z3500⟩,⟨(R u65 Z845 65),Z1765,Z2680,Z3775⟩,⟨Z1032,Z2022,Z2833,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4085,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1279 121),Z2341,(R Z3235 u64 64)⟩,⟨Z609,Z1568,(R Z2563 u58 58),Z3570⟩,⟨Z891,Z1844,(R u101 Z2742 101),Z3827⟩,⟨Z1087,Z2064,(R u128 Z2887 128),Z3970⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4108,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2370,Z3322⟩,⟨Z682,(R u128 (R u96 Z1647 96) 128),Z2624,Z3656⟩,⟨Z911,(R u101 Z1895 101),Z2769,Z3873⟩,⟨Z1128,(R Z2143 u58 58),(R u121 Z2939 121),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1146 7),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1469,Z2376,Z3333⟩,⟨Z699,(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123),Z3666⟩,⟨(R Z938 u27 27),(R u101 (R Z1904 u69 69) 101),Z2780,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1203 u32 32),(R u60 Z2242 60),(R u57 Z3123 57)⟩,⟨⟨Z441,Z4135,Z441,Z441⟩,Z1508,(R Z2456 u64 64),Z3439⟩,⟨(R u96 Z798 96),Z1751,(R u60 Z2661 60),Z3733⟩,⟨(R u28 Z988 28),Z1957,Z2803,Z3931⟩⟩,⟨⟨⟨Z164,Z4056,Z164,Z164⟩,Z1227,(R u101 Z2320 101),(R Z3183 u58 58)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4163,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u96 Z1537 96),(R u121 Z2519 121),Z3515⟩,⟨(R u65 Z856 65),Z1818,Z2692,Z3783⟩,⟨Z1054,Z2031,Z2855,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z287,Z4093,Z287,Z287⟩,Z1331,Z2346,(R u128 (R u96 Z3299 96) 128)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u96 Z1583 96),Z2586,Z3610⟩,⟨Z899,Z1869,Z2754,Z3835⟩,⟨Z1099,(R u121 Z2096 121),(R u57 Z2919 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),(R u107 (R u75 Z2209 75) 107),(R u57 Z3010 57)⟩,⟨⟨Z360,Z4120,Z360,Z360⟩,Z1473,Z2381,Z3351⟩,⟨Z704,(R u101 (R u65 Z1704 65) 101),Z2648,Z3689⟩,⟨Z947,(R u37 Z1909 37),Z2788,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1212,(R u107 Z2254 107),(R u121 Z3137 121)⟩,⟨⟨Z451,Z4147,Z451,Z451⟩,Z1518,(R u128 Z2464 128),Z3469⟩,⟨Z811,Z1755,(R u60 Z2665 60),Z3756⟩,⟨(R Z1018 u92 92),(R u37 (R u7 Z1973 7) 37),Z2808,(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z186,Z4061,Z186,Z186⟩,(R u57 Z1253 57),Z2330,Z3193⟩,⟨(R u28 Z558 28),(R u96 Z1541 96),(R u121 Z2532 121),Z3531⟩,⟨Z871,Z1830,(R u37 Z2716 37),Z3789⟩,⟨Z1067,Z2048,Z2859,Z3960⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4099,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1339 u122 122),Z2356,(R u128 (R u96 Z3306 96) 128)⟩,⟨Z656,(R u91 Z1592 91),(R Z2592 u122 122),Z3633⟩,⟨Z904,(R u37 Z1879 37),Z2760,Z3860⟩,⟨Z1111,Z2126,(R u57 Z2923 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2234,Z3105⟩,⟨⟨(R u71 Z367 71),Z4124,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1496,(R Z2404 u43 43),Z3382⟩,⟨(R u7 Z725 7),Z1726,(R u60 Z2652 60),Z3694⟩,⟨Z956,(R u37 Z1913 37),Z2794,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u96 Z1219 96),(R u37 Z2294 37),(R u121 Z3144 121)⟩,⟨⟨Z456,Z4152,Z456,Z456⟩,(R u96 Z1527 96),Z2483,Z3488⟩,⟨Z833,Z1760,Z2676,Z3760⟩,⟨Z1023,(R u101 (R u71 Z1999 71) 101),Z2817,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z261,Z4082,Z261,Z261⟩,(R u121 Z1270 121),Z2336,(R Z3232 u64 64)⟩,⟨Z599,Z1545,Z2551,Z3566⟩,⟨Z882,Z1840,(R u101 Z2734 101),Z3823⟩,⟨Z1076,Z2056,(R Z2881 u64 64),Z3967⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1408 28),Z2366,Z3318⟩,⟨Z678,(R u128 (R u96 Z1636 96) 128),Z2616,Z3645⟩,⟨Z908,(R u101 Z1890 101),Z2766,Z3864⟩,⟨Z1125,(R Z2140 u58 58),(R u57 Z2927 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2238,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z392 1),Z4130,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1500,(R u107 Z2420 107),Z3390⟩,⟨Z765,Z1734,(R u60 Z2656 60),Z3708⟩,⟨Z970,(R u101 Z1937 101),Z2798,Z3915⟩⟩,⟨⟨⟨Z152,Z4052,Z152,Z152⟩,(R u96 Z1223 96),(R u101 Z2310 101),Z3158⟩,⟨⟨Z483,Z4157,Z483,Z483⟩,Z1531,(R u57 Z2497 57),Z3501⟩,⟨(R u65 Z847 65),(R Z1787 u43 43),Z2683,Z3776⟩,⟨(R Z1044 u5 5),Z2025,Z2837,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4086,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,Z2342,(R Z3236 u64 64)⟩,⟨Z611,Z1569,(R Z2565 u58 58),Z3589⟩,⟨Z892,Z1865,(R u101 Z2745 101),Z3828⟩,⟨Z1089,(R u57 Z2070 57),(R u128 Z2894 128),Z3971⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,Z2372,Z3324⟩,⟨Z685,(R u96 (R Z1653 u92 92) 96),Z2627,Z3658⟩,⟨Z913,(R u101 Z1896 101),Z2770,Z3874⟩,⟨(R u7 Z1135 7),Z2145,(R u121 Z2940 121),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1149 7),(R Z2168 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1470,Z2378,Z3337⟩,⟨Z701,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3668⟩,⟨(R Z943 u27 27),Z1905,Z2783,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1204 u32 32),(R u60 Z2243 60),(R u57 Z3124 57)⟩,⟨⟨Z444,Z4136,Z444,Z444⟩,Z1509,(R Z2458 u64 64),Z3443⟩,⟨(R u96 Z800 96),Z1752,(R u60 Z2662 60),Z3752⟩,⟨Z993,Z1958,Z2804,Z3935⟩⟩,⟨⟨⟨Z179,Z4058,Z179,Z179⟩,(R u96 Z1228 96),(R u101 Z2322 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4164,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u96 Z1538 96),(R u121 Z2523 121),Z3519⟩,⟨Z859,Z1819,(R Z2694 u124 124),Z3784⟩,⟨Z1056,Z2033,Z2856,(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z289,Z4094,Z289,Z289⟩,(R (R Z1336 u92 92) u122 122),Z2347,(R u128 (R u96 Z3300 96) 128)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u96 (R u91 Z1584 91) 96),(R Z2588 u122 122),Z3613⟩,⟨Z901,Z1870,Z2755,Z3854⟩,⟨Z1102,(R u121 (R u107 Z2102 107) 121),(R u57 Z2920 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),(R u107 (R u75 Z2214 75) 107),(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨(R u71 Z362 71),Z4121,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1487,Z2382,Z3352⟩,⟨(R u7 Z713 7),Z1712,(R u60 Z2649 60),Z3690⟩,⟨(R u91 Z948 91),(R u37 Z1910 37),Z2790,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1213 96),Z2260,(R u121 Z3138 121)⟩,⟨⟨Z452,Z4148,Z452,Z452⟩,Z1519,(R u128 Z2473 128),Z3472⟩,⟨(R u1 Z814 1),Z1756,Z2666,Z3757⟩,⟨(R Z1020 u92 92),(R u37 (R u7 Z1974 7) 37),Z2811,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4063,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u57 Z1254 57),Z2332,(R Z3209 u122 122)⟩,⟨(R u28 Z560 28),(R u96 Z1542 96),Z2537,Z3534⟩,⟨Z877,Z1836,Z2722,Z3801⟩,⟨(R Z1072 u69 69),Z2050,Z2862,Z3961⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4100,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2359,(R u128 (R u96 Z3310 96) 128)⟩,⟨Z662,Z1594,(R Z2593 u122 122),Z3635⟩,⟨Z905,(R u37 Z1880 37),Z2762,Z3861⟩,⟨Z1114,Z2128,(R u57 Z2924 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4010,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1183,(R u60 Z2235 60),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z369 71),Z4125,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1497,(R Z2408 u43 43),Z3384⟩,⟨Z758,Z1728,Z2653,Z3696⟩,⟨(R u91 Z958 91),Z1931,Z2795,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1220,Z2299,(R u121 Z3149 121)⟩,⟨⟨Z458,Z4153,Z458,Z458⟩,(R u96 Z1528 96),Z2488,Z3491⟩,⟨(R u65 Z840 65),Z1761,Z2677,Z3762⟩,⟨Z1025,(R u101 (R u71 Z2000 71) 101),Z2824,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z264,Z4083,Z264,Z264⟩,(R u121 (R u91 Z1274 91) 121),Z2339,(R Z3233 u64 64)⟩,⟨Z602,Z1546,Z2557,Z3568⟩,⟨Z883,Z1842,(R u101 Z2736 101),Z3824⟩,⟨Z1077,Z2060,(R Z2884 u64 64),Z3968⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4105,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u60 (R u28 Z1409 28) 60),Z2367,Z3319⟩,⟨Z679,(R u128 (R u96 Z1641 96) 128),Z2618,Z3649⟩,⟨Z909,(R u101 Z1891 101),Z2767,Z3866⟩,⟨Z1126,(R Z2141 u58 58),(R u57 Z2928 57),Z3988⟩⟩⟩,⟨⟨⟨⟨Z61,Z4015,Z61,Z61⟩,Z1195,(R u60 Z2239 60),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z396 1),Z4131,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1505,(R Z2432 u79 79),Z3394⟩,⟨Z771,Z1735,(R u60 Z2658 60),Z3710⟩,⟨(R u28 Z979 28),(R u101 Z1938 101),Z2799,Z3925⟩⟩,⟨⟨⟨Z156,Z4053,Z156,Z156⟩,Z1224,(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z484,Z4158,Z484,Z484⟩,Z1532,(R u57 Z2499 57),Z3505⟩,⟨(R u65 Z849 65),(R Z1791 u43 43),Z2685,Z3778⟩,⟨(R Z1046 u5 5),Z2028,Z2845,(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z284,Z4090,Z284,Z284⟩,(R u28 Z1302 28),Z2343,(R u128 Z3240 128)⟩,⟨(R Z620 u5 5),(R (R Z1574 u27 27) u32 32),(R Z2566 u58 58),Z3601⟩,⟨Z894,Z1866,(R u101 Z2746 101),Z3829⟩,⟨Z1091,(R u57 Z2074 57),(R u128 Z2896 128),Z3973⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4110,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1448,Z2373,Z3327⟩,⟨Z691,(R u37 (R u1 Z1666 1) 37),Z2633,Z3661⟩,⟨Z914,(R u101 Z1898 101),Z2771,Z3875⟩,⟨(R u7 Z1137 7),Z2158,(R u121 Z2941 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1161 71),(R Z2169 u122 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z343 7),Z4118,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1471,Z2379,Z3338⟩,⟨Z702,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3670⟩,⟨Z944,(R u37 Z1906 37),Z2784,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1209,(R u107 Z2250 107),(R u121 Z3132 121)⟩,⟨⟨Z447,Z4138,Z447,Z447⟩,Z1510,(R Z2460 u64 64),Z3446⟩,⟨(R u96 Z804 96),Z1753,Z2663,Z3753⟩,⟨Z1000,(R u37 (R u7 Z1962 7) 37),Z2806,Z3937⟩⟩,⟨⟨⟨Z180,Z4059,Z180,Z180⟩,Z1231,Z2325,(R u128 Z3186 128)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4167,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R u96 Z1539 96),(R u121 Z2525 121),Z3524⟩,⟨Z864,Z1820,(R Z2698 u124 124),Z3786⟩,⟨Z1058,Z2034,Z2857,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z290,Z4095,Z290,Z290⟩,(R (R Z1337 u92 92) u122 122),Z2348,(R u128 Z3304 128)⟩,⟨Z652,(R u96 (R u91 Z1586 91) 96),(R Z2589 u122 122),Z3620⟩,⟨Z902,(R u37 Z1873 37),Z2757,Z3858⟩,⟨Z1106,Z2117,(R u57 Z2921 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4006,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1175 71),(R (R u107 Z2217 107) u123 123),(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u71 Z365 71),Z4122,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1494,Z2385,Z3353⟩,⟨(R u7 Z714 7),Z1723,Z2650,Z3691⟩,⟨(R u91 Z952 91),(R u37 Z1911 37),Z2791,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,(R (R Z2275 u76 76) u124 124),(R u121 Z3142 121)⟩,⟨⟨Z453,Z4149,Z453,Z453⟩,Z1520,(R u128 Z2477 128),Z3475⟩,⟨(R u1 Z817 1),Z1757,(R u60 Z2667 60),Z3758⟩,⟨(R Z1021 u92 92),(R u101 (R u71 Z1988 71) 101),Z2813,(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4064,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u121 (R u91 Z1265 91) 121),Z2333,Z3211⟩,⟨(R u28 Z563 28),Z1543,Z2541,Z3545⟩,⟨Z879,Z1837,(R u101 Z2729 101),Z3803⟩,⟨(R Z1073 u69 69),Z2054,Z2869,Z3962⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4102,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 (R u75 Z1384 75) 91),Z2361,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z673,(R u91 Z1597 91),Z2594,Z3639⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z2764,Z3862⟩,⟨Z1123,Z2135,(R u57 Z2925 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4011,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1186,Z2236,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z370 71),Z4128,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1498,(R u107 Z2409 107),Z3385⟩,⟨Z759,Z1729,Z2654,Z3701⟩,⟨(R u91 Z961 91),(R u101 Z1933 101),Z2796,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1221,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,(R u96 Z1529 96),(R u57 Z2490 57),Z3496⟩,⟨(R u65 Z843 65),Z1763,Z2679,Z3763⟩,⟨Z1028,Z2011,Z2832,(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z267,Z4084,Z267,Z267⟩,(R u121 (R u91 Z1276 91) 121),Z2340,(R Z3234 u64 64)⟩,⟨Z605,Z1553,(R Z2562 u58 58),Z3569⟩,⟨Z885,Z1843,(R u101 Z2738 101),Z3826⟩,⟨Z1078,Z2061,(R Z2885 u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u60 (R u28 Z1410 28) 60),Z2368,Z3321⟩,⟨Z680,(R u128 (R u96 Z1642 96) 128),Z2619,Z3651⟩,⟨Z910,(R u101 Z1892 101),Z2768,Z3868⟩,⟨Z1127,(R Z2142 u58 58),(R (R u57 Z2929 57) u58 58),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1198,(R u60 Z2240 60),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z405 1),Z4133,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1506,Z2435,Z3433⟩,⟨Z776,Z1749,Z2659,Z3712⟩,⟨(R u28 Z981 28),(R u101 Z1939 101),Z2800,Z3927⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,(R u96 Z1225 96),(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z485,Z4160,Z485,Z485⟩,Z1533,(R u57 Z2503 57),Z3506⟩,⟨(R u65 Z853 65),(R u107 Z1799 107),Z2686,Z3780⟩,⟨(R Z1049 u5 5),Z2029,Z2850,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z285,Z4091,Z285,Z285⟩,Z1305,Z2344,(R Z3263 u123 123)⟩,⟨(R Z625 u5 5),(R u96 (R u91 Z1580 91) 96),(R Z2567 u58 58),Z3602⟩,⟨Z895,Z1867,Z2748,Z3830⟩,⟨Z1094,(R Z2086 u43 43),(R u128 Z2899 128),Z3974⟩⟩,⟨⟨⟨Z334,Z4112,Z334,Z334⟩,Z1449,Z2374,Z3328⟩,⟨Z693,(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123),Z3663⟩,⟨Z915,(R u101 Z1899 101),Z2772,Z3876⟩,⟨(R u7 Z1139 7),(R Z2164 u122 122),(R u121 Z2942 121),Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446757 ok2446757)
