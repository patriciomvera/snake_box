import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2486556 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953526433) (lf 3514795) (lf 15033983072)) (node (lf 47832447000599) (lf 14765695172) (lf 3293515) (lf 47832447000599)) (node (lf 15369314467) (lf 7181475939) (lf 14228185172) (lf 15369314467)) (node (lf 20669964338) (lf 909361) (lf 13087637548) (lf 20669964338))) (node (node (lf 1122313) (lf 15369674949) (lf 3490067) (lf 15302516836)) (node (lf 1261056276323049494) (lf 66526426865689) (lf 3375461) (lf 1261056276323049494)) (node (lf 1384489) (lf 13208364209916567371814) (lf 100065759117336) (lf 1384489)) (node (lf 136901614297257) (lf 2089175) (lf 647220) (lf 136901614297257))) (node (node (lf 9961593105864873607174) (lf 1925325) (lf 3457321) (lf 123159664394326)) (node (lf 1279072873855819802) (lf 123709890978005) (lf 3252619) (lf 1279072873855819802)) (node (lf 1417261) (lf 16712016101) (lf 102265050841116) (lf 1417261)) (node (lf 16980074653) (lf 16980484317) (lf 123157516910646) (lf 16980074653))) (node (node (lf 1237139) (lf 1695943) (lf 3473719) (lf 138553901154406)) (node (lf 18143888220177) (lf 69825364418591) (lf 3539327) (lf 18143888220177)) (node (lf 106114751783085) (lf 68726792429645) (lf 105564391079976) (lf 106114751783085)) (node (lf 69823216672815) (lf 1024065) (lf 138550948364346) (lf 69823216672815)))) (node (node (node (lf 1597587) (lf 680003) (lf 3211529) (lf 15436636262)) (node (lf 87421443301523) (lf 12617996333166656897094) (lf 3424597) (lf 87421443301523)) (node (lf 15302230178) (lf 1876069) (lf 15301927012) (lf 15302230178)) (node (lf 1499191) (lf 13577299093589848621104) (lf 117659287601196) (lf 1499191))) (node (node (lf 9740061023700435124228) (lf 8486466157489704943750) (lf 3522841) (lf 16644694136)) (node (lf 10268893321) (lf 6376104027) (lf 3539301) (lf 10268893321)) (node (lf 10920940892388331929608) (lf 7047274597) (lf 10201194520) (lf 10920940892388331929608)) (node (lf 136902151184537) (lf 1761463) (lf 15033172020) (lf 136902151184537))) (node (node (lf 1302663) (lf 1053962173398220994) (lf 3309867) (lf 138552827412566)) (node (lf 4228128799) (lf 139103053766813) (lf 3449251) (lf 4228128799)) (node (lf 4228259887) (lf 109412288176133265261609002) (lf 116558702215196) (lf 4228259887)) (node (lf 16979959965) (lf 69827243532351) (lf 138550679928886) (lf 16979959965))) (node (node (lf 14295441555) (lf 15101206733) (lf 3440955) (lf 139654889193596)) (node (lf 87046201075363972919787536) (lf 140202833862871) (lf 11543085063) (lf 87046201075363972919787536)) (node (lf 106114751733905) (lf 139104127639725) (lf 116559507521576) (lf 106114751733905)) (node (lf 106115691372703) (lf 8120967233) (lf 13893107776) (lf 106115691372703)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 3244301) (lf 16913031292)) (node (lf 118208171548823) (lf 53332287348821) (lf 3408215) (lf 118208171548823)) (node (lf 30239724216359) (lf 1603340847750594628) (lf 16644104312) (lf 30239724216359)) (node (lf 1396149973036613654) (lf 811059) (lf 136350985551916) (lf 1396149973036613654))) (node (node (lf 11342651529) (lf 114362498449544) (lf 3277089) (lf 17047347326)) (node (lf 32437539397651) (lf 68725718605909) (lf 3539303) (lf 32437539397651)) (node (lf 11879653513) (lf 7047274537) (lf 125354526933016) (lf 11879653513)) (node (lf 1116994424628641944) (lf 8523849851) (lf 16912449588) (lf 1116994424628641944))) (node (node (lf 1187857) (lf 14832771277) (lf 3375413) (lf 136354475212896)) (node (lf 86441664369572614550798358) (lf 139103322218701) (lf 3219847) (lf 86441664369572614550798358)) (node (lf 3288719401) (lf 7315742821) (lf 126454307012636) (lf 3288719401)) (node (lf 35738356244535) (lf 1040509) (lf 12482895930) (lf 35738356244535))) (node (node (lf 14228357266) (lf 5704933395) (lf 3178821) (lf 14228357266)) (node (lf 123705863938201) (lf 1843297) (lf 12214255623) (lf 123705863938201)) (node (lf 3557187619) (lf 1067481769849749676) (lf 126455112319016) (lf 3557187619)) (node (lf 140200551866543) (lf 3227907) (lf 125357211287616) (lf 140200551866543)))) (node (node (node (lf 581639) (lf 11953868503918561476612) (lf 3260687) (lf 14362001487)) (node (lf 7896026205551422750854) (lf 53332287348761) (lf 3211615) (lf 7896026205551422750854)) (node (lf 56628540203047) (lf 15906676933) (lf 85772107743256) (lf 56628540203047)) (node (lf 106115288719529) (lf 2040039) (lf 12482723892) (lf 106115288719529))) (node (node (lf 24740957888517) (lf 127557309071496) (lf 3227943) (lf 126458065109076)) (node (lf 837756402579759250) (lf 53332555767837) (lf 3457393) (lf 837756402579759250)) (node (lf 32438613270563) (lf 66527500738601) (lf 139648178307096) (lf 32438613270563)) (node (lf 12953542829) (lf 8255135803) (lf 12214460470) (lf 12953542829))) (node (node (lf 5435957257) (lf 647239) (lf 3506485) (lf 136354743648356)) (node (lf 14966579351) (lf 8265136760400524181660) (lf 3473789) (lf 14966579351)) (node (lf 4362477613) (lf 7315693645) (lf 94569274638376) (lf 4362477613)) (node (lf 34638576148527) (lf 1040449) (lf 123157785346106) (lf 34638576148527))) (node (node (lf 30238247673875) (lf 1531272257522516036) (lf 3342663) (lf 30238247673875)) (node (lf 123708011454617) (lf 1013431976714698912) (lf 1597575) (lf 123708011454617)) (node (lf 3691405331) (lf 1144045712696983758) (lf 11543150636) (lf 3691405331)) (node (lf 1441187619047604256) (lf 3350935) (lf 139650862661696) (lf 1441187619047604256))))) (node (node (node (node (lf 1204359) (lf 869299194036617376) (lf 3547567) (lf 15301640259)) (node (lf 30238650327059) (lf 1761367) (lf 3342667) (lf 30238650327059)) (node (lf 15369347235) (lf 6778806307) (lf 14362001415) (lf 15369347235)) (node (lf 20669964338) (lf 893033) (lf 11543371820) (lf 20669964338))) (node (node (lf 22541666164741) (lf 1630279) (lf 3375385) (lf 15435874383)) (node (lf 1261056275853262856) (lf 66526963769369) (lf 3391845) (lf 1261056275853262856)) (node (lf 1333091880732508168) (lf 13208337187768711561254) (lf 102264782405656) (lf 1333091880732508168)) (node (lf 136901614297241) (lf 2089143) (lf 1695796) (lf 136901614297241))) (node (node (lf 1187975) (lf 1794243) (lf 3522857) (lf 125358687682646)) (node (lf 1279072873855819788) (lf 139103322218715) (lf 3375481) (lf 1279072873855819788)) (node (lf 1351139265060642858) (lf 136904835899561) (lf 105563585773596) (lf 1351139265060642858)) (node (lf 12953428125) (lf 16980476124) (lf 125356540198966) (lf 12953428125))) (node (node (lf 1269907) (lf 1827023) (lf 3506487) (lf 139653412798566)) (node (lf 35736342732825) (lf 105784551419033653416149022) (lf 10201653272) (lf 35736342732825)) (node (lf 106114751783081) (lf 68726792429613) (lf 13087604776) (lf 106114751783081)) (node (lf 69823216672799) (lf 8389402689) (lf 139650460008506) (lf 69823216672799)))) (node (node (node (lf 1597603) (lf 811075) (lf 3227913) (lf 16643981379)) (node (lf 100615582834835) (lf 12617996333166656897046) (lf 3490133) (lf 100615582834835)) (node (lf 15302230184) (lf 13134568226422340206660) (lf 15435874311) (lf 15302230184)) (node (lf 1396149973036711974) (lf 1007715) (lf 123156845821996) (lf 1396149973036711974))) (node (node (lf 92919001391241) (lf 15638077637) (lf 3490077) (lf 16912449615)) (node (lf 12416393353) (lf 14967070875) (lf 3359079) (lf 12416393353)) (node (lf 1333122667527872520) (lf 66527500755045) (lf 13892780056) (lf 1333122667527872520)) (node (lf 136901614182553) (lf 2039929) (lf 15301640244) (lf 136901614182553))) (node (node (lf 1433735) (lf 6241755205) (lf 3326251) (lf 139652339056726)) (node (lf 4228112407) (lf 123709890928845) (lf 3473785) (lf 4228112407)) (node (lf 3154468903) (lf 16040960235) (lf 117658213859356) (lf 3154468903)) (node (lf 105565599924380) (lf 14093884496544365527102) (lf 139650191573046) (lf 105565599924380))) (node (node (lf 14295474323) (lf 15101206673) (lf 3350935) (lf 14295474323)) (node (lf 106113677910169) (lf 140202833862815) (lf 11543830572) (lf 106113677910169)) (node (lf 797232803100295312) (lf 139104127590605) (lf 117659019165736) (lf 797232803100295312)) (node (lf 140200686117047) (lf 794689) (lf 116561118134336) (lf 140200686117047)))) (node (node (node (lf 73735) (lf 55531042086981) (lf 3162383) (lf 17047249022)) (node (lf 118209782161559) (lf 66526426882133) (lf 3490135) (lf 118209782161559)) (node (lf 56628003282983) (lf 1603340847951945796) (lf 16912449543) (lf 56628003282983)) (node (lf 105015642742935) (lf 679987) (lf 138550008840236) (lf 105015642742935))) (node (node (lf 756688309946753158) (lf 1044949476048404616) (lf 3359011) (lf 117661971955796)) (node (lf 50031738724379) (lf 51133398294557) (lf 3441003) (lf 50031738724379)) (node (lf 12416524425) (lf 66527500754985) (lf 126454038577176) (lf 12416524425)) (node (lf 11585104751532957909034) (lf 8389615675) (lf 17046683700) (lf 11585104751532957909034))) (node (node (lf 1140957193) (lf 15906513101) (lf 3391797) (lf 138553498501216)) (node (lf 10805829783) (lf 139103322218653) (lf 3277179) (lf 10805829783)) (node (lf 35737416605737) (lf 7315742765) (lf 136349911810076) (lf 35737416605737)) (node (lf 35738356244527) (lf 1040505) (lf 13893058618) (lf 35738356244527))) (node (node (lf 14228357272) (lf 6107586579) (lf 3227973) (lf 14228357272)) (node (lf 123708011454621) (lf 53332690051105) (lf 12214919222) (lf 123708011454621)) (node (lf 3557187603) (lf 7449960551) (lf 136350717116456) (lf 3557187603)) (node (lf 140200551866527) (lf 3252619) (lf 126456722931776) (lf 140200551866527)))) (node (node (node (lf 1122439) (lf 11953940561512599404548) (lf 3293455) (lf 14362992726)) (node (lf 1253401) (lf 66526426882073) (lf 3277151) (lf 1253401)) (node (lf 88859811120685952352403462) (lf 129757943210180) (lf 92369177608216) (lf 88859811120685952352403462)) (node (lf 106115288719513) (lf 2040023) (lf 12885426228) (lf 106115288719513))) (node (node (lf 42334217805837) (lf 12175328519692063703106) (lf 3309863) (lf 136353669906516)) (node (lf 981871590655615122) (lf 68725718556749) (lf 3482023) (lf 981871590655615122)) (node (lf 58827831877675) (lf 8121032745) (lf 92369446043676) (lf 58827831877675)) (node (lf 12953542813) (lf 114248139091603012690067514) (lf 13893025846) (lf 12953542813))) (node (node (lf 14026940553) (lf 778319) (lf 3522869) (lf 138553766936676)) (node (lf 1318945) (lf 1826911) (lf 3539325) (lf 1318945)) (node (lf 3288702993) (lf 7315693613) (lf 11274715176) (lf 3288702993)) (node (lf 34638576148511) (lf 1024121) (lf 125356808634426) (lf 34638576148511))) (node (node (lf 47830433718291) (lf 1531274456545771588) (lf 3195211) (lf 47830433718291)) (node (lf 123708011454609) (lf 123709957996704) (lf 1105999) (lf 123708011454609)) (node (lf 3959840803) (lf 1076488969238724782) (lf 100067101294636) (lf 3959840803)) (node (lf 12953575609) (lf 3416479) (lf 1597519) (lf 12953575609))))) (node (node (node (node (lf 1335431) (lf 565315) (lf 3383707) (lf 15302418532)) (node (lf 47832446984211) (lf 48934106488855) (lf 3375445) (lf 47832446984211)) (node (lf 15369347241) (lf 7181492323) (lf 14362402902) (lf 15369347241)) (node (lf 20669964338) (lf 892977) (lf 13892943916) (lf 20669964338))) (node (node (lf 22541666230281) (lf 12027664488512300269574) (lf 3408153) (lf 15436734566)) (node (lf 1261056276323049480) (lf 12691900407449987481624) (lf 3424613) (lf 1261056276323049480)) (node (lf 1333122667527872550) (lf 13208364209916567142438) (lf 105563317338136) (lf 1333122667527872550)) (node (lf 106115288604825) (lf 1892567) (lf 14227767348) (lf 106115288604825))) (node (node (lf 1302673) (lf 1925315) (lf 3195179) (lf 126458199326806)) (node (lf 1810589) (lf 123709890977949) (lf 3408249) (lf 1810589)) (node (lf 1351139265060642828) (lf 15638241449) (lf 13087506460) (lf 1351139265060642828)) (node (lf 16980123821) (lf 2089087) (lf 126456051843126) (lf 16980123821))) (node (node (lf 10403111059) (lf 1958095) (lf 3522871) (lf 138555109113976)) (node (lf 53328528777241) (lf 105785658228184424664121374) (lf 11274616839) (lf 53328528777241)) (node (lf 106114751766697) (lf 59930162339885) (lf 11274936360) (lf 106114751766697)) (node (lf 106115691405495) (lf 991329) (lf 13087801408) (lf 106115691405495)))) (node (node (node (lf 106663500726406) (lf 1614019) (lf 3293449) (lf 16644595832)) (node (lf 118207768879251) (lf 12617969311018801217558) (lf 3539285) (lf 118207768879251)) (node (lf 30239321546787) (lf 1603340847951945826) (lf 15436144742) (lf 30239321546787)) (node (lf 1396149973036711958) (lf 1007667) (lf 125355869110316) (lf 1396149973036711958))) (node (node (lf 10268844169) (lf 14027366537) (lf 3440927) (lf 16913129596)) (node (lf 828750302635278472) (lf 122060556427418) (lf 3408231) (lf 828750302635278472)) (node (lf 11879653543) (lf 57731273498665) (lf 116558433779736) (lf 11879653543)) (node (lf 864792845495894168) (lf 206716307046488) (lf 15435874356) (lf 864792845495894168))) (node (node (lf 1433759) (lf 5167947789) (lf 3440941) (lf 125359358771296)) (node (lf 6375596055) (lf 139103322218709) (lf 3539321) (lf 6375596055)) (node (lf 8781505959783715651750) (lf 15906726059) (lf 123155772080156) (lf 8781505959783715651750)) (node (lf 138551351410844) (lf 17114587327) (lf 105565599039546) (lf 138551351410844))) (node (node (lf 14295474329) (lf 5839167571) (lf 3440961) (lf 14295474329)) (node (lf 123705863954585) (lf 9371954918370892693662) (lf 425991) (lf 123705863954585)) (node (lf 3691421747) (lf 139104127590573) (lf 123156577386536) (lf 3691421747)) (node (lf 140200686117039) (lf 3162371) (lf 117660629778496) (lf 140200686117039)))) (node (node (node (lf 188423) (lf 55530505150469) (lf 3211535) (lf 14227767375)) (node (lf 100615985488019) (lf 48934106603545) (lf 3539287) (lf 100615985488019)) (node (lf 56628540153895) (lf 130307766132933) (lf 16912539772) (lf 56628540153895)) (node (lf 12819292327) (lf 1666398938913718322) (lf 139649520484396) (lf 12819292327))) (node (node (lf 1155085) (lf 127556637982856) (lf 3162407) (lf 123159530176596)) (node (lf 50029859659795) (lf 68725718605853) (lf 3211631) (lf 50029859659795)) (node (lf 8560118009301034123400) (lf 8121032805) (lf 136349643374616) (lf 8560118009301034123400)) (node (lf 11585104751532957909018) (lf 8523833403) (lf 102266795671606) (lf 11585104751532957909018))) (node (node (lf 2214731785) (lf 14832738501) (lf 3424565) (lf 139653010145376)) (node (lf 10671579287) (lf 139103053717709) (lf 3416479) (lf 10671579287)) (node (lf 26941055115281) (lf 59930565189677) (lf 138548935098396) (lf 26941055115281)) (node (lf 35738356211759) (lf 8523817057) (lf 116560715481146) (lf 35738356211759))) (node (node (lf 1237015) (lf 1744981) (lf 3342661) (lf 1237015)) (node (lf 106113677861009) (lf 123710025212113) (lf 12483354682) (lf 106113677861009)) (node (lf 3959873587) (lf 8523735143) (lf 138549740404776) (lf 3959873587)) (node (lf 1581121) (lf 3285391) (lf 136352327729216) (lf 1581121)))) (node (node (node (lf 1237127) (lf 14295867589) (lf 3326223) (lf 15034081376)) (node (lf 48929945346057) (lf 66526963769429) (lf 3318163) (lf 48929945346057)) (node (lf 100616656707747) (lf 1892455) (lf 94568200896536) (lf 100616656707747)) (node (lf 136902151184567) (lf 2039991) (lf 548916) (lf 136902151184567))) (node (node (lf 9887797112474236461060) (lf 1679555) (lf 3375401) (lf 138552693194836)) (node (lf 1286173) (lf 68725718556701) (lf 3359091) (lf 1286173)) (node (lf 10994736881380318601250) (lf 15638257893) (lf 10469408796) (lf 10994736881380318601250)) (node (lf 16980123835) (lf 2072701) (lf 116560447045686) (lf 16980123835))) (node (node (lf 7674638256168252833928) (lf 909391) (lf 3359031) (lf 139653278580836)) (node (lf 18144022470681) (lf 69825498701911) (lf 3359103) (lf 18144022470681)) (node (lf 4362477609) (lf 8389500973) (lf 100066832859176) (lf 4362477609)) (node (lf 69823216705591) (lf 8389599297) (lf 126456320278586) (lf 69823216705591))) (node (node (lf 30238650343447) (lf 1531274456747122756) (lf 3244363) (lf 30238650343447)) (node (lf 10699552943005631823907) (lf 123709823778976) (lf 1695879) (lf 10699552943005631823907)) (node (lf 20669964338) (lf 909421) (lf 102266124582956) (lf 20669964338)) (node (lf 12953575601) (lf 3449251) (lf 14228676692) (lf 12953575601))))) (node (node (node (node (lf 1335443) (lf 581699) (lf 3178761) (lf 15435874371)) (node (lf 47832447049751) (lf 52232641470535) (lf 3391829) (lf 47832447049751)) (node (lf 11544101026) (lf 6913024035) (lf 15033491552) (lf 11544101026)) (node (lf 2523189) (lf 860209) (lf 116559775957036) (lf 2523189))) (node (node (lf 9739988966106397196292) (lf 12027736546106338197510) (lf 3490073) (lf 16643981391)) (node (lf 10805780631) (lf 1794139) (lf 3457381) (lf 10805780631)) (node (lf 1333122667058085896) (lf 1908841) (lf 13087473688) (lf 1333122667058085896)) (node (lf 136902151184553) (lf 1892535) (lf 14362001460) (lf 136902151184553))) (node (node (lf 1695889) (lf 1925339) (lf 3244331) (lf 136353804124246)) (node (lf 2214846487) (lf 139103053766869) (lf 3424633) (lf 2214846487)) (node (lf 1941677) (lf 16712016041) (lf 13892812828) (lf 1941677)) (node (lf 16980123805) (lf 8523735103) (lf 136351656640566) (lf 16980123805))) (node (node (lf 10537345171) (lf 1712209) (lf 3359035) (lf 139654620758136)) (node (lf 87046201075363972919820304) (lf 140202833862875) (lf 11275395112) (lf 87046201075363972919820304)) (node (lf 106114751766673) (lf 139104127639781) (lf 13892911144) (lf 106114751766673)) (node (lf 106115691372719) (lf 991297) (lf 12885549120) (lf 106115691372719)))) (node (node (node (lf 872488965) (lf 1630403) (lf 3178765) (lf 16912449603)) (node (lf 100615985504407) (lf 122060220711062) (lf 3359063) (lf 100615985504407)) (node (lf 56627600613411) (lf 1603338648727339076) (lf 16643981319) (lf 56627600613411)) (node (lf 1396146124410372118) (lf 811091) (lf 126455380754476) (lf 1396146124410372118))) (node (node (lf 11342585993) (lf 127557309087940) (lf 3178785) (lf 17046683727)) (node (lf 32437673631771) (lf 1810525) (lf 3457383) (lf 32437673631771)) (node (lf 11342766217) (lf 8121032807) (lf 117657945423896) (lf 11342766217)) (node (lf 1116998273120780456) (lf 16712007864) (lf 16643981364) (lf 1116998273120780456))) (node (node (lf 927837191354318982) (lf 6241755149) (lf 3457325) (lf 126458870415456)) (node (lf 6375858207) (lf 123709890928797) (lf 3187075) (lf 6375858207)) (node (lf 1450033) (lf 1941613) (lf 125354795368476) (lf 1450033)) (node (lf 1564735) (lf 140203706269886) (lf 13087752250) (lf 1564735))) (node (node (lf 10470228114) (lf 6107603027) (lf 3547567) (lf 10470228114)) (node (lf 123708011454623) (lf 9371950412022486253726) (lf 1105972) (lf 123708011454623)) (node (lf 3959857203) (lf 139104127393965) (lf 125355600674856) (lf 3959857203)) (node (lf 140200686117023) (lf 3195139) (lf 123158187999296) (lf 140200686117023)))) (node (node (node (lf 319495) (lf 55531042021381) (lf 3244303) (lf 14228774996)) (node (lf 7895918115861830975622) (lf 66526963769431) (lf 3211609) (lf 7895918115861830975622)) (node (lf 56628540137507) (lf 15906709733) (lf 17046757502) (lf 56628540137507)) (node (lf 855785096552431766) (lf 2089209) (lf 12214255668) (lf 855785096552431766))) (node (node (lf 24740957921293) (lf 127557309087880) (lf 3211559) (lf 125358553464916)) (node (lf 120409073868947) (lf 68725987057749) (lf 3285391) (lf 120409073868947)) (node (lf 32438747504683) (lf 7047258153) (lf 138548666662936) (lf 32438747504683)) (node (lf 104466155389082) (lf 8255266875) (lf 105565330604086) (lf 104466155389082))) (node (node (lf 3288473609) (lf 15906480325) (lf 3473717) (lf 126459138850916)) (node (lf 14966579355) (lf 139103053717661) (lf 3441021) (lf 14966579355)) (node (lf 3288703017) (lf 8389501029) (lf 139648446742556) (lf 3288703017)) (node (lf 35738356211743) (lf 1040481) (lf 117660227125306) (lf 35738356211743))) (node (node (lf 17044108140563) (lf 1531274456747122770) (lf 3211591) (lf 17044108140563)) (node (lf 123705863905425) (lf 123709958095008) (lf 12886007872) (lf 123705863905425)) (node (lf 3691405347) (lf 110621361574202983892762670) (lf 139649252048936) (lf 3691405347)) (node (lf 4362592289) (lf 3326211) (lf 138551351017536) (lf 4362592289)))) (node (node (node (lf 1630343) (lf 15369609413) (lf 3358995) (lf 15301640271)) (node (lf 1261025489527685128) (lf 53332287332377) (lf 3514795) (lf 1261025489527685128)) (node (lf 100617059377319) (lf 13208364209916567371846) (lf 10200973336) (lf 100617059377319)) (node (lf 101717107875993) (lf 2089191) (lf 1597492) (lf 101717107875993))) (node (node (lf 385041) (lf 1794253) (lf 3408169) (lf 139652204838996)) (node (lf 51129505521691) (lf 68725718491165) (lf 3539315) (lf 51129505521691)) (node (lf 1053944578930204834) (lf 16712016103) (lf 100066027552796) (lf 1053944578930204834)) (node (lf 16980074669) (lf 1711436586065690716) (lf 117659958689846) (lf 16980074669))) (node (node (lf 10109185075051814371347) (lf 1712335) (lf 3408183) (lf 136354877866086)) (node (lf 35736342749209) (lf 69825364451415) (lf 3383707) (lf 35736342749209)) (node (lf 3288670225) (lf 7315497005) (lf 102265856147496) (lf 3288670225)) (node (lf 69823216705567) (lf 1024097) (lf 136351925076026) (lf 69823216705567))) (node (node (lf 47830836387863) (lf 14832804037) (lf 3260747) (lf 47830836387863)) (node (lf 11611218083) (lf 6913040483) (lf 14227767303) (lf 11611218083)) (node (lf 20669964338) (lf 7449976881) (lf 105564659515436) (lf 20669964338)) (node (lf 12953575585) (lf 3482023) (lf 14362894422) (lf 12953575585))))))
set_option maxRecDepth 524288 in
private def p2486556 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ac225424989fa0922114c4fb0885083e130820e844f0984114420784b2081a112c2590449081e1038226844b081c112424989f20922005c00b049100260048248801b180400644bb8c22003225cc527001912ce306800c895f1794006449f8b3e003224ec5ff0019124e304800c89031814006446f8c260032235c5630019112e2c0800c888717ec00642438486003211ec23d00190836106800c800311ac000443988d6112a11dc49d0475010624e8040881b12742064435898210e2200c4d108010fbe26883ee8827133c2094433899e10d2216c46f0885105e24f84168843127c249441f897612e220dc4bb095d03f626f80fc80bf137c02f43bb89a60eea1cac4bf07290d2625983488477120411d40fd886603f2068c42d01a1017e20f805e882f108402f404188360102209c41300810fde20b804080030fdc00044a78416129a348c32d0d2100a600980288ddb0a54396432b865619fa36cc1750dd91b260cc86c88c8306a4353411b802e046a10dc20504350dde12e837685c7096c17142e584b60b9210cc2050431009e0098026844f0064113422580320892107c20f0db100ce00d8032812f007404b4099803a02621bdc26506f518d6320863486f309941bc42ef84c60bba176c26305d908a610782288e6b09ac027473386ea1cc617f83208e5f0ba417b472d84da02041454419883201021f7c3ef0001119e26f84668e570c341c88182880f137c20347298d061732393c293054214ba375c6eb04ed1c162e9870485bf0b8416f86a4885f010420984cf085d1c96131825f05f51c8e1d085d6896f000c0384419896e1062390c16d0a99190614e82930c811c7e2b5871d82da0ce4343471b82da1bda38cc1150e2f060c22081248e2b084413d471384da09da388c03101591c3e136829304ed079e0f481e7009d116e237845b0d011ae614986b88e1b1c1c266470b84ca098c1e746c582d21b12384c09301591c1e237845b030d0a36136828c88530ff421481848e0b13d402746cd805e04d21f6c4cf07da0002239c4c108e5102e260840a890706643664453890608ea15bc26d056d027e0c08453013d1c0e19b812a8df30bfc19685470df20c32339c16d031d136616382ac88530e341c883bf08520c32253c305060e19f215bc2b704ed1106339844089130efc244827682cf02040c6416182ce0584027442989b2129a201c4030851105620a80408e031b1c186417d82fa114c05246ff85fe0c7a37ec16f0d0d132e265844087ff0ffc22046fb871e0c3235cc26d075a1ae413b447d88fa08ea37cc4d5087d1bde34e827685e70bcc05046f5804204aa379c3eb0ca909f6108827c8d971b2c26246a3838a165223fc69d04f10fd611d83f508fd115608881d90315109e24f842687fb115422b83fd07fe135c25383bf07160c322a6c1150315152619383128a8f0cb408a8124891f137c247454581ea05a40d282028a8315041978551073e15122a0c5410a8b0f4c2ab4541875a0e842a5829705360a4c2a685190a9215042a282cd07b615522a2c2f701f20f9c2a14541875a0e842a582970a9a0a4c2a485470a8a0f9c1ed85430aaa0b341e186a3069e06f42a785410a7a05bc0bf839f08ae15441ff84a70cfd1bc6136828a8ddf06041c9827889930ed40d9448989ae132424446ed83ba063223dc3e70ac110ae110831a880311ec11d41f3880210aa0f8c1f103e6013a375c16f0d391ba60d586d484d309a417e46e783da07bc02746e5868e069c1d7469d8d3a0612371c30f0dc3129c1ff8457030d1b7e1f3853484af095c12a83c28dbb05b41fd46db87c21992265c3ff099507e60e881f88db30e641cd822889b312ec26c46d38be61b4c2f846d78bf21a041d185b68dab0d1c1d746d385fe0cac18746c78d8e129a368c00d041a083c11a46cf86520c3a366c11f0d99047608e81968d9b079c0cb46cb82de0fea364c163023e04d2363c1850ce70ffc22b423784be098411b444f8976113a251c67309451b160b1804e89ab135425146c386820eba360c3e70b5d1afe15e83be8d7b0f4c2f9839f0bf11aee22a84c90899111626884448d73121c26245fd8bfa003235bc3410d6b06a41d746b3835606942fa46b18a02185c02746af84420d1411a44a5899212922e7c5cf09ea0032356c2210d570d1418d46a984da09ea353c0f901591a8e17383c306ce1a8a06bc0d701751a96020823b082a134423d44058516123c202842301411196201846489bb137c26e44c78992131a351c36b04911a8608a83208d3f100c22d445388a61354212469d8916116225ec16d0d09101e25e8394805301040148413099e101a20ec3210722063a1fcc04107f2107234dc0ef01f6013a34cc45b075a100c266469782da04540c5845d88ba1014228817e8d2b05bc1df81810cee135a245c40109151a4e34684c28d230bfc08a830d06421a3e25084ab89be12aa346c4df08b90fce000804107de134420a43f180020fcc1f8468b88ae1a2625d84a68d0f0eb4342c4c507f70fec229817e8d0705bc0bf468182da0602243c4d5090d19fe17f830c8ceb19d41d6467d800208ec1f884c108f919ee16683c28cf313141d6467787fa115233ac4c507f6128c186467389aa1312338c4c50cdf13542294245848a003231ac633052e18d2336c221050119ae19a832f0cad) (q (ReplayFast.packedGroup 6 0x198c3af85770662181408a83af0682197436e84ad087e0c841c081248dbb0e5c2d986dd0c091d7e1cb86e90a7104ce03080ac81570e5c1cc86630c0a04cc2bb81150736192c05587608ea716cc351c16d0ebd19561a08221045e08d402d8032815701b40554133872e04cc32e80ab0732198c302806b0b66112c0b680ff0306165422b868909210d0e0e8845c81570e5c1a180ab0dca17e2055c39701561bca308c08105321d4a1a1c3970b660d0c1cb86110cd218141cc86630736192c2d98577015619541f5816d022a063c04085390bf206a41d786a3064e1e2608a878582da1b3e0ab87168c230e5c05583df0ca902ae1cb85b30d9e001c1cb8517041e18441108341046a01bc05586c28c231b3c00383970cba01bc1cb86110dd215da371c0450056026405646cf872e155c22587850cba1b8c2d9860502da0e5c1cc866305fe145c107839b0c960d1c37285f900d2060429c84570102038c344809f004208d410886ce8dc70e5c32e85770b6618461cb83990cc6181419682ff02da1b8c0bf866908ae1a24308478582660e5c22583970732198c3028577022a0e6c32580690ec316cc29c860982da1d821a1c60908bd04ce1cb8517041e0d0c3c18221026608d23c1c343075d1cd6318800b0012112a391c06b0aa51a6e1d3865e80cb0ea4032468f860e199233ac35706b616c40e2857889230d6c33f43738d1e0c7a1a4c37302760d22244c26d057a122216ec1c90afd0ade0b780d586b61b1c33f406580ca035214fc29f05ba0adc24886f08c230d5c33f432185fe0ca419045d987460ea433382dd0c8d035606a80968bab19541e8865289f30f941e9865489cf18a41b3836b09cd018e03182ac89eb098c12f82f9072e0e7c1d082af059a18a4312861b0c2e0cbc35c4303872219d20b4c4df0bbe05a42ec430186020c0a0b4c7890f0a173426f85df0ba613d438687830f220eb42ea816902c6013c1e985e30d36184437382eb05a20b0c1e7834b09f117563c285cd0f061c3426f85df0f220eb43c485d309ea1e342ee82ff0e46148c0d280f90406073c37185d50526175c0188735015a16d43c5c07508b91c8e3c1870d09be177c3c883ad05421e2a34dc4df0bbe178c33d85d505261c8a308c4f50ba61a6c308479189be0cd42ef47838f0617823c7c70d07591e263c4855e8997132c1d6478989be177c3c485d987ca17621f6c3ed08e208623c4c7890bba1e3626f85df07a60e7c2f147898f06178426f85df06720bfc3c4878b8dc617523c4c4df0bbe0ce40c3866f098a0eb414983d30e46178a3c3c19f011e02b2371c2cd050208443714435886a0fda3c2c4df07ce177a3c1c4df07b6177a3c0c38b077d1dfe1d684c509aa0caa3bec16d0d0d1d6614a87588ef7020422e42e589320b923acc0810eb11dd6108828089bf137c2f083970ee905de0bb84148d3b05b434e477988b612a23bbc3570e0610fc33784d50e551dd61e885e28cff0ca433f4773866e0492052c0a5084b182421246ff86520dd437f473386521cca3b8c07501b602b2207c413081e00f23b7c06101311db60ae81248ed709b4144428f80ea0a3a3b4c459084e02823b3c00108e91d8e1eb85e28eb3028c36e84248923121c24844df8ec60ebc3ac81c50afa1d9c2ed839d0b6a0e5c1cc85e30bba0d1c2af837509bd1d9e3b186c28ecb108422c47638eb206a429181a70abe16640ce85b502da0e641cd85dd0bae04543b0c0810ebf061c267818e8ebb08ac140475b880e11423acc5cd072e0f642f1475782da1c623aac331022a0dd40c7874706411d4e07280a08ea305f4008c01108fd1d3e04080a08e9b05b438b474b873a17223a4c1150a9a0c943a3c41b08c11cd60cd80930e8e1a9a308c2f705fa0bac39a4269859609a21f9c2c105ce0bda1aac3550c2101fe03f807b07e51d1e0cd80f9005a079c101417982ae0d6c37c417782ee05e41f7474586c60c32389c2950e25030605780dd01811d0e19f85ac88ab05d422a473d82ea01f439e430388fa0c0c1f8474186060c3239fc373063d1cf60ed818c8db3184c36c8359080105560aa812a8e77055c0ae857e8e73078c0f084148e6f008c095472d84ee092c13c42098412081413c40df81be033405042a984de0aa413b442f8826105423883ef04e209dc13c824b0435039e21780e68db3184c18982130801184e1a8861186020c3210fc21f067a0c6a306c18708ae113c22c850d028a050c01d803907f11826337818687f305bc09c8137027611f422983f107f209c40588077082d14062f485008c0b0e5c300c39d0b9517fe00a8013014517f620d84568bf70bfc196830c8bcb0d2c1bd45cf891e108a2cfc33f075d160608a832d0b010bce040826d053e114422c848f084e122c179458185fe0c8a179c6ed05e609da2b1c1c70aa50c1e0e2859081fb04e418380fc8a4f008c093450d82aa00dc0a245018016002424f44fd80ea1b6227dc0090016098227cc00b0012173a273c00b001212ba271c13707e5137e1ad869089a70e641cd864489a301140b5445d82da117425d44cf8cde117a260c17102e60fc225fc301080d12ee0b6818c801b141c00644b98a2a12ea259c4e3097112be28884b2893f13dc257449d89de127a249c5010bf91206282849c88df1434249446b8a121202225c51708dd110e273846a84c3) (ReplayFast.packedGroup 6 0x171c31386c10cf60d3c2d7816d0d02115c04f845d089e07540eb85ce884b109430845cf828a00e42e747478f6607061d183970e8e171c0e0875182ee16bc36083428e8f1b6c386c3c501551bae3b486808d8302041d086468b6b0eb4349816681930f9c0644581830e16ca064c0c907b21536055866684fb0abc13e45418e1a1502064c3a307b203241d083e70156074a202c16d02de16d20e9c1d30c8d0c063ca86c08247061c220812283ef1e7c2d741d38b5e1dec2e3417d8a9a1d1c2c040c987b210143de80c901c616cc3b585cb073a1eea064c40507b2155c375834f0f7a0a5413683e10cd218bc2d980c9038207242f1859503a61a0c0b7845908ae122c227872d03ee0c040be46eb8f7a0a5413683d907c2101433483c303820abc2d986eb0bc50c063a883008f7f0ea432547bd87b21014325839b0f7710141ec85a2860307d40a081cb017a0c040a2805702a600a23dcc2d106de0f0a202c39703ee0f9c20247b786061a1a202c4050f6e1dac1d185c68f6f0e841f386468f6b0f9c32845ff8f2a17fa119c327046517fe1f083e70cc9173e01b8028880b0e5c360426f84de09da07ec10f01f9005614a8283002a173c2ff40c9819e032406584048ed71a0414a876981021da23b2c6ed0eca1a02155c2590ed6186206bc2ab01ad05ee0bd81390991188617f865e843b0a0410e86208f6707d40e647b1817a01ba3d7c34f0eff1b842fd4073817a01ca37ac2110dea08d21a9c1770d0616ba000c26d00010c06009830086930d4c1a4440f865a1dfa180c053081d082e105830086930edc1a44731865a1cc2316c2cd0c59089e1b58226881f003c20746038416081418886028f5b0dbc28047a787ae17ba295c59500d214aa379c45b0de617e23a9c1150ea50a361468477040d11fe10b847e88b70f5c3d3428f88b612c2111c11506660c9420e8223051d1cc608a87308f57045427d47a98d021692316c2c70c591e9e1ec85ee8e03085c18742978816085c0134291852e0a4431d438d871a0e2c38047a5830e16b23a2c2ff065a1d12257c069095d1d6e3ad8682805b006c016401982d2176a00ac01500320a342814435802e10d23d1c3e70a491e861ed86688f3f1a042e3479d87a219923cdc1c700e103d61af803b028903ae07a80eb009d1e4e08084ae8f070024005846a805b00b4027472587c214da391c1a10da9019e03384ae8e170f842fa46e78db617d2362c3e70bd918c61f585f48c5b0b54312461b85a2186a314c2bd0ded1896004800b00191886124800900160832237c009001611ba30ec2d50c370dac1e145638ac6199230bc3df0cc918161ed85f68bd30b3433645d387d619422ddc2c70cd9168e1f386668b0b17240e2857a862b0c541e1452b8206112a019c0330d890026019800882c300cc0b0400b8066002a0f3c03303cd07c601981f089eb00cc373404f8066013a22fc1c700dd0c3639184ae85bb071c33042638bee0b742a1425f866e0c32023c65f074a191a019c0330c52097c0198629008e0cbc312839f07a618c2023c0330c52011c30b879304c614ac132c2a10759098e019862904ca18b41e983e70c6217a407c84f4808f011c019862904bf0f9430e404784ca18b4019862904be098c16682f907a60f9c31885e903fe1c2a019c0ab00660f642f4403380660e6c30d40338156011c01986210a561c942e982650c5a0e6431280ab073a16ec0ee81c50b46161422f84d5092100ce01981a70f05168e2dd86050b451c9613287248f330cbc3be426584ca159e1e880aa806700cc2b3426587b618a2019c0330c520f6c1324755822a1cca132c0330c5209942dd87550bd218b419d81bd038a168c2e9858502ae1a0c22b83ff024a0f4c08a8631073e1892132c7550bd200cc31483d304c901960328196886b10d408d475580660f9c31442378816009a019c5a301561e542f480330a56011e11b83d70c3900ce1ce809b0156048402385bb02da0e641cd86250c3602043aa82ff0c420d040194797837a05da3cac3d901551e4e266869f030e168a3c8c2af0d711e36013840b07ed064608a819089f705d427d4725837a18b2132c63104c609943c6423781f21c92019c033046d1e360f583ce87670ecc22b477782a6050a345c5fb0d161a0a3b6c6c70bf51d860b680d48ebf0cdc10b85d88e7f0f841e885f88de313542fd46dd8d3a09e234ac65906ae199211cc23904620cfc112460582da059a2efc5df066e0cc432b45df8ade0ca42b845d986ae0c4a27dc1dd03150ece344832a869b0ecc34a42b9857209b414886f6836f0d340db44df858e0f0a23cc3370eed10be104842e81bf004c06f407f802a01fa16fc25b05bd0fb610283ec81fb05ec07e445385261bc2138c39d0bb1089e2c284fa841f007c1074225803e089a0bbc4df0bbd00061378271000211e422982250e7d02ae1cb80ab0bf205dc372857682ef0e5c1cd864b0dba1814040839902ee198a3a9c3310ed902ae1cb86050dba0e6c32580810732198c0558177822a1d4a06fc025004605da055c6050dba0e5c055863f0736192c14a808104da0e64331862f0b6605b40c1845108b21a342478427031e1bb405080a301be046402a801100510e560b3846507291b761cb83990cc618143af8577022a16cc0b6853906621b740d485f902ba1c5a36ec3970732))) (q (ReplayFast.packedGroup 6 0xa9e16382a684cf0dec133426984d201c21bdc3e709ee0f9428382690092000c0de80b906f609a417384d9096d0dee1f384f706f607fc1e183e50a0e092412982fc86f70f9c27b84ef07ca141c16e868108ae1a240e284eb073e012c01d837b09220f3c28482e70c360922134c26907070f6c28a4269800a000c0e3826884df0ac4137437384da0e84282434d85ba12f427742dd89e60e8c28b839d07a61442153c2d504910a0e1eb800c84d30f9c24f426787a6145a11cc3e3001900ee13485f30472163c21c84c90472163c219864f007609a42f980f90d6a07140e186610aa2099c15782bd05fa1d7431c427d891609ea133c3730cae09a42f982390b1e071433081b90bba16b41ab834c847300ec219864f04d217cc13e865f0d6a0c9c2d682dd0cae0d6c26982830dca15c40ab839d01561714340845108ae1a341ff8689083e04ac2a480210422190411c807504ce0f1c25d427d870e191416e827d0c720a4c33583d30cc616b41d1838284fb10cc32782a704f90b7616e86450736197c1c3c3d30742198a16ec2dd0c720f341c38660879b0dcc32f803b0866193c13485f301f20b3433d82f706d60d9c23783d305ce198a1c3c37309910e0e3be85c486e700ec13486b70be50b7613485f300760b7435b865e85bb16b413a82dd0ae2061c149866f098a0e0a16ec4330c9e00ec13485f3034a0dcc018865f0d4e01841ed82dd00e10dce374803a851b073c3c5426987ce0a3201dc4a30cbe14cc01d857106e618e4150826907070cec1d643738b460dcc330403b8946197c13e803b06e7128c32f84330c9e0a9e1e9806284fb0f6c330403b8c72138c29980c90be6128c32f82a10b5a10cc32781050b1e168c33083cd075a061c0e38383070e116422b861b0aa2122c2278143028a00dc01c803b054e11bc1b383c304fa1aaa153c0c90be616b431186070a160a9c1fc8372879b14cc06485f3079a16b22d1c4a30991138e2d685330cae128c32f82a1030e19bc262875089930f6c32f44a38946159c33044a38a6610cc32784a30be603241ec80630c71128e29985ad073a17140de85dd09a602ac0408604878f0f1c1c444758df60a2a049c03101261c2424180ea88730714330443387ca197c1f9c3d701550f36266869f0d060dce0de85dc86cb055c39b407d80fa0374050428d8f2a197a134c4cd0d3e1e9212bc1cf097501ee03d828c83e305bc1da8406836f055c0c286bb0289035e1da81b5099202bc05884e281770c24085407984221de41854063859a018c03c85b3017619ec12b834f037a071410685e30b2a0d9c0b7865d030a115c34484910cc60e6433383350626084430840bb80c601e42fc85b3059a19ec12b820d06d20d9c2ca865d07ce199c1cc80e30cc501e6166867b06e601e4036806904d2072c05d8257041902ee06b80ed01ee02ec1cb81b703e213dc1f3851081af0bdc06b83cd036d09a6166867b06e603e4134820d06ce0d940d2810a86cb03e4166872f05ee0bac03483a301320bf4056822d0c2101e603c85e9072e0d9212bc2cd04ae0a021b2c1bd074219ec1b9839f0746184410883650a3a147c2918531056e14ca1b2c34f07e616b42d385af0b560bfc194829b06c90fce1a7840507e6060c22b868906260c4419a862087e7190c32c85db053619ac37e40798cf60dcc1cb807902be0f9c2c84373859a1ee41b4820c82bf0dcc2bf407980f204220acc3350f6d01e61cb867b069e09d41f385af0a6a139c32c8159013e061c19b845707fe113c34487730e6e050c0a284910626057c3a08355029601e410c813d087211d21b2c3ad09460c2a031c2cd0cda091c11f867b06e206fc0e481c506ca0b9c1f984d900c601bc07680b886cb17e4126c0ab0b450836124800b00120834140415f86ca0514126831280f3005c064824d07da08642388433023601e41a1412982be04a21b9c3690f590cb617f832d06e617ea302c1dd08b9116e08485ea8633057c0a886a48213042418c85f508b6042c0a383db07ca17dc33d85ee88b70c642fa83d30b3604242b083190bea17e422d8069093e040c1d185b702da0cec39d8717022a0e7c2f9445b88b60314336445b8a4a166c08483190bea061c33784c500de001c08381470c0a0f0c33d827f0bde0734193831a863302ac15183190be217a422d43c5841e195218cc1090612042c0a38319072e17e218cc3c50de619ec151c3d10bed073615183ac82130c642fa83e5063217d42cd8109020203fc37085ef000e1b4c03681cd059a17c41e1834f06561af2369c59b0be2149403780c5030e19bc26286d28633042407f81010b36061c22b86890afe17c424883990be504263b485f50e8e1da42fa8109028e1e7c1e141098ed217d4084879f07860c64140479f859a1e9c0554769893e18143b4810907ca17a42f747698c0a166c0c3866f098a115c34480690a4a04142f887690bde0a8c3a847698be20b34369c28104221b4c1d285ed05361d4619a83ac8e9f0dfc2a347478ace17da36dc185094a0e4412f46c1847e091c1b84611859a0a022e9c1570ee5173e255868d06ea0cc408a841c812f034c04b40cd819a12ea0eac4cd08061d3a04fc397013d070615780350185027e1d1809f0b8e1b6c0df8750813f0e8c1cb809e81c71b84248409f8e8e07042c885530ba6056407180c90c76) (q (ReplayFast.packedGroup 6 0x36606c824485cf03ec00d428f8f5216f210fc29b0c6506b610f866c8347036417741a1843211cc1474167813604841e240d788b6166c06b836d0756059c29286b3034609842b085b70662045439d874c82cf166c1cd85ed01ae0dac1b385010136059c1ce81ac82cf06842db868105e608a417340e782de0604228868d0e7a0bcc0b3876b0eb2076402a80e685cf1144247839b0bda1bb4179876b05b6036c12240d7821217ac0c3845909160d041e182af07360c6c2f682110d51007600e80d6809f007402742df803a10d216ec01d06310b6600e867c841700741054001803a000206fc01d01bd01fe00e807e81cf007407342d7803a10ba169c01d0e710b4600e860c859f007435242cd803a1b6211dc01d04750b2e00e83f4858b007420042c3803a1062160c01d0829010600e804085570074209428f803a11f2146c01d07ed0a0e00e84a680530074014426b8d0a0992083c007020d0976104826d0e5a0b7a026c04d09a103be077801a812300c407c80ad04060244019425b839a03ec037401d803a16820cdc0f9047d05661ad81588007066c001425985e20b6212ac2f105d901be17d806e84a30be4037424585ee01ba11fc2fd00dd03de07b806e81f703ec03740ed81da01ba077c0ef00dd08d6162806e84530b0c037421f858201ba07cc0f900dd0736135806e82fb0bd4037417b85d601ba0b5c2e700dd04c6174806e82470b2c03740f385a201ba078c2cf00dd0226078806e80c70b4c0374057859a01ba024c0f300dd007600e804907a6189a00ec62f003a0d32024c01d04c1011634085fd0e610076022801d0ace189a022c01d0c4e0114374856504ba09641ce85b9022a0124193828f0649012631380ab0d6a0f642f34045808a0074313862b0a52015c1d780ab07360f6430c839d0bce0a542dc81a70c2a15941e280490c3d015e00e862704ba096419383470682159430f82ff065a05ec1ad84b10b061a7c0df821e808b18ac022861504b6015c15584950d3e00743138795047d015e00e839b0c4d011600e8627015618ac02283d700dd01260b6801d04b2015c0be4045803a189c12d825d00c60f642f381bd073a17442dc83b503ba0f2c27084650e421b942b2401d803a0f94037401d848a08d41c8801d0a521a140e6401d865e097412c82550b7200740d28565022a0c94258842d01d60f6c1288582803b09542dc80f907a618bc11a82ff0c3e0074026804503de080c0248101026208a404480ac809305ac0e283db0c5500761978235072200741018033009215941248582803b0a341e9862f046a0e4412e82590246073c3a4801d0ac9048e101814f0066159408a812284ab0f4c1d1862e84a307143154235846a09161f385e6846b0cbc0bd84b10d3e0f6c11a862a839b0cbc0e6826507b60f4c037861500c618aa11fc5e7046b06f410fc6830ba105ee12c825d063d048e05680210245049e018810100d2010a037c06f024e0f6c328412780de0ef41cb85d480df01bc2d440bb8242027a037c653024e08d405d806e82931dd418940bb858e091c11f85bb06e20f0a037c2350b16049c0378653029217040bd856d04a2087c05d864d06ce090e14e842a843f1704328862d0c4a087432682810422091210ec36b043d05ee2e0865109f21a0422b8689043a0d34248817b04850876316821c84a305b411a858b00de19441998249822a1b3a122c16d066a0d6c11c42438d5a19320bdc34f06ce08cc32640d782f6035a11ec04b015908d611a85ef038a194a11cc6c7062508d603787b4824f01bc09341e78d0219bc26283ad02c30cbc1a641278ca205242e086810cde13140b0834d065e049a00ec1a5039e117403a81ed003a012c01580ac82c313e432841498ca20e8c27c4127875a0e8431a40eb82ae0492047c08f032d032e34084410ea501be329806f0155024e35a8315050101be1ec85ef04c20e742e0806f0dca15b2037c3ab07b217bc34b805783ba1e5a027c11502da063c39080cb0a8e049c0a480570f19000e00180928097000c0754033800600ca024c00302c1010e00186d0803f000c0f3401d800613d200dc003009d00360648493003612e404d800d05ae01ba00dc0030192124c04d823d04860914106806f059e08e2006c003047a090c122800d093e03241068492801b026c22f4005851e1d52001c0050006003400d8282801b02ac006401b801a0014001825100361b94006401b801a0de4002800308860954225801b08d60924130401b85ba0014001800d003a006c1bc86410966012c0248043003e0e6c32a834109021ac411a829504da084436e849c86f300140018251001b0034288431d863a179201dc59f00750dce18e85de843f087c01d434d873e00ea19fc3a500750cf61d3803a854f0cfc01d429d867a00ea134c31d06f1099e18e866a844b0c741124261873200ea12ac00d072e1442128c795093d092616e81150e6612c421684650096012402180050006174c27d826103721c12006c00d070508ce0b683b303050036001800505ba0034277816d07a6112c1cf803b04660da41b384eb01aa1422119c3c300060f9428382cd04d100361198249000a000c13382a709260b0c00683d508960dcc14e82af05ba1c6c2774233800a000c13382a70926094412a82d1001a0a74119834d075908ce00f801b0465) (ReplayFast.packedGroup 6 0x7940de852302de14d40c0845909161c3c297853507420f4c29c41e783ca1e8c29a41e583ca1e5429241e5837a071428f8523009e07941d78261056e0d0429841e5838a013c28f839d0a42069c28d826103c70454198878483af1a7c0c380a2836f190c2d386470e3e16fa074c2c3086203a200bc33b002d04b61cd8642814f19741ec85f0802f04541308017066e196200bc1d7014e078c0eb86670cca0f642fa860b022a005c0c4812d037a07141a78177009e16bc0e3817503ba1a0c2a9845108ce00dc0db41e383ae199c193811503c618ec023826d0b5e0f4433284e706360f0c10882af030e09f422c41e383ae045412184e705f507260e4804e8207040c027412d825a0f0a0ebc1150699070e1cd80ab07b217b20dfc1c50bd906e608a816d033f0714367804e820b04140274197860a0d220cac0a30b5e0a6c2d3819387420f4c2d9419184da0e520a6c1b9009d04fe1f582ea8147028c3ca859a82530d6c06fc1bf009d028e2ce84ed073a165c0a681a9034e147c2ad8261022a0cc409f85ab01560dd41cd83c5041e169c2d28081052a173c211843d090a04a4051846108c6106c21086a103260c140ca81510249028e08a818f032207840f180df0145065614a825c827f05340d3855b04c20e7409f85968327147c32a86ed0b4905361ce8597075e1d0c1d783470ab60d042d5813f81560f442d88755096211940de87ab0b3104d615c8646825b0d3419f81bd04521d8c09683d70c9504b60de82c704520b24096853f0b2e16f420282b8825b0b1c11482c902ea04b431f83d504c218ea096c12d07ae16ca096c2b90aae09841ea8552823f070c027411d838a035402740d386b602be0e2804e80331a0c00c40a9837207142f0409786da0f0c0df82af0e521164245870f074217b203cc40f0ab5019600385c6809f02bc069857b009e15e403285870b2a01e42c4829303cd01e61d0859480cb15e4069857b009e02bc2ca80650b1a02a41f2833500ae0bac1a7834d05fe01e41404065809e025c02783e505d606b403240ff83ae0632077c3330d41034e1d18595015f0f4c02740a9809e025e1ed8592812b0b541e14093822a19ca033c68108a2115c25583ff0d120984398854706fe17ea030c69d0e25013e2c8839d0af602ac1cd8589012a164c030804f037a15f40ee877b0af101961b3822680c301842c8404f809e02ac2c8404f8a3a1644032858700ce0f642bf81a9073a0ebc130857b009e0d042c6404f864e156427482ff0eaa12c42568465085a1354380804f0af1019628e80950b26024c2bf857907d60192047c2c70501019604780670ab20bac18b8064812716440338559072e16542bc83d700ae0bac0498064812b16441cb83d10b29023e2c886b500c3018405540678dd21642032c06504c21642032c7af0b1901861ec857e806f00e401b801f82ea0072003c3a30ae6025407f800701ee047c0cc8195023a03bc101400781fe025434d80670ae6007c31d800703ca05dc03080650cb20d1405740658b5e0adc183406183d60be2003c3a30cce001c0e2879c800f06641d4864704da14d414a80650b5e018400382af06ee09da030c1990746199c33283b1032e01d429a83a90c8e0a7c10185910cca14d432382950092154c1ae8488800f0ea41d18199032e16bc10180d3012e06f41e18177000e164415b8659011e0d9c156813f04d209540a682e6803f15cc07f80950d36019c054801f0332065c1d48060823b03ec101401f8cca16bc08e81e502ee007c0cc81c50b2200bc09a82b70cb20c5c17540618406018404b40a98746029e1e88666812b019c29a80a90ae604b42b9869b014e00cc0b28591033202540c98491095206f434f8352814f1e7405341938f26196207fc0670a6a02a605485f4815f06640f4801f00661b32054c3d9013e199a033c57300ce17d41ec80a78746199a047c36b06ce0022045c72d05520b14172404b816602bc167402b875200ac00186c48057191c1cb80030bda0f643254003800602a401540038096067c047803300ce000c07f83ab014e064a001c0ff0116000c13a807101f20c5400f80c505e5064e101811d83d603da025c195023e012c0c94003800604720c9c12d033e080a047c1e9011d0476364804b033e03fc3c38033003604d40c985448007019c1d5811d0456000c1d180f680070cf40018225046203e40e6831881ff067c07f422b845608f407c827f047d08f61f28066823b019c1d183d30c7d019e1ce806681ff120c11e406785fa01b417e83790b5e1e4c32c833d05fe000c323863b04da019c07f85910922128408e81eb03ca199c0f88176823b0cf41bc87930cb20bf431d806701fe164424884a1091e000c323826d033e04741c18075052209c414542fd86f20dec0bb807106f216bc0b787930cb20cf413a82fd01fe03542c84383806203e418a437b874606f417c4379833e022c241804b0e210dde246832d8d3e1a0c3cb4319803e0c52097c3d10cb500ae0cf812f0056007c0cb4315833e080c3c3803285fb12bc31d42fb85ee0be63ce866685ef0f4c3d042f587a6197207bc3e507ae199a037c0f7039a01ba179c1cd047d015602a802885e30ddc1c442ef87fa1a02094c02502510bb6341816885d7015c1e141cb8282072a04ac1e9012a065a174c0f3078502c605880b305b1)))) (q (q (ReplayFast.packedGroup 6 0x7c634084cf09f504ee09d804a83af0f6400541c786761a1a0e2c2bb06c20efa0dcc2a1043d01e62d580ef00f1068e34c80188293165c2de85bf080a0a4c343404b836606d409b804a8253015c106411f85361eda08ec0a30b5d034e2e486f90ae9033e1ec85f4814f094c0e240458242042a002c2610146002c05380050756033c0bb82b7015e0dd41ec839d0b6e01143748560819f0014053812903ae19fa002c00b000a029c05183ab07b2034c06785f703520ebc0a68177023a0a9c2ba816f076a0bfc1ba80450b920ea4324826d0eb5047600583d9019e17dc0d486d481a7002c1e880d28113022401d40d380160f642fb81a9075e0a9c00580a706b60dd41ce85c90d22047a053c0d3014e002c1ec82a301af0d0406b83ae81a7002c0d483af0daa0c9c15383410ade0f4432d839d0b8604540de80a3080a067a002c0a3034605240678005023a06a406986c30cb5034e0d483af073a098419383410372170a002c26100160f640a4800501a60e742db40d3819e1d2c1d580d30cfe0cb425441a38292002c1ec85eb0b4a1ad41538341073a0dd4107414982921ba42b4414980160f6408481a90016028c1d58149075e02bc0de839d073609840bb8375076a1ba42ae856b03ba0d042b782ff0922128425584dd03e21bfc14383ca8293033c08fc6e90ae9047600583d90211033e1e8800a811b047c01d400b8016153203ac35704a9002e2d9800b02da01d429c808d066a09ac08e82f7011a0d6c2d9863f066a0f94005816d00ae060c22b8689029102361f283ab0cba0bec046863f04fa0baa046c0750a720eac17d85b307ce17e400582a1037a178c0e3803b04ba033c1978029067e192a03ac11d011a01d419d8576811b023431f85b300ea15dc005816d02fe115c1ff86870526192c19f8141822a03aa046c075011a042c08ec3db0cd20f9c126408d80ea15dc2d9800b0a561a0422b83ff07b619a4110808f011a0d9c1b58734811b002c1218115066603aa03ac7a107ce047431f808d0cba0cd41f2800b0b6617e407c81a50b021144337868d098a0eb414987110c9601d412b8090823b023432e83e5001616cc0b6805700620f9c2fc82eb01f20694057811d02820914056833f034502361f2808d06ce0dac39a81ad07ca0f9c2fc879b0bf203e40d28031026502361e183e5001616cc15780570d0218fc1f2845909161c3c3258101089602341f385f901f2069438841bb837600ea005c0ab001503de26680df0d3e0062036c06d0075002e07b800a81e303c401d400b801615dc2e582690cd20f6c391800684d309a42f185b304e217e430086670d06115c3378689098a09dc31f805705d60d3c13e865d066a052213ec36706d606b439a42778b96002c2bb80030a720994197833c84e3002c13885ca84d3002c2e58269037a17e4138c3e70f2a001a134c6690e7e002c2bb85cb03321b5417d400b8b9602ac33383e70bf2002c05787a0849b02bc2fc40d5838e00ea005c24d0bf209a429c827100160e7407b400b8156199c06a833b04ee002c31f42778b6609dc3c7400b85d601a41b58367089606b400540d58b6619740de85e302de035419e427785261efa138c39d05f509a612e80ab05f509762d981870cde131422b86890156199c07b833b04ca18fc02b82eb0cda0d3c0a4865c84ab0af421440f582ae03d20e4c1c900750126024803a846305a42cc4151834a156a05dc151023502a61db84be807714f401d85410aa5025e04b874f065500ee05482550aaa0e5c2ab83d90a8600ec1ba80bb0a760ebc1ce853f04620d042a74231822a0c840698230807702a401d4255872e0952054c0a903521e542a140a98e1a155c1ec8543033a14fc13080a3017614ec08a839b01521a8a0d5c16d023902ee1d586d50356069c28c854301760f642ab425587a2155a0ebc1d70951089e1b0821305761e0418840ff810e03fa111c081022a1a8a107c5bd008a18da006c00b00120034259404f841e013a0a0c1410d8101360a0804c820f050408341d986d2013a0e2c14106e105960b2804e837f0dbc027410b8282042a0cac36d009d051e0a3804e82ab00940aa40e180ea1c42014c26d02ea1bac3bd875901c203740ec80110051033e341867104c9033606780cc824f0d1409341938b6e00ac2b040ef832a147a054c5190102152a04bc097032602a204bc3e701de045404b87310ee612b41c286f0812f0f6c1e98115066603bc075804f02da02a40df85f70bf217c408480970bd506fe0cf83a10cd103be0b683e50152045419983ab087a1a3425583d3044604c417d819f0bf102a60548115066603bc0e2812481df03bc1f383db022a0ccc07581be81df10f421f84ab0cde03bc1c8817f0b4d071608a8333087a089c34684ab064a0a1420e40a982ae013c1e983e707b60f9405485f70bf2166c02285f106da025c17585ea8153055c02783db038a02a432485b102ea05fc08a833308a219bc12a8678837f013c0df864884ab1a342558673050a0c9211ec2930ef908c637884ac845719b431e42278666132a107c1c503d317b41d085f883cf0e84321415b82b605120f2c1e50dbd058628f81e7037a148c0b7820f0a7207a429886cb02c107a608e834c82c307a4107853903ca14d40b083ad074219b4393852c841f07941e9853483d3079c02b852d055e) (q (ReplayFast.packedGroup 6 0x1494027809500ee0654150835b066a08542cd409f869e027c29240e1891e020423a408f81c217da015c109032a004c03b8095011e00ac1498335075a133434f8190811f16dc0ca804f00ee02541ad83350b3602543be82330526072a027c0e10bee166c04a8077066a023c0e482eb01be057c0b584d900c6149402781a280c7015c0348062811f03842fb859b012a01dc19a8195011e149415080f70759023e07085f7012a01dc00983350242023c0c986b9055e051a047c1e90b36025403b83350479004e00980ab08f615ca02cc267048d004e00983e700b1004e02c8077066e004c07f811d0236049408582eb069e037c0ec81bf02d204a40b7808f042208e2092c2050b91046e03b811d021605b419b811b05d60d3c0ec81bf0472070c094411b8196098433240ff87c20162009c059032a004c048c0c900430f841234013841201640ca83e107ce0164048811d00ee061c097845707fe1a240eb844f019200840a9812b024a004c0c4849106b61ddc28687410626052c08d8217087610340134013830e115c1ff81530256004c092844f08a21a3406480ab0b8e0d6c0b680ff022208e428682970519008602c8077025e081408e818708ae0ffc33b846d02ba04ac01080ab0cca171c0d780df02d20d0c3b881f883af02ac323405983ae01da01fc409096a009c01f805905e1075e07085f70b36075c0ca82eb069e1dfc12941d783ae08142db41d7812a1c7414981e881c30f6c04a4091812203842b0851b001a156a070c1d707ce03820ebc07701c20ce40eb80910a4a0d6c104809e83af024407081d703920f742d8800d048f058429b41d78392075a10ac30304d5075e2fb83db01c3024404a80e103070584006811c81c3025408e800d0e4902460eb80e10122060c1f3859b011200ec12a815900ed024607080910429075e04880e107ce098a070c0e101e702ac2b940e181c203ca097c33700ed038608e80770e0e0d6c25480e081e702440e480ed81561992070c5fb0499025606b85f481230f6c38583e101ad01de0488077025d024603b865b01560f6c32c407780ee17c41f385ab00ee17c400680950a61018e12280ed00c501de03b83e503ad01de0eb83d3037a075c04885310b56038403b824c812302441e080f30006069407c82470c6e01a4122813102f61b8c019801b0405091e07980f9034a035413a8241806204cc03841d781e61b9432c40f383ae03cc09685c281e715bc0eb833b0b5603cc298877d0536190c0f3c3d30411075e32c826f0ade02bc32c81570b5605b42b7826106e61c62079c0f30b860254096c3d3040903ce04a856f0b5606f42ed833b02de067c1e980b9822a093204ac0050cb1024604882eb07ca03ca048c63701e6025412382410b5606f41e185db01aa0abc05c816f012214c415086f707a609b4070c2090c85024631b85ab01f2060422c848b0e1e190c1d485c303ce15bc04881cf08ba069407040f38cb2001432c83c3055e03cc31b85ab0a620e742e1868108b2122c389812c81e719641f982ea812b075c3c180f3012a18da137c39d0b8503ce0eb878301aa06f42ed83c301e609bc1f2865884df16ac0b7827283af035413782710b86075c26f86370b560f5432c816d04e70ae409641d783ae0f941374271840a0f5c137c229078509a614d8081075a1a4c0c74267801a0c0210ac3e70bed01ae197820a809701ac25c401f83ba007c10a804a84b319dc12c425d89b6135c34f8259894a1caa0f2c17503c9006e0f781ed0035095e33784870ddd095606b85f50526091409885ec84a7035c2fa820b87a609320e5c33f0bd9070e108808e830701b40ca40d788b61d1c0c180d70be106460c3859a80f70a5419b845108b2115c247848b0d1209bc2fd825f059a01ec10541838b3600141ce85250b6e05b40c8818301560f4406f85f68307166c0c184570d121244130419183220bfc13041918b9a166c0b680ab03860ed40ee8190817b02f40e540b9817a0962038c0bd00e1018e05e80b88077018c01d4235846a00ea062c0c5007501ae035803a80170f3c005417b82f6002a0f7c1ef001507b60f6800a83d707ac005424d869a002a104c3a1001508161d1800a80530a540144001871e0002045c209011501e603c811c81cf0324073404f8536013a0f2c29b0b6902460d28090831705d40c541a1840a0682002c3970009065612685ea813f166c08f85ec80ef099c00c829b0d31011619885c70f120472006c09b0192093403b83eb05d6011430e8367035a0032022c07707ce0f640058195008a027a03bc3e100ed059e3bd864680ef0f9c1ec800b013e032433285130c1e05740b3865b066e061c22c845707fe1a243b9812b0e6e184c012826105fe19fc089810f061e0d6410c83ed034211c40b98273055601dc05a841682cf0f9c1ec800b013e19940648167049905ae0b5800a832b0324126809b027f0f9c09f84df03e20d3c0f283d90016027c0b781950eda0d320cac19507b2075e0558658827f04fc00681bf012904fe0ec813e83a3075c198834c831707440c5424d87ce1e5431d4147828e0f0a0f8c0df02ed04c6098800a83cf0bd419d86370b561a0433784c5075a0a4c0f341d7849a0cec12985c7002e075c2fa811d0b8e002c17c81f10f2d094e198833c849b0cc4130421f802e1822107c1870239) (ReplayFast.packedGroup 6 0x13410482030066058c0bd800b049a0c741e182af056e00842d2404d84120014007804f002e07bc0b080f900060242016c1bd0462023c057402b8e2205ec098876e802f0814002800f00ee06f411880af0116003c01582eb069e005c04d8079049900ae00b8005001e01d401a8077075608240de8231029206e40ba81b70efa09a405c855a802f00140078017041202bc027816101f2080c026802b00ae01a411f8099015a08b4140402b800a013c00b800f02c203e4101814f00ea00d403b8209037a052412681ab0ab619d437c401780ee003c00281bd0462013c0e781eb03de006c0f681ff03fa014401a8017007a00d41d5806300ae0bca00bc161002e04c4037401782c2005c02b8069047e026402d80ac802f06f406a816103ea005c0a4816104620abc01686b900550146002801b00a207ac0e7800f037a035405780ab00b9018e0dc814903ca06da02ec077046215cc305850f023a04bc2028062809f003c0028077009e06940cc816100ba06f40fd82010462082404382eb00ae023c01a808b0b2e03bc2d383ad0986131426a809705b6002c128834b014d025e1ad80e0811f0474045c2b70499021e002800f041206f403b804f02420354118805d034a05840cc81a700f6021401a81b9075a056426184c50b2e169c2d2848f090e05d40ed808104da114c054808a810b191c08e85c7005218ea03dc1d306b60cd40dc83ad099a1a7c042807b0b310216341811f0bad004e0bb8647023a171c009863a80f7165c0f285a6809f081402e804f0362001400780a3037a01dc11882b704c1013e007800500ba01dc12681bd0462013c15b859680eb02ac02e80770ae6171c0ab835b0df2093202ec00f015e0012027c04f02f20adc0a8404f82f2157a01ac33500ed00b60ba809b00a215a42d2863309fe0bb422884590d1a07cc0c68455010e03a401681cd00ba070411f402b8462026c028856b0a06169c176845108b2117434681f308aa00b40e6805d047e00d415780c3018e03a2007c20500ee00ac00785c9013e16c200cc17b00e9003e047804f00ee0014007802b00f605940a68203066a16c407c8537003219bc2628084811f0014007802b009e006c0f781cf0b6200f407d85c90c921dec0488246809f00ac03b8005001e01ec0d285b10a6e023c0278158811f01dc002800f0056069429b85b100f6053400c866f098a0cd4042c3ad009f0a6c027407b8dca1992015c3db005501d60628244805701dc002800f0dca0484032811d0d02115c344824d0d2a19fa007c00f00560492031c35b04b20e34234844d036603d409d400f801e01dc01585750b621a0422b83ff0d12025c126404f8412192201ec13104b500ae1ed800e80431ae42d34017839a066a007c0ab001e0084332804f007a005c03b83630ae609d410784570d1201d200bc07704ea018c2b98363023a083c0b6845108ae1a341ff8689031e005c189802b05dd013e0558665004209d4007803d009e1a542b9811d030e115c344807700eb17ec2b98077066e182c08e8429030e0ad415f845707fe1a2418987410c260b1421b81a10a4e02ec39b404f809e0472031c08100a70824323404f815600f43328021001e1a542b980770d02115c34483ff08a21a34287860b04ea001419b85d90c260bbc15a82bf03421cdc16e814d0e7a05da01ec0ab002a003c0558665004209d434a811d0ae601dc34084570d1217ec228848f000a14d407c860b066e097c30982ef071e0abc15a82bf048a0b1416d813108ee125c3238207054a0a22015c35504960ad41b281a08043003c05586650c7615cc03b811d066e01d2007c00f04ea008403b811d015615cc305850f0cca01b429a8363066e055c214825908f211340128023028a093c01e841108e6130410c8238801f00ac0078015840a171a007c11d005600840028077001e013c2ae400f823a00ac010800500ee003c02785bc801f0474007802b0042001403b80150b92013e0ce81bb075e05dc15b82a6802b01dc1b1818708ae19dc34484d70c061d1411382a7075e0674278839b0ebe0052007c11d0056008403b874b009e014c19b800e80a70e742ae404f873a16f2007c15706c6097423c8259071a0714226814500a6003c01e8237082100fe04586ec8057008403b811d015615cc332863b0d02114422c84570d1a122c34482090c8e09b401f821f005500fe305868108ae107c344816d06c61db419b81570ebe0bbc1aa847905620b3401f402b852a1d941aa80cd011500860468004802b01ec2df4013802a039a002c02b07ce00ac00981210042013c03280050305013e0108085005603dc17581c901be07640df811d027e04a40b5806309b1008608e804f005600340104085810a0f9c01540858026023c0158195019205843748121000e171c04280f7823a01dc04fc76104990216009808f0056065403b83e7041203240b0809f0392047437485c70d021144287860b077a191c136824d01ee084c10b81f102da0bfc203868d068602a40c583b9010a045c16c40f78d0211440b6826d05fe101c19484570d12116424584ab04f20c2c13d835106b20df4159831f05960a141a183ba809f013c00940918ede1c42047c0130056023c0488194813f04843748006811f0f9c027c6e90dcd00ae015804f011e0bac104809500ee0cd404f404f8056))) (q (q (ReplayFast.packedGroup 6 0xf2c01b81b501660b8c24c849b058a0b0c1af815a802b04b400b80050012058400983d3065e00641d684c3099a1314263848f0d3e100c243828f041200542cb8181037a101200ac01701aa02bc340807d037a16642d381970029006600982090371004e002800b808201ec02b804f05d5002600b800507ae035405783e50c1614d408e80e50412191c14c842500ca07440c380a508a2116422b81bd0046009421383ff02ee028407580fd022601fa002c017000a00d41cd86e50d6a004a002c0170012002c00286650b6208142e480190c7a082432482930f31006600b816d00f215d419981150d9e017200ac26d007d002e00b80050cca0cbc00485370b62082400586488013021c002c3d1040a005c00483d107b6006431d82090c8e09b4002811d0b8e00540b686810ae618a422886770662045434684ab09ae024c142832506460e2c1be86be803300241e883db023a08142e3816d07f6005c03c8573022a0cc421f80eb012d005600a80f9000a06941204009800a01cc00c800907a2007c1ed85350c8e005c0c38451040a1a342e380810125002e14d878e8013005c00c822507a2014400483db0ae5002600a812300f600f4002803900ce08bc017817d0036002c3d880090696018a00cc3d1041100561f98082800b001401a86b5002e00141cd86e500270e7405185670a6e17242ba82230c91001600b8083000a004c332811d07a2023400c833102ae005200cc209009215cc015800700320242009c00500da0f6c2d8863d011a004c2ba8031075206ec32485e1052605bc0e34031802e15d40ab832f0eae1722009c083000a012401c81a50061001600b80050cca14d408e808d0026055c1e88331002b1d5c00a40138ae6001c04583d1037608240094005802e020c1ed85130c1e14dc2d8804b0aea0ccc04680050542099413584cd098a0e4c0b88173085a121c12b83650e5a011a002c63d01e20012025c53700960132023c767008d005e130801680d7041c0384017867a005a026c63d054201ac3c7404382d608d41224017849a023c10580cf0086013407c811d00ee18ec2e3816d0c16143c037817f002e0cfc22c82af0452191c245805504da1c5403a401781aa02bc0de83c3048a05dc1a782db002d0136105811d0a6a082c06780430b8e06f40bb833f03ba059a021c20b0f39010602082e8806300c4099804d0085023e1eb824c81070f9430b407784c2093404783d700ae020c03d8077009f013c10640698f2a035a006c535001a17d202ec06900ba12e204bc05d095d023e1e8808680970134025408b809a0c32043c3d30cc900161158004810b1e4c00240838486001203dc1ad000901e6093800480ef0874002407586360012037c29d0009019e357800480c71ab4002405d8206001202dc6ab000901562738004801f003c16b40518cda0012027c367000901360808004808f003c10d404186d6001201ec221000900e61a28004806b0d040024021820a001200fc3db0239003e1848005800a00d4026801f001e1a3c051800f003e1a3c1ce85850042019c03b4021800a008401c83d90ac100e60108005001e02bc1e88574804300140108035803e009e1ec80948043003c00286e5015e1e7400fc3d30009003e00283d3001d00760d2803102661e6a00bc1dd076a114422b846709ba113c01b83cb07020512007c00f00420982007c00507a2047400b8665000a0f6404a800f0f2e00d4305850f003e01dc1ad8157007a11340a2803902861434234800502de1a0c09b8139003a115c0ef83ff05be1dca00fc07706b6055c01e844d028a00e40a1850d01ea11a419b80050d0205b438b838d0472114422b8111021a1a341ff86890e060d5400f813d088e1124222840b07e2010411d82d3004e020c05a80dd019a0342007c07706b6047400283d9012a003c3cb403d8cee1b6a00bc04f000e01942b98665000a0f6404a8077023a00f40de805702ee077415b80170ef6011a00bc247002e03e419f871101b20242027c63b00ca199403b811d02da061422884570d1a1a242488051007a00142b9806500aa013c29a405587b2025407c81bd0e2213f40bb405180ee0474032816d0c76061422b8689092200141ec8095002e013e023816d000a01dc13687650ef61d643b5829508fe0b840f08054806b00d4026c3d1000900d600283d9012a013406a800507b20254372826100ee15d40ab835b073a034a019c0330069013600283d90ac6025201ec3d70009007e002801f00ed003e3458076800b00141ef800e806b069c2ae4033833a001a00bc02b0a36069c29a400f800a003c1f280ec801f003c0578016805b017c1f7400f801e0932015c1a5035215ca007c00f004301dc071811c802f005c1f58004802f0254007c3e5000b01dc002800f004202bc0de8231002e036c1028209049a01dc194809b056e04742cb80ef0b4e07541d64017802e013c007800500560bac01682030066058c0bd800b063a0932016c005001e00ac02b82f3003500ae002800f009e005c102802100ee03540de8231015e04840158209040600cc0b1817b001602ac1268329063a0adc04283c30b4e1e442d2402b815e06f40e7801b005a0eac01e807a8043005c027800f000a058400180f90042015c01582448043001400b800f02c2013c03b802d006a06f411880f9015e) (ReplayFast.packedGroup 4 0x116422b85bf09160ffc14a826d0dea09e2007c0170002028c0028035073a02bc00180130dca02ac00483af01aa1ad40b0839b075600cc272856b02da1a0414a876b010209b403087590eca1dec34e8451017e1cb415980110792101c02f82828013005c2de81e30ad1001e3ab801680070fcc000c001000e004c00280d5015e0024001806a8013005c0028009015e003c0228572801304b400b80070026001405783d304120cbc004800f037a00540a4868108ae19bc1ff84c5075a0a4c0a0856a802b005c19785bd02da09242b4400f8002001c07c8013003a0012004c017000a001c057801307a6082419785a50b2e169c14983ad099a10b40a08007000a000407c801301aa0544120855a800f001c1eb8204800f0f9408e83d7000e18ec00285c702da03541048134800f005c00280af0b8e000403c81e301e5000600b80090026001406a80af02c20054287860b023a18ec0de817702de0064003833102ae061c0cf845108b2115c33b8113021e12ac0f9848b07fe113c0cb836502aa04ac07a80010162003c06082af05660f0c1a782d0801f003c160809d0059006600b8015023a001400481bd02ee05bc06a80af002618ec305850f02c2171c02281f70052114422b86770c8e1a3423384dd089e065c10484fb0e7a0dd41da81dd0232)) (q (ReplayFast.packedGroup 3 0x171c0108012802b17fc0004013801e15ca000c001000f0f9c003400180020252004c0890011004600080bc801f032c00b400384da000a005c27b0005001e00b80030002166c197800b05260eb41e98006801700040f385ec8007000c00081948007000c007800a8007000400686e707ce000a007c001001a18c41f48002801b00040344009801a00241ee800f00b20022007c3e5001b00040048795001a0472004c0170002035c2fa832f0a4a00142cd8003032a0994003c4cd0d3e1b5a002c00107a6009a001c1090003005c0008005073608940578035073a1ad4051800302c2004c3728009001e055c1988187000e) (ReplayFast.packedGroup 2 0x5040a001c002800d002a005c00980010022002401d83c300860152000c001000e001408e800d0b8e005400b818708b2122c007857300320abc1e0805b0422002c00180528033001400383c300aa05ac15680b70109005e1f5800080270004003811d001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486556 : (runProg 5 (evenMask 217) (s2486556,get4 s2486556 0) p2486556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h28 h56 h58 h64 h74 h82 h94 h100 h108 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486556 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 Z1644 94),Z3337,Z4090⟩,⟨Z503,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3668,Z503⟩,⟨(R u82 Z894 82),(R u57 Z2493 57),Z3922,(R u82 Z894 82)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u64 (R u56 Z2868 56) 64),Z4004,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z141,(R u100 Z1752 100),Z3408,Z4121⟩,⟨(R (R Z569 u10 10) u28 28),Z2239,Z3775,(R (R Z569 u10 10) u28 28)⟩,⟨Z970,(R Z2616 u59 59),Z3943,Z970⟩,⟨Z1429,(R u123 (R u121 Z3037 121) 123),(R Z4023 u90 90),Z1429⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1892 101),Z3512,Z4140⟩,⟨(R (R Z675 u10 10) u30 30),Z2356,Z3854,(R (R Z675 u10 10) u30 30)⟩,⟨Z1076,(R u100 Z2687 100),Z3964,Z1076⟩,⟨(R u94 Z1536 94),(R u94 Z3204 94),Z4043,(R u94 Z1536 94)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u101 (R u71 Z1997 71) 101),Z3577,Z4160⟩,⟨Z769,Z2401,Z3886,Z769⟩,⟨Z1210,Z2770,Z3984,Z1210⟩,⟨Z1571,(R u64 (R u56 Z3279 56) 64),Z4063,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1677 1) 37),Z3352,Z4094⟩,⟨Z520,(R Z2191 u59 59),Z3710,Z520⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2541,Z3928,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1341,(R u56 Z2882 56),Z4009,Z1341⟩⟩,⟨⟨(R Z164 u36 36),Z1817,Z3439,Z4127⟩,⟨(R u74 Z574 74),(R u37 Z2278 37),Z3783,(R u74 Z574 74)⟩,⟨(R Z995 u28 28),(R u56 Z2648 56),Z3949,(R Z995 u28 28)⟩,⟨Z1439,(R u123 (R u121 Z3041 121) 123),(R Z4027 u90 90),Z1439⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R Z1904 u69 69) 101),Z3524,Z4145⟩,⟨(R u7 Z713 7),Z2365,Z3861,(R u7 Z713 7)⟩,⟨(R u7 Z1137 7),Z2722,Z3971,(R u7 Z1137 7)⟩,⟨(R u94 Z1546 94),Z3227,Z4048,(R u94 Z1546 94)⟩⟩,⟨⟨(R u74 Z470 74),(R u100 Z2048 100),Z3593,Z4167⟩,⟨Z783,Z2414,Z3901,Z783⟩,⟨Z1225,Z2788,Z3990,Z1225⟩,⟨Z1585,(R u64 Z3283 64),Z4069,Z1585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,Z3375,Z4100⟩,⟨Z526,Z2224,Z3718,Z526⟩,⟨Z922,(R (R Z2566 u18 18) u58 58),Z3934,Z922⟩,⟨(R (R Z1366 u28 28) u59 59),(R u57 Z2927 57),Z4014,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z187 100),(R (R u100 Z1866 100) u108 108),Z3472,Z4131⟩,⟨Z605,Z2335,Z3792,Z605⟩,⟨(R u82 Z1008 82),(R u56 Z2654 56),Z3954,(R u82 Z1008 82)⟩,⟨(R Z1444 u90 90),(R u57 Z3106 57),(R Z4032 u90 90),(R Z1444 u90 90)⟩⟩,⟨⟨Z334,(R u101 Z1933 101),Z3563,Z4150⟩,⟨Z728,Z2369,Z3868,Z728⟩,⟨(R u56 Z1189 56),(R u56 Z2754 56),Z3975,(R u56 Z1189 56)⟩,⟨Z1554,(R u64 (R u56 Z3266 56) 64),Z4054,Z1554⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u57 Z2074 57),Z3632,(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z797,Z2435,Z3905,Z797⟩,⟨(R u57 Z1244 57),(R Z2802 u120 120),Z3994,(R u57 Z1244 57)⟩,⟨Z1594,Z3321,Z4073,Z1594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1734 u36 36),Z3386,Z4116⟩,⟨Z545,Z2230,Z3752,Z545⟩,⟨Z935,(R u82 Z2586 82),Z3939,Z935⟩,⟨Z1425,(R u123 (R u121 Z3027 121) 123),(R Z4018 u90 90),Z1425⟩⟩,⟨⟨Z264,(R (R u100 Z1870 100) u108 108),Z3501,Z4135⟩,⟨(R Z646 u69 69),Z2342,Z3829,(R Z646 u69 69)⟩,⟨Z1028,Z2662,Z3959,Z1028⟩,⟨(R u94 Z1528 94),(R u57 Z3124 57),Z4039,(R u94 Z1528 94)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u7 Z1971 7) 37),Z3569,Z4155⟩,⟨(R u71 Z749 71),Z2377,Z3877,(R u71 Z749 71)⟩,⟨(R u56 Z1197 56),(R u56 Z2765 56),Z3980,(R u56 Z1197 56)⟩,⟨Z1564,(R u64 (R u56 Z3273 56) 64),Z4058,Z1564⟩⟩,⟨⟨Z496,(R (R Z2141 u10 10) u58 58),Z3651,Z496⟩,⟨Z803,(R Z2485 u128 128),Z3914,Z803⟩,⟨(R u57 Z1251 57),(R Z2853 u120 120),(R Z3999 u90 90),(R u57 Z1251 57)⟩,⟨(R (R Z1627 u28 28) u30 30),Z3328,Z4078,(R (R Z1627 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1657 u128 128),Z3339,Z4091⟩,⟨Z505,Z2170,Z3670,Z505⟩,⟨(R u82 Z897 82),(R u57 Z2497 57),Z3923,(R u82 Z897 82)⟩,⟨(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R u64 (R u56 Z2870 56) 64),Z4006,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58)⟩⟩,⟨⟨Z155,Z1765,Z3432,Z4122⟩,⟨(R (R Z570 u10 10) u28 28),Z2242,Z3776,(R (R Z570 u10 10) u28 28)⟩,⟨(R (R Z991 u18 18) u28 28),(R Z2618 u59 59),Z3944,(R (R Z991 u18 18) u28 28)⟩,⟨Z1430,(R u123 (R u121 Z3038 121) 123),(R Z4024 u90 90),Z1430⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1898 101),Z3515,Z4141⟩,⟨(R (R Z678 u10 10) u30 30),Z2358,Z3858,(R (R Z678 u10 10) u30 30)⟩,⟨(R (R Z1098 u18 18) u30 30),Z2688,Z3965,(R (R Z1098 u18 18) u30 30)⟩,⟨(R u94 Z1540 94),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4044,(R u94 Z1540 94)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u101 (R u71 Z1999 71) 101),Z3578,Z4161⟩,⟨Z770,Z2404,Z3896,Z770⟩,⟨Z1213,Z2771,Z3986,Z1213⟩,⟨Z1572,(R u64 Z3280 64),Z4064,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 (R u1 Z1678 1) 37),Z3353,Z4097⟩,⟨Z522,(R Z2193 u59 59),Z3713,Z522⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2562 u58 58),Z3929,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u57 Z2923 57),Z4010,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z184,(R u100 Z1856 100),Z3456,Z4128⟩,⟨(R u74 Z586 74),(R u101 Z2317 101),Z3784,(R u74 Z586 74)⟩,⟨(R (R Z996 u18 18) u28 28),Z2649,Z3950,(R (R Z996 u18 18) u28 28)⟩,⟨Z1440,Z3052,(R Z4028 u90 90),Z1440⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1910 37),Z3525,Z4146⟩,⟨(R u7 Z722 7),Z2366,Z3862,(R u7 Z722 7)⟩,⟨(R u7 Z1141 7),(R u101 Z2729 101),Z3972,(R u7 Z1141 7)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z3237 u59 59),Z4049,(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨(R u74 Z473 74),(R u100 Z2055 100),Z3613,(R u74 Z473 74)⟩,⟨Z790,Z2418,Z3902,Z790⟩,⟨(R Z1231 u120 120),Z2796,Z3991,(R Z1231 u120 120)⟩,⟨Z1586,(R u64 (R u56 Z3284 56) 64),Z4070,Z1586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1729,Z3382,Z4102⟩,⟨Z529,Z2226,Z3722,Z529⟩,⟨Z924,(R (R Z2567 u18 18) u58 58),Z3935,Z924⟩,⟨Z1384,(R u57 Z2928 57),Z4015,Z1384⟩⟩,⟨⟨(R Z188 u66 66),(R u100 Z1867 100),Z3477,Z4132⟩,⟨Z609,Z2336,Z3805,Z609⟩,⟨(R u82 Z1010 82),Z2656,Z3955,(R u82 Z1010 82)⟩,⟨(R Z1469 u30 30),(R u57 Z3112 57),(R Z4033 u90 90),(R Z1469 u30 30)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z1934 101),Z3564,Z4151⟩,⟨(R u71 Z736 71),Z2371,Z3870,(R u71 Z736 71)⟩,⟨Z1193,(R u56 Z2757 56),Z3977,Z1193⟩,⟨Z1555,(R u64 (R u56 Z3269 56) 64),Z4055,Z1555⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u57 Z2083 57),Z3635,(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨Z800,Z2439,Z3906,Z800⟩,⟨(R u57 Z1245 57),(R u56 Z2807 56),Z3996,(R u57 Z1245 57)⟩,⟨Z1595,Z3322,Z4074,Z1595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1735 u36 36),Z3388,Z4117⟩,⟨Z546,Z2233,Z3754,Z546⟩,⟨Z943,(R (R Z2588 u113 113) u122 122),Z3940,Z943⟩,⟨Z1426,(R u123 (R u121 Z3028 121) 123),(R Z4019 u90 90),Z1426⟩⟩,⟨⟨Z267,(R u37 (R Z1888 u5 5) 37),Z3505,Z4137⟩,⟨(R Z647 u69 69),Z2346,Z3830,(R Z647 u69 69)⟩,⟨Z1032,(R u56 Z2665 56),Z3960,Z1032⟩,⟨(R u94 Z1529 94),Z3129,Z4040,(R u94 Z1529 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u7 Z1973 7) 37),Z3570,Z4156⟩,⟨Z758,Z2382,Z3879,Z758⟩,⟨(R u56 Z1198 56),(R u56 Z2766 56),(R Z3981 u90 90),(R u56 Z1198 56)⟩,⟨Z1565,(R u64 (R u56 Z3275 56) 64),Z4059,Z1565⟩⟩,⟨⟨Z497,(R (R Z2142 u10 10) u58 58),Z3663,Z497⟩,⟨Z804,(R (R Z2486 u108 108) u128 128),Z3919,Z804⟩,⟨(R u57 Z1253 57),(R Z2855 u120 120),Z4000,(R u57 Z1253 57)⟩,⟨(R u94 Z1633 94),Z3331,Z4083,(R u94 Z1633 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1666 1) 37),Z3341,Z4092⟩,⟨Z509,Z2179,Z3707,Z509⟩,⟨(R u82 Z903 82),(R u57 Z2499 57),Z3924,(R u82 Z903 82)⟩,⟨(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),(R u64 (R u56 Z2874 56) 64),Z4007,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58)⟩⟩,⟨⟨Z158,(R Z1787 u36 36),Z3433,Z4123⟩,⟨(R (R Z572 u10 10) u28 28),(R Z2249 u36 36),Z3778,(R (R Z572 u10 10) u28 28)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z2619 u59 59),Z3945,(R (R Z992 u18 18) u28 28)⟩,⟨Z1437,(R u123 (R u121 Z3039 121) 123),(R Z4025 u90 90),Z1437⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1899 101),Z3519,Z4142⟩,⟨(R u94 (R u74 Z697 74) 94),Z2359,Z3859,(R u94 (R u74 Z697 74) 94)⟩,⟨(R (R Z1102 u18 18) u30 30),(R u100 Z2689 100),Z3967,(R (R Z1102 u18 18) u30 30)⟩,⟨(R u94 Z1541 94),Z3211,Z4045,(R u94 Z1541 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u71 Z2000 71) 101),Z3579,Z4165⟩,⟨Z771,Z2406,Z3899,Z771⟩,⟨Z1219,Z2772,Z3988,Z1219⟩,⟨Z1580,(R u64 (R u56 Z3281 56) 64),Z4066,Z1580⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u101 (R u65 Z1692 65) 101),Z3357,Z4098⟩,⟨Z523,(R Z2194 u59 59),Z3715,Z523⟩,⟨Z919,(R (R Z2563 u18 18) u58 58),Z3930,Z919⟩,⟨(R (R Z1364 u28 28) u59 59),(R u57 Z2925 57),Z4011,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z185 100),(R u100 Z1857 100),Z3463,Z4129⟩,⟨(R Z597 u108 108),(R (R Z2325 u105 105) u125 125),Z3786,(R Z597 u108 108)⟩,⟨(R u82 Z997 82),Z2651,Z3951,(R u82 Z997 82)⟩,⟨(R Z1441 u90 90),(R (R (R Z3076 u28 28) u58 58) u59 59),(R Z4029 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 Z1912 37),Z3530,Z4147⟩,⟨(R u7 Z723 7),Z2367,Z3864,(R u7 Z723 7)⟩,⟨Z1177,(R u101 Z2736 101),Z3973,Z1177⟩,⟨(R u94 (R Z1552 u90 90) 94),(R u123 Z3256 123),Z4050,(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨(R u74 Z479 74),(R u57 Z2067 57),Z3616,(R u74 Z479 74)⟩,⟨Z791,Z2433,(R Z3903 u90 90),Z791⟩,⟨(R u57 Z1239 57),Z2797,Z3992,(R u57 Z1239 57)⟩,⟨Z1588,Z3317,Z4071,Z1588⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1731,Z3384,Z4114⟩,⟨Z531,Z2227,Z3724,Z531⟩,⟨Z926,Z2579,Z3936,Z926⟩,⟨(R u123 Z1385 123),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4016,(R u123 Z1385 123)⟩⟩,⟨⟨Z247,(R (R u100 Z1868 100) u108 108),Z3498,Z4133⟩,⟨Z612,Z2339,Z3820,Z612⟩,⟨Z1021,(R u56 Z2658 56),Z3957,Z1021⟩,⟨(R Z1470 u30 30),(R u57 Z3118 57),Z4034,(R Z1470 u30 30)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1936 101),Z3566,Z4152⟩,⟨(R u71 Z742 71),Z2372,Z3875,(R u71 Z742 71)⟩,⟨Z1194,Z2760,Z3978,Z1194⟩,⟨Z1558,(R u64 Z3270 64),Z4056,Z1558⟩⟩,⟨⟨Z493,Z2117,Z3641,Z493⟩,⟨Z801,Z2463,Z3908,Z801⟩,⟨(R u57 Z1248 57),(R u56 Z2811 56),Z3997,(R u57 Z1248 57)⟩,⟨Z1606,Z3324,Z4076,Z1606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u100 Z1749 100),Z3390,Z4119⟩,⟨Z555,Z2235,Z3756,Z555⟩,⟨Z945,Z2594,Z3941,Z945⟩,⟨Z1427,(R u123 (R u121 Z3029 121) 123),(R Z4020 u90 90),Z1427⟩⟩,⟨⟨(R Z269 u5 5),(R u101 Z1890 101),Z3508,Z4138⟩,⟨Z652,Z2348,Z3833,Z652⟩,⟨(R Z1049 u5 5),(R u100 Z2676 100),(R Z3962 u90 90),(R Z1049 u5 5)⟩,⟨(R u94 Z1530 94),Z3158,Z4041,(R u94 Z1530 94)⟩⟩,⟨⟨Z386,(R u37 (R u7 Z1974 7) 37),Z3572,Z4157⟩,⟨Z759,Z2388,Z3880,Z759⟩,⟨(R u56 Z1200 56),(R u56 Z2768 56),Z3982,(R u56 Z1200 56)⟩,⟨Z1566,(R u64 Z3277 64),Z4060,Z1566⟩⟩,⟨⟨Z499,(R (R Z2143 u10 10) u58 58),Z3665,Z499⟩,⟨(R Z833 u18 18),(R (R Z2487 u108 108) u128 128),Z3920,(R Z833 u18 18)⟩,⟨(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),(R u64 (R u56 Z2861 56) 64),Z4001,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30)⟩,⟨(R u94 Z1634 94),Z3333,Z4086,(R u94 Z1634 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),Z3351,Z4093⟩,⟨Z512,Z2181,Z3708,Z512⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u57 Z2503 57),Z3926,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),(R u64 (R u56 Z2877 56) 64),Z4008,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1788 u36 36),Z3437,Z4126⟩,⟨(R u74 Z573 74),Z2276,Z3780,(R u74 Z573 74)⟩,⟨(R (R Z994 u18 18) u28 28),Z2647,Z3947,(R (R Z994 u18 18) u28 28)⟩,⟨Z1438,(R u123 (R u121 Z3040 121) 123),(R Z4026 u90 90),Z1438⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1901 101),Z3521,Z4144⟩,⟨(R u7 Z710 7),Z2361,Z3860,(R u7 Z710 7)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u100 Z2693 100),Z3970,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1542 94),(R u64 Z3220 64),Z4047,(R u94 Z1542 94)⟩⟩,⟨⟨(R u74 Z467 74),Z2011,Z3589,Z4166⟩,⟨Z782,Z2411,Z3900,Z782⟩,⟨Z1222,Z2784,Z3989,Z1222⟩,⟨Z1584,(R u64 (R u56 Z3282 56) 64),Z4068,Z1584⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 (R u65 Z1698 65) 101),Z3372,Z4099⟩,⟨Z525,(R (R Z2218 u105 105) u108 108),Z3716,Z525⟩,⟨Z921,(R (R Z2565 u18 18) u58 58),Z3933,Z921⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z2926 57),Z4012,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z186 100),(R (R u100 Z1865 100) u108 108),Z3469,Z4130⟩,⟨Z602,Z2329,Z3789,Z602⟩,⟨(R u82 Z999 82),(R u56 Z2652 56),Z3952,(R u82 Z999 82)⟩,⟨(R Z1442 u90 90),(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z4031 u90 90),(R Z1442 u90 90)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1914 37),Z3531,Z4148⟩,⟨(R u7 Z725 7),Z2368,Z3866,(R u7 Z725 7)⟩,⟨Z1182,Z2753,Z3974,Z1182⟩,⟨Z1553,(R (R Z3261 u125 125) u128 128),Z4052,Z1553⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u57 Z2070 57),Z3620,(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z794,Z2434,(R Z3904 u90 90),Z794⟩,⟨(R u57 Z1242 57),Z2799,Z3993,(R u57 Z1242 57)⟩,⟨Z1589,Z3319,Z4072,Z1589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1732,Z3385,Z4115⟩,⟨Z541,Z2229,Z3726,Z541⟩,⟨Z932,(R u82 Z2580 82),Z3938,Z932⟩,⟨(R Z1388 u89 89),(R u123 (R u121 Z3026 121) 123),(R Z4017 u90 90),(R Z1388 u89 89)⟩⟩,⟨⟨Z261,(R (R u100 Z1869 100) u108 108),Z3500,Z4134⟩,⟨Z644,Z2341,Z3823,Z644⟩,⟨Z1025,(R u56 Z2660 56),Z3958,Z1025⟩,⟨(R (R Z1499 u89 89) u125 125),(R u57 Z3123 57),Z4035,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1937 101),Z3568,Z4153⟩,⟨(R u71 Z746 71),Z2374,Z3876,(R u71 Z746 71)⟩,⟨(R u56 Z1195 56),(R u56 Z2764 56),Z3979,(R u56 Z1195 56)⟩,⟨Z1559,(R u64 (R u56 Z3272 56) 64),Z4057,Z1559⟩⟩,⟨⟨Z494,(R (R Z2140 u10 10) u58 58),Z3644,Z494⟩,⟨Z802,(R (R Z2484 u108 108) u128 128),Z3910,Z802⟩,⟨(R u57 Z1250 57),Z2832,Z3998,(R u57 Z1250 57)⟩,⟨(R u64 Z1616 64),Z3327,Z4077,(R u64 Z1616 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z1750 100),Z3401,Z4120⟩,⟨(R (R Z567 u10 10) u28 28),Z2236,Z3763,(R (R Z567 u10 10) u28 28)⟩,⟨Z948,(R Z2615 u59 59),(R Z3942 u90 90),Z948⟩,⟨Z1428,(R u123 (R u121 Z3036 121) 123),(R Z4021 u90 90),Z1428⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1891 101),Z3509,Z4139⟩,⟨Z656,Z2349,Z3841,Z656⟩,⟨(R Z1074 u69 69),(R u100 Z2681 100),Z3963,(R Z1074 u69 69)⟩,⟨(R u94 Z1535 94),(R (R Z3183 u30 30) u58 58),Z4042,(R u94 Z1535 94)⟩⟩,⟨⟨(R Z410 u10 10),(R u101 (R u71 Z1988 71) 101),Z3574,Z4159⟩,⟨Z764,Z2394,Z3881,Z764⟩,⟨(R u56 Z1201 56),(R u56 Z2769 56),Z3983,(R u56 Z1201 56)⟩,⟨Z1569,(R u64 (R u56 Z3278 56) 64),Z4062,Z1569⟩⟩,⟨⟨Z500,(R u74 Z2161 74),Z3666,Z500⟩,⟨(R u82 Z891 82),(R u57 Z2490 57),Z3921,(R u82 Z891 82)⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u56 Z2863 56),Z4002,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R u94 Z1635 94),Z3335,Z4088,(R u94 Z1635 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2486556 ok2486556)
