import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080242740) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112241161) (lf 14295916691) (lf 16712130793)) (node (node (lf 82209907429036952849055752) (lf 126458065109076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91882494582086001678942224) (lf 139103322218715) (lf 3162395)) (node (lf 10330428900450345598996) (lf 31339638497305) (lf 9076870068535266394278) (lf 3539285)) (node (lf 15235063971) (lf 5704818693) (lf 9298226494919463764140) (lf 16912539772))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957384) (lf 14295802005) (lf 139105067180253)) (node (node (lf 12013756563) (lf 16644964464) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 1843297) (lf 3424553)) (node (lf 1286173) (lf 16980123829) (lf 128108608659625) (lf 3408231)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 132507057856689) (lf 16644243480))) (node (node (node (lf 22541666230281) (lf 13893107776) (lf 22541666230281) (lf 22541666230281)) (lf 11068262641749675245580) (lf 16711950489) (lf 3195139)) (node (lf 46732801122309) (lf 93091568007182266614972436) (lf 15369789603) (lf 3408183)) (node (lf 12819112095) (lf 34638576148527) (lf 16846250155) (lf 3375485)) (node (lf 125906229502117) (lf 14832771277) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 9961593105864873607174) (lf 16913031292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 53332555816989) (lf 3244303)) (node (lf 7822230220957885309060) (lf 105015642742935) (lf 130307766132963) (lf 3408201)) (node (lf 87046201075363972919820304) (lf 12953575601) (lf 139104396091627) (lf 11543830572)) (node (lf 88859811120685952352403462) (lf 7583965261) (lf 8389566565) (lf 98967589650476)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 89464347826477860678582308) (lf 1744981) (lf 8389615707)) (node (node (lf 14026940553) (lf 125359358771296) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 139103322218701) (lf 3326235)) (node (lf 88520954929289) (lf 11585104751532957909018) (lf 9076870067985174806694) (lf 3244383)) (node (lf 1351717) (lf 125907840311429) (lf 7584211047) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 32438613270563) (lf 1826967) (lf 974911)) (node (lf 46730922074131) (lf 12282405043) (lf 15101304993) (lf 3440941)) (node (lf 10478164982626875768844) (lf 12148121757) (lf 136905372803301) (lf 3309933)) (node (lf 55528894275589) (lf 1925325) (lf 1085498367650955440) (lf 98966515908636))) (node (node (node (lf 92918464454789) (lf 126456722931776) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 6241869907) (lf 3326211)) (node (lf 99516339626131) (lf 12148056213) (lf 8634112179769926238370) (lf 3391803)) (node (lf 18144022470681) (lf 4228341791) (lf 68726792478821) (lf 3473789)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 679987) (lf 102265856147496))) (node (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 53332555767885) (lf 3457297)) (node (lf 30238650343447) (lf 1107989974220161174) (lf 1062977070778040484) (lf 3195211)) (node (lf 123708011454621) (lf 581699) (lf 139104396091621) (lf 12885426183)) (node (lf 127005338443943) (lf 6510223377) (lf 7852564533) (lf 13087637548)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 89464347826477860678565896) (lf 12544308438262509879364) (lf 8255135803)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 9298154428528259072156) (lf 3178785)) (node (lf 32437673631771) (lf 12953542829) (lf 57731273498665) (lf 3195235)) (node (lf 29140078338083) (lf 1630279) (lf 132507192090855) (lf 13087473688))) (node (node (node (lf 581639) (lf 125356808634426) (lf 581639) (lf 581639)) (lf 1417261) (lf 2040021) (lf 1024113)) (node (lf 29139004497941) (lf 12282388643) (lf 6913040483) (lf 3178801)) (node (lf 2080595991) (lf 864793395117523100) (lf 1117024664621465828) (lf 3482023)) (node (lf 125905692565667) (lf 1925315) (lf 958563) (lf 13087506460))) (node (node (node (lf 756688309476966532) (lf 14228676692) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228259887) (lf 104576584825608357357961242) (lf 3457285)) (node (lf 99516071190661) (lf 93694038668630720082395158) (lf 59930430971973) (lf 3350935)) (node (lf 18143888220177) (lf 106115691405487) (lf 62129722662957) (lf 3408255)) (node (lf 56627600613411) (lf 647239) (lf 2023635) (lf 13892911144))) (node (node (node (lf 1695903) (lf 16107044943) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 68725987057693) (lf 3227927)) (node (lf 100615582834835) (lf 35737953558581) (lf 1892455) (lf 3342667)) (node (lf 7084274890716363292816) (lf 1630403) (lf 139104396091565) (lf 14228185172)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 974903) (lf 125355869110316)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12214460470) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104447385737) (lf 102762974726246480931749908) (lf 16846119099)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 12913153249393756454942) (lf 3227943)) (node (lf 10404369013426501148690) (lf 16980074669) (lf 7047258153) (lf 3457381)) (node (lf 24741763391493) (lf 1477224662940811272) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 1630343) (lf 138550948364346) (lf 1630343) (lf 1630343)) (lf 59926403964941) (lf 2039961) (lf 925761)) (node (lf 46732801155093) (lf 1482805) (lf 6913024035) (lf 3473717)) (node (lf 6375858207) (lf 4362592315) (lf 109412288176133265261609002) (lf 3252619)) (node (lf 125905692598437) (lf 6241755205) (lf 974947) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 16107044931) (lf 42334217805837) (lf 42334217805837)) (lf 7449468967) (lf 16846151899) (lf 3522821)) (node (lf 117110136283269) (lf 93696104730989123407757334) (lf 107598382910851810972958756) (lf 3547567)) (node (lf 53328528777233) (lf 864796144299262110) (lf 59930162339885) (lf 10201653272)) (node (lf 56628540137507) (lf 1695943) (lf 2056371) (lf 126455112319016))) (node (node (node (lf 2214731789) (lf 16912449615) (lf 2214731789) (lf 2214731789)) (lf 35737416605713) (lf 68725718491165) (lf 3408153)) (node (lf 12282159251) (lf 35737953558553) (lf 128108608413863) (lf 3391829)) (node (lf 2886000675) (lf 5704884293) (lf 139104127393965) (lf 16107044871)) (node (lf 31338833174565) (lf 5704933395) (lf 16712130743) (lf 100067638165556))))) (node (node (node (node (node (lf 1106053) (lf 13893009460) (lf 1106053) (lf 1106053)) (lf 57728185999397) (lf 1794259) (lf 16712122600)) (node (node (lf 9731940489) (lf 131955623329876) (lf 9731940489) (lf 9731940489)) (lf 106114751783081) (lf 123709890977949) (lf 3195163)) (node (lf 10330428896601853558792) (lf 35737953443865) (lf 8781695141208057757862) (lf 3359067)) (node (lf 11476983971) (lf 6778560517) (lf 9298240007367613317292) (lf 85772107743256))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 990909030104334484) (lf 16980599021)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 6510338141) (lf 3457321)) (node (lf 18143888236557) (lf 12953428125) (lf 136905372803303) (lf 3424615)) (node (lf 29140078338053) (lf 1695949) (lf 1085498367919587536) (lf 138548666662936))) (node (node (node (lf 1677860873) (lf 116561118134336) (lf 1677860873) (lf 1677860873)) (lf 11068532859376786292772) (lf 136354475966616) (lf 3227907)) (node (lf 86321931657363) (lf 11363716796102272647188) (lf 15772475619) (lf 3473719)) (node (lf 12819095707) (lf 34638576148511) (lf 1941613) (lf 3391869)) (node (lf 125905692565637) (lf 14832738501) (lf 1007667) (lf 94569274638376))) (node (node (node (lf 1187975) (lf 14227767375) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 68725718605909) (lf 3260687)) (node (lf 1237015) (lf 135802505322663) (lf 130307766132901) (lf 3457353)) (node (lf 106113677910169) (lf 12953575585) (lf 132507057873069) (lf 12080021511)) (node (lf 100616656707747) (lf 62128917192781) (lf 8389566549) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 51132995624981) (lf 8389615675)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 139103053717709) (lf 3490077)) (node (lf 720660063086346376) (lf 11585104749883086422042) (lf 1908841) (lf 3277151)) (node (lf 24741763391523) (lf 125908377182341) (lf 7449960551) (lf 100065759117336))) (node (node (node (lf 73735) (lf 13893058618) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 1630359) (lf 909407)) (node (lf 46731190509587) (lf 12148170915) (lf 123709890896033) (lf 3457325)) (node (lf 8117288054694580748428) (lf 16980025517) (lf 132506789388457) (lf 3211631)) (node (lf 95119098552483) (lf 1794255) (lf 1085497268139327664) (lf 100066027552796))) (node (node (node (lf 92919001325701) (lf 131954281152576) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 6241869851) (lf 3350935)) (node (lf 117108525670547) (lf 99517749035156) (lf 1876069) (lf 3440955)) (node (lf 35736342749213) (lf 4228309039) (lf 59930565189677) (lf 3539325)) (node (lf 1368103) (lf 15906480269) (lf 111830139851395718072385586) (lf 105564391079976))) (node (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 68725987057749) (lf 3490065)) (node (lf 10256524826167014998022) (lf 1107986125593821334) (lf 1044961022799544484) (lf 3244363)) (node (lf 106113677861009) (lf 680003) (lf 132507057823949) (lf 12886007872)) (node (lf 127005875314855) (lf 7583965201) (lf 7852433461) (lf 13892943916)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 92919941079177) (lf 12544200348022960848916) (lf 16980599019)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 1826911) (lf 3359011)) (node (lf 32437539397651) (lf 12953542813) (lf 7584161895) (lf 3375461)) (node (lf 55528357404707) (lf 12027736546106338197510) (lf 132507192058031) (lf 10201194520))) (node (node (node (lf 1122439) (lf 126456320278586) (lf 1122439) (lf 1122439)) (lf 26941055131685) (lf 1745049) (lf 1024097)) (node (lf 46731190542357) (lf 12282388627) (lf 7181475939) (lf 3375413)) (node (lf 6375596059) (lf 1135009372759752860) (lf 1925227) (lf 3359091)) (node (lf 125906229436579) (lf 1925339) (lf 958547) (lf 13892812828))) (node (node (node (lf 24740152582149) (lf 15033172035) (lf 24740152582149) (lf 24740152582149)) (lf 7449485359) (lf 14832853203) (lf 3482023)) (node (lf 117108257235077) (lf 93696104730989123407855654) (lf 59930162274341) (lf 3375425)) (node (lf 35736342732825) (lf 106115691405471) (lf 62129722466349) (lf 3539327)) (node (lf 30239724216359) (lf 778319) (lf 2023603) (lf 116559507521576))) (node (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 68725718556749) (lf 3277079)) (node (lf 100615985504407) (lf 31339772813353) (lf 108203214782563847118798918) (lf 3457357)) (node (lf 8264866511433774596240) (lf 1728707) (lf 132507057627309) (lf 15033171975)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 7986798647) (lf 131952938975276)))) (node (node (node (node (lf 10000343173) (lf 13893025846) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 12544308438262509764628) (lf 1135045110511911098)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 15101321435) (lf 3309863)) (node (lf 120407194820755) (lf 16980074653) (lf 7584161833) (lf 3506533)) (node (lf 55528357437477) (lf 1477237857080344584) (lf 132507192107241) (lf 125354526933016))) (node (node (node (lf 1140924421) (lf 12885450816) (lf 1140924421) (lf 1140924421)) (lf 26941055082509) (lf 16711950549) (lf 794689)) (node (lf 29139004465157) (lf 11363446580124630417428) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 86441664369572614550798358) (lf 4362592311) (lf 16040960235) (lf 3449251)) (node (lf 99517145063557) (lf 7315497029) (lf 974931) (lf 126454307012636))) (node (node (node (lf 918828891648401540) (lf 16107724912) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 9224371956933029675162) (lf 3547567)) (node (lf 6641530511650192507012) (lf 93696104730988573316399126) (lf 107598678058756990325784612) (lf 3211591)) (node (lf 35736342700049) (lf 860289795624386718) (lf 68726792233005) (lf 10470088732)) (node (lf 56628540203047) (lf 1827023) (lf 1859763) (lf 131952670539816))) (node (node (node (lf 2214731785) (lf 16913129596) (lf 2214731785) (lf 2214731785)) (lf 62125695672337) (lf 105180088500219139439820828) (lf 3424537)) (node (lf 12282224791) (lf 31339772715033) (lf 131407143526567) (lf 3424597)) (node (lf 6644097059) (lf 6778626117) (lf 9298240007368016167084) (lf 16107233392)) (node (lf 57727112241189) (lf 12470404363979179180050) (lf 2023655) (lf 102266661453876))))) (node (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 57728186064937) (lf 1728659) (lf 2056315)) (node (node (lf 10805715081) (lf 16644735060) (lf 10805715081) (lf 10805715081)) (lf 132503030849705) (lf 139103053766869) (lf 3244315)) (node (lf 10330428900450345598984) (lf 1531963) (lf 9076843046387410583718) (lf 3277149)) (node (lf 15235080355) (lf 55531042021381) (lf 1957999) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 16644489270) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1728663) (lf 16980599005)) (node (node (lf 1220629) (lf 16913465468) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 6510321697) (lf 3506473)) (node (lf 10477894764999764770828) (lf 16980123821) (lf 132506789404841) (lf 3391851)) (node (lf 55528894341157) (lf 1679555) (lf 1085498367919587504) (lf 92369446043676))) (node (node (node (lf 2751602697) (lf 123158187999296) (lf 2751602697) (lf 2751602697)) (lf 11068532859376786243596) (lf 1794139) (lf 3252619)) (node (lf 99516071190675) (lf 11363716797751741415444) (lf 15504007331) (lf 3522871)) (node (lf 12819095703) (lf 4228341815) (lf 62129722712165) (lf 3416479)) (node (lf 125906229436549) (lf 15906480325) (lf 811091) (lf 98967321215016))) (node (node (node (lf 1302673) (lf 14228774996) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 51133398294557) (lf 3293455)) (node (lf 17044108140563) (lf 855784546461073558) (lf 128108474179749) (lf 3490121)) (node (lf 123708011454623) (lf 106115624206496) (lf 139104127639781) (lf 12080701492)) (node (lf 127004935774371) (lf 53331750395921) (lf 8389566517) (lf 105564659515436)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 89464347826474012186542088) (lf 46734814781461) (lf 1007675)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 132503030833321) (lf 139103053717661) (lf 3522845)) (node (lf 1269787) (lf 9224227823600260169882) (lf 62129454243941) (lf 3318163)) (node (lf 29139809902627) (lf 954875284410613892) (lf 7449927727) (lf 102264782405656))) (node (node (node (lf 188423) (lf 116560715481146) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 1108007568218308758) (lf 909375)) (node (lf 46732801122323) (lf 12148170899) (lf 1013431976714698912) (lf 3522861)) (node (lf 2214846487) (lf 16980025501) (lf 136904835899561) (lf 3285391)) (node (lf 99517145063587) (lf 1925327) (lf 974965) (lf 102265050841116))) (node (node (node (lf 92919001391241) (lf 16644571200) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 6376087579) (lf 3424517)) (node (lf 117110136283283) (lf 1499191) (lf 57731139264581) (lf 3506491)) (node (lf 35736342749209) (lf 4228309023) (lf 68726792478765) (lf 3359103)) (node (lf 25841275035683) (lf 8707854109071898083468) (lf 2056439) (lf 13087604776))) (node (node (node (lf 1433735) (lf 15302516836) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 53332555767837) (lf 3358995)) (node (lf 10256632915856606773254) (lf 1107989974220062870) (lf 1062975421309026468) (lf 3260747)) (node (lf 123708011454617) (lf 811075) (lf 132507057823917) (lf 1597575)) (node (lf 127005875298467) (lf 62128917192721) (lf 2023543) (lf 116559775957036)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 12544308438262509879316) (lf 16980599003)) (node (node (lf 5570224147) (lf 131956697071716) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 6510338139) (lf 3457315)) (node (lf 50031738724379) (lf 16980123835) (lf 7047274537) (lf 3391845)) (node (lf 55528894275619) (lf 1035941177349128326) (lf 1080995317913600174) (lf 13892780056))) (node (node (node (lf 1237127) (lf 131953878499386) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 2040033) (lf 1024065)) (node (lf 29138736029701) (lf 12550824099) (lf 6778806307) (lf 3391797)) (node (lf 4228112407) (lf 1564735) (lf 7315742763) (lf 3424627)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 958515) (lf 116558702215196))) (node (node (node (lf 24740957921293) (lf 15033983072) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 16846135515) (lf 3490053)) (node (lf 99516339626117) (lf 93696104730989123407855638) (lf 107598678076773038304280644) (lf 3408193)) (node (lf 53328528777241) (lf 106115691372719) (lf 68726792429645) (lf 3211649)) (node (lf 56628003282983) (lf 909391) (lf 2056419) (lf 123156577386536))) (node (node (node (lf 927837191354318982) (lf 2031695) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 51132995575837) (lf 3326231)) (node (lf 12282175639) (lf 31339772813337) (lf 108203214782563847118798886) (lf 3227987)) (node (lf 1335331) (lf 1859779) (lf 139104127590605) (lf 15033491552)) (node (lf 8486322024707295297670) (lf 1008921229322190992) (lf 16712130791) (lf 16644407340)))) (node (node (node (node (lf 11074084997) (lf 116560447045686) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 14832804051) (lf 2072701)) (node (node (lf 10403111059) (lf 16644882534) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 15101321375) (lf 3375401)) (node (lf 837756402579759250) (lf 12953493677) (lf 132506789404901) (lf 3539301)) (node (lf 29139809902597) (lf 1477237857751449608) (lf 132507192107217) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 13087801408) (lf 1677795333) (lf 1677795333)) (lf 59926672416781) (lf 15101239449) (lf 8389533793)) (node (lf 46731190509573) (lf 11363716797751741530148) (lf 15504023779) (lf 3522869)) (node (lf 10805829787) (lf 4362592303) (lf 15906726115) (lf 3187075)) (node (lf 125906229469349) (lf 100344827939109294114897932) (lf 974899) (lf 131951865233436))) (node (node (node (lf 918828892453707908) (lf 2031683) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122169894) (lf 1810525) (lf 3162383)) (node (lf 7822122132367603810436) (lf 105015642841255) (lf 107598678076771388835266596) (lf 3342663)) (node (lf 53328528744465) (lf 1581121) (lf 110016382146554406048989228) (lf 11275395112)) (node (lf 88858040197222780681601030) (lf 1958095) (lf 1728691) (lf 16644374568))) (node (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (lf 62126769446953) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 1253401) (lf 35737953542185) (lf 135805726941351) (lf 3473749)) (node (lf 87650737709102135901454371) (lf 5167947781) (lf 8855504637150434525356) (lf 2031623)) (node (lf 57727649128487) (lf 1745107) (lf 16577781943) (lf 105565196386356))))) (node (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 89462576903014139050622984) (lf 14698569875) (lf 1024123)) (node (node (lf 11879456905) (lf 138552693194836) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 139103322218709) (lf 3277083)) (node (lf 10330428900450345582600) (lf 11585104751532957909034) (lf 9076870068535266164902) (lf 3342685)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 62129856929895) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 138550679928886) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 1827015) (lf 139105000063196)) (node (lf 29138736029715) (lf 3959840787) (lf 15101305041) (lf 3522857)) (node (lf 10478164982626875818004) (lf 16980123805) (lf 136904835915945) (lf 3441003)) (node (lf 55528357404677) (lf 1794253) (lf 1085498367919390896) (lf 94568469331996))) (node (node (node (lf 2751668233) (lf 125357211287616) (lf 2751668233) (lf 2751668233)) (lf 15906250925) (lf 6376104027) (lf 3285391)) (node (lf 117108257235091) (lf 12148170917) (lf 15772442787) (lf 3359035)) (node (lf 1318945) (lf 4228341807) (lf 62129722712109) (lf 3441021)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 811059) (lf 100066832859176))) (node (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 68725718605853) (lf 3326223)) (node (lf 30238247673875) (lf 1107989974220161190) (lf 1062977070778040516) (lf 3539273)) (node (lf 106113677893785) (lf 565315) (lf 139104127639725) (lf 12214919222)) (node (lf 100617059377319) (lf 7584096337) (lf 7852564565) (lf 11543273516)))) (node (node (node (node (lf 1335443) (lf 16644472884) (lf 1335443) (lf 1335443)) (lf 89464347826477860678582280) (lf 51132995510293) (lf 8255266875)) (node (node (lf 7674638256168252833928) (lf 16644833376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 8265136760400524181660) (lf 3359007)) (node (lf 17044376608787) (lf 12953542837) (lf 7047274597) (lf 3514795)) (node (lf 55528088969251) (lf 1026932878448541828) (lf 110620845065368920025317422) (lf 105563317338136))) (node (node (node (lf 319495) (lf 123157785346106) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 1843413) (lf 14093861976347205419070)) (node (lf 15944596496389) (lf 12550856883) (lf 1859683) (lf 3359023)) (node (lf 4228128799) (lf 16979959965) (lf 136905372803241) (lf 3342703)) (node (lf 125905424130211) (lf 1794243) (lf 1007733) (lf 105563585773596))) (node (node (node (lf 684626317392527492) (lf 138551351017536) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 6107586587) (lf 3449251)) (node (lf 86321931657349) (lf 34638307581975) (lf 59930162520101) (lf 3522875)) (node (lf 53328528793625) (lf 106115691405495) (lf 68727060930661) (lf 3383707)) (node (lf 30239321546787) (lf 663631) (lf 2023651) (lf 11274936360))) (node (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 53332555702301) (lf 3211543)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 1062977070777794724) (lf 3293515)) (node (lf 123708011454609) (lf 1614019) (lf 139104396091597) (lf 1695879)) (node (lf 127005875364007) (lf 132506252353741) (lf 974951) (lf 123156845821996)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 12544308434414017740820) (lf 16980598971)) (node (node (lf 82814444134824463330082835) (lf 16644866148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607889) (lf 6510338079) (lf 3211559)) (node (lf 10404368998033204142098) (lf 16980074677) (lf 7584161893) (lf 3424613)) (node (lf 29140078370853) (lf 1477237857751449668) (lf 1076488969238724782) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 16644522042) (lf 1368199) (lf 1368199)) (lf 59926403964965) (lf 1843353) (lf 925793)) (node (lf 46730922074117) (lf 12550824083) (lf 7181492323) (lf 3424565)) (node (lf 6375596055) (lf 35738356244535) (lf 7449960491) (lf 3539315)) (node (lf 95119098552453) (lf 1679437) (lf 1007735) (lf 123155772080156))) (node (node (node (lf 24740957888517) (lf 15302418532) (lf 24740957888517) (lf 24740957888517)) (lf 4228243495) (lf 14967070931) (lf 3514795)) (node (lf 117108525670533) (lf 93696104703966975552176150) (lf 107598678076773038304280612) (lf 3440961)) (node (lf 35736342732817) (lf 106115691372703) (lf 68726792429613) (lf 3277185)) (node (lf 56628540153895) (lf 1712335) (lf 2056403) (lf 125355600674856))) (node (node (node (lf 1187857) (lf 2031823) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 68725718556701) (lf 3375385)) (node (lf 100615985488019) (lf 35737953558569) (lf 108203214782563847118569510) (lf 3375445)) (node (lf 2885984291) (lf 1613893) (lf 139104127590573) (lf 15301927012)) (node (lf 1384489) (lf 6107603027) (lf 2040055) (lf 138550008840236)))) (node (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 1044928033423917192) (lf 14832804037) (lf 14020088513050675347548)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 1008928926708908190) (lf 3408169)) (node (lf 981871590655615122) (lf 12953493661) (lf 136904835916005) (lf 3359079)) (node (lf 55528894308389) (lf 1477237857751433224) (lf 132507192107185) (lf 131951596797976))) (node (node (node (lf 2751537157) (lf 12885549120) (lf 2751537157) (lf 2751537157)) (lf 59926403915789) (lf 16711852185) (lf 1729450434148171840)) (node (lf 46732801187861) (lf 11363716797751741530132) (lf 15772459235) (lf 3359031)) (node (lf 10805829783) (lf 4362592287) (lf 16846266603) (lf 3219847)) (node (lf 125905424130181) (lf 14027432133) (lf 1007715) (lf 16644276252))) (node (node (node (lf 385055) (lf 2031811) (lf 385055) (lf 385055)) (lf 11879702695) (lf 53332555817045) (lf 3211535)) (node (lf 7822230220957885309074) (lf 100617327796375) (lf 107598678076773038304034852) (lf 3375433)) (node (lf 53330676293657) (lf 11806208975238511067168) (lf 132507057873125) (lf 11543085063)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 1126035161941164210) (lf 138549740404776))) (node (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (lf 62125695639569) (lf 123709890978005) (lf 3490073)) (node (lf 10330320810210796666888) (lf 35737953542169) (lf 9076870068535266394310) (lf 3490133)) (node (lf 11208532131) (lf 6778691653) (lf 9298240007368015970476) (lf 2031751)) (node (lf 57728185999399) (lf 14698586323) (lf 2023607) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19963a286648d1f1d1436446598e1e1962324c70f0c9119b638786e4877b1cc41de46618e621982040c7310101194639886508cd71cc437144518e9e114212ec74f04b905f63a7817c82771d3c09d40978e9e025a2e5c7370b9519a639a85ca8a731c9c29c46658e4a14e225dc71109751146381845087f71bd41fd43bd8de60ef21d0c6ef07410976357825c82fb1a4c0be46618d2a05f209dc68f0275025e3368096810319a404046598cd60202030c66500c1195633080608033196400c464d8c9a0062328c6510031192632a80188003192400048bd802222f24c1c02d13052536004894c91d3179c47449278bd6249a374c3d50dd126862d689a092cb179c4b2464f86ea193a19bc2f1066d270e2f088c8933f17944cd498b87fe262a48ec2a31239078601781e083bb00bc0ee41df805e077a1fdc36b07f512ee1b684ba8b1f0f542c7449987a612621c9c031072503b601680ec81d700b4075492987ba267a467c5f9119d0e361b7838c809f00cc02743f587ae0fd20f9c03703e507c601b81f083eb00dc0fa449f87b6127a1c7c36f071d16561ee859489930dd4264459787ba165a1cac3710729014601980508cc7198c030466f800224a433746418c8200024e0c049043526fe0eb820c8d9f1b6436749bd86121acc363c74f0d8d26ee2608186937303e417446dd8e9e1b72077c0ef080e028a321c1170002190c34246e98742163c374873f0e5526de2ff80fb05d125ee4bd82be881b1034208465d80c2197439e86908e5b17ec46641b98ada06e427746638e5a198a4dac19f0fe126ce14e89468923048424849b186ee13ba206c5c5081a136a4d7c01f09d5245617482e701e624524d6c1e705cd26ae1ab835500e9262618987aa8b7f26242df82bc935306940cb87d6934f0a7446548f3852223ca4d2c04d011d268e1ee83d70b5126862de85bb1329267e25e84bf0b2d26760df84e893370a7c161499981ce040a4c8c5eb1321265e38f869c932b0afc3998414932702c44c646f18de20e824c8c0b91319263e2588511128625a426b498d820e1ad415f49558bd625524c5c48508b5050617582e904ce05024c4c5e10b86171c30f871909ad261e2e08414930b0a7449d498381d2039c45b498183960baa4bfc2ff0589259e1bf896692fb0b044bdc5c908291a8e49e868d8d1a1a8a48fc5e30c3e247c20a47498a5a13aa358c6b100c11c663a487188cf71cec33d465f8cbe01824bcc29f033e0c0415d89778d6a041a4bac33506c9194e32986a292e707ac17348bd8bb217340078099117a0bac13382e88d431cec35043c7878e13b24b8c51d09d125be059895a92db1734301496b81f20baa375c6eb074125a638a869e92cf12c426a496586fe145c26f4963817e2586236895e91d323a426d495f86fe104a4aec0f505d1256e0aa8959808e041a4abc52109d1255605c841692a70a4c2d541098212086a4a8c57509d122be0f182e68ddb1c14323c3a10c8e1bb235bc1d306820b4a33fc70f0cfd193e2ea84bf115e189a2dfc6b70d72193c32987470e32187c2df84d6929f0a7c465494d926a06fc10f84e909d60f1400f838c9297146c1f3839c929303d417549478be6075c16949458a4208724a1c51103ae08224a0c1d70a2a083249fc5290c0524de2428936927b17ac05c82c49277179415e493982d60a441b2493787fe108a49ac1bf071613aa499c0f300e924c61428074925f157c25f84e6925b0a5c143807492570a7c15e49298e7e1902493c0b9057e172420b4925839607ac44e84b10bde13d2491c60d060d248645a82bc923f1d1c37dc73b0df524762f8834505a9246e2ff82e88d171ba41d046578cae1a2a1a9c8470ad2212a1a8c35106a52466110817f0445245e1a782e8922b079c03a49138e66105a488c6351149243e31d888e921b17ac2f2888692171ccc1614909901e17ac4424907897a139a482c56909d1240e1e283c30c4d240631d8798866f0cdc1af47498e621d2247fc1e305620baa47ec4db11f71c6432986b905850d4e1a9807491f31c6439886fc91eb079c47a835511ef174c1764141828201d247ac35505c91a3632986b88cb7196c34646ab8e621aaa479c28300e91c563a2871491e30c8445248ef8c722282476c4770c3d23ae33786838e7e1a0a354c6a90d6d23a62e284168d531cec35448e786be0aec472c8a90da92146428801491c71dc4432807491c31aa438bc73b0e2d237e32786fb0825237614985a491b70a4c11048d9852616a246bc5db09d5235645f869c8d7f1afc3a7867691a701841d0865f0e7e1ba2468c5f50a3e180a391c73b0e451b1632d86c48e9b1d3c3a648cf85520ba2466c4bd0a42140235ec65b0d791ad635a87450cf11cce37f86ba8dbb1ccc2e546678dba192e030864b0ccd232e0cb82bc9193069415e48c78ada070427448c591561d1a37fc6570dfd230e14f82be8e871d143a148c1880e177a38fc74f0e3d22fe3a786be917b00540f9809905d522ee2978602917304a409380570226044445bc00100c2190439f865e8c8b0004321c6450c8522d635c88b38e621c62458c29d057d1be63a286f8915f120424483b4915b00041d086430e721baa455c64f0d6d22a63a286b48d63197439e86b08b6714940f5822088370dfc20843b187620052209c4130b66106a453c2f1101d) (ReplayFast.packedGroup 6 0x1064269861e946321843d6c7ad09cd28be2158504945b0e5c279871f0dbd0fb626185de87c70fb41f14a298bf222ea4e9c0b913a5273629484e7077e098e2d585a304c6165a4a1c0b112b520d62d585a304c624a2418c19f139903860708829086a28a23fdc5c90b761d3a3e4c9030f5b009c1c6478d8bea1afe293860281c3038421c878c81c303844f187ad0f920c043fd40e193c610d441786bf01c21f223d6c435105e0386297883481bf037c00280e08d7f10c441686bf064e1eb235fc9e3086a20bc4e3894310610b5e16b86bf020528ae13b84b891f302e4398441191f21042346c68d09711fee19087fa945318ec41749e38bee180a45bc8b7119d277636b835e84fb0c0c13e84b8928714a441ac637106924162958904926319a43a347338e660afa132c81705fa278a116c5e706fe14644af88f909bd060e132818304590a5614a8930924f22a437c8926922f0abc48b4601886a22444a1860108da02cc28588bb0a4614a43ef889f113212c44af837f0bce271c37e8301060622cc408884f13ba136a4a1c637114524ce4d582e705d207bc499472b8a961caa3b8c19b1286263c34e85b50ee1288e17d8a22944f232c0cb86b90ca62502512c41313b20de44694a23808e14542f981d712821cf416b820f033209d44c1498b8aae262a510c26903e1287e26a85c5082114d61848093060e0c2429a81170d121bc250ec3030166054c4ac4a1b8fde0c8c3db4a198f520c8c3f04a17886a222a50ac4350fdd284e15482ca94230bec1818814868704440a4812686830d0c1a08654941f101c15685de892b045424a48df91be1d1a506c3f9082d1cae259898a84b31cac2c7420984b2094c1044a0b825a040a504c2530dd1280e25984d48d6f0a8c35b4729854603a4501455d8dd612d432241a18e2a1be41c281a111d10e862ae83a10e511bb6341811688f71bb423d4a07863e0c743d349e982620c22371c2ad0dc5063e25a818e93a327444f488d2940b010c083474f85a61d3c16a4a0386860b52379c87b0026002400886f293fb15a4313483d93fa20f2500c2750421260610680e3130127fe0208151020d15e62b8857913f527f62b4857513f721cc00980090022005241ec89510da15bc0098009107927be2b889ee8fe31fcc2b487f093f30a7c3e649f784ee09f43f249f5869a0d2c32f418f831e135a4f9c04102b6041a4f8c321065a1eba4f7c57711290dce1b983750bbd0ee620a83b9082d1c16323870508f927b6320869693d70fdc08a8465088e11424f4c36b06ce105a4f3c14d026e0402223c3f7088e105224ac3f708be1254228466f87f219bc076465d8cba05824f2c36b06da1b724f1c7d10012004c00886ac93c3183436e49df8172067c42b49dd83360c743fb49db8bde22722a2c5450966135a4ecc3f708be10524ebc5f90c051ffe42087fe93ab10d442249d3927a1ad44ac476b80121daa4dac19713692746016802b0205273e0cb84b8939b12c428884d6938f02cc23689c712dd272e2f38435108a11b44af837f0dfa22cc26d49c98e3a136a4e3c6790df2257a4e2c5750aca205e40188169317066c26b494785520844107818903960b2c17580a501c6040a0afc15f02a61eda45ec2a90366071436c80f905d20bac45bc26703e5218625e851f09d1217e27f850504d2165242dc45f08d21bc20e9c0b90bd60bec16086b90ca6011c4a080b90bd60bec16086bb0d7219fc336865305f62154023851b12b208344a5814f03a6199a42bc51906fe23a23b0c0090ec1125e24a849711a52156020815d020d12e6023851b042105f611484b902f9214613a805504891dd63f587f30ade00243ba483d80221aba40bc0130022002436847ff8026004400486d8889b113408b47e984520c1a064c0d501921b923e6c5eb01720afa3d8c55112c90f8e1f188d28f2308ac45647818a46180a3bac01100261a9a3b8c8bf128d1dbe4a388d504111db61a285f105460bec48e874f05a51dae00980110d911d3e0e9874e8e171c2c24c473f808e1cfa3b0c01300221b923adc227116d1d3e0e789828e8b0e04209473f820619dc45f891c8e7b073c0c5820c8ccf0f4433383688e7713ac27483c507191ce611489228cb301541f486588e6f066c10847358be20b4a398c29d0a0e0afc393c8a90d811c9625f85de856b0adc15a83ae8e230f241e284228e1f17742114507853a0b52281c5030b9e141a386c00b117900563bd80148deb1dd437a46f38f021bca377c7590ddd1b963bf86e48dc71d9c37146d98ed61b62368c7650da11c0e3b888508d931d6c36446af8eee1aba356c75d0d591a9e3b086a6876b18544c543958ede0ed21b8c03906e10e4e1ec839486d30f441b48392876b1db41da401380260ed2004c0090769004600883b4802b216c00a46f590aa0052379c86100291bbe3c880148dcb217c00a46e3902e005236cc83d00291b463ff80148d931ec400a46af90ae0052356c7cd00291a9e3f48014875f0ebc00a437186e200521b9c37300290e961d2801486df0dbc00a437586ea0052000c6d100011a2636886888ceb1b4433a43a18e1a0e82030c70d00c10fee39c83fa8d331ce434c46718e7219c225dc73f09751a2e39f868a8c831cfc32046818e7a1a0200cc6d900311a5636c86a68d271b6435646698e7619a2326c73b0c99)) (q (ReplayFast.packedGroup 6 0x168a168c197057509962ff82e6830b17fc4ae418383ae0b420b3c2a30e6901c643b887300e221b408fc52913c5027629489d680e30bc40fb81830a8621cc0398071075a0e8c26581670fd616041ec850b0a460bdc2fc809d05520c5c190862306b2233c17381f3030a10942ef409d8bf221bc0cd81f707560eb41d188030bd220c438e86bd0d2a0f6c51c809d069e21041398265042218ec023886908821e5204ec2af0c2e0eac0398071061a0c6c08f809d001e07cc17743db929e0c0421c879485ef148c40d886f0fd60f6c17b832104e621021edc8030bd20bcc14e8aa885ef206c3f5832110820bdc3b843d989960eb41d185810fd6066c0fb854300e601a41eb83dd0b5209b414c89d710360f6443783db0642200a1edc5e905e6263a1ecc3d900e60f742fa84ff0a0613140f8416785e221cc1d5856702cd091e17989b282cf0eac3798543048e0f5c1ee863310d216a4291886f02ce200c18e8aac82cf181c2f083d707b620c40cf87170e8e187c31a845d108212b421d814702ce2194337879485e31f4443b8a7110e50b6629581bd1475089631d8868830721cc1d58073075a089455885670eea20f411781830a860b643e882f10a061aa2178c7d10a860bc4354c6a910dd1dc619d87708d530c5418b8841100620c44708ab285b32aac2a183d707ba23644208877134628a4136881b062e200c2f481a505b21aa41214ab1956221ea559c273032e090a558c63310ee2abe21a8868934f0bcc4d34aad8c6a21020b3c3ab075a0e8c0b6816710d211c43b54aab8a5e21da554c19f124220c2178c52310ed06ae0d781ab0af90b6614e82f105790b4616c85bd05a12a9e319888e954b07b41734aa385e6209235ac6b502012a8631d8890953f02e43d04a9d8c6222822a7c8971142153c4524a9b91422a6631888a4952f18cc44f4a958c662932549c51b0a322252548c6370fb51cd61a2873494ff02c453b895b0d6a0aea539c0b90829068605b81a094df190434b81e0937b06944de4a67853e27ca41ac529106a139a371c2ab0dc529462ab8a4586fe27aa4bec6f912f9186e2ab81a50c3528fe2ab899f8c0e187a339c55f09d1186e30585e5133e231430f43b18cc619cc076437386e60ec41d7861a944f06740c68644944b18e445149dd8d42277250fc6010f811cde28c873693a709e44c146f38ae6158c379485f8bea217a4e6c56b139922f617989d28cb306f445e461185ea18421b5c36b0cb120c62f488308b070bfc4fc450387b20f74281457b8af60ea42c1441988322892269c5e309a51d3e17d874e83a70a740e949eb8bc6287a4e9c29d144d22f62ff88bc86cf0d9c537497d8bd625f247cc5e7148909f617f827c87c70f3c1f146a386d61a8a308c5eb11f1125e30889ea87a70f4c24b40f7801603da337c30113a51966016866e82b3056432c414194c605024f9c5e514cd1ece29087b2931717844c5470d860627ca24ac611092905f6152817c8517001438641b7851606da4b3c50f12cd25c625e89708ccf00c433347758ace1dd247bc5ff11ed28662ff8a72940f29fc3ee49ef8ad228fa2bcca071431159e2b385788fe327bc3f8476190ee1d821c9c03714a100e601c8392951f088c12f81f4951b1b743894a8b8e26136a2dac7190c3d0b16258850f09ad0aee15d85b505892a2615986e493830a444e04a8781ae1b92542c37f082d2a0e1a782af05cd06de0db89c09503298410e81ab0dc929fe180880e94630c943f6485f897a13fc42f83a90a7628c253ec9ab136e01d253dc087009e087a024c2910092088a53cc80f05ea209253bca770ff20bec3e24a7785ea0c043e34a7594e229d421a863714d52586059896094eb208c17c884a8287050c1ac4a73880a03e421648d78036007c46b82ca87d30fa41cf4a718a5e278a537c37b070622b2536c37f0bce136a2c3c43b12010516175814505cd14e62c3822b0a7129ae40f82f9108929a600f821a8a1b15440d288fb0a19287e30f87470df61c5c50f4a67834a0b0a4b3c5e712cd2996192878694c700d401b82ea94c3087400e8220915f0ac44574a5f83d60baa52ec1bf0445296e319881e8a1b12c428684d694b3150c2d54a5790960bfc40640f7856626ac07b807494ab18dc42240f781ee0ba220cc36b06ce1062529c6630d0e234c08b860f061120de18b8321106e0ce442640b5816a00f40834a5189f20e4a527c2fd0f960bfc3c242fd85fa0c043c7437185620dc2526c891149718c44464087843a021c10f496b817e02c43cb48f7856625aa3d9c4bd037e06bc1b885048ed71ecc3b542e591ee0b924dec29f0c1626f449d456590ee15942ba87608adf21dc2b785610ec10f1e1e583c69493004400480da948f1f8c0cb87c6932b17ac4ca4a45882e171426a455d89661572176c291050626ac03a80f305d924ce2fe893294871a6432a425384a6093c27a4a41832a191251fc51d120d28f60cf84de94770a4c10e44c38b22130c2804a3981c220da51bc14706c928d6033804e8ff70a3c2b684e709d216ac0e183bf07191a8e17d87fa81c303843514a3385fe02c40a9897712fd277e2fc88398a5a180a351c435105d0cfe180819f127a1aec35c86ff1166277a19ec33d067e234a2e5c01f004e087a13ec6a304f9038641b80e10c6620e2269c5cb0dba1af437b87410586) (ReplayFast.packedGroup 6 0x192a242c485070d0ade15b88c093570fe44ca49a983ae059a3c0c0bf116114162fa878089ff141427f817f1441268e0e281b30d5924ce4998884934307140d986e4932f069415d40d381a61b9227bc99709ed264e31b87bc931f18dc3f94981896214444c548c3918620a24bdc637101925a631b801483bb190434b81dc92bb20dc452494d8c6622924a2c40912111046258837f0822136a499c5e7112d24b64968439109924b631d89158872223a489c93f111923ce2f588a90df225ea0a5c14b02ae1952477c3c311d5127e24f842c881b0dfc38a86f9081a257a475c9ef0ad20e34013897091c3031406886e491b318ec418487b8c76201a42fc635112120c631c888c8b7b18cc42745bb8a3e217a2d6c1ad03761b9229ac9e90a690fb630983ec83db13140f643f1834a1fba039c02f00e5072643d81c913b50bb60f582ec839321ec1f888a503921e8421b8aa68aa7154c02c824487e3072443d87a1106216ec2de85ad064a0fc43fa8897034a10cc442837f11b2244c16143f1906221ec0e487a10be220944348409086e223c281877f0ad227bc28e8971004e1ecc1c6864f07e20a5c2d548d9817e1092110c1eb05da0882467c7b3154a1b920b1c16b02c601d243dc1c910f620ae21c882a90f7072421c84350f3217b430185230c6e1e7a43bc0f5122d15ce3fa85730ac61d82439c56b0abe1d82437c1bf035e1b92067c0cf01861b9214ac2950b6521b62d1808d811a1692434c433110907b60f68504883716ec2d6841a90cb17c43c548418c7610dc4474831906221040e484370f412106418890f109920c621a8439039224043c7482b8bde1e72410c7b313721b92314c1eb05ce0acc314481b81962a1a401c5db03d6141453083708fd722d426e437185660dc21cac009038d0e1e1c58387072a0044009836e8fa313042ef47b385622a2209ac87d05e22222082c13502091eae4d489b50f851e562a0818680d301a447942ed80d20bb23bac069149103de03480f68d5301a453e464f80d224ca14ac069052900260348008802301a4008401380d2004a2dcc0691355153e0348914828301a40a0435180d224b214cc0690c9d0a26034835080eb01a403a427d8f6625120e4c5f1053220942f7889d04fa1f740f580fd0b7616e42de85ed0b5a1aa445288f70c52225c0e480b905e20dfc38086fd0d7a22cc3e689f305fe1fd442682891502142c292854f09a91afe21788848d5317c414c88250bde227413e87dd03d603f42dd85bd0bda16b40e480b911ee18a444b82f10e021af4354884d058606942db46a98b76072414c85ed04fa1f742f7889d0be2209407e81eb11ee18a444b82f10e021af42de82ff0f9918a6290862883930a64442842f0bda17bc2f88299104a227413e87dd01fa0ae4447863b109a072435488a0839307ac47b8525052618a410e8a8114c2072415884c50e691aa614c86a888b31214245876085330a642f885ef104209f43c687c6853317bc22c8435111609f43ec86bf0c6e0a6235fc5ed0c05116621a85ed0d7e1162314c4bd0f66253453d445984fa1f5431b85670fb50e8e044808d044109f61d18629085e223c319827c87b311642ef427d8c520e8c13e884d114a0c042de85ad064a1fd421783271196223c3df86bb01620f623b8c4870d5318dc447462988620e8a1eec6130c2a1d821ecc67f12b50e8e2f783dd07460f6431b8a1687b30f7431483d9086a21f2314c3d907ba10d42f883dd0c52147c4eb881e8c530f6419f83dd086a22221ecc63707470f7413e83010bde16ec2de83a31092210c4258435108a0cfc4238629109e27bc1bb83d88c5302e423589a087470f742f785ed0c5217b42f785f107ba0e8c3548771114610d454a47718ace0f7239aca2f05d51bce4c081028d53209c21a8a5a874707dc15c862907460c941938a470f5610d453f881e8c53220444d893f067e224a1d1c9d711a2148c1d188948acf148c4eb43dd910a0f74452827d109a159c2dbc3250fe9159e1ee88a5017217bc44e83010b7616f42d6819705821aec2b386ff04ee0cfc450889713de0ddc4aa4567832e0f7445285ef113a0c042dd86bb0d721bfc329833f112e12e44aa88a106ee27ba281c6371141109619387be87bb02e42f8827d109a0c042db85bd0f9a1acc35d86c70cfe18a4023895902062684096846308ee1efc1d6830907b70c4c51c43ad8126045c47580ec84fb18d431d83ab0c7617bc1d68a170c760f6c21a843110fa0cfc44484bd0a3e27bc275888d031209f21edc63b060216ec2de8377086a10c443e83d992aa1c0435e87cc87af25a426d43ad8bde227431d888f060216ec2de842f110a0cfc44b87cd0d761bfc4aa837713de23ba1d5c8a5086a22421d1c33f11050c3644287bf091a229217bc48d090a122c3b542f186fe255214cc89d0a5e226a112c5f7107101a6034887680e7290c0f04071862a28e2034c0690c6e2aba034c877155e18cc43d807310e621dc1ee83d700e201a442085a30a5e1f443ca804705e221b418a882b07560eb41d18321064e200c3b585e906020a7c0aa899280e710e443b406990ee01c443983d707ba01a429785a280d30d743e8863510f601a4401822510ee0bc4436843b0882219419f879480d301c4439807300d20f5c1ee85a706560a62178c87700e221cc1eb83dd0a52))) (q (q (ReplayFast.packedGroup 6 0x17440a045fd90ca10e441242638bfa297a11fc2a30c1a098c0b342378bce08da057c0af047d10462878410844317f411045398a8e14e2374c5ff10ed08de287823689a70724269423f870608fa1f1c3d507c510462f384108c5317f4314455d8bfe1cd21b6c36d0ab91b8e2ff88208d6317f4467460f8bd22aa229cc60f0a711a860e4873085430a8439742ed8bfa0bb2348c5d310051a1e2f58a728c23072430842579422095a283c1c90a0d07b62fe81ec8d030aa437146718bfa227201ac03501f601d22dec15301660402223c9e7088e27422d6c5ff129113de08b86810d2105de0a6817688cb0a743e643b98c2618543b543598752273214ac67b0d42251a131c30702f305e40ef4193808e083a018c5c509e900ae018802b005e13dc107414f8b5216ac2b08596828b129425183030fba0bfc40782f9104a16f419587f50c3a0aa43bf80fd029e10241ae863911420ee429b88971266257419683170f7e28e40a9846505960cec0dd81930bfa07ac1738145052a28d41ac419381660dfc204889d04c612c411f819311ed119607e840908ca17f40f5826088cb02cc1bf832b0fea03f4204889d04c612c411f81930bfe098211fc057034e00f400c89c883270dfc0e58193096221d43be885d0b5a1bdc38086fd0e3e196c459892512ce136c2c58559047e04a40928465022622b22d6c37f0396064c43a877d10ba104c20b847508ca17241fc823700021c84378858b1249064e258819302fa2a2a130c2a905ce0bac0a280990b5a0c5c196835901ba09842e5c01b043516f625189108b5f17fc45788208b1f18d45124537837a0eb211bc37f09621a3c38a8237060d129625187a1086e053a251c435029d103654785ca85330dfc25887530ea21b3c38a8923046f259c11b84da84c72274285850f0a26225c4508569080a0a644ce838d07520fbc13144058a5615a414c84e68773183418b8a38876314543ee43ad8ad20a64482433b8b5a1f7219bc1bd13450c162fe8972829f10241ae863b0c6a053c448417782b6197a016c02d0761057e2f38176829f057c0a7863b121e0c1419d833714d60c0c2fc83ad0fa90cde19b863914e222321d6c8bb10610cee19c831701c10cde3ea80b302a60cdc139835f0dae19ec4ac433786561fba182c63b029e0cb43db414385520b2c0dd81ad0b5a208407c840511ee028c133814284af29d43e3423d8b5e261a0bbc5190819053e05a887a8233026445b88f6816b046442285bd125a0464422823d10861e3c05c80b5029e0cdc4258305075a11b43d7831b10520d144fc88150d7628a433f833b0f95057612b84f4829f046419b884b029e05ec3e5414f823202d44968845047a210c2f5878f01721da441f814f0f5e0c6c414829f068a0d1c1a482c10d7619fc42a86550ce20574252895882bb02e42c780ed008e040a0a7c0b908da230433c895a816b24b408c8845047a1e3c42180b90ed220ec41f814f066e212c18283ad08da11a422f87af063620a4306829f13f21acc35d88bf0d8e19fc4918309067605dc3e58a29102a184416980e70e52095408b8a530d0a057405a43ad909606242f580b911e619e419d87cb0a5e28a440a88b10d761bfc209837f06ee211c1a984ee8677065c3f2832f12b61eba19bc11914a90c1608c884c847b1e3c15c8637149e295c0bdca711099053e08c88430bd624b43c78845017220ec41f884d0c6e24f435986bb0d8e1d3433f86ff13b2053c252846d094604043d7831b1052183414f8923061218bc29b813101261ba20a7c92d0f1e24f435d86ff0d6622fc42585eb108a02e441d883f082a104c2e483770702053c1bf87cb108e0d4c2978a2913de139c41a88151092175430882d303b607644fe8983078201dc1fa414f927a1aec37f80b9082617ac1c084150b8217244ec867f0d661b1c45f883b107e21544b7866f008e1ebc0a781030e9e0c6c1d683091051046608c863b10bd057e49689008233046431d887c8233243c496863b0f32214c3b982ff0c72223408c832f063215c43db815f105e160c3068339053e1acc35d88ab117e1b1c3a6867f0dae248c184835f02220454089826d02f61f542978a290b4a207c2c282d30c5e05e424c8709016b02d4322417b8f32160c35d867f01720bfc4ac41198f3218e444682b90fde0cdc3db815f06620c1430b81190676207c51487d5026b065c337411981720bfc2f583b90faa28a440f829d0c2222c435988ab117e1b5c169835f04e202e42f588b10d7222cc35d86ff0cae19fc07480e7053a1dcc4298867131a02d402189830cc606440ec817b0d0e222c3258889026a0dfc1fb84dd023208f4092464b93fa23bc4f743b985fe09cc0cb835f11ca25fa19bc79901720bfc3b9885310ce17ac090831b105e160c3068339053e1acc35d88ab117e1b1c33f86ff0dae248c1848229044e0ee440f86110e520cdc0ad89830cc60e04343847d12a90cde17f8337016a274a1dcc61d111a1dcc4338a290faa09cc386835f029a192c33187070d0e11f41dc841488fb0fdc1fc811687730ee4225847c85031ac4140497d8a4e07ac10e48c1915225f242dc5c905e11cce150858e8e5f17ac056873309bd031615680c505951ba608b868910b5163e05689aa89bf17ac0568a0c89b313642d884de87cb17a451e43e387c6163c374872f07ca) (ReplayFast.packedGroup 6 0x12f44ab442980de2132207c1c9053e2782024c1bf00911036292869106090f5e2f083d713011016306830912460444089875a87af155c2da43538c66228a194c27f041d0c6631b806e84c30bf446141938dfe104a0bdc4b106fe179c28c83d7128101be4258a7106a621243e5884b0ed220fc4f18529108e09840d3878f086210d4421884500de2054508817b03260c62037c84306fe179c0d3878f096214540378a1303120ca426d884f0e3627c437f896084c3212c4f1852904c2211a1a9c50510950ca6421846b034e1e3c258837f0bce146426d84110e36170437f89610f5e0ca452887e484c310c442187cb0ffa0cfc116c4390f1d06862f488c88327278c4258529108e0cfc4e387fd06521eba0bdc04712821a7c0afc5190342179c38a86f902be215c0548260816f02dc3a240d58a2a064a037c0d5014a212c21a884506a6101421888430c0622ec29181a70f1e05ec1d687fd00de0374090822c880b17e40d383ad0f1d0d4e1a98847023e212a116c329045a27c4427435386a61ff40d3878f086a2114052884b0bee22ec3e584311086271c3d78329065a180c116884e86a710d4218858681af17a447e40d593aa009401180a50c66213c1a980d7034e036406a878f10861ebc20283ad034e1e3c42585f71176271c3e544059086132c42589d71452159c285832b10920c6425889ca81af128449687fd0942101406b8586880b10c406f43539096211c1a9852909dd08b63f2846b0a5e14a43e588470632155c11643ad94ea28443e5437d9262187a0bdc17b149d0dae3f289f7139d0d7e218884c867b18c44274339874e0ecc2c043318a32262a18dc01f08190c6642387e503361f2a18bc1bd0a56088a09bc1370a0d04be15482e6820b04bc08242ff807a0df41cf42f98ad616aa152c6b511610a6605888b0850310c443e42798aae09ce0d282c484e306a4520426188d2117c207814c84bb00e4216425791120cfc3ea424d834a259211dc29d053e204a11bc22704b9076e021803d0231076614f89948317240c2ba890682ef0fdc20a41718316056e0e8817c82af21743be88750ec20edc469415385f2095c412414d86da136a0a1c2a50e71048e3d684e882330b4c16a81db03b2260a05ac5c709b901be007811880c318d4487842f024618d401a880f05fe072443a877d02ae0d744428909016a18e405c88a100c21f740378a390672183414f85830d661aec35c88ab0d8e1bfc45986d706120c1c0a187f5065e1efc0a98111131a0d7c021824d0501050e51c84a1101e221405c890910ea217430e823104560cc40908143112e10141d68377004e2554209838d07ee0edc3824143817206941bf82f1082617141fb84dd0ab21c12037c63500c21f740ab8035101e07241ae80b5110a18e4450890910ea1df442e81230c2e0c6418d87f50f7e01bc44b84050f920eb2037c153017218e417f81c9034a0dfc51982bb124e010c35d86b90cf21d4437f88b305e2104c42d88e90b8217141fb84750a1e13742a5833d11ce09c450484470c5d018631a8035101e048c44280b912120bfc0e488750efa21740ab8047067e018451c83390c1a0a7c2c1898d0d661aec35c8153029a056c45f86c70cfe194c3df83070612040c19780930fea08ac113822902ee00b45118683097611f436e406186320c6c3fa87bf032e28ca01ac635121e055c31a8123106e0cac19687f50f7e054c31c88a100c200d429b87dd04e60d7c36b867b143a1afa030c42f0c6a048c0ab8837062e28e419587f5065a1efc0a98897006a17f43ee86391142183443a877d10ba03f41ae888512660dfc059806104e209e40a1806f08ba104c37b87010d8e196c45c82a50fd1050e2f685ef0be2227441281eb04c2050a030c0b306fe054c2fe860d06be1b4c36a86d70d8e1be433d84170b7a041c2e4803d061208dc183811100c208a41b5406f912e22141bf8933062e28e4306832d0f7e0cac3fa883704da01bc31385430ade1584201849b08b604340b8882505460c2436586cd0df61c5c32b8417024a171411d84dc82e30aa42ff81430bbe09840f581e3099101be18b8a390c1a0cac3fa832d106e176430986150c461d841f785ab0b4e142c2928585113a165c033806f04d605c42568493085218bc48d8299054620922fec0470bf900d631a812305f20c0c41287dd006a1afa31ac431086a18d431d887d094617bc2f8888b0ace207a31ac43511b117f613989dd0e6d1746058858f92ee0aea131c435100d055e0ab8910828b036406686e481f3156c2a686f0806b18e445081f702460bfc0a2880f0bde0aa444e826303d6149401a80f9050a0cec10e403583ee098c0f5852501f200d419d808684af0d7417c82568b0f072405a41578c6a2a8421d858f02ae17c42f78635113e159c41341578946055a252c4bf0ce5034e06380d283db12f428e897109ce07b41c2c02706dd055e31a88868247048c0ab886902ae0d740d3c4411259055e09187970b0e1e820a5c5f90ce1034606881c50595048e09188410f41048e25285f10c7217f405e8567105502f621c879e80c30a8c4918309044e08a4115811302220454030835f02ae052c09188d30d3219142ac823f034e091435586c280c30a8c4918229044e1b4c36b88bf047e1a5c34d864100c202f402b81a7070a00ec32641418146)) (q (ReplayFast.packedGroup 6 0x277c40c4441888218dc0c945b3839210fc279c3d510c513462208192893f18f443843198742218c18c87cf10ea07241ea822510d50f561ea83d1079e12c4287837f14590ebe21c8874863321d41e883cf0392145421c8793008e0e7436f86e70e3e1af418c85c70f990e86218887486330f441ea84f285030c64426427184e20e820c9c193111d041e0838103025a00b20c9c4310325095e007800701b5064e2de8193050208c403085b283271a9c43e89150f32223c0c986a90a52095a0c9c4d1032621f424f80bf075e11d439089150f32223c1408061108a0a3c0e486a90faa17044eb856d103e169414e81d70b0a00c434145c190fa1aa412b44d190fa24543cc888f00c2211435482810a461ab412b419390fa127c05f83af08ee018442286a90faa0a0428585c10d5a22240cf82bb002a1aec26881928d5b12f43fd45c18d5214543ea449f8d521f5444785c1100e0c0424f45b394362112084c16303ce042447a440d881a16ca354c3af0c3a223c5388a4c85030a04353c8070b82223a352c14b15051a6e47b835503e5111e3a186f908ee00320d6c1ad03ca149451d42818502223a13cc5e504f10a0621c8280858b12c454682c48503111c2de881f0f32223c14089d7111d0a06294852f04ae0a02223c7ef0b7a111c4474683817e11dc4ca44478872047c444829d0f320bd41d789c30d7222cc2ab81a50b320ebc2f282c5088d130626082888d03179447645fb822a049a2e0c5fb1112170408f888c8bf710c443e8061108a17ec34083af0c0e1a0a348c2fb13511a0e1d7831f063a1edc3f7847707ad1a062e084468bf71f5453885bc8b87174430145c18c620eba210c421059516f652583af875e018442243af91220ebc19088068b73066c3d840d1855203421d7c3af111d161e0018a688a9f149414985610b221692283c143080901d60e9807489e3131427841df82ce24740ef80e713d913c60a582b10bbd1036206804d03a5128e0e9836487e303cc17243af886221f40e484a30862224443e83af08721e6405c8889108a095c2fe850f09620dfc18a80e1053e0c941f880d6875f211419283270fde1edc2fb83af093f10e43cc43af875e159a223c50511190ebe05888390faa0c040cb82d1008e145435c8653042209dc48942738bd209ca1d2c32706a50a4614889a485df052c177438587fa17b42ef400380060e120f6c00303d90bb600182ec82c7000c0b1422180060882034c00300d10dce001837286eb000c354436f800617ea15ac00305690d46001836e8513000c1ba425f80060eba0f8c0030749074e00185b880eb000c2a7406d80060d42035c0030511018e0018074806f097c0f840338bfe03d421b849e802b11dc2f180bf00160b0c35d88ab0dfe1d1c006c23d0c3d002e2e185c9123d000e0068003001616f437a80150c6e00ca00ac587001a002c0018015006e1bba014c30f14710056031806d00d6238c001800d00161ab42de86f50efe141c01482fb00c21b64223811f002a011c27886d1053a074c0cb86a7064626440aa86c889e3000c006800b0d5a1dfc22380470ace145428381d70b7a047c00a806300da01ac47180610db21bd417d831d0d4e09dc10786a50cfe25bc2e04447801a002c001806300da01ac47180610db2141c17d85bd0dea1abc19f89c70b821b42019c0330ef509ae278826a857b111c15e440d881a0af218dc4f106350976278825c8317062c15e467b8e5a0af20a7c4f1029d07b60f682bc860b0c1415e467392fa0af2325c64b057913fe27f82bc8b7716ec15e467191d60af2282c50505790fb61f682bc85db0bb415e4659919a0af2314c6290579193e34882bc8c9b1ac415e422184420af213ec27d057915762ae82bc8c77241c15e44c389860af231cc9ef057917f63c682bc86b313c41ac45fb8c9e0af22fcc4f10cb117d643082bc851713c414541ef83de0af20f4c1e9057913e627c82bc83cb079415e45938b260af22c8c5910579131626282bc83d707ac15e451f8a3e0af22f6c5fb057917462fa82bc8a4b149415e45218a420af2293c527057907ce27881f283eb13c40fa45098a120af2280c501057913f627e82bc89f713ec15e44bd897a0af22cbc4f10b2d14c62788530807313c401c45b38b660af228ec51d0579148e29182bc8acf234415e4033801a000c00580330acd170618f86c8806f10e43bf40338efe14bc01b803311b505de23181768b07011c4df45078ece141c006800b0006161c38185830eca16f437a87670c6e1dfc3bd8a29127e1d743bb833f08721d622dec4350efd161e218877e8b071d9c001868114c5159e03086d88a0f17e43bf447d8bca203a135c26b0b2d11d623b88f2857b0af450b889c80f701ec1ce427184e21baa15ec47d113a11d440585070b061f640cf858710660a7c2b387bb0bd216f415e86bb0dfe19fc4a189630f3a10fc44045bd8b0e20cc23a880b0ace1eec14f85070b061f640cf85e906021e7444e843f110216d605f890b12c5159e03085671091161e0308849062a2a5a2c1ca71113915ae0258a5c8acf0c9c54b4537853e0c2a283c893023e2272264c0470ba111d62648474820303a40a4810089df00ec32844db88ee2942264c89d0642227c3198a1689770544094447d8c6e226a23ac061109111a60aa85d088bf199c0eb802c888f) (ReplayFast.packedGroup 6 0x244e2896d1341002603a85cd0c2a184c2ba8009002615dc15c81c71072159206dc5eb01720c0434682c280eb01d40d580610132175431184e901b610fc42140db81b6175431184e90a5201d4083820f8fb6076e31b8434820f06ac06d85d50c4613a429484ed06ee185c51c8061020e076c0d38327132613420edc1db10960bf43c787af124e0cbc34f836a83b70c9c19287830f4e1ef41808927032e09dc34f84b8820f17ac1bb829f017e10e408387010d7a0afc16182610602065c5324107817e104c236843481b701d430b8a3903560a7c15c8061013218542ea88850aca21343ee890909da13a41bb81db068e0d144128325064e1fd43df8197017e0b0c35d867f020e036c3d04107806a02fc180804713fe0a8408340f185d203c432641db87ba175430a856509da0ddc1db81ab0572026448480750fba221430b8a390c0a00d4030884d0efa217414f8327064a1efc3fa80bf032e0b0c35986b90d8e0c241838143022a044c11588ad00ae00fc32840758356072415c86171472026430a86050b9a175c2ea890503b620e4442856507ba21743be8909114213b415e83b7078e0ddc1df83c30712162419387bf064a02fc3fa8075104a0d1412b87530c5e18dc249820e84af00d414f86bd0d9e0b0c18483070286068c08a81130f21083e442819302da1e8412e80e30c2101d644280bf0b120ae4484877d10ba072430280750f4218dc107875104ae18bc249819306c616ba12bc3350b5d083e01a829f11521be416184df12aa068c0c885c507ee22b411585470cc9076e03086150c26175410741ab80c2185430985cd0baa06ac0ed8321041f21343ff852d12a1076e41c880e835718542ea81db03560c8430b8a3900c2185430985d5109a1ffc3e5881500de069c2ba878f09d217d4508850b03ae26a436180470ca6083c19589f683b701840ed8321109a159c03080990c2a184c2ea8a130c460c84196828b09da069c3ff838901b9076e30a85d50357271440784e901fb14a4406863704c501d614885cd0bb201d206dc0f50b9a175c2ec82e905d60d5c1c98032819716b427c80328133185430985d5070e036c3098615070e175c06581db0916108c0d58099036603340f840998132203c03080fd109906ae0d580990c6a14a41d7835f01fa0c844bd41db8c2618541c380cb0132004400980610db203f419088168357184c30a83870b9a175427386030ac9032e30a86130bae008c004848b0845031e03087fe8133184c30a83870bae175404c84e709d624d42ba85690c4206ac0de801108462714030835f018e032a04cc6130c2a0e1c2ea809901b7188c27640cb81b6048406540998a5614842968613037e06bc10a81bd0132116406340998c2611640c480350c2618541c385d70846029430b85cd0bb221744078061147221343d086e5053e032c04c82eb14f2209415d83450d6622fc0ed8469085d031e3098615070e175c211843d018e25a207ec0cb0c2618541c382b907aa11ac12b841a81970c9c3098615070e0ae406580fd07a9032e3098615070e175406583b90aea139c07ec46b0f7d032e3098615070e175406585990bae0bdc21185cd01fa139c2758575035620e440d40fd8c2618541c385d705ee108c2ea846b01fa0f462b284ec81fb06bc40d40cb8c2618541c385d705ee108c2ea84cb107a13b4273802301fa14ac0d787bd13f6032c0f840fd8c261854265883d070e1754273846b083603f4450832707a1106e15c841a84af048415c80fd04ae127c3ee42578c2618541c385d70baa10ec211877504ae15d42768023064a071a24fc6130c2a0e1c2ea8155093e13b40c484c887a3184c30a83870812175c2ea82b90ad213b41e88423064a008c12b81c688d70ae4294852d075e106c2358a90893f18542b2446b875e0c942358327132511ae023830108d2065c4c7443f887e03f43e988850a52220c19387b512d628c422bc30104ee065c34682d0887f0ae420d8797110a14a4220888288371854309838707aa0f64294843f0f3e18dc1d743d988661e821eac6150c26175427384eb0aea15dc1cac01307290f461ee848b11090f3e22b83d8874301843f24035806a21d21cbc16500c503160de80c4806b17dc1d08863006a21e41e883cf0c06142c24f886b06fe0e5c37084350df211ac31e841b10e20f54291449f806a21e449f849f08690c6628f8602806b00d441f83190642200201ac319006a2002279c06300da164c2d441db8be6076a08cc5f3023108fe1a2823e89930c04264445f87a2117a1b5c30106d50a9617a82a4895b14542c141dd805e0772255c301128509362a8824c852305ac14844a18bca24aa232c2f508c906e629581b8888712842214173894205ca247c4a1091d0fd625083f4832712b40c9416f82de064a0b2c1650325126e24d81928907120c0c944818902064a23fc47f032512a6254819282db05b40c9442f885e064a21bc4370325129e2558192893b129c0c943f387e6064a244c49d03250fbe1f78192890f12240c9443d887a064a21dc487032510d621a8192875f10ec0c9416982d2064a18cc875075e1f3c18c856710d610e43c9833f0862218a1d7c5fd063321d418c83af0b6621aa18cc3af10d60c6443a81c90f260c043e78a7110e218dc0c9843b09e50ebe18c8875075e1e4c18082f50f9e)))) (q (q (q (ReplayFast.packedGroup 6 0xcea084c7dd114214940f58061109a0a4c327821d14c223dc37281810ab9026e2f4809a81eb1f74019827080cb019409e814081a7045408882f6819f0fcc047409b853e1432025c99b00e100ce0698189009600e421980f50bfe1ba447a810911fe28e40b1810b087210dc052802310ba1df444288e1019e1ecc37285af128a203c3df824f0136286419a835703920a7c23680770066124c161860d088a1acc35d86c70e9a1bfc184862f082604442c5858d04330de417b42178962143c536416b8c6e2252084c0d3042601340e982e481a7034c21c8503086d034e084816b042e042c10c81e300960a4c1b28223069e142c295852f014a034c4708a39112e203c21b84b106fe0a7c06b81a50fea18cc19288a4842f0864084804d042e128a0b5c21903ce05aa10cc37500d20d841f8416b81e60b8449c806282130a0c08440d381a62212025c1eb05da05ac339821b009601340b6c7b306dd05ae176816b009a0864327836e82d707ac2d6816d02d601942ee82b3056203d4085802306e2097c019416d83a605b2110c43d110905b6110852705da10341b2850302d90dd610d8109009a128a197c07503250ca613a836a8633289c0f842838506058a0f2c1e504bd0bf625e84e885a700244fe42c182da0d9215dc2bb0e150a160f586a484ff023c2d583cb00b905960b7816500c6164c0f4867a84c30104194424f8bfe074c4d6837484930aac165421f837a001c025856b01a2087c14281f4845b10ec31341d188ba064a0e0c4e90b4a09a44944099910a0704030884303a20262107c6c70831082e089811507a9070e0e181d18c62220a0e1c885038304b40d741b182ca05bc03141af80c2210a0d3c41b13f905fe0eb8047095a035439e819904de09d40d5412d8a0a10e40964175916a09e2096c12d14e21f4a096c797008e03f4180812d0f6a0c4c1938323105a221c48687ed117a253c40e86b9013a22cc13c887e825b1e5c02380fd0602047c43f8435033e11a207ec8050642221c06dc6330869031e0eb82a305f612b446a82d281330c8444340918012192a03ac16f02ca13ca015c0b108ad004e154814b0bbd00262e6841b10720184015800906421f2a004c0750056070420d80610012062404c85d90baa024403781a70b3227dc28d878f008e004c28f85bb09ce0e441bb839b0dce1a5425c820b1422072c2ae40138836018403a802b0122069c3c7806f0a3607044fb861701c2062400985f910290246190802b80c202640158805108610fc4b6841a8057106c03085cd005605d43e587fd0c0601d40e1841b00c206c436c809100de146c2f5861701c20a7c3098615018e00240c484e501fa092419783cd0f5e0f7c05f81a704c20bf43c786bb0d72011c06d866f0cfe19b43298103041a093c13f812d08be0e7207ec6130c2a031c03080fd00dd05d6192802a81fb18dc243402b883600ac07e896c8057184c30a8075072a06bc03080090baa05d400184e7005608b43e5402b8836147c294850b0c2e038403a81890c0a17342ec85d5064e083c0bf80b90bd60a7c18082c10d72194c35d867f008e08340e581d100560c620bac41b0b9a05d4107c93f041d05d603a85eb0836018430b80e1053e06242e681750fca0c9c3d380bf05861aec33f8319060224fc3c3898f09a10c663d380bf08721e1c4ad843482eb01d43098615072a08b420d85cd02ea0c0449f817f8872076c3cf417588360c9c03a817f02ea185c07081890c0a17342ec85d5063200ae2f5894f0d72194c35d867f053e072435989e50d8e22fc1ac89a9087200ac3de879f095610d2015c515053e072413b84b90b1200ac10887830f16011401f82e7066a1012116c41b00c2185c070829f00ea062403789f701b608b220dc0cb04e301844264035806a09c220cc0350a0d01ce01a8072880b00d4202415f806a057a07cc03501f10f5601a88ac829b00d40a64119806a0462016c03500590db601a836c86cf00d41b343c7806a1a8a1dcc0350a690e4e01a8418868300d41a0436b806a19721afc0350e9d0cb601a89f485ef00d446942bf806a11ea15ec03513a10aee01a8646854300d4345428b806a198a12ec0350cbd095e01a86ea83e300d432a41ed806a1db20d5c0351305061601a88b882af2a7c44240cb835607dc04c8321121201d40c486150c26185c3028327064a0e541db8a39110a1fd440787bf053e02fc16186b30d721b1c0658825068a0c240898156819702641908909101e185c51c829f00ea062419387bf110a02fc16186bb0dfe19fc19287f50c2618540d581f7072a06bc31280090bae17642ea818501961e84180845712b225bc450814707de07b42138192819702fc1b78065086e11b420983770196139a0c2c6150bae17640f88039030907c604c83211212203c30b8a39053e01d40c483270f7e221405f82c30d72194c35d867f035617342ec87a1060202fc28a80470de506160c283570065071e2448192835706ac3ee41af800a003c0e341ab86420f741928327076e026448480750312185430986170c0a06fc0d781f1012228e444287f5101e1efc14f80bf05861acc35c86c702ae0cd41a286e31049055e01a877d10ba0c24183814302220454113822b02ae22b402a838109dd041e0f588f680270a8c1a281d705f61dba004c6130c2a01d427185750022) (ReplayFast.packedGroup 6 0xc62042c7f500d202744c7407786421f82034ca150fe9015e02b856680cb1fd421c878680c709b44ba405f8bee22ec0ed87f280af15a449f85290b9e0d640914049812a0fea01cc05700aa0a8c20c4035806a0c24225844f06f900d636586c70cd21d04224861e80071f7401c827100be079c01a80490362000c0da8213042a06ec478863106ca22840e9831f07e609fa001c2710fba017c0f38049006a078c01c8003055206c41278087110a0c7c3df831d0fea0c8445286070c620d9445080c9112e143c26d4049806a09c431988f0806b1f7407a8003007209c402f8035110a079c3d0806300ca14ac024806900ee25340d3814f09160fd203bc0690a5625341b2808b029d01263d0803500ca14ac44281e305c60b740e980490dca100403b8009034e1c9422c4077827a2292032c80f03961df442e88970bd203644528327064a0c543df87f5147202c40d2860d13361acc0be806480b3015c02c4065816217a40d2899b0d7222cc35d86570d661b1c14f84b10a1e09cc05781870a960eec105830b061208e419a8a370249018e3ee80f5000600e4138805f006a2214281842e806b018c54d8063114a1e8440781e70c66181c05c81b106ca074c1a780c907e628e444b829f0962143c1bf8035030e11dc0db87f4806b225c1bf850f053e00d452c89ea80c72514204880f03ce1e84042832701be0c943fa806300ee01a2031c0b9062a28e419287f501360c9c3df840903ce01dc0a783650116018c09f80fb112e15a40e0886f0566019207dc46d034a266c35d86ff12bd026e14f850b0a56225c258837f030d01de18a8a39064e1efc3be885d066a074c03b8141112e14ac0d38569029e21b41e089290245021603881e7010a0cd407d408591421624407829f128a1e8405c81c903ce072c3be885d0136225c004851301f60b8c16e81d300ee0c9c19287bf0fea02140c481a30322101436586fb0e4613d425785c50bbe105c201837707a103ee281806982de0e5c1b2405f8fba00e413880f5000601a407d8885101e055c484810704ca074c3d0811d066a0d3c51c83250fea01dc02f8085901e0a7c3be885d05861acc35d83270d8e1efc20c8057070200f4324405f8fba000c01c827100d2203c07d888501ea055c484810704ca1e8408e81451142144c19a834f14721624306829f03a601dc0e482cd0efa21740c4821b010a022419287f50346064428183270f7e1064365868f0df61d4431784930326017c22e85c50d0d017e391866909ea0fdc1fc864503ba1c2402f849881372284407809b0b6d05161a78a39053e074c0a288970962143c1bf81870b6d0476407834f14720a7c0e988a5027a225c258850f06fe035c0c481eb0439016602c820a820f01a407d880f01ea055c44287dd04e200e400185db053617642ee82b3055e0ac43d98a3914c2161c285810703a60b940b181eb10de14ac2768a9b0aca0c9c1b2813f02e6047424d845a83d7142c44b84b106fe061c3fa8325114a00d423b81b786461efa0c3c1a501ad041e3d9829b030e270444b81890962041a01ac60b0a161df442e88970a6212c430d837f0b32134c4f580d707ee0fe42a485550069058e1b284430951041e1bf80d681f701a43ee82710072000c07a87a1019a22940b182e5036e093c15982b10f6603ec2c3810706ca12340b9843a836f1e840b1880f114a01dc20487a10efa21740f58897096217a428785ff15060b9c51c829b0f6606dc4e080270fea0624083845d06ca116418681470a6602c416180d702821aec1bd83470692195c2fd82f683d705bc0a28502830f0acc3d9886f138105be0b7836482c72294407877d10ba0cd40e9834f00ee28e42178503064e1efc19287f50282225c0a2c52b0ad20e8c2d5414181620a7c25885e9034a143c16180af041e1aca09ec6330c622284064c52b07e616a42d5853b04d501a609e82a90fba00e407a821b00d20b2c04380c9003623dc06e406984e21f7401c80f50bfe001c0078321043a0aa4541812f06aa0c7418f87bf028226ec11782cb00d20ff406e41418fea2294303850b112e136c06cc885019b18cc2174069898e1e542ef403980061f74138806906ae0334149806901b2174c2ee82df114200e42168637091103661ab89b6810f0514509400384e204242cc814b0fba07ac07a8141010e000c44b857b02c6036447b83fd030e11642be83c50e22041c17582e7049e10ac1aa85950a12131414480231381061e06c814b03d60fb43d982e1020e009c53441078f661c3c01185ca81b307ac0348357019b03ec17240038fba03d40848141050a052c0f58087112e058c001810705520c14509832106aa0364066837307fa13140c384f10a8208ba083c1410fea021c3d08a99112e203c0d28107060a1764170862680071f7407a8087112e058c084814b05060c1445785dd05661ecc001802308460b863b88a98850706243ee80f5010e04240a087f50f420a0c083c2851472183419a88970a2e15443be885d101e0a7c2f48a99020e1acc35c86c71166050c184854509b20c9c1bd838304161efa083c80f0bd20a7c16180b10849021e0f586290a42041c0e9886f010d058e07a87dd021205043fa82851472058c407828386422a620c0c6bb0d721bfc45988f882c722142f3829f034a055c47d824c82830c9454c413d91ee)) (q (ReplayFast.packedGroup 6 0x173c1d787490e76001c18d41eb80ae264a0c9c193091201b20f4c49b0325078e2c888dc827b164c0f48658825b0fbc17c411f853a262411d4087817211dc043841280af10d4319805681fb108427540e18aae0dfc2f180b9034a02d417885c90b8a1fac4f940b5834a155c38086fd0d7a22cc05a89f280af10d40708431023e015c07e8a710fad03f60708431023e015c2cc806100de10e43cd832701fa1ee208fc0e1023e226207ec11d064204f4045c197011503862cc806100de04b407e80e114e21f7a070c1eb01fa1664030806f03c61664030806f023a02e428284b10b32018403781a50bee180c45d850b06fe085c0b9871b01c21bfc18989610f4907ae07e843914e21e1207ec59900c201bc21c80fd0f460c9c282811d0f06066c0f584310f2d07ae10b871b0dfe0c844b1813c83cf0c8441340fd8b32018403781e7027a03f4190831f0f8103f62cc806100de079c09e81210bee10c430180fd0642287a0f3c59900c201bc19f812d886204b20f1c321027903ee05f80fa83bb29c400141d18a561292055c3f9015610520c6c02f0319073e3188138831b01840c641c78c621f7a0c6c06f031a0cf2032c23100c906e6118833880bf06e402f41c18ff6017a02ec23100b906de125805e836b08c42c0405b8462016a0d5c231066506662b1805e83070a3402f417f836a017a020c041140104d638f820904de075407a8236820b075c02384ad02fe035439e8199030609d41378645020a07c2054c0a9133102f646f861e8147228405180bd086a0d4c09a8321101904d60db81c1026a225421a80db114606ac4b04135836e04d40e040fb8bd6182c23b84130e021bec35e874701f6266a0e0c7bd074a10d20ddc32300bd06de2188140835318cc1d741958872228207dc0fb099e1a0209ac8a108721e7c2fb883900c21f6c18087db1142212c0ca88a3026a02f20cac0bf08721e7c23a867912de10d207dc6fb0e8e1bdc0ca81a90bd60724305829f0d021b742a4855501f506ae030884b026a225438086bd0bd602c418a8a391336069408e413591420c9402f813902aa17dc41c81350fb504e621a88a0826f04e409b419d813220120c6c32b00bd061e21a87a082f714ac0914173853e061a0b1c67501f1057e2b6805e82bb18e40d3848501210506096888281470184037400183ae142c2e1800100eb146444b402f863a017a011c0610642213200cc5e1147d00060a0861d1536050403a81d703f607fc0ae80011472181c030884d0a1600bc00c8885061e203c14e893b11561d1c34080a2803312f423f83ff00320e2c27580230845006630c801881470c4c3df402f9472142c2a18619074e12f431d82fd0246009c00cc2b5070900060a0860700ea11140eb84bd10ba08040fe81fb03fe142c0e7802f05460d140af87410e9622fc36386bd0d26247425080e3101e231c02f8309021a024c0b182450a8603e431d82fd00020ddc4d08019055a101c05280a282bf05740a0860700ea075c030884d0a16072c0af416f887a1e820b1c34500c2213442e8039063e1efa0afc3a7097a17b424d85010b2610bc0d888850246178c2a1859d03a2187a0aec633028301d41d983a703ae12f428588a50282069c2b48459024501d628581d70396057403a41418a36228203ac0750c6601d4030884d0a16075c452800902be22840d3818b0281057e31b807583ae057c28d8061109a142c450887302c61d841f785ab00da01d431d83c3038d058e25e83a90245057e28581d70396057628d88a110e618ec1c385ed09850226463805e80cf0fd41d18067011224640fa407f896e14e203dc07f00f5053e09e880e828b0a8c1a28922827b076c406850504c610e43c481db101a058c29787c5029e2024258850f0bde01843fe8763086220140ae87210cf204f402f81450b0a13d419187a912de25840fc86fd1166085a09ec4390f12076c40681630a5e1f140a7880900c21ff4319819b027a20420a2c14f1012143c0ed880d086220141bf81630a5e1f1421c8789008e1d8c03087fd02ba1b841cf83df051e169c2b8814482bb1be40af896102b9058e0b184390f11058e21a81db101a01843fe89d70ff2053c40485f7086222ec40287c514ee271c023817b02bb066c2bc414f83b6047c40641458c6620420a0c327091d04fe147805e827b085c38d86ff12c20c9c3d441258622017a08ec32500bd04260588996820f152c2ac82a081f70fe41fb83d481eb096c0ae40df82122092064c60d0612050c105408d811a0fd204ac095064e210a057c2b9140e1e8204ec2b9013729e43d04095812a0ebc193884c812b0c9c14040858006209203bc1a509b101a634c81f080cb12f427584ed0a3a15fa02fc05f0fee18cc034405f874201dc193806500be1f0c04287ab00d21e9c045c1550991017e02f87f4810f1c0435e8464810b1fd41128077010a0c9c3d387c30fc6021c03280b100121fd403487e7008e12ac33b867d117e194c335808b0ba212f40c580950fe6146c1f3894b073e0e441bb84ff09d5025600489fd0ce2107c31c408b808e0a740e482fb099614540eb824712820b5c06a8251031206340ce81ab04c20fa43f889b0810f0a7403280b103920bec03487f50fce1d7c285851f0a52075c3f9804709560b5c33b867d01d2039c45f8653048e250413080d504a2) (ReplayFast.packedGroup 6 0x1c402b83b301de026c089810c81df0f241d9855f020e066408d821b00e203bc10c411b88ba01c402b8019914a225c0a780190e3209e2089c219085e1242086c1530f41041e04881070a4a12742d4410781220a4c10d404f8b52088c1f9804e820b02440fb80570005004e25e8012812310dc04840ef887a1242048c07100ae02441d9845508a603bc50387dd06060bec4268825055200bc0dc85ff020a177c25e84e1013a04bc4db81f300da09a40ff836481df015c3d0409d83a60d541b083f30b2e16a2048c057079201c43b0809109221e8402b8a070fba015c18182191099024629e81990a7e157c02b80af08ba01c42cc88a5112e053c3ee813506060bec4268825061e28e430583d7083a004a025c1b5005d0046008811b01dd00ee143817a8013002412e4027808a09d40ac40098012012c03880570b32072442e877d112e17a418a811d04c228e40d2829f0076142c03a87dd01be0a4c2a78459013a02441d386150c4e150c08382c3014a24dc1c7801f004e088a083c445068a183435986b90d8e1d343558145061200e40a1822b044e04340898111048a0d9c1da84930c5e28241f1846f0779024602b854f08b20c5451c834505260a7c306811d034a09842f4877d10ba072403881850ec202442d283b7077e161421180a505861acc35c86c70e9a05141848039028618bc11582270226045410583d306ce13ba01dc0570096002444b803b04c20474038859901be022c1ec409d8bae0ffc20e81850c4d00ee18a8a39053e04740d282610bd2015c3be885d00e20b3401d81a108660272046c3450c1a1b1c3a68145028618bc1158227011900ee1a2860d0d661aec35c86c71166051418481430462089c0898111022a0d9c26c8559046a0534083803b02b102363208258801301c4004815d0ad214740c58591011909ae0d285b484bb0c840a741eb817e0982025c3210095024629289528097053c02b888500ae02444998897023a01c413089630e021af405f81a50095076e2368260820f097417b81071405067e0cf892107c906ae0238a0b12b101be0ed806e824304840d540dd8242037202ec12100b904ae09581ea84c7120c0f54261864e07aa061c0c303d500d63048034801b178c006422f8bd608ba063c5f3018d096e2f1844684a30bd414c40b58bca02d2104c5b10411057602b815c843f14ac10f424f817e11d20d7ca31035d092e30c82b684770c0411d41778bc605da123c0570ae5069e02b887282f309540bc418580ae15ba0a9c153030906360c68204828305040d74185875a21320adc77d00ae1de209ac7a100ae1e7a093c85d00ae2162069c0571149016614f81c900ae01c40fb885d0efa1e8405780b102aa08ec35986bb0d721b1c0ad86570ca622cc02c81a7112e144425885e90e56183c2ac8041026a150c0c2862708c2181406982f680b321743be845d08b2049c094853300b102e60d28985118a006204ac0b1017202540f5423b81620b4211cc14f104a29e44584237854600e425d8418811b02342d1420580c200bc426420391e2053a0b1c1d306c20fcc2d540eb85460d1430385f100021b14367869302ce0b6c01c830905f6080c102811501260444122816301d508be0b387270f0108b61ed81ea845322fc348402985f622fc4d480288213053c503810884330c7c0f540759526015c03a4189831212820bac1a502ea26120eec31303d5035e02b80d7030310dc3d040e18bc211cc2aa861e81af0dfc02b8071114a0384030833f109a000c4128087037501c602b85990c3a01c42228481034e086c1ae811d10ba225c06b81070eaa18fa06bc0710902086c1908437030e053c06b8057085e055c08e81a7112e0694442890906fe265c0c086bb0d721bfc459820909b905ee2c985a481af015c057830103b9032e114822b07a901c602b827100ae01c4285856f01960a4c2d583ef0ec20f742a7822d0a1e035c44b40cb80ae01c43ee851500ea01c42858057034e032c0c5843b0ce101c6193807103d5034e1a480d281af15841d484bf02f501c606b807083131acc363814481af08bc2b086130642053c21b8187053e08b402b8885017e2424313811d08ba062406b889683130a7c05f81c900ae1df442e8533097e062416186b30d761ae432b86ff0ca60d0c24b8413082a0ddc2e2892f0c7214ac3ee80af008204d410c418980ae06240cb89050fb9035e0d280d6845f015c3b08487064e069c08e8315064207ac44b8a39029e069414f822f087a221405f80d6845f0c5451c832703d60c84243811d076e0d740a781870162015c0d388970bd20a7c1178151008626344bc80af03bb077453c422f80ae069c44b814f034a17a414f80b105861ae445982310d661b1c306877d10ba18742cc80d3069208ba118c4b30a96135a117c60d01a60d1c14587570c7d034e1838309044e034a0fec32703fa22c200ec5db003a26ba112c5db09ce0e24091421b80ae09c210bc7dd0427015c05141c784261f7402b80a30642071a10ac06d0581084e03087ca841f0cdc16542098b8a133420b40d786fe17a416180d70d76171437f8a84840302fc4cb419580ae11040ca41bb837607aa0ffc4a70b5107f605881ea83f709dc0cb855282d305a40f5c1eb0f7d041615587d08153011c17d80a9020907ae0f5843483f314b42fe883913ae))) (q (q (ReplayFast.packedGroup 6 0x2bc08486b30d7222ac45f86530d5622cc3a388510c3e119c23c8075008e063c3958077041a1cdc1b3825704de1a6417b81e102920d3409b80e9021e04ea020c061085222840a7800d0032012431980590c0e1874025804d01520a740208220809b052c026834f02410166303804b13020f5c38e847108ee1af4442823b02dd012600c8607009600340a78085053a0364020c557017e1a0446289f28033084c00c80d7029e003402581a500c210a4450888500120c5451c804108660162020c14f01ae01842148019062a28e414f860d0096228400484b1110a01c400685e902b6049c0428003068a10cc09a809b016207f40aa86a10d661aec363840f0cae051401c8309045604a408a846f0092095a00cc0d70426012c4508071029e00340308429017a0022006c08d012600340d48140801b024c0a7808d009600640fb815b024e018421488850c6605a403a843d026a02bc03182cd016a02b42f48557001a011c0d2819f11960e0c1bd86b30d72194c4598041041a1cdc198872b031e09bc2e282bf00e629bc22580e5014e025a05ac5570c1e02b614f822c80c704d402381f7029e02bc2ab81a50bd2072409380a9023e269c0cf86b30d720e0c45f865300821cdc031835e8127053c04686070096155c00c85e902b6018421481dd147201d41bf83e50e261c7438b86bd0e8e299c070861f015a0304205846306da103a046c0610852098406b4019829e01842148213010a000c06f80d701e600644428093011a08b2049c43d013502361a2829d0096069449d80b902ea06244de86b30896089c45f86c7047e247434b809302621bb200cc061085203cc0b480a3029e037c06b86070096155c1098085053a085c14985e902b6049c1b281dd066a28e400c808d0e261c7438b86c70d7a1d1c491814313e6038430f822b015a030423183d4811b012c030842902d20dfc14981dd14720d9419a86070aae0a740d285e90392056c09384dd096612d405a80ad01821914342808d0e82038430f846304ad0236363808d061204cc22640b5834a17a41bf855709ba01dc05a82088033012c1bf814f034a17a40e484b10032143c162840b02e503ce06f80ef8c66035a06fc06104c210a206bc8a500ae228a069c2a30682046205ec1a50bd211b413585c9082102a64128057104502763ee88a10056053a048c5e1016611dc1bf80bc80d30c1c184822702f20444034406f80c201ae037884c809b085409080f3122d012e44b843500ae05aa01bc195114900d6090805d00d60fcc148400d834a16fa003c07100ae229400681a7112e1784123804d0a8611742cc8271000e053c0d280b9003216fc28c80de801b015c1388035000e225c006814e806b015c03888a5009a150c22e815f034e11fc1318885006a001c0a740358bc602fc00988ab0e8e267a009c8b105a20212006c05708fe035c4424007886e001c2f782b9009a0f242a1845d00e2015c2cc800d033a11fc009809d0c0e1df40d38135112e1d8400182470bc212c42878533104a0c3c30f8a390e821d1c1a282a3117e1b1c38b82d5028600d426a80e706cd004e02b88a500ae181c0d3889707ae091a006c0070bde004c026854308ba01c402b8599006e057c0258091114a21743be81a7026a1f742f1860704c6011c059800d123e187c36087210cf21a7c2e283f90e8e02a408181ab13fe209401685ff04a60a52048c2930a5606f418b88d7009d012e01b855f000e142c28a800700260f2402b87dd00060a4c0ff8112806f001c02b80370a1e225a01bc54308ba01c402b88a5112e181c5224007879201c42178007076600da003c0070a3a01c41e4804a80cb015c2cc81350fba28e4059873e806f124410c400781a610bc04c801308ba01c402b849d0b5204fc00388a50c0e1f7444b807514a1001e009849d0b5204fc069842f079201c42af84bd0122019439d8025000e284c16580370ba61402048c3c90026157c24e85a900da10bc03881c50366024410c849104be0b1c164801081230f24038809104c6069a048c4bd0922024422a85ed141d034e2178013079201c4149821909220ecc017811b036a04bc1118065003e013a04ec07101a5003637c87430019024606e825f03660922009c05704e2015c0098825079214ec3b0847f0132098c048845d03020c3c51c854300e2015c452860b0166178c30f87470df61d2c32d87410d8e1df442e8345016e08da009c07100ae02441e4853b0ec2114c22a81b50b360aa4009821b0b2e027413482648123015c102404d81de02441e4853b009a015c3b0845500ae14ec3b0859b0b3e01c408d821d04d2088c2cb8271035a13f427d802f036a0194507801f06a10136077859d0b3e14ec2cd810501220f2403880570136041c160876104c60534148804d036e088c0da81bf00b905360a780570efa217403888a500d610f4090815f1472221444b80fb86fe03ea077c057020a03bc086c4370135041e41288a7109903be03883c9012203bc08d810d020e086c01781b50a5604be21e856b018a04ba083c07107920244077811b021a041c0c185a1036a087c06284c109d610f41c6412f89821cea08dc1bd036a05fa086c0ef020e041404883c900e2015c08682930226129c2d4852b0095044e149807106ca00bc0da852b037a0b640278267000e07d2077c1050792) (ReplayFast.packedGroup 6 0x53c42e877d129a25142f7811d04c2076c18a80bf14720a7c306803f003e00cc00183b1032e266c35986bb0d8e1c7c24a81710dfe02ac209841506f20e042e280cb0c8a14dc0138307022203d40f8401f80020c5451c8261104a00ec3ee8aa3003d00fe204844280472214219894d007e0b343d0814f0046021201fc001129a053c01f877d10ba20943ee829d1546098418a811d1472065c1a289a90d821b0c454868f0ca60b444a080bb008a106201fc63700770004051806300c2043c14985ab0782019a011c2610116047200fc1d7045d0046000869b0dc500261348596800f1e8400182388003035c004802304e222944a6801f153a00040a5800901a203c4154816d018202f41f98163000e0044072401f914a2a740048001005e08644a6800303ee052c05e801f011202b402888f703de06c407b83f3052e023c079805c803f002400080490182284c05380250119002600080030076007c0048071007e07dc04e8180807f0984138400984e2053c00080030076065c00f80491212221442e877d0012228413b831514720a7c01f80bf08da266c35986bb0d721b1c37f86ab092e08f40558415082607ec2e283810196090c120830b0a8e0154088820b07260734330403f84c2007a01dc271023a007e138894d029e229400f843706ba0004001819703ee0124442885d0efa0b343d08157015e011c337893d0d661aec35c86c70cfe1bfc32986ab0356040c0bb811301c6228405e8607002a00e401f8207066a0d3c01d8a390ab60a7c1dc401588ee005439980f90cea03b201fc00100061df40248039040e072c177803b0f66150c084403b8486091412a807906d500e61378328803f007c138403589ee058200fc049114a030431888a1017a0242008c3cf065d000604b827100020c8421b87a1012e000413880711142098408e88250092221442e877d029e026c14e84650d661ae4363865302260c5451c83450c1a08bc01c806902a2010c1f5827b0101000602d88a504e200d454c83a7009222143d0801f147200443ee882505f6000445286070bc621743be80970182228405e806b016a150c01d84770166096c032861f0bda126c20186c10cf21b84071874b085a25640758391007d00ee000821904e100d631880970092030445080bd01ca02d403a803b07de03cc1e181b10325007e138830f000100460008271114a007c54e4001914a053c008803514721f7402d8825068a0bcc14e86070be20124442885d0f42055c4fc86110d661aec07480e7117e1b1c33f866d0dfe1adc0b38309000225640bb803f06d2199c36d89ff0dd900fe01f807b03d900d604b8437029e20943ee82f3053a09c40248885006a07741fb868280b7025c21b4035829e09c441287dd05e60a743038049110a21743be87a102ae119409281dd0d661aec4558477117e19fc37f87470d0215342ad82a1016e1a0c4ff832d078d0046452863104e2025c01a810d002100d6066809711420a4c079876101ca078a008c09704e22284066829301e601240608011000e02d2008c5ed04e2028451c83b3029e025c450809f019a0a4c07980db03ee03ec070803505820364041835b0186016c00840e1904a0d14024888510ba1df404b87a103d2119430883df0d661aec07188bf0d8e19b424d8403085a05140a18391044e077c1c0803d073102862f688a5029e2284066882500922214060824b01c2020c04687a106ee021c0ee401f809a0304066808d00920a4c053801f0171027e06680490182024201ac29301e60b0406c8034807f0e0401f409782362532041c293019a03640f2809680b7028404f812b0216020c02d40f18f6603c2024c431085e012408dc2710012140a031c0630145044e0cb8a2a801b1304006410f85a6003200ec01d00190426112800c820f07e4006410583a2003207ec20f001903ee09e800c81e704b400640ef81fa0032072c1a700190386437800c81bf087c00640db82ca0032062c0c5001903662b5800c81a3034400640d78ace0032066c5210019030625e800c817b147400640b9862e003202fc05f001902d6091800c815b268400640a78e76003204bc27d0019024e16c800c81230704006408d89d60032044c1c5001901de0d9800c80eb139c006407389da0032035c0890019018e295800c80c315a4006404d837a0032024c0cd11490036006806f023a012201fc03f0735012e31b80d68093012c06b86370091012e3198049801a10bc024804b035e221a025c049085e070a024c06100d60034024811d0755012606d806100d60034024800d031a053c3be885d0096013403180fb1471018e0068061024a01aa026c061009a01aa02cc02f029d013600681ba809304744524019853206ea006c019086a003400c842e801b0034318806100d6229412e800d0096221402485b90e3a1af431b819b114a24cc030806b067e061c02680bf0402266c55186e914710136030826100d50126452806100d60c84030806b010a24cc442800d0096053c0d2824d053a1c7435e81eb0585006631b800d801a006409c400d80ae00344428019085d003602680490c0e012c2ab809104360864006404d80ae1e8400c843680930184214800d00830c8406b401981de01842148321001b084c00c86070096155c0a7800d034a17a40ad8127009207dc02c8041026a)) (q (ReplayFast.packedGroup 5 0x2a740008003000a0c3c51c82cd010a1e84023851510ba1df400382a9005e17fc0048a13014a004c442800f002e006c0108025002226dc17382e900da072c0718365028e03fc33b817100150046006800503a60d841b180ce8017000438f86c708ee178c00280031426029401786070bde0044005861f123e1d1c2e286fb09ea104c2c5862d06f20322008c0010e3e1b1c30385ef000600bc2a1855b0a9a01cc10584af09ea18b431580c90b920a9c22883d4801f0014001800914260b3404281f701ba003c0084013885e003600186330642012a004c005059a02140fb800300ee022400880ac800b00140048003057206541014009800a000c0f380010012000c15c800d03ae18dc0c3805905f609dc06a80290d3900360028003038e0134006810711e1003631b8009800a010400140058c6218cc21b8004800f08640014005800a000c0548135000e0c3c0064007805e000a002c0050c62001a002c6310c66000c05181c7009a018c0828093052602e4004804f000a006c00e80fc80130024000400d80020bec0eb8a390d220d1436086c3018e1a3c329814504660352003c0010006071c062804d0146018c06f800d011a029c1a882ab01dd000e00184350c6e084c001c01f086e053c00f87a1000e000c00988a500e20474130802b1141004e000847d0f42001c0018047029e0c0428a82cd10ba00640588027110a093c33c81ab0206008c0cb8013002a1aec37f81768047000402383010162093c33c8023020606ac39084770e660b340e48125147200b40ec858d03aa00c200cc0010f42000c023814f060214543be801f06ba10bc44281570376065c2c7893d0d761ae433f8653035600e410840078f42053c00f835d104a026c00388a500e20474130809511420c5451c8019085e242200cc001068a18342898589053a072442e877d00261a8435986bb115603a407386c70e9a19b403f8309028618bc08a849905761c241f082ff0c89001e00087a1000e1f74023847d013620940a788bd024a006451c82290d65001e318800108fa181c0a78825053a026c3d0885d0146001c12880b10d661aec45588bf0cfe1bfc3a38027110a021c34081770202008c1bb838106f2017c08c854d06960af2013c01f085d001e0fb847d0c0e053c412829d01361e840e4885d0efa007c1ae81bb085e22140ab84650d661aec35c88bf0d8e1bfc355817703ba28e41a2891d000e1ca4184814301ce045c01a86430d12014c03e81a301f20912011c1511409001e000814f010a0a74001809b0f4221743be8007054a263435980e7008600f445f80d302321914167819102f9007e31b80010046) (ReplayFast.packedGroup 1 0xde000c1908005000200da002c00d030e000c0098099064200040028007114a18044eb40018002003421b4001801a000402b81ce8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h36 h60 h63 h64 h92 h94 h100 h107 h108 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u121 Z2100 121),(R u108 Z3086 108)⟩,⟨⟨Z360,Z4135,Z360,Z360⟩,Z1205,Z2358,Z3441⟩,⟨(R Z569 u44 44),Z1408,Z2642,Z3715⟩,⟨(R u65 Z847 65),(R u36 Z1727 36),Z2804,Z3936⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4045,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1021 u92 92),(R u108 Z2158 108),Z3192⟩,⟨⟨(R u65 Z430 65),(R Z4162 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1245 57),Z2435,Z3510⟩,⟨Z652,(R u94 Z1539 94),Z2677,Z3786⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),Z2898,(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z158,Z4069,Z158,Z158⟩,(R Z1097 u30 30),(R u108 Z2268 108),Z3319⟩,⟨Z460,Z1312,(R u121 Z2523 121),Z3574⟩,⟨(R u71 Z739 71),Z1564,(R u101 Z2746 101),Z3873⟩,⟨Z908,(R u101 Z1933 101),(R u57 Z2924 57),Z3978⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4100,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),Z2333,Z3385⟩,⟨Z492,Z1384,Z2568,Z3653⟩,⟨Z782,(R u94 Z1634 94),Z2781,Z3902⟩,⟨Z943,(R u36 Z2023 36),(R u57 Z2951 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z367 71),Z4147,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,Z2369,Z3449⟩,⟨Z577,(R Z1470 u30 30),Z2646,Z3753⟩,⟨Z864,Z1757,(R u63 Z2811 63),Z3942⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z1028,(R u108 (R u107 Z2203 107) 108),(R u64 (R u63 Z3218 63) 64)⟩,⟨Z444,(R u121 Z1265 121),(R u108 Z2474 108),Z3530⟩,⟨(R Z678 u30 30),(R u94 Z1543 94),Z2684,Z3816⟩,⟨Z884,(R u101 Z1892 101),(R Z2910 u128 128),Z3962⟩⟩,⟨⟨⟨Z179,Z4074,Z179,Z179⟩,(R u94 Z1119 94),(R u37 Z2281 37),Z3327⟩,⟨Z472,(R u94 Z1331 94),Z2537,Z3591⟩,⟨Z759,(R u63 Z1569 63),Z2758,Z3877⟩,⟨Z915,(R u101 Z1939 101),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2340,Z3395⟩,⟨Z499,(R Z1390 u92 92),(R Z2589 u122 122),Z3663⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),Z2790,Z3909⟩,⟨Z950,(R u36 Z2029 36),(R u57 Z2955 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,Z996,(R Z2138 u44 44),(R u57 Z3124 57)⟩,⟨⟨Z387,Z4151,Z387,Z387⟩,Z1225,Z2380,Z3469⟩,⟨Z602,(R u94 Z1528 94),Z2651,Z3767⟩,⟨Z869,Z1765,Z2833,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R u108 (R u107 Z2252 107) 108),(R u64 (R u63 Z3266 63) 64)⟩,⟨Z452,(R u121 Z1276 121),(R u57 Z2490 57),Z3545⟩,⟨(R u7 Z716 7),(R u94 Z1547 94),(R Z2694 u100 100),Z3830⟩,⟨Z897,(R u101 Z1899 101),(R u57 Z2916 57),Z3967⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4086,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u7 Z1137 7),Z2299,Z3334⟩,⟨Z480,Z1362,Z2553,Z3613⟩,⟨Z769,Z1581,Z2766,Z3882⟩,⟨Z921,(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121),Z3989⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4124,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,Z2345,Z3425⟩,⟨Z522,Z1395,Z2594,Z3670⟩,⟨Z805,(R u101 (R u65 Z1698 65) 101),Z2794,Z3922⟩,⟨Z964,Z2053,(R u63 (R u57 Z3012 57) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨Z61,Z4039,Z61,Z61⟩,Z1012,Z2142,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z415 65),Z4156,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1229,(R Z2404 u43 43),Z3501⟩,⟨(R Z625 u5 5),(R u94 Z1535 94),(R u36 Z2663 36),Z3780⟩,⟨Z876,(R (R u36 Z1840 36) u44 44),Z2859,Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4063,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1086,(R u108 (R u107 Z2259 107) 108),(R u64 (R u63 Z3273 63) 64)⟩,⟨Z456,Z1288,(R u57 Z2503 57),Z3568⟩,⟨(R u7 Z725 7),(R u63 Z1557 63),Z2722,Z3854⟩,⟨Z903,(R u37 Z1910 37),(R u57 Z2920 57),Z3974⟩⟩,⟨⟨⟨Z267,Z4095,Z267,Z267⟩,(R u7 Z1148 7),(R u101 Z2316 101),Z3338⟩,⟨Z486,Z1366,Z2564,Z3620⟩,⟨Z773,(R Z1603 u127 127),Z2772,Z3896⟩,⟨Z932,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),Z3994⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4128,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1196,Z2349,Z3433⟩,⟨(R u107 Z535 107),Z1400,Z2630,Z3708⟩,⟨(R u1 Z823 1),(R u36 Z1723 36),Z2799,Z3931⟩,⟨Z972,(R u57 Z2074 57),(R u121 Z3029 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R u121 (R u107 Z2102 107) 121),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4136,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1213,Z2359,Z3443⟩,⟨(R Z570 u44 44),Z1411,Z2643,Z3733⟩,⟨(R u65 Z849 65),(R u36 Z1728 36),Z2805,Z3939⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1022 u92 92),(R Z2168 u122 122),(R u94 Z3193 94)⟩,⟨⟨Z436,Z4163,Z436,Z436⟩,(R u57 Z1248 57),(R u64 Z2438 64),Z3512⟩,⟨Z654,(R u94 Z1540 94),Z2678,Z3787⟩,⟨Z881,(R u101 Z1889 101),(R Z2906 u128 128),Z3958⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4070,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1098 u30 30),(R u108 (R Z2275 u100 100) 108),Z3321⟩,⟨Z467,(R Z1313 u30 30),(R u121 Z2525 121),Z3577⟩,⟨(R u71 Z745 71),Z1565,Z2753,Z3874⟩,⟨Z909,(R u101 Z1936 101),(R u57 Z2925 57),Z3980⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),Z2335,Z3386⟩,⟨Z493,Z1385,Z2580,Z3656⟩,⟨Z790,(R u94 Z1635 94),Z2783,Z3903⟩,⟨Z945,Z2025,(R u57 Z2952 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,Z2124,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,Z2372,Z3456⟩,⟨(R Z593 u92 92),(R Z1472 u30 30),Z2647,Z3754⟩,⟨Z865,Z1758,(R u63 Z2817 63),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u108 (R u107 Z2205 107) 108),(R u64 (R u63 Z3219 63) 64)⟩,⟨Z447,(R u121 Z1270 121),Z2476,Z3531⟩,⟨Z700,(R u94 Z1544 94),Z2686,Z3820⟩,⟨Z891,(R u101 Z1895 101),(R Z2911 u128 128),Z3963⟩⟩,⟨⟨⟨Z181,Z4075,Z181,Z181⟩,(R u94 Z1122 94),(R u37 Z2285 37),Z3328⟩,⟨Z473,(R (R Z1338 u92 92) u122 122),Z2541,Z3593⟩,⟨Z761,(R u63 Z1571 63),Z2760,Z3879⟩,⟨Z917,(R u101 Z1941 101),(R u57 Z2929 57),Z3984⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2341,Z3397⟩,⟨(R Z515 u43 43),(R Z1391 u92 92),(R Z2591 u122 122),Z3665⟩,⟨Z801,(R u37 (R u1 Z1677 1) 37),Z2791,Z3910⟩,⟨Z952,(R u36 Z2030 36),(R u57 Z2956 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R Z2139 u44 44),(R u121 Z3136 121)⟩,⟨⟨(R u1 Z398 1),Z4153,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1226,Z2382,Z3477⟩,⟨Z605,(R u94 Z1529 94),(R u36 Z2653 36),Z3775⟩,⟨Z871,(R Z1791 u43 43),Z2839,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1077,(R u108 (R u107 Z2253 107) 108),(R u64 (R u63 Z3267 63) 64)⟩,⟨Z453,(R u121 Z1277 121),(R u57 Z2493 57),Z3563⟩,⟨(R u7 Z720 7),(R u94 Z1551 94),Z2700,Z3833⟩,⟨Z899,(R u101 Z1901 101),(R u57 Z2917 57),Z3970⟩⟩,⟨⟨⟨Z259,Z4089,Z259,Z259⟩,(R u7 Z1139 7),(R u101 Z2307 101),Z3335⟩,⟨Z481,Z1363,Z2560,Z3614⟩,⟨Z770,Z1582,Z2769,Z3886⟩,⟨Z922,(R u37 (R u7 Z1973 7) 37),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1193,Z2346,Z3427⟩,⟨Z525,Z1396,Z2615,Z3675⟩,⟨Z806,(R u101 (R u65 Z1703 65) 101),Z2795,Z3925⟩,⟨Z966,Z2057,(R u57 Z3014 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1017 u92 92),(R Z2143 u44 44),(R Z3155 u127 127)⟩,⟨⟨(R u65 Z422 65),Z4158,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1235,(R u107 Z2409 107),Z3505⟩,⟨Z638,(R u94 Z1536 94),(R u36 Z2666 36),Z3782⟩,⟨Z877,(R (R u36 Z1842 36) u44 44),Z2886,Z3954⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4065,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1088,(R u108 Z2261 108),(R u64 (R u63 Z3274 63) 64)⟩,⟨Z457,(R Z1309 u30 30),Z2511,Z3569⟩,⟨Z728,(R u63 Z1560 63),(R u101 Z2729 101),Z3861⟩,⟨Z904,(R u37 Z1911 37),(R u57 Z2921 57),Z3975⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4096,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1149 7),Z2325,Z3339⟩,⟨Z487,Z1367,Z2565,Z3644⟩,⟨Z775,(R Z1605 u127 127),Z2773,Z3898⟩,⟨Z935,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z3995⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4129,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1198,Z2351,Z3434⟩,⟨(R u107 Z538 107),Z1402,Z2633,Z3710⟩,⟨(R u1 Z827 1),(R u36 Z1724 36),Z2801,Z3932⟩,⟨Z974,(R Z2086 u43 43),(R u121 (R u107 Z3039 107) 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z988,(R u121 (R u107 Z2106 107) 121),Z3105⟩,⟨⟨(R u71 Z365 71),(R Z4137 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1215,Z2361,Z3445⟩,⟨(R Z571 u44 44),Z1447,Z2644,Z3746⟩,⟨(R u65 Z853 65),Z1732,Z2806,Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4047 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u108 (R u107 Z2200 107) 108),(R u94 Z3194 94)⟩,⟨⟨Z440,(R Z4165 u60 60),Z440,Z440⟩,(R u57 Z1253 57),(R u64 Z2451 64),Z3514⟩,⟨(R Z673 u30 30),(R u94 Z1541 94),Z2680,Z3803⟩,⟨Z882,(R u101 Z1890 101),(R Z2907 u128 128),Z3960⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4072,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1102 u30 30),Z2276,Z3322⟩,⟨Z469,(R Z1314 u30 30),(R u121 Z2529 121),Z3579⟩,⟨(R u71 Z748 71),(R u63 Z1566 63),Z2754,Z3875⟩,⟨Z910,(R u101 Z1937 101),(R u57 Z2926 57),Z3981⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4115,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2336,Z3388⟩,⟨Z494,(R Z1388 u92 92),Z2583,Z3658⟩,⟨Z794,(R (R Z1657 u92 92) u128 128),Z2784,Z3904⟩,⟨Z947,Z2026,(R u57 Z2953 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z994,Z2126,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z370 71),Z4149,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1221,Z2374,Z3458⟩,⟨Z599,Z1499,Z2648,Z3756⟩,⟨Z866,(R Z1760 u100 100),(R u63 Z2824 63),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),(R u107 Z2222 107),(R u64 (R u63 Z3220 63) 64)⟩,⟨Z450,(R u121 Z1271 121),(R Z2485 u128 128),Z3534⟩,⟨(R u7 Z710 7),(R u94 Z1545 94),Z2688,Z3823⟩,⟨Z892,(R u101 Z1896 101),(R u57 Z2914 57),Z3964⟩⟩,⟨⟨⟨Z184,(R Z4076 u60 60),Z184,Z184⟩,(R u7 Z1132 7),(R u37 Z2291 37),Z3332⟩,⟨Z476,Z1341,Z2544,Z3595⟩,⟨Z764,(R u63 Z1572 63),Z2762,Z3880⟩,⟨Z918,Z1957,(R u121 Z2935 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4121,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2342,Z3401⟩,⟨(R Z519 u43 43),(R Z1392 u92 92),(R Z2592 u122 122),Z3666⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),Z2792,Z3914⟩,⟨Z958,Z2031,Z2999,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,(R Z2140 u44 44),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z402 1),Z4154,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1227,(R u63 Z2385 63),Z3483⟩,⟨Z609,(R u94 Z1530 94),(R u36 Z2657 36),Z3776⟩,⟨Z873,(R Z1814 u100 100),(R Z2856 u127 127),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4061,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,(R u108 (R u107 Z2255 107) 108),(R u64 (R u63 Z3268 63) 64)⟩,⟨Z454,(R u121 Z1279 121),(R u57 Z2497 57),Z3564⟩,⟨(R u7 Z722 7),Z1553,(R u37 Z2710 37),Z3837⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R u57 Z2918 57),Z3971⟩⟩,⟨⟨⟨Z261,Z4090,Z261,Z261⟩,(R u7 Z1141 7),(R u101 Z2310 101),Z3336⟩,⟨Z483,Z1364,Z2562,Z3615⟩,⟨Z771,Z1584,Z2770,Z3888⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4126 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,Z2347,Z3430⟩,⟨(R u107 Z529 107),Z1397,Z2616,Z3701⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2796,Z3926⟩,⟨Z969,(R Z2059 u100 100),(R u121 Z3027 121),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1018 u92 92),(R u108 Z2144 108),Z3158⟩,⟨⟨(R u65 Z424 65),(R Z4159 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1239 57),(R u107 Z2415 107),Z3508⟩,⟨(R Z646 u69 69),(R u94 Z1537 94),Z2674,Z3783⟩,⟨Z878,(R (R u36 Z1843 36) u44 44),Z2888,Z3955⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4066,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1092,(R u108 Z2262 108),(R u64 Z3278 64)⟩,⟨Z458,(R Z1310 u30 30),(R u121 Z2516 121),Z3570⟩,⟨(R u71 Z733 71),(R u63 Z1562 63),(R u101 Z2732 101),Z3866⟩,⟨Z905,Z1931,(R u57 Z2922 57),Z3976⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4097 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1151,Z2329,Z3382⟩,⟨Z488,Z1378,Z2566,Z3651⟩,⟨Z776,Z1606,Z2776,Z3900⟩,⟨Z938,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4133,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1200,Z2353,Z3436⟩,⟨Z546,Z1405,Z2638,Z3712⟩,⟨Z833,(R u36 Z1725 36),Z2802,(R Z3933 u60 60)⟩,⟨Z977,(R u121 (R u107 Z2093 107) 121),(R u121 Z3040 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,Z991,(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z366 71),Z4138,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1217,Z2367,Z3446⟩,⟨(R Z572 u44 44),(R Z1469 u30 30),Z2645,Z3749⟩,⟨Z859,Z1755,Z2807,Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u108 (R u107 Z2201 107) 108),(R (R Z3205 u122 122) u128 128)⟩,⟨Z443,(R u57 Z1254 57),(R u108 Z2472 108),Z3515⟩,⟨(R Z675 u30 30),(R u94 Z1542 94),Z2682,Z3805⟩,⟨Z883,(R u101 Z1891 101),(R Z2909 u128 128),Z3961⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4073,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u94 Z1117 94),(R u37 Z2278 37),Z3324⟩,⟨Z470,(R u94 Z1319 94),(R u121 Z2532 121),Z3589⟩,⟨Z758,(R u63 Z1568 63),Z2757,Z3876⟩,⟨Z911,(R u101 Z1938 101),(R u57 Z2927 57),Z3982⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2339,Z3390⟩,⟨Z496,(R Z1389 u92 92),(R Z2588 u122 122),Z3660⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),Z2788,Z3906⟩,⟨Z948,(R u36 Z2028 36),(R u57 Z2954 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4031 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,Z2135,(R u57 Z3123 57)⟩,⟨⟨Z386,(R Z4150 u60 60),Z386,Z386⟩,Z1223,Z2377,Z3460⟩,⟨Z600,(R u94 Z1527 94),(R u36 Z2650 36),Z3763⟩,⟨Z868,(R Z1761 u100 100),Z2829,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),(R u108 (R u107 Z2250 107) 108),(R u63 Z3237 63)⟩,⟨Z451,(R u121 Z1274 121),Z2488,Z3536⟩,⟨(R u7 Z713 7),(R u94 Z1546 94),Z2691,Z3825⟩,⟨Z894,(R u101 Z1898 101),(R u57 Z2915 57),Z3965⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4077,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1135 7),(R u37 Z2294 37),Z3333⟩,⟨Z477,Z1358,Z2548,Z3596⟩,⟨Z765,Z1580,Z2764,Z3881⟩,⟨Z919,(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121),Z3988⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,Z2344,Z3424⟩,⟨Z520,Z1393,(R Z2593 u122 122),Z3668⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),Z2793,Z3920⟩,⟨Z961,Z2051,(R u63 (R u57 Z3010 57) 63),Z4010⟩⟩⟩,⟨⟨⟨⟨Z35,Z4037,Z35,Z35⟩,Z1002,(R Z2141 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z410,(R Z4155 u60 60),Z410,Z410⟩,Z1228,(R u63 Z2392 63),Z3500⟩,⟨(R Z621 u5 5),(R u94 Z1533 94),(R u36 Z2659 36),Z3778⟩,⟨Z875,(R (R u36 Z1839 36) u44 44),(R Z2858 u127 127),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4062 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1083,(R u108 (R u107 Z2256 107) 108),(R u64 (R u63 Z3272 63) 64)⟩,⟨Z455,(R u121 Z1280 121),(R u57 Z2499 57),Z3566⟩,⟨(R u7 Z723 7),Z1554,(R u37 Z2716 37),Z3841⟩,⟨Z902,Z1905,(R u57 Z2919 57),Z3973⟩⟩,⟨⟨⟨Z264,Z4092,Z264,Z264⟩,(R u7 Z1146 7),(R u101 Z2313 101),Z3337⟩,⟨Z484,Z1365,Z2563,Z3616⟩,⟨Z772,Z1585,Z2771,Z3890⟩,⟨Z926,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121),Z3993⟩⟩,⟨⟨⟨Z334,(R Z4127 u60 60),Z334,Z334⟩,Z1195,Z2348,Z3432⟩,⟨Z531,Z1399,Z2619,Z3707⟩,⟨(R u1 Z817 1),Z1712,Z2797,Z3928⟩,⟨Z970,(R u57 Z2070 57),(R u121 (R u107 Z3028 107) 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1020 u92 92),(R u108 Z2154 108),(R Z3183 u30 30)⟩,⟨⟨(R u65 Z427 65),Z4160,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1242 57),(R Z2432 u127 127),Z3509⟩,⟨(R Z647 u69 69),(R u94 Z1538 94),Z2675,Z3784⟩,⟨Z879,(R (R u36 Z1844 36) u44 44),Z2889,Z3956⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4068,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1095,(R u108 Z2265 108),(R u64 (R Z3290 u60 60) 64)⟩,⟨Z459,(R Z1311 u30 30),(R u121 Z2519 121),Z3572⟩,⟨(R u71 Z736 71),(R u63 Z1563 63),(R u101 Z2734 101),Z3868⟩,⟨Z906,(R u101 Z1932 101),(R u57 Z2923 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4098 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1161 71),Z2330,Z3384⟩,⟨Z489,Z1381,Z2567,Z3652⟩,⟨Z777,(R Z1627 u30 30),Z2780,Z3901⟩,⟨Z940,Z2011,(R (R u121 Z2945 121) u122 122),Z3997⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4134,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1201,Z2356,Z3437⟩,⟨(R Z568 u44 44),Z1406,Z2641,Z3713⟩,⟨(R u65 Z840 65),(R u36 Z1726 36),Z2803,(R Z3934 u60 60)⟩,⟨Z979,(R u121 Z2096 121),(R u121 (R u107 Z3041 107) 121),Z4021⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
