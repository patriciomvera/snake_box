import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2482341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577650871) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 16913006716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953526433) (lf 139103053717709)) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 128107668906121) (lf 15369789603)) (node (node (lf 10268876947) (lf 3195235) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 6107603027) (lf 7047028777)) (node (node (lf 120407060603027) (lf 109961632350236) (lf 120407060603027) (lf 120407060603027)) (lf 12953526425) (lf 5973385241) (lf 140203773485287))) (node (node (node (lf 872488965) (lf 17114816747) (lf 872488965) (lf 872488965)) (node (lf 55528357404707) (lf 13422420040) (lf 55528357404707) (lf 55528357404707)) (lf 46734412161093) (lf 105784551419033653416149022)) (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 1794243) (lf 125909316706469)) (node (node (lf 30238650343447) (lf 10470088732) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 396363501956268052) (lf 7181459499)) (node (node (lf 414348759850450956) (lf 123156577386536) (lf 414348759850450956) (lf 414348759850450956)) (lf 16980123835) (lf 977398781112287384) (lf 974947))) (node (node (node (lf 73735) (lf 9445872513900345131228) (lf 73735) (lf 73735)) (node (lf 15369314469) (lf 125358553464916) (lf 15369314469) (lf 15369314469)) (lf 125907840311429) (lf 53332689952801)) (node (node (lf 5436088337) (lf 3277119) (lf 5436088337) (lf 5436088337)) (lf 1417261) (lf 14832738501) (lf 4353927054535982596166)) (node (node (lf 6715326495144419672198) (lf 14362001415) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466517) (lf 52232775720983) (lf 59930565189677)) (node (node (lf 12819112095) (lf 138550008840236) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 14967070875) (lf 2023651))) (node (node (node (lf 40133852274697) (lf 9445881518900173848766) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 53331750395977) (lf 57731273498697)) (node (node (lf 119307817394327) (lf 13087473688) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091751) (lf 9076798001593970114710) (lf 139104127590605)) (node (node (lf 10625473221738958618640) (lf 117660227125306) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200686117039) (lf 68725987057693) (lf 2023543)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615723) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 1695939) (lf 6644080675) (lf 6644080675)) (lf 17248559265) (lf 9298167940976811278492)) (node (node (lf 24740957921293) (lf 3178761) (lf 24740957921293) (lf 24740957921293)) (lf 468396903785332744) (lf 8560262138234951729288) (lf 8634112179769926238370)) (node (node (lf 10537345173) (lf 3195245) (lf 10537345173) (lf 10537345173)) (lf 26941055115281) (lf 14430150867) (lf 128108608430249)) (node (node (lf 981871590655615122) (lf 117658213859356) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 5973286937) (lf 1144045712696787118))) (node (node (node (lf 2483200005) (lf 16846119099) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404677) (lf 126457259802696) (lf 55528357404677) (lf 55528357404677)) (lf 55530236715013) (lf 140202833862875)) (node (node (lf 1302673) (lf 3326235) (lf 1302673) (lf 1302673)) (lf 58826892337187) (lf 1679437) (lf 128108474179749)) (node (node (lf 47832447049751) (lf 12214255623) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 121510330785941) (lf 16846266603)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (lf 12550774941) (lf 8255152219) (lf 1007699))) (node (node (node (lf 1122439) (lf 572024230805094494) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 8412670172895966150788) (lf 436900847076180000)) (node (node (lf 10805715081) (lf 3195205) (lf 10805715081) (lf 10805715081)) (lf 216197523944275980) (lf 14832738445) (lf 131407277777063)) (node (node (lf 1253401) (lf 15301927012) (lf 1253401) (lf 1253401)) (lf 1098979476094877844) (lf 4353854988144777773126) (lf 7315693613)) (node (node (lf 14966579355) (lf 12214362166) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 1810525) (lf 2056403))) (node (node (node (lf 79791760533807327459983364) (lf 141304358772929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100616656707747) (lf 44535120437257) (lf 9445746397715736690848)) (node (node (lf 14161207443) (lf 3211601) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 6510223433) (lf 7047274537)) (node (node (lf 7969822190145161576596) (lf 117657945423896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651925158) (lf 48934106603545) (lf 1067481769849749676)) (node (node (lf 123705863954585) (lf 138550948364346) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866551) (lf 68725718491165) (lf 974903)))) (node (node (node (node (lf 1597573) (lf 8523833435) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 15033983072) (lf 11208532131) (lf 11208532131)) (lf 581699) (lf 69825498701915)) (node (node (lf 86321394720901) (lf 3178765) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402149) (lf 745549) (lf 59930162274341)) (node (node (lf 14295441557) (lf 3309935) (lf 14295441557) (lf 14295441557)) (lf 11215841098488869093392) (lf 14430134419) (lf 128108541313192)) (node (node (lf 18143888236565) (lf 139648446742556) (lf 18143888236565) (lf 18143888236565)) (lf 549473243359494170) (lf 123709622509769) (lf 7315529777))) (node (node (node (lf 10000343173) (lf 8389607516) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130211) (lf 14228774996) (lf 125905424130211) (lf 125905424130211)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 6241755205) (lf 8707908163813707907236)) (node (node (lf 100615582834835) (lf 1572871) (lf 100615582834835) (lf 100615582834835)) (lf 1466515) (lf 121510330671253) (lf 16040943787)) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (lf 12953428125) (lf 6376087579) (lf 679987))) (node (node (node (lf 1122313) (lf 572022031244836926) (lf 1122313) (lf 1122313)) (node (lf 25841275035683) (lf 125359358771296) (lf 25841275035683) (lf 25841275035683)) (lf 98531217785703672605851654) (lf 141302345490653)) (node (node (lf 14027071633) (lf 3211591) (lf 14027071633) (lf 14027071633)) (lf 486413501586505740) (lf 647239) (lf 9076870068535266394278)) (node (node (lf 396334361072549908) (lf 17046757502) (lf 396334361072549908) (lf 396334361072549908)) (lf 30239992635415) (lf 122610110881943) (lf 68726792429645)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 11732412989545260630046) (lf 68725718605909) (lf 1728691))) (node (node (node (lf 92919001325701) (lf 141304157438144) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 3837319128084159971336) (lf 7181475939)) (node (node (lf 15944596496403) (lf 3277149) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 101553310987325458780586000) (lf 860261)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 9076653868811560468630) (lf 5973401673) (lf 8523735147)) (node (node (lf 123705863938201) (lf 13423345736) (lf 123705863938201) (lf 123705863938201)) (lf 7084410014100092207262) (lf 123709890977949) (lf 7986798679)))) (node (node (node (node (lf 1597587) (lf 17114833147) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 16912449603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1630403) (lf 69825498701855)) (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (lf 6789194545579406164104) (lf 1695949) (lf 486445941139210276)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 46734814781461) (lf 7315742763)) (node (node (lf 144131132739452940) (lf 11274838056) (lf 144131132739452940) (lf 144131132739452940)) (lf 12819325099) (lf 123709622493337) (lf 60480387940400))) (node (node (node (lf 11074183301) (lf 17249050869) (lf 11074183301) (lf 11074183301)) (node (lf 11611218085) (lf 16913129596) (lf 11611218085) (lf 11611218085)) (lf 125908377215173) (lf 9371950412022486253726)) (node (node (lf 2214731785) (lf 3309867) (lf 2214731785) (lf 2214731785)) (lf 129204361715875) (lf 3984911095072614285324) (lf 1892455)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 9002984002601856041108) (lf 7315742821)) (node (node (lf 6375858207) (lf 117659287601196) (lf 6375858207) (lf 6375858207)) (lf 2072749) (lf 14832853203) (lf 2007267))) (node (node (node (lf 22541666164741) (lf 9445881521099734106334) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 1695943) (lf 9076870067985174806694)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 531458844581576726) (lf 8191327264458147414166) (lf 110016824868412175078228012)) (node (node (lf 18143888220177) (lf 109963645616186) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117051) (lf 68725987057749) (lf 2072821))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 110514274869385) (lf 7181459491)) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 941365585509941392) (lf 7047258153)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 6510288981) (lf 8523735087)) (node (node (lf 123705863905425) (lf 14362869846) (lf 123705863905425) (lf 123705863905425)) (lf 12953575585) (lf 123709890928797) (lf 17114783959))))) (node (node (node (node (node (lf 155653) (lf 1144050110474928310) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 17047224446) (lf 1335331) (lf 1335331)) (lf 17248559289) (lf 139103053717661)) (node (node (lf 7379454313395251101828) (lf 3293443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663461) (lf 8560262142083443769540) (lf 15772475619)) (node (node (lf 117108257235091) (lf 3228003) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 5704933395) (lf 7047028777)) (node (node (lf 120409073885339) (lf 10469629980) (lf 120409073885339) (lf 120409073885339)) (lf 12416524441) (lf 6510288969) (lf 140203773485231))) (node (node (node (lf 1409359877) (lf 17114816731) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 116561655005256) (lf 24741763391493) (lf 24741763391493)) (lf 55530505183301) (lf 105785658228184424664121374)) (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (lf 1400875) (lf 1925315) (lf 134706081112293)) (node (node (lf 47830836387863) (lf 11275395112) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 414377900465750036) (lf 4501501009324950700074)) (node (node (lf 10537361549) (lf 126455112319016) (lf 10537361549) (lf 10537361549)) (lf 1532077) (lf 1008925627905540248) (lf 974931))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 125905424130181) (lf 138552693194836) (lf 125905424130181) (lf 125905424130181)) (lf 125908377182341) (lf 53332555735073)) (node (node (lf 5436219409) (lf 3309887) (lf 5436219409) (lf 5436219409)) (lf 26941055131685) (lf 15906480325) (lf 4353927054535982596134)) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515685) (lf 48934106488855) (lf 68726792478765)) (node (node (lf 14966595743) (lf 139649520484396) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 14698569883) (lf 2023635))) (node (node (node (lf 40134926016521) (lf 9408965512754617893054) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 44535120453641) (lf 8302034753247350751392)) (node (node (lf 12013707411) (lf 3293515) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 5436448841) (lf 57731273498665)) (node (node (lf 119307280507017) (lf 109961363914776) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 1777753) (lf 139104127590573)) (node (node (lf 10625756950164884652048) (lf 123157785346106) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200686117023) (lf 68725718556749) (lf 1040503)))) (node (node (node (node (lf 1106053) (lf 8389615707) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 14228676692) (lf 2886000675) (lf 2886000675)) (lf 9445602264933327044768) (lf 9298154428528259072156)) (node (node (lf 24740957888517) (lf 3211529) (lf 24740957888517) (lf 24740957888517)) (lf 468400752277372936) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 117108525703317) (lf 3211631) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 14698586323) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 123155772080156) (lf 981886983952629915) (lf 981886983952629915)) (lf 67624193450011) (lf 123709622509781) (lf 7449976913))) (node (node (node (lf 4630683653) (lf 2072701) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 138551887888456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 5436448837) (lf 130307497435301)) (node (node (lf 84022336846697872777953286) (lf 12214919222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499315) (lf 117112149942421) (lf 15906726059)) (node (node (lf 2214846487) (lf 12886310956) (lf 2214846487) (lf 2214846487)) (lf 1581229) (lf 6241869851) (lf 1007667))) (node (node (node (lf 1237127) (lf 572024230805094462) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 126458199326806) (lf 15369281669) (lf 15369281669)) (lf 1630279) (lf 436900846807679008)) (node (node (lf 11879456905) (lf 3227973) (lf 11879456905) (lf 11879456905)) (lf 486415151055323172) (lf 15906480269) (lf 128108608413863)) (node (node (lf 18143619768341) (lf 16912449543) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 4353854988144777773078) (lf 8389501005)) (node (node (lf 12819095703) (lf 13087719478) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 53332555817045) (lf 2056371))) (node (node (node (lf 79791760605864921497911300) (lf 141304224555201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774371) (lf 3837319128084159971396) (lf 9445746396616225063072)) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 53331750363153) (lf 7047274569)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651925142) (lf 53332287348809) (lf 1135037413930401964)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866543) (lf 105181121517887267174711324) (lf 8523800679)))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 15301640259) (lf 11476967587) (lf 11476967587)) (lf 680003) (lf 53332690034719)) (node (node (lf 774704907479523460) (lf 3162383) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318121824393) (lf 745551) (lf 486445941139456068)) (node (node (lf 14295474325) (lf 3342703) (lf 14295474325) (lf 14295474325)) (lf 97318524526761) (lf 14698569875) (lf 1925227)) (node (node (lf 51129505521691) (lf 94569274638376) (lf 51129505521691) (lf 51129505521691)) (lf 549473243359428634) (lf 123709622509721) (lf 60480388137040))) (node (node (node (lf 11074084997) (lf 8389492828) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 14362001487) (lf 11611185315) (lf 11611185315)) (lf 97926681115943859833552900) (lf 8265145767599913156766)) (node (node (lf 927837191354318982) (lf 3227943) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 7315497029) (lf 9003056068993060733092)) (node (node (lf 118207768879251) (lf 1572999) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 9003002018649834406084) (lf 16846250155)) (node (node (lf 6375596059) (lf 11543371820) (lf 6375596059) (lf 6375596059)) (lf 16980123821) (lf 6107586587) (lf 549504032302579762))) (node (node (node (lf 13745036271621) (lf 141304358887615) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239321546787) (lf 138553498501216) (lf 30239321546787) (lf 30239321546787)) (lf 98531217821735768159698950) (lf 123710025212065)) (node (node (lf 14027202705) (lf 3227975) (lf 14027202705) (lf 14027202705)) (lf 486415151055273996) (lf 778319) (lf 8781695141208057757862)) (node (node (lf 396330512580509704) (lf 85772107743256) (lf 396330512580509704) (lf 396330512580509704)) (lf 34638307581975) (lf 119311441649815) (lf 68726792429613)) (node (node (lf 18144022470681) (lf 12886425658) (lf 18144022470681) (lf 18144022470681)) (lf 11732696719070832476190) (lf 51133398294557) (lf 9224480056518695862450))) (node (node (node (lf 110511187370117) (lf 3162371) (lf 110511187370117) (lf 110511187370117)) (lf 100617059360931) (lf 3837319128084159954952) (lf 6778806307)) (node (node (lf 46730922074131) (lf 3162463) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 123709085556937) (lf 7047258185)) (node (node (lf 17044376608787) (lf 139648178307096) (lf 17044376608787) (lf 17044376608787)) (lf 12953526455) (lf 48934106505241) (lf 7449960495)) (node (node (lf 123705863938193) (lf 1572943) (lf 123705863938193) (lf 123705863938193)) (lf 9371810785588751483038) (lf 139103053766869) (lf 7986798647)))) (node (node (node (node (lf 1597603) (lf 16980599019) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 69825364451415)) (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (lf 8560118009301034123428) (lf 1679555) (lf 130307766132963)) (node (node (lf 17044108140563) (lf 10200743943) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 51132995510293) (lf 7449960547)) (node (node (lf 414348759850500116) (lf 13087604776) (lf 414348759850500116) (lf 414348759850500116)) (lf 9224227823600260169882) (lf 119311307448473) (lf 60480119504944))) (node (node (node (lf 13221666949) (lf 17249050861) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 17046683727) (lf 95119098552453) (lf 95119098552453)) (lf 117111478853765) (lf 1843297)) (node (node (lf 3288473609) (lf 3178801) (lf 3288473609) (lf 3288473609)) (lf 837765199746654370) (lf 14027432133) (lf 61029942616103)) (node (node (lf 100615985488019) (lf 1105999) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 9003002017000365523092) (lf 8389501035)) (node (node (lf 3468267126628559306774) (lf 123156845821996) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 2072733) (lf 16846135515) (lf 2007251))) (node (node (node (lf 40133852209157) (lf 9445881521099734106302) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 8486466157489704943750) (lf 123710025113761)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 1827023) (lf 1908841)) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (lf 531454995955236886) (lf 9076798002144061571222) (lf 139104127639781)) (node (node (lf 53328528777241) (lf 12482895930) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372719) (lf 53332555767837) (lf 16443547861))) (node (node (node (lf 110512261177481) (lf 3227907) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 128107668906183) (lf 106993846205060452603936802)) (node (node (lf 46730922074117) (lf 3293535) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 1008921229322190992) (lf 57731139051561)) (node (node (lf 10404224882845128286226) (lf 12886179868) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719513) (lf 53332287332377) (lf 69826438324271)) (node (node (lf 123708011454617) (lf 15033958496) (lf 123708011454617) (lf 123708011454617)) (lf 17248559295) (lf 139103322218701) (lf 17114783927))))) (node (node (node (node (node (lf 286725) (lf 2056315) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 13422362691) (lf 2617548835) (lf 2617548835)) (lf 12953460897) (lf 9298167940976811344076)) (node (node (lf 7379454317793297612932) (lf 3326211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786647049) (lf 7969930299079227113608) (lf 15504007331)) (node (node (lf 14295408787) (lf 3342691) (lf 14295408787) (lf 14295408787)) (lf 3288719405) (lf 6107619411) (lf 128108608659657)) (node (node (lf 120409073868947) (lf 13892812828) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 53332287234073) (lf 140203773452463))) (node (node (node (lf 2483101701) (lf 17114816699) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 105785658223678075989245982)) (node (node (lf 9961593105864873607174) (lf 3326231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 1925339) (lf 130307766132933)) (node (node (lf 47832447000599) (lf 11543085063) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 414379549934518292) (lf 16040960235)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (lf 1532061) (lf 1794139) (lf 974899))) (node (node (node (lf 319495) (lf 69827243532351) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 139652204838996) (lf 11611185285) (lf 11611185285)) (lf 7822338331541218279556) (lf 436900847076180048)) (node (node (lf 2951695242168969035784) (lf 3350935) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 59926403964965) (lf 13758931085) (lf 4353900032388126785574)) (node (node (lf 7896026205551489900678) (lf 15033491552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1515669) (lf 47834326425623) (lf 8389501029)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 16846119067) (lf 2023603))) (node (node (node (lf 40134926082057) (lf 141304359002337) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 48933166964745) (lf 9445746397716005191840)) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (lf 7449468971) (lf 6510223437) (lf 860263)) (node (node (lf 6789122479188201341064) (lf 10201194520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135801968320663) (lf 48934106603593) (lf 130307497500845)) (node (node (lf 88521357631641) (lf 125356808634426) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309487) (lf 51132995575837) (lf 974951)))) (node (node (node (node (lf 1204357) (lf 8389615675) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 14362001475) (lf 6644097059) (lf 6644097059)) (lf 1597507) (lf 1826911)) (node (node (lf 42334217805837) (lf 3227913) (lf 42334217805837) (lf 42334217805837)) (lf 468400752277356552) (lf 8560262142083443753096) (lf 59930162520133)) (node (node (lf 10268876933) (lf 3244399) (lf 10268876933) (lf 10268876933)) (lf 3288702993) (lf 14295916691) (lf 128108541542600)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 279255615845777434) (lf 119311441764553) (lf 7449976881))) (node (node (node (lf 4630814725) (lf 68727664902236) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552483) (lf 139651399532616) (lf 95119098552483) (lf 95119098552483)) (lf 55531042021381) (lf 123710025162911)) (node (node (lf 1302663) (lf 3178789) (lf 1302663) (lf 1302663)) (lf 32438747488291) (lf 6241787981) (lf 9003074085041039229124)) (node (node (lf 84023517438318590189256710) (lf 12482723847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1532083) (lf 121510599237829) (lf 16040943843)) (node (node (lf 4228128799) (lf 11543273516) (lf 4228128799) (lf 4228128799)) (lf 1581213) (lf 6376087635) (lf 811091))) (node (node (node (lf 1368199) (lf 572024230804963390) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687899719) (lf 436899747296051232)) (node (node (lf 14026940553) (lf 3293509) (lf 14026940553) (lf 14026940553)) (lf 3984712917445207425036) (lf 8707854109071898083468) (lf 135805189808295)) (node (node (lf 13745439023113) (lf 16912539772) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680295) (lf 4353827965996922093590) (lf 8389500973)) (node (node (lf 14966579351) (lf 12214460470) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 68725987057755) (lf 1859795))) (node (node (node (lf 84122371432581) (lf 141304291885280) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 3246987285079943315464) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 5436416017) (lf 7047274537)) (node (node (lf 7969822190145161576584) (lf 125354526933016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076626847213796245654) (lf 6510288983) (lf 1957999)) (node (node (lf 88521223381137) (lf 1572931) (lf 88521223381137) (lf 88521223381137)) (lf 140200551833775) (lf 123709890978005) (lf 8523800663)))) (node (node (node (node (lf 1335431) (lf 8255266875) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 15302418532) (lf 11476983971) (lf 11476983971)) (lf 811075) (lf 69825498701911)) (node (node (lf 918828891648401540) (lf 3211535) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 876623) (lf 486445941139456036)) (node (node (lf 14295408773) (lf 3252619) (lf 14295408773) (lf 14295408773)) (lf 106114751783081) (lf 8043744303020015894674) (lf 7449976939)) (node (node (lf 18143888187405) (lf 102265856147496) (lf 18143888187405) (lf 18143888187405)) (lf 549471593488007194) (lf 119311441666201) (lf 60480388137008))) (node (node (node (lf 13221568645) (lf 17249050875) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 15301640271) (lf 125905692565667) (lf 125905692565667)) (lf 117111747322053) (lf 9371954918371161129118)) (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 5167947789) (lf 9003074083391570215076)) (node (node (lf 100615985504407) (lf 1105987) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 8117540287063797563540) (lf 9224444023324234498218)) (node (node (lf 4228112407) (lf 13892943916) (lf 4228112407) (lf 4228112407)) (lf 16980123805) (lf 4501428942933745877018) (lf 2023669))) (node (node (node (lf 22541129293829) (lf 141304358756543) (lf 22541129293829) (lf 22541129293829)) (node (lf 56627600613411) (lf 139653010145376) (lf 56627600613411) (lf 56627600613411)) (lf 127008023060679) (lf 141302345490649)) (node (node (lf 7674638256168252833928) (lf 3260743) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218155) (lf 909391) (lf 9076843046387410583718)) (node (node (lf 396334361072549896) (lf 92369177608216) (lf 396334361072549896) (lf 396334361072549896)) (lf 279253416822489110) (lf 122609976533143) (lf 59930162339885)) (node (node (lf 53328528793629) (lf 12482797626) (lf 53328528793629) (lf 53328528793629)) (lf 11732696719070564040734) (lf 68725718605853) (lf 16980549861))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 114912455614661) (lf 7181492323)) (node (node (lf 46731190509587) (lf 3211615) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 123709085556881) (lf 7047258153)) (node (node (lf 32437673631771) (lf 92369446043676) (lf 32437673631771) (lf 32437673631771)) (lf 12416639145) (lf 5973401625) (lf 8523735143)) (node (node (lf 123708011454621) (lf 1695936) (lf 123708011454621) (lf 123708011454621)) (lf 12953575609) (lf 123709890928845) (lf 7986667575)))) (node (node (node (node (lf 873787397950718084) (lf 16980599003) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 17046683715) (lf 24741763391523) (lf 24741763391523)) (lf 1859779) (lf 52232909938719)) (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (lf 8560118005452542083208) (lf 1794253) (lf 128108474425541)) (node (node (lf 30238247673875) (lf 10201653272) (lf 30238247673875) (lf 30238247673875)) (lf 797232803100295312) (lf 414379549934633028) (lf 8255299691)) (node (node (lf 414348759850500108) (lf 109962437656616) (lf 414348759850500108) (lf 414348759850500108)) (lf 1581243) (lf 123709622395033) (lf 59380607877168))) (node (node (node (lf 13221798021) (lf 17249050845) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 125907571875973) (lf 53332690051153)) (node (node (lf 5435957257) (lf 3326257) (lf 5435957257) (lf 5435957257)) (lf 1053937981860438178) (lf 14832771277) (lf 61029808365639)) (node (node (lf 118209782145171) (lf 1695879) (lf 118209782145171) (lf 118209782145171)) (lf 1515699) (lf 9003002018649834291348) (lf 7315742765)) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (lf 16979959965) (lf 14967070931) (lf 2007219))) (node (node (node (lf 40134925950981) (lf 9445881521099733975230) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540137507) (lf 138553901154406) (lf 56628540137507) (lf 56628540137507)) (lf 1646665) (lf 123709890896033)) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 1958095) (lf 7047274597)) (node (node (lf 119307280507029) (lf 12886147096) (lf 119307280507029) (lf 119307280507029)) (lf 531458844581478422) (lf 9076770979996205891734) (lf 130307900350637)) (node (node (lf 53328528777233) (lf 13893058618) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372703) (lf 68725987057741) (lf 2007269))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707362447494) (lf 128106595131529) (lf 15504023779)) (node (node (lf 46731190509573) (lf 3318163) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 1728595) (lf 860233)) (node (node (lf 10404368998033204142098) (lf 10469531676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 5973385289) (lf 69826438291503)) (node (node (lf 123708011454609) (lf 15302393956) (lf 123708011454609) (lf 123708011454609)) (lf 141300197744817) (lf 123709890863261) (lf 16577781975))))) (node (node (node (node (node (lf 286739) (lf 8523849851) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 13423370312) (lf 2885984291) (lf 2885984291)) (lf 17248559281) (lf 8265136760400524181660)) (node (node (lf 7379454317793767399558) (lf 3350935) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 468400752277372964) (lf 8560226109437932765320) (lf 15772442787)) (node (node (lf 86321931657349) (lf 3178861) (lf 86321931657349) (lf 86321931657349)) (lf 3288719401) (lf 5839151123) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 116558702215196) (lf 837756402579759250) (lf 837756402579759250)) (lf 864792845495894168) (lf 6510288921) (lf 1076488969238724782))) (node (node (node (lf 4630585349) (lf 16846250171) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 125357748158536) (lf 55528088969221) (lf 55528088969221)) (lf 46734143692805) (lf 123710025195735)) (node (node (lf 1187975) (lf 3195163) (lf 1187975) (lf 1187975)) (lf 32438613270563) (lf 1053962173398220994) (lf 130307766132901)) (node (node (lf 47832446984211) (lf 11543830572) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 119311307530437) (lf 15906726115)) (node (node (lf 8117288054694580748428) (lf 100067101294636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 2072763) (lf 6376104027) (lf 1007715))) (node (node (node (lf 581639) (lf 69826438225983) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 123159664394326) (lf 15369347237) (lf 15369347237)) (lf 8412634141899923931268) (lf 3579091739248066953248)) (node (node (lf 9731940489) (lf 3178821) (lf 9731940489) (lf 9731940489)) (lf 26941055082509) (lf 15906611405) (lf 4353927054535982366758)) (node (node (lf 7896026205551422750854) (lf 15301640199) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1351829) (lf 52232641372183) (lf 7315693645)) (node (node (lf 12819095707) (lf 12886392886) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 9224371956933029675162) (lf 2056419))) (node (node (node (lf 79790579942186610048679940) (lf 141304359002305) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96218610196643) (lf 57729796874309) (lf 9445746397716005126304)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 53331750395921) (lf 7047274569)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7010591510958326464662) (lf 5973401685) (lf 139104127393965)) (node (node (lf 106113677910169) (lf 126456320278586) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309471) (lf 68725718556701) (lf 974935)))) (node (node (node (node (lf 1335429) (lf 8523833451) (lf 1335429) (lf 1335429)) (node (lf 3615787041520735256611) (lf 14362894422) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 565315) (lf 53332690034775)) (node (node (lf 9887797112474236461060) (lf 3326217) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 92919941079177) (lf 647245) (lf 55531981545509)) (node (node (lf 117108257235077) (lf 3285391) (lf 117108257235077) (lf 117108257235077)) (lf 3288670225) (lf 14698602707) (lf 128108541542568)) (node (node (lf 1286173) (lf 138548935098396) (lf 1286173) (lf 1286173)) (lf 549473243359494186) (lf 119311441764505) (lf 7449747505))) (node (node (node (lf 2508919334607006007301) (lf 8389607532) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 11342749859) (lf 14227767375) (lf 11342749859) (lf 11342749859)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 1433735) (lf 3326245) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 7315529805) (lf 9003074085041039229092)) (node (node (lf 84023517546408279781031942) (lf 12483354682) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466531) (lf 119311307415701) (lf 16846282987)) (node (node (lf 6375612447) (lf 13087637548) (lf 6375612447) (lf 6375612447)) (lf 2072769) (lf 8255168603) (lf 811059))) (node (node (node (lf 1630343) (lf 572024230268092478) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 123710025212121)) (node (node (lf 11879587985) (lf 3342661) (lf 11879587985) (lf 11879587985)) (lf 486415151055323148) (lf 663631) (lf 9076870068535266394310)) (node (node (lf 18143619768329) (lf 17046683655) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680279) (lf 4353854988144777674774) (lf 7315497005)) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 53332555816989) (lf 1859763))) (node (node (node (lf 92918464454789) (lf 141304291655872) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 3837319124235667931144) (lf 6913040483)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 6510223377) (lf 57731273269289)) (node (node (lf 7969822190145161560200) (lf 126454038577176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651826838) (lf 53332287348761) (lf 7449960551)) (node (node (lf 106113677893785) (lf 1597632) (lf 106113677893785) (lf 106113677893785)) (lf 140200551833759) (lf 139103322218715) (lf 8523800631)))) (node (node (node (node (lf 1335443) (lf 8255135803) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 15435874371) (lf 12013854883) (lf 12013854883)) (lf 1614019) (lf 53332690001951)) (node (node (lf 918828892453707908) (lf 3244303) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447402121) (lf 12175328519692063703106) (lf 468429893160960036)) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 1744981) (lf 7315742819)) (node (node (lf 51129505521685) (lf 12886278184) (lf 51129505521685) (lf 51129505521685)) (lf 4501284809600976371738) (lf 123709622493385) (lf 495455339618631728))) (node (node (node (lf 13221601413) (lf 16980599021) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 16912449615) (lf 15369281699) (lf 15369281699)) (lf 125907840344261) (lf 9371954918370892693662)) (node (node (lf 2214731789) (lf 3326247) (lf 2214731789) (lf 2214731789)) (lf 129204227498147) (lf 7315628109) (lf 9003074085041038983332)) (node (node (lf 118208171548823) (lf 1597575) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 9003002018649834406036) (lf 1941613)) (node (node (lf 6375596055) (lf 116559775957036) (lf 6375596055) (lf 6375596055)) (lf 1417373) (lf 14967087323) (lf 2056437))) (node (node (node (lf 40133315338245) (lf 140204310257855) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724216359) (lf 126459138850916) (lf 30239724216359) (lf 30239724216359)) (lf 7896134315035445444742) (lf 123710025179297)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 1712335) (lf 9076870068535266164902)) (node (node (lf 396334361072533512) (lf 94568200896536) (lf 396334361072533512) (lf 396334361072533512)) (lf 531458844581576742) (lf 9076798002144061571270) (lf 68726792233005)) (node (node (lf 53328528793625) (lf 13087752250) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 53332555767885) (lf 16980549845))) (node (node (node (lf 92919001391241) (lf 3195139) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 128106595147973) (lf 6913024035)) (node (node (lf 15944596496389) (lf 3244383) (lf 15944596496389) (lf 15944596496389)) (lf 12819226795) (lf 123709085524113) (lf 7047258185)) (node (node (lf 32437539397651) (lf 94568469331996) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 53332287332425) (lf 7449927727)) (node (node (lf 106113677861009) (lf 14228652116) (lf 106113677861009) (lf 106113677861009)) (lf 12953575601) (lf 139103322218709) (lf 17114783975)))) (node (node (node (node (lf 1089541) (lf 16980598971) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 17047249022) (lf 55528088969251) (lf 55528088969251)) (lf 1613893) (lf 69825364418591)) (node (node (lf 385055) (lf 3211543) (lf 385055) (lf 385055)) (lf 8560118009301034123400) (lf 1925325) (lf 130307497681093)) (node (node (lf 47830433718291) (lf 10469212167) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 414379549934632980) (lf 7449960491)) (node (node (lf 414347110381682700) (lf 116559507521576) (lf 414347110381682700) (lf 414347110381682700)) (lf 12953542813) (lf 1008925627905638600) (lf 1007735))) (node (node (node (lf 7231862348606289805445) (lf 16980484317) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749829) (lf 123159530176596) (lf 11342749829) (lf 11342749829)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 3288604689) (lf 3211583) (lf 3288604689) (lf 3288604689)) (lf 1053944579064430763) (lf 15906513101) (lf 61029808136231)) (node (node (lf 118209782210711) (lf 14228185172) (lf 118209782210711) (lf 118209782210711)) (lf 1466533) (lf 1761367) (lf 68726792478821)) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (lf 1135012671697289372) (lf 16846151899) (lf 2056439))) (node (node (node (lf 22541666230281) (lf 9445881521099197104318) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 139654889193596) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453701) (lf 141302345474209)) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 1712209) (lf 7047274597)) (node (node (lf 88520954929289) (lf 10201096216) (lf 88520954929289) (lf 88520954929289)) (lf 4353710854812276670486) (lf 9076798002144061472918) (lf 139104127639725)) (node (node (lf 53328528744465) (lf 116560715481146) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117047) (lf 53332555702301) (lf 2007253))) (node (node (node (lf 6198790635083801870468) (lf 3260675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 128107668971721) (lf 15772459235)) (node (node (lf 86321931657363) (lf 3342687) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 5839167571) (lf 860201)) (node (node (lf 87421711769747) (lf 13087506460) (lf 87421711769747) (lf 87421711769747)) (lf 12953526441) (lf 48933972287513) (lf 110621361574202983892762670)) (node (node (lf 7084274890716363292816) (lf 15436611686) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953526449) (lf 139103322218653) (lf 16577781943))))))
set_option maxRecDepth 524288 in
private def p2482341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c12184430d652c8e09a80b2964319fc3564b1f821e14e2583c0730876122243ac87511b6125a575c66f0d292b9648c887695a313bc3ce4ab788b61c2422b4a87900e20ba541c1c7030d267e38a871b0d2525d60e485c10c69229e27f854a90a311bc05e846a909f21443cf884e83e3204c1c740578f4a1eac42640538fde0f1c1ac400180aa0004029895502320144453805500a600044aa8057133a0464011802700a225d40f88381133d07c602a8001132d008627e855a8003000405c8053004600840f8895d075a06644a94a7188721ab251fc7750f252376400836a8b5711542b044fb8d021aba189c8dd092d07c60008119017a02ec05c805500ae02d40128023004e0084028801f07060c4c084816503de07c44f88ad313f62bac24cc3bb14010c4e1898a8713e10c4e1c18ab506262484499893f159a2ae44a2431387062ad41898199130d0c4e1c18ab5160e0c4c51f8acd12f62bac1d7898e86270e0c55a84fb02da05ac24c810114e200742d58acd12f60c4c54145ab89f60e0c0b58101003a2ad424c816d0b5627ec1d583af03ce2b4452980b315ca099c55b4b07870618ec0cc85aa957f09041a44a098ff60daa24cca0909310c4e1c18267155e0a644c68313157e25da55dc721072d13ee4f78abb09f52c161e38a0295d715e42ec85249593042c30187d70a1214da24ccaeb0e16126254dc61510992a1e1d589b115922a1a4b7c3e906d5000608c805500a601444b7800112ea2554453c109132e2acc0f781648003014c00088a706fe25724c5c7cd0a6d229e0298001003e04640b8896f12a624744b08a9b114e1f7c0898b04800305c408c8057003e262c503893915362c1c0008a2293170464028898b070604240b281ef00022b4a58ec1ef03e227ea4c5c05100ae04644b7838313022ad40008986914f00044b345b389e619aa2d5c97b1572262a000c96f00a60264011802700060004561812d113e21e4453817d0b6616ac2914b1b87c20f8c0594b1984da02ca4d0c231053925be08c805500ae014c011802700a225bc4ce89a112a92c5e28487f90ab92c5633e86ac9627091c588c7630d5d2c3e39b85c910812c36330866b038607fa585c4c309822102584c2710539291e40c8840947f158c2ce8595148e28fa46ac90f11a9126624c84d709b211242424b0787061f7c0888b05960a0d2257fc4550ffa157257dc8070ea620ba573c50d0a712946406883092df01440108027004a014c02b80bb14a225744b18afb0e121c2c4b78ae712d92bee1bf8aff15f52c16538834715812bfe1d789710e9a0b4a57dc957062e08e41504a518232015c05a8023004e014400f8a5115f627c41c18afe96071f6c21c86b2960309a419a836c95ff24cc4fa89ef15a608e456689fb0b3a05b40b581e9020202cc00e831304ce0a6257ec26905312bee1d58a5095f3007457bc41708321222523cadd148d2bb61368aed07b62bd63e2836e95931b6c1d78ac914552bce134833506cd2a1e49c8a0715362a1a578c2f115df070405944fb882e106424d8a0909f61212576c3db06cd2bae26b84d909152ba62f087531065294605e80bb00ae0094010801f14a2281c49c89f113622a6c1d78a2b150e1b6c564c74d0f392a1e1d78a2b070a2b945138ac90fba2a1c1a44a518232015c011802700a2294456889aa95bf0c540594ad1870a2ae44dd8acd15a1294608c80bb004a008c013802100a2007c5284ad58e921e72528c17115be2b545284ae78cde1b7c34b4ae58ea60b4a56fc70b0fba090456f8417083a1aca56fcaaf0e16090402687dd15be1abc39b82d294a30e0c55a8a51159a2902571c50b0a6d2b8624584890976112256fc7cd0f9e1a0400e810101d92b163ed87cd0d022b1429c4add89fe14824d0cab3133f2ad44d08acd133d2b6e3fc855a95b324644534ad7820a2b0256ac7490de21a62568cad113612b4e55a89f695a32ad44db4acf8b36040c0b54acd8bb615e42924acb847226f2505ca0b00392b261208a26958f24fc51880b2958b040c00e4ac389fe159c2904ac18a1a03b255fc74905a5275e4eb892f00392af643289fa95770e1455c4ab79566294455789a193422adc55e4a5194a22aec55ec59d02d92aee4fe81fb14a12ae62ce81fb02d92ade4cb81fb13412ad6088859b02d52ace1c08383132d2ac63ec87df14852abe385838304820a72556c7f910b12aae1e3884c9553029424b8895154f246446e4aa586d20db40e5814295471f3429386b2954317dc29b4a9f8a12157254ec67d0e0e1b4254dc331065e007254cc1c501ce050254bc6150c912a563068848952714242ad4a9184b61b0a547c57514492a36284855695171cdc4174a898206143429b4a878fba24e45038111021a040400e86810d661abc2618444950b07e40594a8383ce02ca540c0a500d6224c48b888894ff1fcc36187af06b5227646c8887814a221c44e4a7d883e148253dc5130fa509360068017049921f600480a510ee246444a487b801221f443d4a79815202ac1f84a778012125c43d891511bd29d62fb884094e7203441748bb9126245c45d4a71845e08fc00e4a6f884a1472251c4a3003929b63fa81250ade1532535c25f0eee1b0a534c54b0f620d62533c4e50bbe1932532c5cf0c1e1922531c56d0b0e25a2530c4390a65295e37886e514ad) (ReplayFast.packedGroup 6 0x231445e48b7918a22da457c8c5115d22a646288a8914b2314452488f918a223a24bc8fd092d029647e80a4801323f400448cd91fa2332476c8fd11d923ce47e88fa91af23f446b487f921e21fa33dc9150cf522ce48a88b29143245445048d3922a234a44bc919112d0c4e48c831290ef246443b48e392322422464c9191191224e48b88929137245c479467b920619ea44bc9010cf5125e4718496814b226c052489391260292441c89701490026441800890ff21fc0044885910a002258cc37d16312dee0218b9a811f133c0474b4780222d1a595c57716f52bde2b38b7e958b10745624ae195ee2b82540c04115012ca62b48c3e94d71fcc5354b078a162eb2575c59b160d2ade36f8aea955f106455b40538642014a3c3c07d155d0996022826484c30114130412b808604aa131c04504c519ee20a867a8863103c218477f89aa1dfa312c4d30c49188626986208c47134c3114433881e10ca217c40f085d01ae020806a80d3010403440678082019a229c04708a511460238450889f011c22744f1899e13c2097c043025d04b6021812c8c6b1f6c59444f98fae2caa222c4170889020e024808280ff012403f408180920202043c049010d135e26b84f88287012c0a141478096051a0a0c04b02810516025814484fb013413e427b809a09ea26ec4dd0f0d09e6026827884ff013413f44db89b618d228ac41b0a29111e20b84468f1313743c44689883a1a2231cc4db0c7118ce26d86328c6f136c31b445b8832116a22bc41908ad116620c8458810b01240424bcd85f22f324bac4db12e92a660258a989803217c6008666989b13dc0594c4b8eea312633786c2988f2e744184c458c561992621c5e717a531063fe84550d9d30fe27f81250a952e8622a8ba0913322640524c3d825a2b960048ae5113d30ee3b68862918300b414443d191820f4261cc12506b530de3e087b50d692a9e24b8aa711e921de43b8008986b01bc14c4c338eea212a618c25b051130be20a87b28e1f1c3c2464c2d8bb220b2615c63b10d92bc60678af0985317644184c278d020862612c7af0d29308e09e836a9843179c5284c1f8232093c1ad4905801219ec44288c51209307615b821898371e2c3264c198ace16044b4413f900204fc1b5492f93ba24ba60bc07d02dd3056403882c982714043d94c118c3e186c5544c0f8a321472606c7c510c5301e60380a4981703bc0b34c098eda1b620f0c0a503c2301e449891711553016528895a98071e0442d4c0189be1db43cd4bff89b6135c334455f8096012455c45598ab21f0c2af4bfd8f5a147a5fdc7fd08aa157a5fcca51073e26a25fbc307061e2fd61e988c19182029244cc90f11312fce2a386c497e31cdc416496b8af216044b54449882e1122305c18f0c152fbe27f85670a392fb63a2883297d71ea441645198f5a146434b4be98266156a58cc36b06d204d458c4be7826205925f2c26d06d12f8e2dc85b70aad2f863e8855a97bf0f741ed80b294530f0459e49a394521c0c37589a2945326743768a2895bf0c6c56f4bdd87da0fbc0594bdb827205b25ecc44d17ad218603b80d490bf21843df885e8d6f20c43d4851c8d631adc3dc86b097af13fc2a64b2f89d21e7203ac075165d2f563a6883297a7201c418492f925e02ca5e8c1190c1a156a5e7c8010fa52f3639882bc979715f45b042b5856a08625e4c07b053d2f1e282860f0a9121ce48b88730011232e48a88ca978b1d145de4bc3824a054a5e0c07d053d2efe38286ce911b24544464bbd8bb220ca5ddc7f70d0a1f4a576c37915d92ee62ae855f0a1e18d25dbc80d176b178441848e591ca125a5d9c2bd07352ec63e18532975f14242c68536975b17cc2e34bab8bf2165c29a4ba989d611c2577c36d06d60bec5774ba788f214e2147c36706d60a3c5d2c7b5069114f63ef83490fa214e229ac5350f7614f25d1c7bf06d12e8603e8488973f176428f4b9d8f52147a5cdc121023a21f25ccc42516dd2e5e2748472972b18342b04b93849e0a2a5c8c26915492e3e09287f506b12e3622686c491770c4445d80a49717076c3264b5b8b0a2d6a44ac89501492e2633786c0839307240c64b87814a239c48b8892970b0bb415f4b8384e20da25b1c6df16c52e062ed851e90f3055c0a8805f10f12dfe27f851e96fb131435a4b7b81f22d6a5bcc4e90c992dde09e836c91bf237c24b4b7590322dce1d78a0296e313fc28e4b6f8cde1a4a5b6c1390ab92dae21286f30d312da6127828696cf01441464b658bb62d7a5b1c66f0e921a525b0c6970f5a14825afc577084a14925aec13906d52d6e0ed8b5696b315fc5abc06502ad2d5638386ae96a7057c14c4b5184d20da2470c2230519220624b888111c121e6190811d02421fa4004887710f222540528b4f84ae0f0c1ab4b4d80ca16240a94b4b887a1aca5a4c7a70d292d1e5928243053a1abc35984c3006a1112542c1e915092d163808b4389d211c25a0c13906d92cfe33e87fd08aa1c1436a4b3d8fe6096c1ab4b3b8e0e0a6a59cc043008a0d6a59bc7ed100e2a6a59ac6950f4e20ba46dc6e304b60a1a448c25b0dde0a22047c4e509de125c04788db122e2242595c5f316552cce0fb831b070a102a460c899121e2302598c745105d2cbe121829c965b10fc2994b2b8a1614ea594c67d08722c9e38286b2964b)) (q (ReplayFast.packedGroup 6 0x30405f8153191a026c66d8d01197a1bfc3ce828b0f360a3438a8775040a19643d8832106521484132802d10ee22c232cc20519b6204c32c867911c6338443b802d0446149425b87588cf322c447a8d0904c919661028503023a14843d982650d22225c45841e39992336c06e812f113e2b64189817d0bae2b34255864c832716043f18cdb1a0232f44098cef1086339444a8d05032605445ac815700a2016463881e3064e0ca443b41e39132228c44988c7112a1bfc2c08cdb075e21bc0f1812f10ee2bdc5618c1319e9078e4f8811919b6001c281811f19ee14843d989f9083e19bc2c889ff08aa121432c8558832716043f18d01102633bc65e8ce51132228c47c80a5116a224c45588950dfe336c0f183af0b6a33740c987af0f620c8419383290a3e148443b85e5005a109c02c83131a060a240a9877104ca21242a386c0832716043f18813197a336c67786ff0b6a33744fe8d011a12342c33c887700b2054c09784ff15ee1ecc2f281930e430c4c39083948b6b14040bc85d319fe16d233cc9c70fc61604677867909fe27e4097862110022d3442489f10eda1dd44ff867d08aa2efa33cccdb0a3e1ecc2f286790625342e66d850302ee147c3d983950ba6179439083129a13204c1e38b8f109a341e67f86209827336c66e867318253416421863b075e21ba66dc413081e148266cc58102ae01645ac8cbd1126231c44a86ff10261f8c67e8c7119b62bdc66c8ac29a0732f44498899118e228c218800300b204bc0a94cf18dfe16046648c2f197a22544418cf710ee234c0328b4d09d211cc2388503023e10842298cf10f6534064098cf3198e054267fc5010b4e147a675ccfd01e603ec675887699fb332466e4cfb8a02172c30885b4840f0c9c103839499f313fc2818ae595ca04ba663c813036e331a67bc893112a231c43b85030a3e148467ac4b1086133ce0d681af1099301e60381e299e319d41894cef89aa134c4244c2f882630ba675c32719d5336e0a881571992323402c88951132232466e88a319b604ba676c8130c32331a675c21f0ce614643d94ce986163274673c73d0e9e0c4a64ec79d0f2a139464e4ce590260f24671c7791095337666e87b1064e0ca4290842d10ed33766708ccb19ba2d82670c21f044e21dc28187b30d1e148266fcccb0d323376215831299b7140c28f852119b3175c2184cd78eda1b42604c24f181133563a388de99a70c2c668c3ab1381333e3068ccd8eea1fac42448ed89e223b445a4ccb8e7219c434a4cc98a02172c28f4cc787962132662c4370e0a1ab2661c1710c1a171a4bfc01112fd33060eb8150990327d46404cbf89fe32ba636c01118d932f6021804102a532ee225876d0d9d32e61128694996f0cac146828b0436093c1a4836d01de04640a94cb58e4a1372659c36906da072c658c0df028532be2bd80f9170132b617d827a9957204c54d4ca984962d2a653c813186532961858749165d328e17984dc9943109434b4c9f89d613846474c9d8ee20c4a64dc67d0f3a1e6c39b876d0d5a1b3c20f8c99889611aa54dc7ed153530ce3f58c32992f220c4698450992b1fcc12d86e3192719bc3624c91849e0a22637c01118dd323e30886191551323602f81df02ad322e0328701051932261538677041d321e2ed8648990b0c2404482d298eb004463a4c838a06147a640c01b0032004448a4c7f8e922daa63ec32f124531ee271847298f313945544c77855629da63ac019003623ea639c7cd0aad31c61e387ef0642014c631835698df006c00c89d6968b01945a24c6d803600644844c6b80ca16145a2497f803625fa634c0fd0116109c02e8223005d318e12b8c6298cf23e43104c5187863142632c2a510f9318e1298b7a98c30c2c3ce4c5f96f6095c181828a98bb094c10e828898b7134444e845298b31acc35784c30889315e054831c98ab08941464c538fde0d5a628c32104ae0a941ab879f071d313e3fb87810d9d30fe0e280e7028d2eb63db87c90a6d2e6e3c086830e69262e3dc898a96f324642ba890e965300742c38918960f20a42e34a8f960e2a3c4b14b078ae216244b44aaf8b0e160c4b14a618ab2156c3fe8458943f1f6c33f87d294370cec19c84a0942b1f6c5304a11898e130c29d4a0f8ce21eca505c6730f65281e3ed86b493df20cc41785d50bd2202446f49cb8f6e1f2429c49af82de05942c7814693371ef43e8853a8da71b4c3e086d6830b0614250497f803224824b0c7bd0fa20ce44a4c4170a7524fe2c18b78927b1fd4594401d928a0072491c94d12c1246648e8918922f24ac48b491592662452490c93f1415243e4a1890e9213248448449039292240a480c951120123f649188fc91f7249c47d48c59272231249bc81d160d136626c8aae894f24f42534419809e1062206c9350819116e26c845a88af136422b445989b21162229c4d108a511462688450889f134422744538822114a228c41108a1113e208844e894f24dc253401b8036129a008c011094d006600c84a6803b284400e49619436007248cc9610039245e4e5801c922b27bc00e490f941e0072484c97f0039240e50a801c9203287c00e48fd9336007247dc9af00392316503801c8943128400e441988320072206c40d0039106e20d801c8937126c00e4417882e007220ec41d003922164628884917b) (ReplayFast.packedGroup 6 0x19e4472463d8dfe064c4b88a4313d218f45008b698b020eb44c780f903a62da40a88cdf14bd18f62c08a371432252c50083ad0756263c4e080f9168a18f4681c7dd14b133ae146820505152da63f18d00964f076c0a8486d84ca0a2a31ec94b143228dc2c08b4506160f5431e8a5f10da1f8c4098ce50cb218ec449888719b2231c39e88e50a0216d42908c070d1e2d64218463d8b020c2c1ea894b143228dc5a28a591402210c4348a53055e332431e8a2b164e081c39e87730f292c9e3f387e5164e293452e821b16d22cfa5a2c30b0e9208943ca8c8b050e0a3434a869905d2017c3d087a7085622546758d0887ab1d3c1ea42078626081a593c7a30fca148452e841f0cfa2c9a157c581191a0abc3d187e70fd21f9433c85211a06316c5a24d05878a0d6266fc1190246048452689d10ff2342a43ccccb19be1d1c189411b8b0203cc08d81508d23242c3bf421f946e28644a5821f19960a1c146824f00be34143a38313112a095c4e886438ff60cac1b983df06d1087e2c08a371432252c113821f0d221e742778581146e28644a587950f3a139455d850301e6147c321887902a2274408c87fb1a170cac1b983df06d51a463a387390d222394442850301e61482684c7950f3a0ba45c3cb8709e134163ca8cdf05d2225267eca390036004400c89228327064c4bf4a318c1a21324bfc3af13ed0946518897e832730bc0c9825119b933d6184828c99cf017c0ec8156955b1f9c4534251955a22ac3f185810dfe204c6778d01197a339432c889519b609441d783b903c633c44d585b519ce336665e888711de225466d88130f3a1e5419484f10ee22d6418985b5180d09462c086ff0fc6339465e8d01102633bc32c889519b6332466c8ce903b60942556c8ab0b021bfc66d8cbd16ea1f6442083af07721cdc678879d0f2a133c26f876d155a0ca44fa89331406078c4fd89ab0cce183431589f90fce24f44538ac315ee047c4e381230d1e174c3fd885b17ba02d455d821d054e0b2a556c3af16ea160450181e303b6176c57b864913f218345564cf1861626aa0c9c19319b933861e783cd112933761d789d2993b087c34a4c71836a05420c9c193185f0ebc4ae4c1383ba19325a1c21b050d2af63ce8c9d09de2252012c287004a0a2a55dc87710f622543b988de832722ac0c94a5580ca0a22471cc2f06422722461c6770d892306021804102a922ae07c81e3875e0eec4bd41938326078c39085811919078e0f187218e42219c4358a548e432af4501467b899e13543cd43d58f3a0ca625684ab0a4909461dc83bb12ed078e2c0872104a21e943cf81e303ae05440da82e783620e42142c41b083a1f4a0f1c58104a21e8c33c85210a3e1f943f487e70f3e1e9437f81e30d1e10b421383071a05078e2c086ff19b6078c142830711550a1665e8893014a225462d88c711860f54142843100ca2d0a142ccbd19961ce410f8877071e0e4438f80dd0f2a0a140a941e38b021bfc65e8cc919b60c4c43a8895118e18f421883290c8605440f18391060e0b9c17582870d221e52194c3070f361e741748691050d09462c08cc9197a094405081d716b205440ab81b5036e046c0d880590c9619242eb8cdb0dfe0ca43d587a70f52205429088e510ea22144638431043e1a543c8828704160e32194c3290f620e42194ccdb0a420b8c194832710e6231c2188ccb0e720e4c142871f0f290ca655d87b285c7239443a8885118e0ab61938a0b086109462c08cc919b61c8437f82af060e22ac1038313041f13942eb879d09661492103c5810dfe18f41838cbd1992336c46882070f561e9c3d485210cf21a3c4728875118e10c419482e30f2a221434882ad04a2083a31ec30700ca13a414582e90f350b8e2c08cc919b619e443a88c70dfe0c1c290868f0a3e10c4194879b0f2a190c3488151050e037417182e707190ca62c08cc919b619e443a88c70a421bfc183868f0862147c175877705ca0ba41ab8451050e1a443ce863d0c860e342a481e302a1081e47a889f060e1bfc2c08cbd19920ca427f85030c4a19ec4718059040d22ae3b987950e7a1c5e1d7868d877226aa103c5811992336c4728875118e081a33dc1530516095c0974207915216046648cdb110a0944145828700ca087c2188acd02fa081a194c307197a332466d85210cf20ca4347867b0f660c9c43d887311be231c3b9879b0f2a13a439c84308cf70c1c346867a8d1f0164016828c8d1b0944104828686530c1c003800306521ecc33dc67b0e361c5c3ca467b860e21d446f88c70cf61e6c3ca84e90d1a10c233dc3070eee0ba433d868f050d1c8651d886713e50abe2c08cbd1992336c44a82af0f52205433c8312855f160465e8899114623e444a8ad9014a230c45a8893118e1bfc6648cdb19fa22ac15787b106420c9c28f8521195e19e41ea8877005a05f418980590512055c13286430ede1e4c38c8392855f160465e8cdb0dfe33f456c8cc90e421eb427f862511c60c4c157805902a6055c09781db02fa0e5438c871f0f260e443218353118214925dfc30b05150abe56c8581197a332466d8877055e2efc595843115992efe0be8207072e083c12983d491c713942eb86448e432b646648cdb195e1ecc33c817d0e4122ae0038003065233c233cc51f096214820c9c1930cb316043f1805f02ae))) (q (q (ReplayFast.packedGroup 6 0x144c07085c69c3f2e74416473f90121cfc4174e1d8a421eb434945cf8b9e18443244e1b849e0a6270cc4e90c8925f6338897c9c2f1dd4361436f870a0c6c18a8bdf016604d41b74e15827220042c78a9e9c2717845f64e0b8fee382a6ecc5d51bb138462e786110c892c8e3ff8b22979710945e54e0f90e6231c2174e0d8e8a2a1a705c78507c2216a584c37d161138261be813502d9381e0b781bf02d529d63eb8a749c0b10945614e038faa1ab2700c67d167e1c646204dff817602f43ce4a718fb629c26fec0bd0172192a6fdcd1d0a9137e659e825b0f5e1b0a6fbc0f915ed1d0e4048743105d37d60e8840a9be726a43a989e49be311342a74def91ea188a6f6c1df02a921f612b825310f937ae0e681409bcf1fcc0928573089a379a6f4c3231129379e1ad8de58f6215325ecc7f3024a2f626f1c15301e603ec43b435386a605526f0c4ab1551377e33e868104fd37763e185389bb717346ecc80b1061375e418882f096e173446f4dd5839a051a6e9c6170c1e2aa26e8c11906d9373e3d386929b9b107c29d4dcb8e7620244174dc98ef21dc45544dc7806200e414e4dc589d21b9c51f4dc3849e1b1a6e0c5c901de2f426dfc06309da36ea6dec0d9025536ee373844d08e1215609c8b6d0ab21f4442a836a97131b743f587751711312e36e8c4a9b7304441238d689b6f03bc29b4db58b9220c26d9c7a7105936c6088853c9b5f107c3494dad89d2192a6d5c55d0aae07346d4c0df0281369e61987a70d812ee62ac855d17721f440e7813e9b4b11343634da386d20f044274da182de037c0a34d9f822214da6cbc80f1b2d335627f85488e731ce466a4d9d851601440b64d9b8a1214ca6ccc7751866213c4078c8e9b2f20445544d95823215626c9c7ad0d81364634187d29b1f17cc29b4d8d902221226c5c43b163d31e62778c789b1304942b78b8f0f62152a6c3c44d0d81361627487010f35360e3a4879496ff176c5bf4d818616322a6bfc105022a275a6beca6b16f535ee1978375172135e626086b09aef1c944204d75847e128a6b4c3490a7a0cc41978d689ae719f436a4d71823218345304d6f8fa214da6b6c58d0a7135ae2cd85389ad3110c20b4d67938a20344e8487f86b60d5c43f81b5114604b26b2c2fb05fa216a6b1c7a309fe140c3628d6190ee357e468844e9abb0bd410a82bc9ab71e2c2354d59889e234c46f489d8d861b0412c889c97a305445e88648913b22742274d57837e05026aac5370076111a626c6650cd618bc62649cb939613045d64d5380b203dc0ab4d518f56212a591c37b17be0da41b58277164534ae3a08d2a9a9f0cac1bb836c9a9b0cd419b84168c3b237c30e88829a97089418588da86470c8c19288769a9310bc464888a9a8f04941ae4d458fb610e43598d438f721f3429c4979875a25e26a0c78310b534fe3f68615109132ee3f6854919762122454c5770a4a33242108aa88e330bf413c417d8d261eb428e40dd872203741c783910e3205f445488e49a7b1d344174d3b849623ea69cc13d0a222bfa56ec56915b934de2b48b7e8e371c6c3d94d35878e32aa699c321078e2cf2698c3c50786220a697c51306621f4a694c17919f53446688895b13be16040c98d29075a25e4696c0f9188f179c6234d2b8ce232e2694cd1113a5349e0d581b70c91282e1938a0a9a4b0ba417082869a4719c43494b4f86422d3a690c3210242341268fcb4d03562d6268ec7ad0d8925f646f867310f5247e48f897d15510d4e1a9828a99c70c4c6708ce31551346e3ff868504ea1b4268cc3ad12a5345e216822716c134561e3884a872f0f1c1cb4d138a0214723bdc77b1095253e4a78a1d155134460c9880d19a227dc417874d075626da674c1d70242055266fc06508dd33662c48a2299a71dc44254a0987be2822668c80d105e20c43a685e7193b327465ec3ad075625da64ec9ab076e25ea628c06508e130062f18b698e9620b248bc331122d2ce6209840f0a391a3e347843092532ce44944b45899e13543c948e78ce63272470c67d0e0a1aba3b9ccbd19b62aa232cc9b3124a26b455445ab81de29f20c9c1930b5518f628787d28b57265c1d789a487ab1ff42d542078ede1b020c9c6ff0c7a064c10389e885b3087c43d82af80b2238210fc21d04a60a1a107c35718c60d62103c9711486160410387e31026083c1e58cc719da33cc4268a5302aa183430f80650cca29342c88a2a841f280410785810fc633944098a01146e28644a58659112a0eb41d5898f138216d418583d519d20c4c39e8cd8840f28044b88a43040e083e07c8d0e840f290c4b88a0116d2081c6698a00840f290c4b88a0114be30042c0820714a628044b88a371432252c521820f075a0eac4c789c119ce087c16c82af18a22742157c3df0ff60dcc1958d1106d60c7406981190cce183431588a71499087e1ea8883112a224c44388cb11ce337c10f8c070b6a0c4c39e879d09be13c4333866b08ba18ac2d0421f87aa2d640ab84f100b21e74218873d0a421404189420f946e28644a58b4519a1081e2c08cc9041e297c5008a371432252c10f82af040e1dcc3ca873d19a130063f489d107be34441808c009a230dcc2054c018fd227441ef87e7149a3444529862b180134463d18caf1a1f0eb44c74d0d889e1b12685c6810d69337e3d48815102e) (ReplayFast.packedGroup 6 0x3c4e221843f1e23129c787c0190036105a786c7db0c021d845234f0b8d021f4a784c43f0eca1ac24b7c33312dd3c1e13a8aa49e0b10ec29a4f0380362312780c04b009e157277fc04b009a0d9a77ec1b502a93bee33e823d0d653be608c8ef7849e3bd61e083669de7180464041418a1205042ae4deb9bd6155a775c64d0b4e1892399c73304312b7e2848eea936b26d456f4ea7936a3a9a1b7c9b506dd39e64da8e78977326d45dc4b23936a2c8a008c9b5002100664da8018803726d400d4bdf936a2f7a578c9b515e12f764da8bdc963726d458d4b19936a2c62577c9b515dd2a164da8a84816726d40594a6f8bb229ba777c7071ddd3bc6299803b0a6d3bbe33e8af5168e3892776c5bf0fa53bae2c68a149dd31bd434a4ee7819201fa772c4390a693b8e08c8ee186660db276fc41f090d1c8e3b887229dbb02f43cd4edb89de304a76cc5db127d3b5e44288d89dab051c0b44eb58b1e3ad251cc5c917a527d6226854893bb1d2c41949b593ea28e41ce83ab13ba26d4769c80d1a793b4620f86989d9f1d2c2f488329d9b21f41ad4a3993ea0ebc51c4ecb83b61922764c509022214e2763c23704963b16286841a84f3085413c4ec38232153a760c32b06ee0d2275fc13106d92d764008b5c98e731cc36c46b78bb2109435b4ebd84b60d5275dc58f15193ae621286989d6f03641ad4eb5822234a2759c3c1166d3ac6192811d06b5314e1908c529a131e54684879286bb053c145435586ba1e941aa4eaf89fe04942a64ead8f5e1e841ab4eab90ee3aa647484f0845b09ac1164ea78eba1d9400d4ba980c62ea2629c3c718a53a96195836a9a2f03ec68b4c8381e6320a166c4fd0a3d023e04782cc9d47110c4cd4ea18dee3a7e212857d1c39245e19789169d3b2134175884897d314445f44e719132228c0974e3f9cde0da410c82f707e50ce61bd836a856b015c59e422d86721a1411682b498ab1bec62a41418a122a346d581cd1cb600340a04cd7849e335a71ac8270e560e6a0c1c183160d38c61c2807702c9338e3f78ce28cf7011433d4ded80be37b26b1c4131ac5161603085849ab310446ac4d69802a35a267cc41319f12a862848aa098df2094410882318dd33de2ec8bd285c7103c1714cef99b633da671ccef19c534262678e30915338d4454467b8cf634226b1c7ad1ac52aee26a8aba9c1f1fd41ad4ca58e0232926f4c0411bd116162c28ba89bf3103c7384c9f89a6327a6e4c4d51b9131e62678c789ba7134c6e94a698fea29a243ec04510f936263fa8d889a8f1fcc6fc4c4d8fea351a30ec4d30c3930462698c1097ff2ffc62645b5902e16d2647c4d3191d364e3f88d929ab3134c6ac4e018fbe38fa6dcc40f1c1d35ee3ef8db89ad3005c6bd4d298fb635a267cc04319f1253e51d894e923f260c48f4aef9cb22bba5a3c075168d2bd63838af4972300545c84bd98aca2f62644c7051c012e6640b8d2892c30c9c64443198676258211dc31904752c863ed8b208dc31b845cc4e3b8fde38ea550c7d715412db64008b6c99f7204467d4cc58cfa3312556c5671559316e0238c5a96ef20045bb4e73900239ca5cdc8211735313e3418c4e98eb26d463a4c6f93ba31ba715c04d1c55136602784d888b7013c22d4459809e1162103c5010a06221446c88e5089e081a6f4c05f00b237a2650c66f0dc2328274dc7b50f82316274cc10d1d2f08fc1a44e959c0e051a749c0c901053a46066807e9d1f10e429c4e8d824a15bc5934e8b89d21b9c2354e8989d211aa743c25b1bcd3a1639b88329d0702a403b814702d938c63c88e309d0312ec26b45558aaa15442424e7f8dce11346c9cd930a9939f63e087b50d5d38ce13887ff1ae530d618d8e32847708ec61a447b8ac211ec2ad4d598c2a18446ac40758e1601d273dc749060a1e52590c4390e162c826b9c7071ae529f633687ad14fa1aca552ce591549115e02784569cf32f7c09f80b29c4b3894040829c9cef1f442ab4e758dce1dd461442d785ae1c943b54031801e00c46e3803b05421acc177867d04fd2d9607c8b6499271b846494b91802e2e42739c511027a1582275c4eb0c952e36370866f171939c6211842914ed39be1b681cb06d139b60e785609cd700ec2224e6982322f5a733c76f05561c8a732c58509d2395a731c989076226e2730c50d1cbe1f441a44e5f845e08fc20d4e5d9b5e14e272dc5390a6e13042234e59809601341b64e5783b617843264e5584360d22729c7f11ca31e9c3624e4f853600cc14f4b91866a2e42037c31900de08ec1504b51866a2d42726c7cd0a75347668e854c9c9709c41b641c58e9a2a1a073c0e70389392612182a09c8f201c6194e4589861122721c7750fda38e2720c3c7194d38fe29b8533020a105a71ec745156d33863f78ce1112a18644264c4b8fd6312a10bc2170662245271dc321078e0d7a71cc66f0dba1b0a71bc56913f138d6209840f0a4538ce03d82a09c6331e43c78722838b07140a14aa18b162a82717c33504ea0db2716c169006205b2715c6cb08b138a62f38d369c4f0cd420c4e258536032c14e4c6d900e2ed25bbc33716ed2bd633e82430462106436a4985930a31b21b3caf506cd30a622687ed0c2a1b043d388488daf1ff438484550dad2e7e5cf87a91851388e17b82fb043118f641187f90c792df62658b7c9c43)) (q (ReplayFast.packedGroup 6 0x368c1278c298d861e9c666477d86fa04e46148b7f16021df2761c101026205aa567cacf021e1062063c6eb089a031a584c2710ffe1c1c57a8b089d1f01f421c870b0911389e024816a9a9b1bac2268615018d268603e837d0e1626842458489087a2be46a6813102da03445774bb98cfe1cd2063cec31ded0256063809496ff04e45dc41e593f6079409589ff15a627e45bf8a0118da25ec0e28bfd876e26aa5bfcbfd13ee1f7c19581110ada1ffc71384fd16fd389e6c88537192717cc7794bfd9ed613fc2bc8b7f8c2a152c08c8f6495a70ddc19587ff02722f845dc8c0f02021df6086841885470a8c10c43e7836a152a0f2c9fb0efa07944fc81ed8ada03bc084811112f62dfc4fb41e58efa265c1bb86b90256200409c8bb9089611640f689d3102604e409581e483db04e440080ef132e1bb449986b906663b847b4836b049e09cc1f380b30d6e05b40f6897b15a615e42ed8bfd0d891df61bb86b902561df461489f90c2a274c4098ccc9853200409c8bb917c205ac6148458990f31b44bd4c2980e6389a5f0c80102722e060b5816901922bba5b6c0c30c9528c63ed8e8e83cb1bb4666860d0ab2112c0f246378fa2389c5b643718faa1aca0f2c77510021b0436387a7049e30cc42483c10c1a2f841b8412b940627ec095837d0656079408c8139026205744fc86151e3a27dc3ef834905cf08bc11f891483cb18dc4ff812b0ac60b9c4fc86151926166c4fb84ff03ca03bc0848b8112f507962cd89f700fa18541be856302ca07440f28c8712f507961be807d02ca36f40f28c29078228c2649c9f906560df42b189f10b3e11343ef8111069209044fe854919261ea41278ef510990b9e31b832b02560df42b188010b1e16541b589f708b227c41e082e712f6176c4ba851f0a3a03bc21289fd04821f741a44f6d821a0d22173c32b02120b9a78ecaad13f13bde2a487a90f5a213477b86c49cdb11342374949883625226dec07703da0592614ceff1e3a0d9a518c775109d25d627e87a914621582173c13910020df472c836b06da25d4173826905f605940388077083639b4059412b940618dc4ff89fb132e158c6de89f70b1e166c4fc89f10256274c3bec3a5074e3acc4bd412b8dda30a43be8615089a24c44f9834b029233b42a4854f1752141c0954dbd8c6e27ec6de8f6b99ee28026dec563126227b44f9834b02920eec4bd85db1ed627e430a84ff155a1924322851f0a3a349c6de81dd032212ac44f88a319f60c4c44c880f1d393dae3ec83770656158c40081390b2a0e9c6a7836b08b20bec1f98afb039e03bc1668560995b32b46a74f6986663b84656836a9ecf10442098a0d0c2a1522095c899114604aa7afc6170a9d3cb622689809aeb010c023854e8d6f012479646378ffe0cac1bb8e590c6e09c46a78369027204c40ae86b709b20bfc3c48f5f045e35d27afc7ff04e2353c0b1815d02720ddc1958f5e8d6f1ee43428e97083918de4fd8a030d6e25ec31b8eb398da280231bc9fb14061adc1bb87ff065639642b187d91d6627e430a8f65023204c409a815d155a152c31b834913ee13f43d483a71b222a6c0c383c1126e0da464082750c02126c01e853a9ecb0ddc19587ff06d60f041d38cab13a53ace1bb87ff027216546a78c0f04ee3acc7aec101021a2452771c61515593ace1bb832b06d61f641d383f315f73d741a446b786ee0cac3ff8109077625d450189fb14021adc4fc8eb304ee09d47b187df0b360d2477183b7026226ac48a824b15f627f27b1c9fb1ec30eec7acca0119ee27da759c37706563acc1b446b7877628044fd87ff06ee0cac4ba81090ac604e42c785951a9e0dac0b289f713e209dc7ac87dd0d6e27f2771c10906ee0cac1b58f5902c938be4fc861504e21ffc71787a91026152c77189d29c5f185413887ff153621241e0876d06d21f3c26c44eb83ba13aa46bc8d71169325e2688c96981f1ffc7174b5f884a303c5af4f5f96120d2438487df0b3d3d7605481c102ca3d6e01980829eb304241d2834907e600cc054808292eb05844ba4f5781fe041c48743e58ffe09dc1f2837092eb07b457742e78a2204f407689751ce5037617380dc9eab1f7c1a4823f1cb538fe1ba827106561a141178e3e9b23206c6c84f07802e3c1a795c105022a0a1278fc7bd0f9e09c47958f1e9ea700ec35943a992f6274c1d489aa9ea32084411801a9e9f33c43ce4b1f8fb62c7a727c75d140d35ce1be82711c9e35cc713836c9e9b0df41388366963f110c58f436f84e20dba601c82118053d2e138836f053d3d26411863110c509262218249140d3d1e0fb81e7016500d601a8e5a9e8b208c318885896231f5411e8b109e87163c5644f41886e1aca79fc16902de04dc03b80b29e7b1dfc79dc00912213ce63c284d89e6f208c7894f359cb22f7458c49a184d22682799ca1f1e253cc61e0876d0c1a217a797c06d02dd3cb603c80b29c9f01c41be827106ce0db47278dc715e20592795c707168d33662c08cd889b31b6426c86d09e531e0434186d89e4f004c005801512293c963ad86b494971f943f38a4a9c9f1f3c13886d51c9e389a791c821143d3c86383867d164a3c7c3e94f158c023c5278fc2711c4e35ca78ec26d01653c6e28887d29c4f0cdc7134f198bea165c2d94f178022006400d890e9e2b0064008801b0039) (ReplayFast.packedGroup 6 0x166c6c54b8d8fe22e32761c3771d853a661c18e9895471f6c5514f1f8f8a3c7a77dc7071df538c60fb8e309b4720046d1496b8c7625aa27dc7dd09f53b5e14089a287cb17dc76b412b8faa04aa199c33307c93d263fc8f489e8b1fe47a2496f8ff625ba601c7f718053ca63fb8f2884f30bd413c49178656245a588c67d1621148e3d685229f0f1bfc1454f858f2a1e6c25784f0833f1794046819e9f071cdc3ca4f8186460d627bfc10d0202248a7becb3113793dee2f1875110592d064008b409ef31abc62c87650eba0042344c7270d113dde034888f09e13c0e00c80111e0521b6675886c9eeb0e3c10582629ee7103c20a86929ee301941454f6f91fe18825c3c05f00ca2e1a7b5c041008a0a2a7b0c74d13613d56585844882ff022c114805b005d04ee09d817f01d93c966e38e249e2b04dc0b64ec789c63042762cf4d15e205b2759c07702dd2a162ce8a8502d205bc09a86b68467086c5b182329ce308bc4914e618bca10ac28e4e2f882210543604dfb89fe15944fa4de18ba220c25c1c0c70dd6113442386c691fb08945b141ed848207b2122c66f0dc632e211cc7ff170508ce1198239045e08fc47d42339326091411988fc99af314c66b884a89f708dc27d4da7808639c26d1c511027a156a5afc33111f511b623684730dd6114a37dc6fb16bd363e3b38c80911f223c4774cab919610ba643c67f0d5d25ae2c3896b12cd01be0378a02982710e431a8ec70a712fbe080810d12012e660878ac49593018c43e406f80de27ea273c7cf06910ad63ba8da682bf0cc40808348825719fc792406f856a04ac27389c702be280403789f9166e0f1c4e983a5190d057e15a84e70256271c1d389d3078e2e640af8ac89733163c564ccab13f1267e3eb850b1b1d17ce37b899e84771c1c1b841a58fbe3982037c3830fbe04442c785090a7214dc60984c1034a18242db8bef1bc21f14196832f1cee156c1df8419026e362c100845904761b2c03741c382223b146d1850d1aa9057e1c181110fae142456485390a6e17cc60981c317de37843e2832f1cee156c780841702be08fc6c58b990532116436582a09bc30e0c7628da297df004c5f741c38386136a6aac34904823d52609c383022205bc0b4804900e23b140998de097f735546cd44e793ee139c7b54b9982de381c067820089cf27dc5fd82b5074e274c1e38cab074e274c1dc89ab03c60c841e3881317320e440f882a5055605dc67689f9078e204c2ed8579126227b44f981491bf638ec096889f11460c4c44c84e7182537ee425876d109a24c44f689f3049e37ec4f886d7186627fa6fdc5db0af2327c32681dd032222a2604c4d509a6213a5fdc12b138d2fbe1c181010a2204cc0b5807d14c10ad615a89fa96ff15ac377844d1bf5190630a856b1c310ad6717897b1d6604ac4cb89c70c822dfc3eb8bfb13f204445f7856d0c2a24c44f682b514d22a6c02b85370252203c40883570b92095c63c8644856b1f0c27e87cd056a152402b884f13fe112c6044bfb8c82265c09589c716fe2fbc5fd4d719ae221325fdc509025624cc4e383a713a6204c1908053109a2cf408c860d13fe2fec5304e2f8256271c3208b7f0776280478a8e2f13f13c56500810b0a121f7c51c85369bc30cbc20b4c298eea30a26cacdc91b2e212a53dc4ff0a0604b219dc33b14f519065bf812b138e265c4fb8f610c820f1c4e983a71ed531ce12d86ed0d8e29fc2258d948c8327dc0c7812b0af2271c49889ed13e63784306861513f23c544ff8c730c823daa78ac25b0dda3af47568f149bc3176c42680570c9219143d4880f10220d5c0ee81d50a3a095c6f04f6984b631227b2c9ab1ec70ee45004f619ec225ea78ecd5106ad3c5608c855908961b1277bcae1007a122252bc22714ad3bce012806898e711545fd811918e53026604835698e71ff41aa8359049e1eac02b884b0c1a1db46394e778f8a39da5bfcb7f13f53b5e2f98f1496ff2dfc2c7859b1dae158c09589f313da24c44e3897b13f227c430a8ef3078e274c1d38a010bc23862779c61509d629a454d8057109e3864094835705d2177c6cb4b7f96fe27ea589c7d90e0a19f45894ed981fa2bda5bfced7132e27dc7b5812b138e2dfc5f7c3c71a992dfe2b1812b13ee25ec2ed89c713da27cc320859513f2185427f8bef0c92015c28f802b03ba07545bf464193ee25ec2ed89f11db207740ea8e190c8227c43818e190c220ee449889ed135633c46c2879d0e9e372276cc9f71db227c2770c043008a0d5276bc9fb1ec6163c09589c713f20eec5008e2f966e0f1c1d289d29a9b0e9c4e94bf39dae114238cc6d50d9e084438c42b584b61bb415a8ebd1d5a2fca5b6c0bf16d92dfe1ab8359024e21f2569c76d049e1b4a52bc42d0d2d07b6125823711f904ae0958a0283cb396c01e8538825704ac0f281ed0efb0cac1be8ec51d86368a0f6c9fb03ca0df409589f70af207b45698e2e83db27ec4fb857903ca0df409589ff03da01f44f884591a9a27e44008b7e83db27ec19581e506fa04ac761877d0f6a200474c89f9122a08bc0f683488efb04ac0f2837d1d8627fc4fd89f70af224cc3be845b13f2185406389f11342295a762c07d00e2012408887df069208bc1208ec51cb5368e08887df02d60d2474c804b045e397c20b853894af0cac1be8a570eea)))) (q (q (q (ReplayFast.packedGroup 6 0xc846908ecc9ee31bbc7b84f31824a37946c98f310a9d3f4e1d2897a9f37209c7cd4fc1865e24527d9c30f060e2aa27ccc8cb11d53ce63fe85090fa60cbc6a842a386420d5c1c7824f054506ce1e583910366213279bc17710f53c8e3b78f989c9b39345034abf86560dd455f439981f23a32109cb9b1806084c1cc82f705750b961e4838f05ca212a74ace8d13f139b624e84a50ed1389e2b384ff155a15240938bf297bb1f0c3da85f70a652eae2a585490252325a59ac30b1f652b06424884f05be365a4d1c753166921c674a816a8d43012c71342f993fa26ac112899683e709bc79c418182260cac3ef818106921fec72c8fe105f214ec28681f30cab092c7f342f98ff60cac0c08e5902261f7c1a48fe103e608dc350803d0a1a12020f9c3b707760e941d68fd883030eec0c041a387da0d8410c872b057d06061bb83751fc21fec1d6832b02261f7c7f283b7074a0604340823703e612043e485090a160be432a8871151e268c560841f0e221abc39b872b0432093c5d581a314b92eae41787a7101a27844ec8fcd13cd2b0638886b290e310e45d58fc08cab1f7c089832b0ff63f84240850b0a121f241ba83ad1e26281c3598711175621c442d885d196a02c431942f98d021fec31a827508ae086479486d905f20afa240c53b1e463cdc3e941f39fca060411b8681076e0e941ba87fb06561f7c1f6836104320afc4108a1f0e56142427d8d0b0872115c7948710834726944b88a4d145601947364181875a3f944998fe10ff60cac08987df034614ec29b8f230872110c20b8f131faa06045608fd7027a18a47e941a3874a0ddc1ba8fe10ff60eb419581130fbe1f343e485090a1a142c1428443049614d42408bab0caa068c5ee809103e5120622186b30ff6168c7e084811eea2df401f46558f9a110c3ef824b0d663f8408985350a161f241d2837706ea1fec5d581a303e62df400886550e2107ce0d3803f03e6021a32ac7811806195443141a3831a068c0548087007d3f9e11b841a9fcb0e941d68a0113a627f47f1c80d16611cfe39f874313793f063fd8a070e4a21c442d8fc110b13f861d286030b920eb47f04e9786560dd474b4df3906220cc4068df29fc328047efca5113a53f7631a8237049610627edc1bf02853f6650089ab13a627f43a98a729faf208c2e34aa584222a927eac49d1046111c35087d29fa70cac1a483770b450636286850b03193f46088859902dd3f3e0fc8f4700dd3f363f3844d0dd61b127e3c32b06e60da277ec1ad1df9302627184ed181131162c5862b0a122b6c6228661037e3f1a7e5c1251499321e3ae8c8698470cdc6114c458b1631127e4c60d0a9d2e565ca8dac9f8f03440ff4fc5898e1daa50bc411081e28147458a169a13342440a8aa89f5b175c2e5851b1f593b7e2928edf02ad38a63d38ee89a071f64681448781f238a2148c34906da0a442434fc395e2032414f447b8ac211ec22c4fc187de18ca7d0c50f0c623e826f2c7f51bc93efe0e083f0961f1bdc2128e9f161e14927dec1b70c453b7e0288ede8ecf17ec3b38a469f771b943614fb989fa32ba7dbc73105f213727bac4a71ee93ed6280851e9eeb00647ba4fb38dea08941434fb1843a09544b045fd931e17f45294faf8436322a638c1ad18e1083610687b28f4328cc3d04d5d8fce33524a0c7dd18b11e86506894115511d5e2f187568f331cc46ae446781360bac3cc879508ce13c23abc757106508363d0820d06b527762f189dc9bc3202c6f04fad92fa1a5a193c327054e07c2689c5d11a252466009800b12313eae195837716b92a5e1ab835904be09745bd456f8ade2a5a795c4390fb61c2c12086b31a8a1f043e386811e55362630a8d889e233bc429984351e213ea63e686851aa13e9e1d283a312ed3e9640981750c32015c1c84e55996639527d1c321171d3e862b08a990b8d3e7e2d28f129f3b19bc6d74f9b90523c4a7ccc6750d8137960928de499af1fbc66b4f97808e01042384d71902635c40294de59bca2e3a6a8cef11c0114162d385050a912b4e0928d5115a60d525ccc4390e162c0c5cc8d449e0b043c782403d807a105a34ec5330d3a1f4a7cac7c9104e20a47898532959301745644f2f821e3cba72dc07d00e2396a7c9c115020a24627c8c10d04960d22738c23f1ce13e3e45b89129f1b293409c89709f17275440988e29f130dd411c4e4b86ea1ffc72548dd86ea23726a8c7ef1aa22e3a7bac01100360a127a5c1ab19e61eac1ac4f358642204c7ba8c529e3b1de412b8f1c836306cc0d8805706b12c463838b10840f13fc1034c738fe631ca0bfc0f702fd2e1e2678b869e431ffc7a541c38fbe070a783c7db1e4135ce3ff8d729ccf1cf473346e38fe61b8a6cac7fb1e692e863ff8f068f471c245d042078f46081a604cc091b292e7e2bc8b9e82ff10a40bf4afb83962bea5c3c041170d3b161be8ec484670a041194b7f8fe22dfa6aac7df1aa925d63d189749e970de47a54c298fd630a215ac7eb0569304e3ed8c1283870e0c0e1497d882a25f271fc7ff1c7d3c863ff8f209ae71c1c6b94f698fbe3caa73fc7f11cfd399e40a8e668063090c018485590022152688c2811a211b8e3718f689e6b0df479a436f8ffe0dba783c3351e0d2e862ca8ba082770cdc09d423b8cfa08ea6fdc7f11bf5325e0238c969b17) (ReplayFast.packedGroup 6 0x26fa36ac7fd137d1b4e38389be8da31c244df46cf8ffe26fa350c705137d09f635c827c84f71ae413d44dd8d72137213fc6b904fd1a0e36c89be8cfb1b4c4df445b8da226fa22cc6d5137d02be36789be815b1a0c4df40a78cfa26fa037c6b908b5013e35c870c809b1ae422c404b8d721c42024c6b9100500762bb8a6e802b17447da400b92661a840258943009a0054024801d014e02bc056892b158e24cc0278919024a18ec3f4800b00dd004e0cb81548017013449a893b002a002c009839d07560eb44eb89271212014c4068d210e86376441886230bd22a9a037c04b1286013400a8049003a029c05780ad12562b1c0278919024a01bc3f4854b0f520eac69e8926809f07ec1c08fd08097029c05780ad12562b1c00e804d0fd2013c02585090b163c042ac87f90c1a25444998aab073a24ba495c0150016004c499839d075e0eb44eb894d1842242248ec25b1f7502ee14380bb0511245e0328c3091af091c33f8e4e8d430ebc4a6455f88a2235c1314541956e00b4349401d926600540058013003a00540058013073a0ebc1d689d7129a2edc48440cf82423302037c0cf00de25342b1804f002a002c02580130a8224645bc85890a122a7c2ac893915fe1fe430689bf12a2201c66645418016004c00a8563019e044435083811229033e00a800b002624842bc857d0b02251449c891d12660e042af406f80920054005804b002601bc49085790afa16044a28939123a24cc1c08ab880df01bc06789390ae216244a1891d02222a82067c06f019e158c02687e9002a002c009891712860e9c4eb8aab0a82014a48bc0cf009a02bc05680a7009e012c2ac860d15560e9c497406f8ac601343f480af015a029c02780150016012c009801d165215b44a18a9f0ab21fe4306895100de2aac1d0892e809b00540058013122a24ac48b8eff0096013472c836707821fec4a888130ffe30cc4df4e5986e624aa48bcf271256002c48b83731cb13bfe49580ad014e02bc49780150016004c77f83d712293bfe4958eff06e63c9a798c5c915ed3c767c7877e9e33014414c4f0f8a5a14c40b746418bb23592275c4e91c22190430a85df0c9613ac0ea8dc915821e6a348cd571b962a1c41985dd06261a4257ec23115f905867a3816115d93a9e03e8385054127fe2ed89fe9d1f372456087949c9317645ea4bdb8b2a2f6a70fc0711c91363e284858f0a6d35963a28e1e95af0cc456b4d57901617344164c618e9a3182157c30b055d35061e68f1c9557204c5554cad86160a1a632c12102a231c40d78a68913704840e981508ef7176c2c087e901f2055c0a88acd19922e7432489e708d202f40908027095610c4463889b112621d431283cd0ef52e2e3fc885a94bb03bc28f49ff83aa19224f3c5db171526fe4ff89e713fe26fc52e4c5f8bce2bda4dfc9ff07563b4c4df49e7873a279a52ec3af14b931160868f5509092f9e0808be693471be44d14bff86ee0cac00b8131195a0daa5fec3cb1f492fce39b8a8697bb317462f4bc79d4e342a4d1c22513451bce3a286f30d252ec62a58549023e2fca5ccc7e50dd6113479843a597fa28041d28b7f9da6274a542c7030fce096c2268b7f1f9a2f1c36386170f5e19dc33a8ead06b60bac0938a8496e73f9c5034b5580fa1c2414e4acf8cfa2d52391c07d0b1e0df440081391c2a2c04567816a898b08741118a768893204c1558722839317040e44037806e13142244b6f860e0c3c44c4b0d8a2204cc2ae4b0b87be3eaa552c5e117a92a165d48aa9112a138443b805d08e1139e3ef84430496139c5034a7590260e440f8817502ee3192096c35b06ae06d40964767866204146aa475f8f6a2ec2346c15901be355a246c43b086a3c3a23ec8211a81068e5cc870b1d1e2c941188418819f2dd40678b730bee1f5c2cb85370f86219429a84350fa23fbc53a872510b62164317872b133e123421d84390a1a262c55083af074e0eec0d18a7907e202bc17d8949043208bc1a1868d10e211f423c8c4f039f27f40e789c7132e352c4ff468d8e6e219458684751e521c3c0e741a38b2e14d421d85370a1a1f444c583ed0d1a0d0c0d189148d1b165c29a843b0a6e14343e187d1069239645428aa5129116ce7fa83350431123643285f70fae1d9c3af84a6839f363c4d540cf9fe22dd40888113022a04145b9886514ea0ebc1dc83a7068a0d1c1a0868d1fe624542cb85f710ca31143eb8a750e6e3fd410c848d094e1d6c39281cf083e14ac5dd87d30ff6033c27b85b31e321c3e4cb89ff048a27f22d9c65b03fe070442f40cf90ca19ac58680ab0192033c13e82a10db627fc5b789fc839f00542cb85f710ca31145ee8d6510b621645ff81cf07e2196c0ff826917420324387448d961616cc2798b0d0192123424286cb08b53fd63e686871e213fce2fb87d70b2e1cac15f84a7015613cc5864f19802a21942fb87d70b2e2ffc78c8267094e1a1c39582189fe318ec39085f70b2e142c50a84a5093a2dd453a83b90ed1129e253801b0022006420b841b0a653fbe3eb899f0a6e1f0c7ba44b58eaa0b4c25a86989fdb1ddc12c86c69fd7018c7f4c30f051535c61e38d709a2b204c68a4fe78eca1d746404fe5824e2f5a7f0c80d0f65363e3af8d8e9fab049427f854d127a0d6c5c7825304b6095c0dc8c9708a2017c6f188d09d9b)) (q (ReplayFast.packedGroup 6 0x1b6c2418b3b8dfa2882241c597182610e431a8b3b0912120c120824b02223a42538c6a1014e29c27dbc455189d034633280d10cc13ea63a487929f4b1f8c4244f99875e27ca7c8c62b10b134262ce81fb0cd52d165a28d089d1f2d14747477b83b61dea713c7f51c4d2e0e3f58b8293df1d144f74a978fe62a5a79ac3c71e69031e3f580c69f131fac6e14bab8fea2eaa233c2df08cd2e662b98b9885cb204c17241b3902606ca7a5c1ad1e953d563f88f54922f1bbc48b4d418fde35020d8c7ef03612d4e1c28b5287cb165c1f249f58fe227d2782c6e91fd91c063808fea94a70e145294b0d8b2a2c3218dc1f7063534563f78d1495571fbc5554d7b8b2e3e224ddc0ab1af518ee2cd8f048b3f18ec2cf42018c760802304c63b0c11181e31d86068c0b18ec30245a38c76168a437c63b10dd136e31d84da8c6718ec31946698cd226ea331c6631375199e33389ba8ccb19944dd46618cc226ea335c66b137507e60fc89ba83fb07f44dd41e983d226ea0f5c1eb1375189e31389ba8be317c44dd45ef8bde26ea32fc65f137517b62f689ba83f707ec4dd46578cae26ea2c5c58b1375164e2c989ba8b2316444dd459d8b3a26ea32ec65d137513d627a89ba8cb7196c4dd44f789ee26ea329c653137518b631689ba8c5f18bc4dd46298c5226ea315c62b1375194632889ba8beb17d44dd45fb8bf626ea279c4f3137517e62fc89ba8bff17fc4dd464f8c9e26ea2ccc599137517de2fb89ba90cb21944dd486990d226ea0fac1f5137521ae43589ba8b2f165c4dd4d79898e35e27c7c7d50ec223827c4c7c9103620741f24f698daa115422c4c518e0616246284f558ae227d2601c3c7180537761e382a2958b10e42cd8ac493f71ed46ee49bb93760eac4fd4e298e8a38a44164f4d8ae636ea5a9cd3904da2d4c5764ebf866e3afa7a3c32b06ea0d2216cc2d90516017c4414f3f86560dcc1a44f39865e08bc1bf83489e5712ac2178f9909e132ae3b6868293df1bc441787a70d261a544198ecf13de00b42f38caa9e5309d410c4f278e162d2a759c3211fc1294e0fb8eb293c7166c59d49bb93f6294c4dd874d14a6278c4174f21878e30ca3abc80706420f1c6108053150e37843ab80dc93c720341ce89e2851f0cac1bb8aed1c6234e45ef828f02c92516368807d1289394e373844d1ca53c7e2e488329a8b1a0420e4bc1870a2f02551c7db08723514551853a9e23029c3e94f078bce20ca780c03d0a713bfe29783489827304c0828b3a9df7089463f4b0d88aa2c3277ac37706563e42777c58f17c1294e52989fa9daf16343844a53875e294a1f2c7d707ca3c42762c23102553ad61938a749cf301dc0b64e5f907a102a72ccbdf1631068e2cd81a29c9f055c0a981d916f5392e34286cf066a1f4a391c723009a385271fcbdf0815291e3ea875b148d38ce58d885c87fb0e141fe89b51c1704d41b34dc38eea1b942268dc317d538061be827116a937ae09a80b29b2304446c7431b863621820b0c5090daa1f4a005c00b02c135ee0058fce8cab002c32a4c31801630c2246c00b091935c60058d70807b002c01e41a38016068a6b9c00b1f8535460058f2a9777002c5dd4ba180162e8269ec00b1aa12cee0058b3a834b002c0d249a1801626824a4c00b12910dbe005836e9a73002c7a34d2980163cfa4a2c00b1289250e00589429a37002c7b44cd780163ad24dac00b136933160058e5e9983002c7004cbb801639e265ac00b1af5249e00589269947002c694428580160a120c2c00b0309286e0058a1a8633002c18c44178016105a20ec00b0839128600584a095f3002c57c44a38016128a20dc00b0835126e005849a94c3002c5304bdf80162f7a578c00b15e12c6e0058b1a9633002c58c4ac580162b12059c00b0165326e1128b6a8c6f18dc09c837b1c59230e22788c297bb339c0328bdd02a52b960218ae4991318646798648989f16342ab4c4186161e525f5c44d0dd61dd473f81191dea0ad22aecdeb0ab900762ec874517d6007235cc6b919452ffe35c8bfe937f1ae47db41f383e626fa567cacf137d30c679c89be839f1ae40e7470f8d721c3a5aacb55137d304e7ee89be8427084c4df4c0f8d7232d223dc6b908f5285e35c8a169807335c4df4bbb9f5226fa5d0cec5137d2b4e56989be8d131ae43444b9b9c9626fa5bccf89137d08e611c89be967f38cc4df4b11962226fa59dcc13137d08ee11d89be96531ae476b4b09961226fa38cc719137d2c4e58989be86670ccc4df4b23981e26fa58acd91137d2bfe71f89be86df0dbc4df4af5974226fa525c6b914952a7654e89be958f3c7c4df4ab99e9a26fa553cc03137d2a8658a89be94df3ca44df49519e0e26fa4a6cefb137d1e8e3d189be928b3c844df49439ae626fa26cc4d9137d24ee77789be87ab0f544df422d845a26fa36bc6d7137d24e657a89be926b382c4df4933988226fa497cc89137d24ae65d89be924f2c8c4df49199a7226fa470ccc5137d200e47089be8fff346c4df47fd973626fa3fbcc4f137d1e1664d89be8f032eec4df46358c6a26fa388cb3b137d1c3659f89be8e132bfc4df427784ee26fa137c26f137d1b2e36589be84d709ac4df427584ea26fa22ac455137d1b2636489be8e0f1e144df47058f0226fa342c685137d09c613889be8d9b1b344df46d98fee) (ReplayFast.packedGroup 6 0x2cba316c1eb0c5a19a254bc0b5152d3c363328eed897a19a2766c5fb1081031e2b88615018d2446127844b0d0523366a5830b044a1bc43a484690f3a1e541468d251a561a6427484e5004e1dfc21788cd12213b2618582250de21d242348d410f3a0a3465c869909d2139427780270f4e10bc4648aa891e723cc75ac9df073a27da70dc3c107f20fdc0b6816f02320d1c70d835e9baf25fc52148f393ee375c4db83af1da6290a2d8c32110263cd41c888b50b6223cc310417782ee05e453b44698de21d24112830b051a1a643ce8dff004e11a47954ea58fba091c4014e91839a1992727c62b0aad37e634a8ab70cda31da6f4c6d508aa2f8a6ebc3ab13ed369e0f581fd0165301e3678c06968f029c12087dd0da61e1c5a38c589b33096c03289171ee2317411183030612260a6cbc7f90c5621726bec575147935262f785fb1901133e2ce81390e1a11542ac8277099d18de09c837b03f605b431b8d3580f22f7c5ae4d3182220e040b4403582221f7c1c081e502de00d429e4cef8b82136a670c50b0bda285263bc32b0d9e1f4a631c9ab1b02265a62bc6d50a123eda61ec8cb11bd30c66a4806a97ef2eec6184a479b1e2a2443848e180721f5478685f7148e3dd241bc44d09d236ec2a6854f00b6141c30b82d990f6220a151c76d015d06ae05c8a20807300e4151823703550a8e125803883570ebc41b87d5103620745ba8c81054623844f8849b05b2265c38187e313da207c4e980d70072086c3df8247135606ac4ae8cf1050e0a341278bf7138e301e0988d4e97ef014c6638ac8835720dc3ea881b103a320447089f1035600e216cc24100710a8e1d78039054609044cb42a3875e206c40e8c8109360ebc40f89d316ea00e410d88050f7e091c4d586ed050227b469989c717fe25746198ccd07960a8a04ec09d05b127be04e89ee8eaf02743ab4bf5813a393a275c09d09d51a4604e869097bb02745ee477b813a1dea542c09d15092dbe04e8b6e8e73027439c4b87813a3eca5bdc09d1d992b0604e8ac094eb027453a44c5813a13125acc09d1f5929de04e8a76952f027454b4ac9813a2b2259dc09d1b2d25f604e897c87a302741e841e1813a0782103c09d040d2b2e04e8de89177027445d4abd813a37e2554c09d19c12a0604e8d98947702746eb487d813a21f206ec09d01b928de04e8bf4915302744544a35813a35f244ec09d113928ce04e8abc945f02746984a21813a301a107c09d041d27ce04e8cee93b7027455442e3813a0b8a43cc09d10f11dce04e8772892f027424b4875813a21d2440c09d11010c4e04e831291cb02744724887813a221a44cc09d1131225604e8894814b02740524893813a224a4e6c09d18c5237e04e88de9107027444149b3813a2fda4c1c09d16f5259604e8a8087b70dec1b6833907b609ea3d0cc5300a634d41298c3c84f7084413d479f967e09c45bb845688831bf44ce42a38eea0c2c143828d1ed61e543cd825900be1d3c39e8c8f170d06ae10d8d80832702c462b403996ea207c40287cb0faa1e7c3b081ab06920ebc01c8acf06ea274c79089c680731f543e581ab06921e7c3e387610d6a13041dc8441086e2dd401c881f100a0ebc0c9837713ee02741d784a90fc6265c0f189f1126227b44e989ab138e0f1c19082a318d2126c1938391071e035c0bc8c7683270ebc415819303a227dc1d7899703c627c44ae80f916b106ae1a287d5075e06ac3e3879f0ec21ad401d8b75103e20143df899713a62b3c61983c1078e271c5a88ea501be126a0d5c09d01de1f1c3ea879f0ec21abc36d86b5086e107c5ba8039103e1e8406b810107720ebc4fb89ab03c627c449889ed13a625742be80650a421ec427f8c6916ae339c0a98bdd03563ad41e48da68f431f545ba80390f3e1d843e386b5097610dc260803b083e12a420b8203068a206440f88050f7e1f2c1dc8835075e0eec08b89f7013a0ebc07787e303c627c44d5893113da274c566857d0a421ec427f85010a0631a44fc8a770b260aac335838f137605641e38aef138d1e7e40e881b0f8e1f5400c801b0022105c3cf4039903a206c3e387d51e2600e43cf4601846e041424d40398faa206c40e8f130f9200e430083470a7500e63ea881b103a3c4c01c801900360ebc48a4039903a206c3e480390022180429d479f906e1ad21a8c7af06a21b122e2c4f7090916f62de8eec8b87170c2e287d289ab17641d5839d1062203472489a8892b090456544938eee0c143cd448f813a23dc47a88d30626113c7914181873a2712051c59100fa07ec0b6840b026e26d2050c4f703fa19a204ec9f31f3228dc0c08a2f073a276c24a809d014602842478493075a308448f44d386561b4c1208b7904e20fdc14d44d18482057a267c5950c5a02cc35b84f7091506064d98f99146e1254249848f0146028404e84cf0f3e1f8c3f48a3b139a06045da891e899f133c26a8a34899f1f6c51084cf13661254249848f0146028404e85630ada161c3d08ec912c9133e7cc8a371366134c26884cf0c8a17242f08983022614ec27e85090a9228ca510c9b309a2133c20f84391442160c2358439167513567cc8a3709aa133c3a286f10f25304e0fd816897f714245fd49b3936627ca241c6a1090526ce6098f99146e135426787930e9a0eac4d94c1398261bc451a4c138dca))) (q (q (ReplayFast.packedGroup 6 0x38b403e8077052e2f7c58c8839118a040c74d894490730df438881f306df1f94375836e8e23210c388800b07fa09b426a8d3904d20cac0f9837d107205b47048131027202cc0378a25121e1a6e01d84850d3613da41cc37d00fa01dc5f28a248e23210c0f9800b07fa09b426a8d3904d2093c195837d08ba1c440b68e2d00ee0a5c5ef8be51632243c3e087b502063164063471183e61bac22e87e500160ff413684d501de09a4127837d029204c409a813902b626d44878f570542043c01d8989147a15f40278c470eea1a8c3618839107619b435a44d59a720df45298deb02d10ff6195837d07fa0a6403b8bdf16320d9c0ad8ba488ff317c796428f9ea63a6a063c28f149d002e0f9800b06560df420383fb16ba031c03e859b0b3a3a9c23f870b0532093c134869b1b2a28243fd886710c20464098815d13ba1c4426a8a49178a29324eec39f076202447408921178a248a26ac7e50e222ab430684d5069229643db8c3b1c711c4652089871c26290a34dc3af18550a3e6258a4882c7185461440c786560df41fd8b5d03e61f942b180c70a2e167c434886b02c628b45158a250dca201c41882b50bce3cb454383b11ec1058e1be8b5d03e61f943888163150e2f4c2f3828f0e9a398a147c1f306fa3e220b1cde1149e28746fd844d13ba372c1898bd711ea3ef2063c37d080e07cc34d80c702c6013c15040c786560df41fd8b5d03e6031c2cf886b1571031e195837d14120fec5798b5d03e61664147810f0206031a4a2ca27189628b2063c90f118a031c480469b87f6101c19581f306fa1a6c150807702c62c6473e883b15711a6e195837d07f62d7400581f30d3625141b58367157230dc14b886b02ca14bc2cf49458d360cac1be83fb16ba101c005856303e604c409a816302ba0a6457e824f04da0d9466e8a230b3e28f44348e53128a291266ec5990fb62e0c78786b519ba397c3e3867f185613744314cdd8b6e18ca5c1c7db04862522351c1190fca3e34515844d1f9a1eb42a6469b86560df41fd8b5d080e07cc39b883b0d461a6c55c813502c6057414c824f04da0d946078b830b3230ac66e87c9100a20844118a11105e33f266ec7d310c6142c3194b839486288c51e8e53105d2ae65ae856314120d9c615824f0b3229145218a23147a201c4a2cb8318651c4652f8a2b1f12293231cca43021e248a1b7c44d0ae20ad20f9c37d128a1b3c138836f1fba0a643888b5300e201dc4938bdf0f9e1ef43e88337066a2ae448184a3118a128424d8119026a04e40ad81631e2e135c0598e5b0ae207cc4908d930c72109427f851d1dc633727eec2710d9e0df47e980ab06562de409d822f047e2d041ef84a3083a1e2426c4fd38656249a740ca5913ca3b4c4de4e4f86fa0a645a980771c7d111e29a84bb1d02111c05480cd0fb605bc0b38a891b1e0dec0a34e4d8b1614243fc8e4e95471c2c55142438fb6090c2218e4c9ecf1f345034f27896612bc23541e983f207a40594d898a1a106a66ec5c90cc531e627b80b2982f07e427b866883831fe4315866501a221640e0878301652db626b8660966f143421d841a8d0b1a141358f688d77093c36d876d0d761b547ee4ac98b3217dc5444a699da6241a444c59d182d0e963a68cbc81330e944bd400594d231b44448005078e0262534c005078e241e4838979873a3f4a483c97913a523c618a8d389127166c50a4889800a0f1c05b4881956625741bf89548f63090c79347599fd619222f5c0a70d5d0d3e4cb86d313f90b263d8834f0a95081603e859b02dd02de1d38cdc8133280402bc39d13d100166c486150ada14fc3f48ee11ece29a454d884f00ae04a409387a91022203c3b683570a92093c174844b0d7e19f463c86db0c8a026444980a517562cec44488b5096211cc5648067000a098a04cc6150fd215b454d88111dc214fc7b3884f101e29a4094805706ae0ba43d485490d7e31e4322864b049e1db4225867d0db6049c59b809916da37f40ee80b708e612c4440887511be1e7447889070bd61094213875910f6081410582c89fd703043224099813218542b6853f1ece2a6c5b687a91022203c2a48c7908a219144688313096e1e725b6c61516d93fa60828115093506ae0a881ab02a5319e4408c668c430c8469083c7155634545c786210ee23c6e44088f897eb0cc478d4a578efe1e5a461c1250242220c4c188d31185074e1298bf5139a03c40aa81d310f9148e07e842d0a46295a7f0cd3902dd035606a80b29fbb029c22d4de39306378c44a4fd180be3fa22aec7d1066215727e7c07d145932ee3858b02802f1f7c0068017020a34f429d8597088d2f964008bdf17ca32ea6adc2ef04fd2bbe226866f084a1b046ad86e093772f6c09c89bb15dd36f66de8a029f871d543a08fc29d3f15f437b84250d263a7c34c8d230f5a19cc01480f50a3a22142e985e511c9146628e85250a02140c07e85191f87088453b4fb78d2603f407a897c9cb327ac1ce8a029b7b0e744f583af14be0eac76989c282770404098828e81ff04c407f8dbd027602ca6c9cd931cb13ece3a28db30de513463ee838309a13eb608380ff12013be63eb85f71081364e19a833712012c2624584bb09110ad63ba8d93056a3be43634055861e01541464943928604c45844f998dd6361a7b5c74d0f293cd63a686ff0616) (ReplayFast.packedGroup 6 0xebc4e0839d1352203438a808113260f5c4db83ad12ee1f7c1b989ad124a27744d889eb1e7e03bc0888115020a255c47d827504e61f945da872313863b3c6e58ccd19ca2d346ec8ce7036e276a4f5c081132627744d88703049e086c10889eb14aa255a4f5c34713560ebc4e0839d135220344db83ad12ee0dcc5da8033821e20e4019813111f527764d583af13820e744d4880d136e0eb44bb8b31106226f42e485e10872165c4ee882f142a23c439b8f668e2b0c0438a89bd13560ebc1ce89c11fc626a238ac9b70fbe26ac38a89b10872277447883af1e7e0e744e08115135223ec4068a8b1a1527763ef850d020a14ec1d7839d0b9227044d0ca5113511c560408993135626dc1d6897706e61c5410d88f1020a0ebc1ce89c113522034645895702622ed441c47158102264c37f83d7136e1f7c4d583731e7e03bc0888957169a019408c8b9306cd02061eb89b70fbe26ac1b9832b00162de44ab83af073a27044d4880d010226d409f8b31137226f424a8575157e045408288fb10c22d4413489b10ff62fac4e14081935626dc1d789c1073a26a4406800b07ae1f7c1b98b31137a125455f8115020a23ec4308b5115e62bf44008cb1015202021ebc9ab07be270c1eb89a917be26dc1d6897707821f8c409884d0c1a212c05a89ad124a0ebc1fd89c1150e20c45db87150b9212dc068858b1372339460846a384e21b4435148bb818622ea19ac3351e1525d60da8b3a92df093c6248270929f19bc3ba8b890d26117c3c949458b16366a490c14301ce02c45d9490f84363242481c5090a1a1f0c3ef832b06ea33141a481111722346a480cb370a6923c611b8d3a8d0b1b4434248618d0232ea42ac7d51e21141619089a88977366c5fd84bb0cd5048e2b9844d0a0a15344fa8313024637ba41cc59918250d96045808906420d92399c70b05411c8e4348da708151c4634387330fa51b0e2c58bf68d470de41ee8bdf136a2f2234dc5c30b8d19063b0875b003118e622b86828b8b166456485f7007a14d22e0c3770656164c5f043fd889601bc5eb86cf1ba10e4e05986b703f217140b6844b1cd10e361bb832b17010a5e3e887c316310a4e33c8cff051f0c4c6f7423f82f205d44ed41c7871a1eac1c9416386562e6a00ec01d047d03fe20f8acc803b0df440081391602002c1958b9b1a9e23747ae872304da2f844fb85930b2a01344f880ff122a058c11989fd003a280207fc37d17c2164c09c851101fe03b473981c70b8233bc4b7818a847f002c4fc42338fb23a620f9c7df1e8d058e08687dd1d2d04ee3ef8e968017002c09d8162801708bc005416383e6002c0b1828103da08cc48141078fca041a0b1c23f0015056e4098d3e826b166c3be410f83f616640b7400b86fa0a5c127832b03e61f9431c800b16ba0f04083c6e507f9002e005816302b604d41be829302ca03bc0b6829704d22894087859d147a2e7c063c3af1499002e31c81f30fca058c1be813502b60a4c0b2829704d2093c083800b065611743758641021e0ff41e0840b06d6031c14a828e821f040c087890e8c8307cc375863906fa0a5c127832b16ba0f043f283fc8c73041c6de44d592ea147a1b2c32714e9058e149837d0016056c0f9832b020e0a5c09a816502da158c0b183630b320d941fb82a10db60f043f8824f09aa0ff452244d586fa056c09a816306c60a4c00581f30656041c14b816502da158c2cc836507ee0a8436d8bdf016a0f5c1e087f101de09a412783fd145a3eb44f58991089a13fc3f886a313ea3c8c36385b50cf206dc3bb894e87fb1dd461987a70d850d96127840b06d60a541478365144e3e2452d4365971a2512147c7b50f820a3a149c29702b6002c1be8077052638fa1b1c07d0b3a05b209ac29704da002c09a429780160df472789b507ee382a09ac13506c62ccc059416382b6041c00581f306fa0a5c727840b049e09a45ef836302c638c214bc15b020e07cc1be89b507ee04d45798367049e0a4c0b281638dca058c5f7415b91e22d4a083c00b065636541ef8b32801707cc195800b07fa09b469c836500de1354134810702b60a5c527436586fa04e473c8be4852f03bc1be8a0910d2219c42a8131149a243c5cf810f1479056e083800b07fa09b426a80ef1a7209a419582970e2204c40ad88c5145a043c434886714462e7c515415b80160ff413684d5065634e408382970e22056c1be813501660d9409881f30a7e01bc13489a10d3621a4433856d0c82145c797810b0c72240c70989088c8303bc086890312461904490469b8a7e01bc34d89008e230df45048fcf02d90a5e08381f30fca002c1fe826d09aa34e4134824f06560df422e86eb0ae21a8c08c8a0902da38b403b829712022f7c58c8103148a3a6c5778a5a8d4715c422686eb08ff1f9468e410783e61f9400583fd04da1354127837d0e2220e408c813502b626d415086db020e11342b88d1c820f0ff41368839001613541b281310e2209a412781f308fe043c083447f8a7e01bc46289a11c86240a083c00b07fa09b426a883902b60df409a89b505421b6c69c80b3026207cc388853f00de210c134824f020e288c34d8920820f04c408c87e501de05242b38d1d114e3b8c57b860d10d6172433184f7118a1a8c083847e9073210c0f9800b07fa09b426a8d3904d2093c195837d02da)) (q (ReplayFast.packedGroup 6 0x173224ac113072f25dc16ccbb71239061653a89c100b626f43a2818483a705540a983211a422d3c1ad8a2101ee074a0c2c7df14ea270401989a703f2255c3f4805b137a1bdc0ac89ad0e7e2a1c41787ab0f4e1ea44058693083e108c4a28313137223d40928b8f0a9606e4311418385d21bdc2f98c9f08e611ac03086bf18b5016e01989a703f2255c3ed805b030626a4190818513860f1c16c89b90a12251429d8a7513822edc0898976830b29d40c189a900b61f6c4e0880d030a044c29d87cd0a1a195454586b4830b060c4d489c1101a016c3ed81f912ae05644bb8bb5128a26e40c28a8b01de14ec3e6850d0caa1ad20c2c80d0d1600cc4d3812515162edc0a98065132612544f58b9883070e744d540e3814e1dac35a405b8066269c0fc895702b23c4c07189c3030a2704403805b0a1610fc20f845d0ed60e5c0248775199a345430689a9160e060c54c897714c239942c543978066269c2d2868b0daa26e40928a870e761d2c1cb849513250e5e37e8033134e1fa40328d4102aa11cc7a584ed0cb1061602d80e3138606141d389a88417142c22e80491b8a162c3138937153229820c2c1f912ae00cc4d38321078e204c16c89b918661b5202dc0e31386142c20f81f912ae056401989a7030a270401c83a713520c8402d418582b207e44ab841f0886142c07189c304161f6c403839713523e6c3e980a70d0206146678b06872f00cc4d381f912ae056419083c718a6014c68a8aab05b2046430689b90ab6158435d8a090b15082e18f87cb1436016c4d44171865e2d7a02dc033134e0f1c16c89b910261fa44d6835918a6212c42681190d760ba430685c70ac205c4225839710a211bc105805b13050b660198b8f134d038e2858443083e1f6c0fc895702b2208c29380ef0a5e0b6434887d301c60cbc47d46918a1600cc4d381f912ae056422e87e9014e1a0402688fb1b5638844dc860d024a37c216cc033134e1fa44d689250db21fe437589b9024a11346f3825d04be31942a6815310a2141c02d82d88a4f110c3ed8ae30a4e1a4436c89eb13411a4601989a703f2255c3ed8ae30b1626e4411850b0c52171c379818513520c8434846f38fb607e44ab868109020c7c348c033134e2e3c1e089ab10d22172293c823083e00cc0fc815908ba168c3fc8fa108961bf47444447883e11ac2268a6f0fee1b6415186d304f21ff2201c7bd1add0c660948f5e83f329d44e0811103f226f43a28b3110661e9c40686f31352107c29a85990bc23e9a0fcca75138200cc4d381590dfa044450e89b90fb61a4420f844303f23c4c2858ae30b32001427489c308d6113405386d909020c644d48215976e1c520fcc6910fb629d44e0811108ba287422b89b902b200cc4d38ab9151207e429b8599000a270c3fb87fd14de1b4c13c41f988861f6c0888033134e115c4dc850d0a4e23c447d8acf03f200144e187fd042a29ba0fcc0330806291c04180a903f23b52201c9ab080607ec223866a9513056450e89b908ba115c53a89c10d222ae433f841f0fb604442268e8b0b322a2429b88f10fa21abc0e1804a9573107c01989a70fd21bf46e589ad124a1cdc3528a87106620bc4e187a70f52202c3fb8a6b089a27d423588510a9a06dc25689da8d231f6c53a89c102b21bf46e58111143a26e44d689250a6a14ec2cc87cd09fa143427488f10d6a1cdc4198b2f0f261774170869113ea36ec6ff8dd285471cdc352869f05461e4a53ac3af135529563498d230cde1dfa529c60d1ea9287650e87db1b2128762c789bd143a27040888535083e1bcc3d38b308b9b1bdc7d987450de613a42e68d230cde11ac46f88d308a528262258e8882b315c42c489b912ae056450489c1143b1f5c6c84a09943a05662c185f71382056450489c2943b15c44dc85090b12255c2b181591386201c08885370fb63df2504c5830b9217dc5e989c082b302044db8571137216244ab85830ac6117431587f9151a01340ac89eb90d226aa0acc62b02b21c1c38281e90cca272e2fa85ed18e9056628487f90c56156c7a28859104231d42fa89cb02b219924eecb991371268601989a70b1616644dc8b9912ad24761ce89a88053202440588de8047008c0148288864b0c9475b48bb873a268242ac79511761e4a391c70b00fa0d8c60f829c8e2b32f44d5464394e626a2040c9ab073a0eb404089a88b571fa448e44958fba125456743d7807221521c9c6b717b509ce27f859d015601e41c985ab02dd02066108976806700cc4d58cbd075e27041ce8c21135100ce4d589ad124a26dc19583ad06e61f7c4bb83d70066190c7e3836713861f043f08801023226e404083af1e7e0e744e080ef022204540828cb11352255c47d80b1035215d410c8a8717a6054415f84b70baa07643898ce513b502064d583d700663f1c40089b901021b3c3e1864313860dcc4db87df04e61c54082824d075e27045e985c90a7610e45f589b08e2b086c47889bd075e38f44e04273843626ac1eb80331f8e20044dc86cf06e60d9c2ba8957075e04c44e088f11c7a26f2019c3d7136e1f7c4d5837304e6158c38a8211068e1c8c4dc85750ada00cc4ab47238a1220046118f008e2b09cc4d583af13820e744d4880d136e0eb44bb87df135a3cfc0888115020a255c47d8589136227bc41789bd0e6e10e468542739356) (ReplayFast.packedGroup 6 0x1c842cc858b078e25745c789f8848714ec21c89f10886107c29b856310de13a46c2846b0eda112c21d89f9089a029c36c8683042e12020c1c7d7132e2afc1208243138e2a8c56789f1009a39045018721030614dc21d85a3070613441a4832f170510ee29d87f91b1e3e847998f13065e0cc425141838b061b943f4899713da24c4284850d034a106c4fc88810406379c226812504be161441b40dd906a20f41dd897b13da24c43eb8033016e16c43a486f10306271c3f483210c861bcc29b853b083e1a646918693044208a433687a70cde10ec1e380dd036607c417283910b2e0b0c0bc89f118121e7221dc7d70a7627b44988a030e421b643e9832f0662252421d89f109d21e743c9830505861dfc1ca8f3712191bce4cb83210fd21bc43a489ed126213f43e1850913f206944408d210aea2e3c09283c1078e0f0c2a58a030e4218343078e8d03b6218c07880f714ce05543b6897d1bfe1e545a282c30d29190e76488cc83071bc401987490d160eec4bd87d70306190c6fc890308d2265a321c68b03061bc401987490c8627c42748df90de200cc3a489031e9e265a321c68b03061bc4019874913da24c422e8baf13f21f9c2b68ab70d2a37e434c8ccb0f5a19cc481841f132e14d46788c850b360b2c16984b512ba0a940458dd31761060e10d8f4705f103764f68931000a27e45d785091b1e27c429d895d0b06107c06e81828b630e9c05b883501de0d140888105022a0d0448a895d077625ec01987490de21bcc421886f08d2265c2d889c715fe19bc2a086430d2516c63f18ce5078e0c846908aab194e2e3c2d846f38de21d2410189ed0fae280c39081db0b0e055c0a88dff02321bcc4e3812513f214243c0866f0a8228d2379c7fb16462c0447e89968c871d244218775171221bc3ca8793061a117c7954621861a2b42118c23110c1056e3ba815a8a0b1c9433e44cd8eea113c46c88d3099a28fc3ca80c309ca221c1e78a80899b1cf43a78d591b1a237a23ec74f0f250e5e51e8005139d0b661858ad48593014c501421584de0a620fcc801066907be4098c0283af13b43ce41c98bb6016a0e0c60f1c4d06c643e835a830b1bfc3ba825b030905661378bc0810316443158d9701422c6a019ca75138200cc04089b681bb075c1e781b0812b0374029409386420f1c409839119862aaa03fc59d03f605ba019c9ab0066072202dc1db127d00ce03f89b102b200cc274805b12ae395c38a405b935602541cb403393560ebc4e0847d135601fc4d8805b075e27040fc8957042a07bc4e188690066024c4dc858b038100ce4d588690066269c5538d9713b907be03f89b113560ebc4e081f912ae00cc4d387e9135a2f4c543874b03de247210ac033134e1fa44d688051042209c418882f138626a43a581ef9556169c310405b9356272c02d4171989a0b241ad407f8066269c03f89c302e2165c2c68005137105c601989a700fe270c0b88005137229d44e0880717a62cc42e48adf137905c64d5817103930ebc4e0417183de05c401989a70392255c03f89c3135a2494403882f0e8a1cec3a589bd090635445e98c33199a264c1e683cf0b4e096c7e889da839301fc4e1845d135600cc4d389ad012a0e040888977075e27041ce89a9042a07ec44489931a6627bc0e4421580fe270c4d583af13820254636897682e31f4415c817080ff26ac48e89ab00fe219c4e0821510d1024e01989a713560f041ec8505171d01fe4d58a75138201fc1ec89a9101a024c16c449d8702044403c8fe085b329d44e089ab00fe0f644d4880d07c2165c6da86be80ff29d44e087df00fe1f24411882118ea123416c85970bea14ca16cc80501272ed438a407f94ea27043ef89ab00fe1fe4284858d17161bcc42e872d0c6231d42468d9b0a7217247f4839d0d0237ca03fca75138226ac32182d900fe024c23ec5c911750ae63ef843b022a14e2049c5970fbe1afc23e87830f821f0c39a82b91a7901fe2cb87df135601fc049849d0a1618a42f68ae3002e19947eb811303d60e740c340938b2e26ac63a848d0bea13cc35f8535099a02ac0898115012501fe4d5865918ea17d4279807e85b329d44e089ab05b21c5238dc4390d422a8203fc4390fbe165c24185330d7e14d403787d10156044408a84851aa201fa321ca750e6e27044d5839d0c851bce3ef87f90a121f4c0b8843b022a35b235fcda70cca19ac3178c788d771d143788dcf105d1a46284858b0a6d19662cb8ce08c471c7438d45f39ba62eaa2e6cf2314ed06ee7798f86836304840d886190375149e013828c892b044429a439f82220e0c1024283870601f439941ef8de21b940e4c4831379042e3988682812b0e0404a85c90505025624a850903de042c2938169026605bc0fc8535012a363c4d884790f6a313c1cf81c8850712547a18282892b07bc085852702d205bc0198c3f092a025608581f90a6a069c4d8843b086a0252293c59b136207e424ac5c90c060a0e5fc89c0830b30a43068c7283072aac62981831a29016e0c28a75138200cc4d381f912ae1fa402d89bd0dee05644d689250e8a13a46ab8b2f0f260b8424a899300ca239c1878ce908e6221c44a84290846239443b8ccb05063ac224aca751382016c4de87450fbe06140fc815908ba26b41bf84951e7206944198d3d0a7617742d1841f0a7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37641db898c829b3dc40128d60818705340a5802306a60b7c4c1400392ba096c37687e9075e25c4371896d0a8616ac3d787a7167a0d6c36381b508961cfc00189670186258c2268969068639346398a9512e5030e336891b08ba10e43748db30f261e5425680c305be10c6278888711dd000e3f486ed0f5e2cf412d835b036a19d433b87ad1236257c001843112c5000e3f486ed04b61134001851f00460c9443f4003889a1fa43768b3d04b60d6c0da85d10bc60c4c43a889f115a04b400180d90a421184448828b04560b7c18489da88631fa43d7835b1236257c22e84310ba2178c18988d1089e049c53b8b87004910c622e87e90f5a246c4af851f0a3a008c1928885119e10c42598db28e7f0ebc4b885ab0e7e178468c473f8f4e20c22a1c6e312da1f741d789710ac6150c2c18a6312d6258c2848a15087228c42e48f930b5608dc3d38bf11a15150e2b1825b0dda1fa453f86c70a8625a40c28c730c5625ca399ca9518e513361858032862319bc3ba87ef171229ac164844f099a236446988bd0e721e4c3ca84ef06211c76629884b049e32aa38dc30b1b051c5619087b28b471a8c2d146f38fba09047a046e98e6e1d343ee86b50d83091c01946ab8fbe0582352ced30d3f0eac019469d84961a845a5463d8b2e285230cc8d70065180e400834e81d714242868d8908ae24e443040e181d6038429d42e18f3a0b843c9423d8e1608f475344e58dd21dd427484ef09ca0b243018c29109e212412c87a70f52203c59d86c106260f9c6af46038dd21dd427484ef09ca185430c889d0cea323c6ac8f048bff164c0fd85090069025604a85dd17a502561e38321101a29cc6ed80948be318642c18ba9110d16be2f885ae8bfb3a940194235846a00ca2fdc01b0022006420c447190d2208c31484708b8b299c4ed45b1847a00ca2d7c5af0bf617f22d7ccfd0bfe26122d4c6751ccd168e56382388b0b07ec434840a87cf185c1f341ab9a2e3dec2f385d114ee03cc63881aa8a5f17745b44015802a3c6c68341f186420f1c0f8447588ea198212ace9d0eb22252097c12f15ca228c33b825511aa3432296c67704aa385a28cc79f04e224ea27cc0f30bc625f2251c25b0fe62a4453f86771305097622685850fe2379c092825d04be20da240c8d3110511c60508e3285eb2f3415d82f508b511ae33784250856081a099c5090265111e1d980328777103c61e843280c3018423880c102a904a643d812911050d3e2c58a8c8687259c2c589688487090c326433d8b5e16a432242c98c223632121c5a70c95084e2e5851c84171474281850114ed060e3aa87410dee109459c85188267162c6b8405b90260e441938176809314042e9851c807700ec09980490c0620f41dc805a809300ec01c87db009104ce01d87db0e3610e401c86e50092324c590812b132e086c12d83b919e20a1a024c51710820ee406e403b907e1d6c3b083bb190225ec285803b08722b7c32c889309f227e4531895d01de0494593403b8fb620fc3ad87611902142c01d85330266060c07789f1077620ec39b8039074e044408281150682245434083710fa6012436a863d041501264ae89f106961a2c4fc85a3024a084c0248b4d069d084e36c86291bce3f5c1278a83184e26fc42f403b8fb620fc3ad87611902142c099818313e21cdc01c852f00761a9434f8213068a04441a0895d0fa6082c3fc89f91d0e379c4cb824f1e49082e1a5820b1405084e28587e9016e33041a087810876280a0c1c75b0ec23204285883b00721f6c29d8ae308861a9434f81830486084c36a816117ea3f02109c9f908ae001410986d91405090e2c584570b3225742c589f9024a02dc10986d90591084e3e9821708b1060e3eb8ae30a1627c41a581830b1616644fc895d1d0e379c4cb824f1c4a0cf43e98b990091060e37e84e90fae2b8c2b1850b0a76107c05b82430fa6024c2358a03089a060a099c3470d5614ea02dc03912f61f5c77c8841192619fc02d86b51c06090419f804b04260584501800513f1016e01c87d71082324c33f8ef90a5a14c402d81330426280c00289f9067e0582099c21b088602dc12082370686128c190899713e204cc48b895c8267265c12d841d023204cc70789f8883b05a4749816a80b700e43eb88410a6214b420f8c930cfe1c4c2e48ef90d5e02dc02d8ca283071fe44fc405b93e2160c36d87e9126213a402d893f08e6257444081d103aa0774028838319e22d3c0b3888700961e6c08c891300a61dfa06ec3bb12f603744fe883b106a20f43eb80b7030603bc1a28111020a04541a3834112ba245427d86811a1614bc21c852b13e21a742c4841d138e31dc3fd880114063e244fc441d8fc210ec50187210ff23a52121c32f066225220c1c9ed12621f5c019818305021bfc6788243138e0cac08585370a76158c20f8439088627c4223866d0f821a04053841d1e66035c5ff85a512ba318c0328223043a399c63d8a76888f27c43eb828102160cac63b87d300961fec27d8e7d10de086c2e28c8b12b9042e19587cd0f861424286850b0caa1abc35a8f130872110c2518457009609d40858c268487060c37f87d706961fa412187cd0fa21424286850b0caa1ad44fc8f130872110c25189f108ae15c421d8a030e4213a4223443b90263772121c32106961bfc3eb85370486) (ReplayFast.packedGroup 6 0xa2c26280511816067a104c321167a0f04001876d04b6314c00381cf10be18ac3f4835b023218a40b3860d0dda07ec1d78a4d1bf60e0451585850b3a0c046ce41cf8e4221a4500416785020d2c1d289f7140220644328ef90076073a096c321069624a412d835b167a21ec43b8873145e227c4568dff025a059c115866f083a32520b3c2c50e9e05dc1ca400786421fa41a5825b06b6000c376880d11c63344123814902ce3764598882f1b963b4c767878d062623941438025113e22bc1158007041204b4362841d8a8a1eca0b3c32106b604641d289f712f604242cc8b1d02ce014414583b719e10e9647981fb0b3234c2123ccd10fd2096c62980030dda36f41a5880d11c6096c190835b167a0f141e08929169e20343b6825b0ede3b4c01983a512ba259c434824710be3764767862b166220c45c389db12d225b42e480250e02049c53b89630406165c7c98ee4874b3b4c0198119024a3f441d282471bb23b3c4ed43a593ee27e4284858b0ff218ac2ad424790d2217c31583b10087254c0928988805b0eb44c8400384b61fa40018043005a164c12383a5083a11b41ad84630232314c582872103f60e0452f8169022204245228c21132111b63d785aa88c7118c306841d0fd216ac3d388491cb1118e0018043005a164c639441d8006010c01685930c5631ca123c043005a091c00186ed0fd21074315859304b60c8423187c91452365a231c7f90aae112c363441d808600b4123862b0006164c23181fb0cd2199425e8c6f0839118e021802d048e274c412841d9b2e0f041d242478006010c01685930fd2091c231841d016e2804403873288c7091c58283a4883b280c123c0030702010c0fd802d0b26096c37683a50782102c180828b00a205b408c8a7e81b305b406f816e808f27a4190835a805b00b4376825b01b2011c14541bb80660eac7b140d98086000c0a4825b0dda1fa406c86c708ca1e6c23181bb111e3e1206cc02d008f0c2c0198f6306161a7a016c0430006052412d86ed0fd20e9437185ab0d8e29fc3d787ad008e06d4016824708da2dbc45184a3089a292409680d90839128e1d2825b0dda1fa453f81b508ca1b1c02380030292010c2368307110e23bc18585ab0cea38bc25187930e962e1c6ec8cbc89471e4427884ad1b6511b623287950f361d2c23184f1111e06ea232c30f1db91076232846308c231842908033147a16641c08cb4848f1bb412d828b061600cc1d5802d8dda096c1d287e90d8e29fc0da80470b5619dc3d3866d1c5e1b8c02189f913fa3694093854713e2212412382890516086c1878cf1136628bc43d8023005a1072123c9f1048e1e543cd80250e9602f47554247861e33c44d98a2f10f6008c0138247083b2b0c4fb84390cb22dca1d9c7db0f9a362c5624043808615e42b1825b0dda1fa42d586e30d8e29fc3d3844b023211b4639860d10920ecc5208b1714b50ece02185630af21fa4376825b0d8e29fc08c846d0b561e9c2c1856d089e234c33a8e2f00060a041d9841d1476290a240cbc7006511b612d86ed008615b42d587af0fd2000c0a485830d8e113c46c88a5025a035c37185790ac629244fc8a3d144a10e4223c7db0702044429e86550a7110764bf83b38a122c7c0888a3113e20e0420e43a58dda351a1d0c025051621ec6fe8882830b3bac32540438b561e9c021882b176a20bc1d28098808706142d586770f5a19b43768d4704b629fc0da811900861b8c3f48e2f0006340c1d98a0107020eb41ce83ab131e27a40198d33169e297c22383a1148604440a68a4d150a28ac55a8051177d0e862ed851f07421472223c6ed0e6e31021d9c1850b5619dc3d6866d0dda351c12d8a7f036a010c3f48e2f075e1fa401d834313ee02dc0f185db0a3e14745a783a181ea008c20f88770d6a225410d80ba86871cdc3b184cd0f2906162d587a70dc6061452c89fd176a0eb44c641858dc60ebc4fe414d8b1e14243fc8a9f14620132001c25b0dda29fc00187e91c5e0e840c285870d8e3ac402181210b5619dc6a3814d05be111c2278d99122e01941a1868b07662e5c01684a28743096c376812514fd061600183a103090ece05f8b57004621cc456822a8743096c37687e914fe38bc2d58d471fa20e8402181210f4e19dc33a858900ca3dc448b80c302ae0c1c51084a3005a11cc271879113b617544164185800606142c483a0830b061450c894b0dda000c12d8fd106861a2c14083a10b5629fc22e80651ee2245c33686750242366402583070436220c01984a311a6007c016846d1a06138c62c86b3190e3e7c4ed41858dda000c12d8fd106860a043f487d5030a0e8471785ab08ba3dc448b866d00960c1c10d8c59003e128a1d0c6ed04b63f443f48eb11c5e16ac3638a7f0cee011c0a6844f02420c1c24041858bee0ecc0c284390cb2165c50a8adf0ebe1f441d08a4f10ca23821d0cd3313f20e844f04185809a2894726858b030a28b21d9c25b1ee20c2c01983b3007512ce07c8ce70a3e19e42e9877286a717d467e434380060d0c1a9444791a2236443b8887004632321a9c6e314b227f42d5825b0dda1fa436386770f5e251c509825b0dda1fa4758835b024a053418584468687000c12d86ed0fd23ac471785ab0dc629fc36387a70cee19d44a38125024220c4417814d096e251c3a68033170e)) (q (ReplayFast.packedGroup 6 0x140c07a851e877b067434f89d283bf1b040ef86b4877310b4235420b99961a645b086970e8e2d64339820a81f710b407d8b60876b27441da8970876f240429b43b5949a3a1c51543b18bea32021d5c45513f10e962b4861b12550bd63e680e51ea6106a126c4c3098e14ca11ec24d02bd00ce11e803285830b0417a43a3858224821d0c2c11cd9037616080dc81c70b040714249849200ca0c9c2c103250e564a68032845b08b4019438b962600ca1c4c2c11f890936160824c86bb3f9c019416782ce00ca1aac2c11fb10be616082f8864b321c019432385821e6218ecf7900650c5e588803286133c240194303858233c216ac2c117990b161608b84812f0b0404b42b7856e00ca15fc2c10ed50af616a803285771d7401942ad85821da212ac3170065091e160831c84570b0415e421d85820aea109c2c1057d08263b2803283c30b041df41df8ec600ca0e7c51f0f5a32e2090c7f91f2102ee02f8cf4813b1fa412d86ed1d62000c2c081cf013a0a2405d8d2500b2230c75e835b0646077a04ec25b1d62088c10e887711a2027475683550d8a0494227409d843a096c758822310ee0bac0ef835b0242260c184809c83bf0bac45f88d10f5e0c84362844f127a211c0dc83d2839f096c03289171b323dc462e82231d7a0c24181887b1dfa220a0cec3a3006500d60d2803483230904651417b85fe13720b3c6871839053e334814d8cca12f426b40db870a02c40f38d28817f0a6414d807d009d02e636a8b0d08aa01f4368868515d62be2039c4170a71010e4e3801d132d00ae2808611102212443f188490ef233ec64482551992084c02187590c92220c4648ad90056064406d887b055a05ea021c5831c3100b63ba80028047203c66940078642000c12d86ed0fd20d2c5a78b3d12520f140038043029200b401180b9029a053c1d78073075a263c40680be80e7001c021802d004605341d6814f0fd21bb412d822b06420d6c08c834b1252261c1c081110fbe059c4c48a8513022ad402880730512086c0af8349065e24220b3c7f90b1e142454f816b0a7211e4026414f8fd2096c190835b0232158c2bc85830ada0eb44c3898113121fe42848a9f070204443ef8ba715690536011812d83c60262011c02d008605243f486ed04b608ac0038321167a0f141a5892906b6314c5a78003176e05342bc85db029e008c192819d14020ee401981671032096c1158321167a0f041ad876d0c1a218c3fc876f061627e4143828b043e151c728812c833b1fa412d86ed169e314c190835b069624a459e83c5000e010c0a4814d0bb6053c192802301de15e45db802d00060e041d5819d0065059e3ac8167145e258443d419d84b608ac1908b3d07820d2c4948b4f0eda1dbc18588fd050e0a2c10f8d030436059c09683490c1a2014606414f8af2053a0a6c02d0086001c0a683b9000e010c016814d075e27dc019825b0dda0a04185828700760be20b3c3c50446087443d83a1061228ba0a6c7e90dda2edc12d822b06420d6c08c834b12522804521838102220eac01981670436089452c814d194629342b1859b150a28aa0b3c25b195900b612d8c53005a297c1908b3d075e2c120a7caf71992147c53d88a31142226447b86250eb100b61908b3d160a096c0038c53176e00b2021c00704b6314c02189730b0e1fa4190835b024a059c4c886ed167a0f141a58929169e000c7e8889911f206740c2814f05160c2c1db8032833b096c7e8822b0f1e13a40ce404382ce010c68c895c818730bc4b840bf8bb2306c61640b983c202e405f828a8087059c3f486ed04b6001c1908b3d078a0f041a5892906b62d3c001876d0b0e030c42f860d039e053c145830b03be00cc40c8b8b077a010a0e7c25b0456073a061c0070b0e1fa412d832106b60494376822b02322cf41e283c1069624a46298b4f0712000c3b682090c1a091c3fc8f4910c61f2440c8adb0ac211ec225804d0d8a325422e858d0f5a19dc16280c300be016446140c382ae3f4406142c58b0e07440a5814f0c7e344428f82890c0a290410d8d78848f161c37689f910ce29343b78fd1101a225444c852f062623e46ab878b0f1a0d740c24209800e161c3f4825b02ce1bb41158321167a0f141a5892906b62d3c001820903be073a115c411082a1b120efc0990b0e000c12d86ed03be053c145876f06161e3c3c680330c8a0ec44c78d570bba247a104c25b10ce27b44bd81cf029e0a2c1de8cf0839f096c7e8864b1b5a1e3c0cec0251185059e0038321167a0f143f4834b1252096c1ad8b4f00061bb40ce895d13da059a0cec7e90dda001c5db8321167a0f141a5892904b60d6c5a78003075e25c450c81678b0e076c6a981db04b61dbc7e88a671186276c2748242800f0c8459e83c10fd2096c1ad8c5300061db40038167045606743f4832106b6314c0e7885f0c560ebc104422b878225745828a01024a073c40c8d9713f108267e5897082cf001c12d8c5302ce067c1048a5f076a2642104c00702ce08240cfc49912f5059e0038321167a096c6298167160a06761d78a5e82cf001c3f4825b06420d6c08c8b3d07820d2c4948c5300061db437681cf10be183431481670c5608244f68a0113f2049c27f85671bf60ee43118d5d13e200cc35e859d0f66205c1c5830b050e067c26281d1011a17940ce419f850e) (ReplayFast.packedGroup 6 0x15de2bb86fa90a306946aa48498fca3eea231c7f108c514f637e853c8bbb0df42ee462386ee188a16cc6f505b11c6e37a871a8a5b1fac296483d804e30c2267c6a1099d15763e2855c802f143400b4837900e212a3d2c383168d0d463d283508af715ec4f348298fbe2fda3b3c50d0ecd112639e84488f3f1f7c3cf433b90520cea11ac7db046916163ee858483bf1f540ef44a38706128a17ac7bb05e9168e1bc85a28d3b029c34e428384820a0a31bc59d0c6d20b62ce8c1689a70de426944e7822a139a3dcc7b91775209e19588dc90371f7c69e48198fb63e52407cd8919811e4640d87908ffb1f7c6c8413b822a04ea3fbc7c912051fce3eb8ac88fc31f7477a47bf8fba2afa3d3c32b16f102062c480808de71c2c379479f9fd228423ccc0a7090618e20b8c575024a05c23c8c75b177112562cc84948f1b1ed43e28ab306910ece3e187b51b3d068e1d981a28c53007459f853f08ad066e3148dbc8117066c0d0808b02ed079e4da81e71e291c7626182be895f12ac25786988c5718ac6de40b98b3602e22e5c7cb174500ae2e5802a8d8f142c2cc85ed0a6d1a0609c8b2282db1a0411b8b0280f302a427b8079091605b406c8455028d19463ef838104790eb61d684b68c7f09e439a45c3822216641c08ca28a27293400289d0827b144c36785c301da04c409e89688c4f166c36345af8fbe142c40e8c76866b16bc25b4121900e34fa089c7c30f9a204c38e408193e202046de81210b9218fc089412193e233640a48a8f066a18fc51585870242106425341338fd204ca19ac63f145633640a48a8f0a12158c3ef85330c4e2fec4008651066a3e6c4ec86a513e1194666c87df02922a3c66c85090ac634f231fc3af13e1189e4f88cd90292158c2c38a8f010236f41d78a2b0a120504403863e88e30de45f241418fb61e32090c7bf0f6e336428485630292189c2388dab02822eb401c81208c4f05243df8cd90a12161c2b186271b560d3c3288bac8c4f16242c3847110d628ac0408dbd1472158c2c38cd90f6e1624238886b0c4e289c5158f950d4a27623c6c5f51659189e2ab8a2a88e31edc66c85090b12161c2b184710bea14cc21f86270f030ebc51546278b12289c2abc805166111c623885890b0e158c2ab8f030c4e1b0e0688b6c8d7f09dc22d455788e2013466c85870aae129a31fcb31144d155e66c804d0daa14242b187cb0f6e1ca45fd8ef1198208dc27d8e2b0e21129e3ef86c288e3161c66c85f7024317240408dbd0b12044e5e98a2a810316242c3856310d2044c315808119b23934026812108e217b42fa8f0288e321a406886651636369c383885e8243208438281208103161c089862b0ff20e7443485810ac6020423887b70f922064410855704a217242fd85f5148629444ef42518cc213cc25382508227052454787810b0e21a42ba856302260f8431f86bf0bee2932089c5750f02161c43481130bda17d42fb8f170f1a2932089c7810fbe0524547839d0b0e21a42b186bf01621e6421c84350f22208c314850b15c6171c00b8113030d1e463cc8149151e1e043c8848c8f3315d41d78a4d0ac6161c4348149151e1afc3c087df0a661f2420c89348f2315d41d78a4d0b0e21a43c6caa708331e2c20c8dbc8f17071434f44198b02161c2b188f30fbe18fc28487f91c9a013404082b908e2208424689450a7217d40828f51083118fe2ba839d0d4a2782040c86901010ac61c78391056205e431f47818b0235f23b5c3c71f451a5e3d9869502fe141c34b42a7854e0aac53b468d84d608620dfc1bf0d1a1a440a241838afa060a3b4c2291f851d966bd8ef88ec707a42c98d288ebb089465047598bca12e2171c425085610b417147418ce21d0434a474781f216d211fc38f07220a9411f473f860237d2399c79b1ed61cca2d7c18f0b5d1b8e40386e28e6713a45154551870a01c40b781650aa23752380c9f11e6a2802377c113096d1b8e3a68c2c8d8f0cac24e89268d8b113468e46bd932e0ebc4d2839d0d4a265234bc22110f51a1e284858d146108d621c86590469188e1958b0b1002188a33ac5e717a9060e0c18e9e8cbb03bc0848af70bb612da0f6c7dd03da0d2231fc4971171188e69a89ba8c232c7425b460580ee03647414601945639d452645f992ca054a21ec43d0f45068e3ed84390346040c2868d6a895b165436a84ac81d72cfc3698271014e1b3c4a88b2501d5178e2fc84b68bbb07a40b7816900ee37aa0fac1f5096d17663a48225166a349469588e71e3a09922eac971149a3e8c4f445d186fe2652151c41f19320a8a2d5c58b1b4516161978f0a888f10e43ed859b02222b9c22345698fb63cfc29c850d0ca91276055849c8a8b166c1c18db08a871a543498229044236e229ec4e90b0611ca0dbc1b70a9914be12586008a071f8c67244cd8a123b5a019c255006512de4bd8cbd03c629a44c744ad8da201f43428b0d15f1128e086807102dd07060e08a7689332054507449186ee2f9a139c27301650a3e0548272836f06dc147448194e6241a23dc2ff03d108d611a848088db06dc312411f823e03c40a8446b9dfe1aca231c6ef1b0d0ade34382b70e6910762e4853f00de159c27f8af701de0e0c57789f10a3a167403e8889083e197424243d38d9e0cac4818e4b1bf2346c10d8f46878b0c846938d04877f))) (q (q (ReplayFast.packedGroup 6 0x39c40888a43021a248c08481c30067164c0fd838300fa0d8c3428137006626d405f8267016613dc18d8097006e13242aa8662838704445218a2b0b2628040fd800b13a20404738810d12460d4c07784ed14b2340c1ce8d4513d2316421d86d310ce1fe4315804d0cca19a45f184bd038513b63a48ea089c31f9c3f4801d13a10d4e1988c7c811b138404642f78c56217216ac5ed06a50876197832d0f961f1410e82d505ee216a275ca7910b911e636c8705104218fc3414433883e1c0c0328589089611ba0e9c0a70db217ac15f8705104202bc2118456801f158c18587e91f5e007c007843d14b21f7c032829b0a2e28644a58bdd043e0a2c078887304b6231c05380e3140e12a43cf84330a1211cc29e8a4d073a13b409281d313d110f60328c5488370dec19581110c4e3bbc51583ad149a002c4d287030b061f8c50c894b09d5101e42d840b0e0e091a1eec3df10ce102a09ec36f149903b600589a5080e3bec52c829b0fc2106c21e8d0306560dec0a4839d075a27a4634881308f229347d583c107ba30cc0538b2312460404288813d031603b223cc8130a060dec50c894b06de1b3c4938b23067202d449183c101ae213419388770c3e225221ec7e106560dec0a4845d1f1a04c409c836f1a8a248c22b86cf124e09d411b80ab0d062324613441b8ff60cac1ef8fab1f8e0ce4526824f023204c436282751245101e3f187e707be3eac526434d8ff6200430041a3934a29640d18a430066280213fc00f1b8e356c70f4033801600cc1c281a30e161f7414182410f0e0bbc4da8d391bbe09fc37986b30d5e3ce420f82bf075a101c07784a50c162b342ce8e9106c50bd61cd80a9031108364d28a2b14b20bd43c380a7134a28ac3858f69149a1f9c4b88575121a290c50084ff0b462744092841b127a2f5c225845108b2236436c88b715a60f344228263069a083217aca59134a28ac127827113a20bd4526843d12e2049420dc7e90836280217ac27113a2296450c894b053a25c417a858d0b22290c50083991a1d0bd613889d1014e09ac17a87e9049e1c24500811908370d6c190805685eb1eec28887b108350a6e37286ff134a11e414d827113a209ac4b886fd14561bc452c80a70db61f7412086f30d3a17ac500892306fe0e7419889e90d3e0d2415f82f50e521c943e989330db21b3452683c715a511e637e8a2b0dfe26943788a590dca1e1c21ec26b122d0a7621e84ac85371b943788a590db61bf451586ff134a029c3ee82410de61acc2f58a0106fe0a6c14e825508f2141415f49178fba134434e8922921b090431a439987321dea0acc1591a7124262c5824c920b165c1c1811100fa1fcc43849038b1a20a46f484da88ef1a0c23b845a8a6314c4735407f80a201fa480c7fb07da216a211c62b0ff221620dbc7a91012202c3f38571089a108c0db8f54869f18ac3fc834e914b1fec45248fb9bee293247bc32b179d23c64b88a59145603e475048ef99b215f44b148e18db2216a039c9a514b2326c51540198bda166408887df0022006c00c841b00e523764d2800313a1235e2cc81111945235608887df034a07946d848cf87c60f840594035822200d20e1c1c30c16042242ac7dd014e31da2efc7fb07be217226dc4cd09b6315a046c7550bbe023421184b88e730da47378e2307e502961a586f10fc6339440989ed12621dd46538ccd18960f040dc826106d222d44598801014a27e430d873910aa0c343ca48c98e621e22461c9fd084a1aea45fcb8f0f562cc23f8c5090b161fe431587f114c119ee4f689310237089437c87e30b0202ec68b874918fe0c2c59a82d91692239c25784f10cf623ac679811b10f522f63f18ced0df21d241858ce5005628ca45dc60d02320f52457c44d0ae611ba456c19b02f522961f4885a914727e407788a18ae62f0a44fc7250711227640883e910c5224e0568c92849b14241268bfa91232c54649488f8eda183442c44db839a136a434c0ad0e0a2164341862b08ad210e3c188588f7b13fc64b854c82f721640bd885c8f6b1d24370460988aa38dc22584551d5e27e2091c44d1e46048a0f0c7b50f7a2c641f680b2831f063c0f04201831e0802303c18f0c0d12de0c7860883ff063c0ff4117831e045a04bc18f012d06260c781888317063c0c54187831e061a0d3c1a7096d024604884b68213042425b43f390860fca26dc84309b51e26421878890c7218c6de485990b236f242ec85d1b79216e42d8dbc90bf217c6de462f8c5e36f2433c8691b791c163828dbc8f071e0c6de43eb87d636f21f1c3e31b790f861f08dbc87db0fb46de43ef87de36f2318c6311b791c1e3838dbc87b30f646de43df87be36f242bc8571b79214e4298dbc87d30fa46de482590ce36f236cc6d91b79208e4118dbc904320846de47f98ff236f23fdc7fb1b7920464128dbc8fe31634549427383d209ca1d2c8110749005666d801482471fc4091488587ea386a3f6cd751761081e3d682068527336c14942b58fda0ad23fac7f51fa921fe2be8b0e89cb1fac272443b8fde10ea1fec53f07f91506337854082e31fd40b8413d866e04f2235c7dd08d5042e3dd810a90df3b847c046c58fe21b12435c4151209219637f8c408a3318a428c40dd8a2e0372430c7f11f31028e1c280a287b7002c1ed40cf8b0e033a37dc7ef1e95) (ReplayFast.packedGroup 6 0x1f5c2fb8517138e25744fc83a7016e0c845c785110782093c0a2885f03171c94128414592ba271c4fc81250aea165c2fb87e90c1a18bc2a58145031613f456b83e510360b9c3958727065e0862062c505036e1bc45ba80211df21cdc3eb85f704da271c3f4816b12ba18444f6893113e2020448489f9016e04941908b8f07820314306885f10ba1db473f86d8818b0c84092854b0a9e1ea43d686970d2628bc230845f01120c340ec80c4836f09b4010816b138e257430882f905021414014ca010ea627b437889ef0d762cc425a88330fbe107c3d5880b10122d2401485c9128a0c4c11088b313f223a445f81b70a22119c131402193ee0784010826c83c31414308816b12ba27dc0f089ed140227bc13640218e4214140b5895d01f21bc44e386110e92160470e842d0856226c3ec8b7503c227c401089f9024a13fc49e8af702a2183414985c903a21c4c420842f0ccd00865ba89c70ff218ac2c8842310ba0bfc01083a71f7e1992010c62b0ff203e42c086f1113624c42e48d4919063ed401087130e0a25f40ec8a6b0ee509b60f185050c2228043a9848083c324c40f08a0116ea1c843ec88ab10fd078621286f70b021d4c6898b6b1d4205f4349822909f105ae17c816b0b320bc43fd837d0222177405580b104da0fb40f085cb16320a5c72d840302de194c32f885c85e305ac17c861113da141417d845d05e214fc084839b07d61c844f78a0087d7042403e85990fbe0444482839f148e063c0f480190ca60fac3c1885e87370e0c17c42f182d6166417c89f90ff218ac5f482f105022aca17dc16b0b320be41c1876705e305ac17c82e70d9905ae4fb82f905021564308850513da24c417d82f10ff60df400e856707e228045ba81e30e923a7c4f887d902d60e6c20e88591aee05ea1f8c6f313ed0bee17c86110e421b6c50042f193ee0be414085590c2214144f689310de628045ba874903c63a7c4f8859d07061f641d383f113f2159c0b5841d0cca210433081e9097e0ab4392885910be1b6417882fb156e086c05f441d8de22dd414085591a92107436c87098e0a21620b5c4ff0fb201f42ce860d19aa152c225811906c605ac32d8c4487e31fe4315842310ba0bfc7df83f103960d8a379c2f90c221b6e4f689310a0a1b6c2f3818313dd1b6e461810913e118463088f648d9b1f7c14085990222057c3be878d034a0d2472d85370f9621c40b780190c561d8c32f88428c23184428241f3827607cc3fd8d690c3b041448a46118e8a1b6a258c26d096115663f387e900850426140861102122acc44443a98e8a29cc1d442f985f2265a25ac5e90ea220ca23dca510bd2276a00cc5f5003110be27982ac87371fec42c885d105a1c1c1f780b2866f179c5f643238ff6204419b83e906460e6a17cc505025a0be45008b750e421f6438b830308f627dc77c85f7016e1564617842f0c560d3c2c5894508ea0932217c5050e92089437c89ed126227e438787e70aea10f464282cb055e32e46958699096a239c15287ad085e1fb4465861c8ab311ec4fb85f70e2e1d2411286f91da2125223dc7210e2e1d24181822516ea27b4498847b185e2dac12289f10db21bcc4fc862b084611542c8885d0e0a15646a481cb0d991bce2c082250df203e45b0842b0e9230941228b6b15ee174c3fa85d919ce21e4754879688f71c8438b8303044a2dd44f689310292026c4fc87f90c56164c211847b10ba352417f870503d21d7446d89f1138e0ddc1f7839281371d2411286f90ace2dac122828d1a561a644738027013621e443b85d301ea3ed204dc88b121601a404d80bd14ad1b3633280d103fd0be6282812d05f21d144ae86cd08d21b6e53983bc8d9b179c07c85811ac900860a8851f0232008217cc50505f21b342e48495083e1aea366cbed0a090be64fb812d0bce14147148c2105f20ef223dc72116ea18ac211866508f621720d5c783120102ee37c82251ed61d4c55b8e290b022d2461285d91a2e1fa405d821f050e3494695820f139a06aa35cc7e70df22adc47387ec8d6f1b644108868866f204445241eb94d232720a1c3df10ce0de400587fb03d6369c1368aed06d2172c19b85df0c56050a351c70703d108e63e588210d7208e2342c7270e4a24ca31fc8cf10b914164fe8505075e29621e1c53d0d3d0d7e190807d1d4e2d544da8405049e06a40b2811917ae0d7c1e18c968bd72f5434f45a381963d6a24ec59b093906c602f8acb036115be37287751ed5155635187a68a7b2a941d645118fd230e2282c9fd073a1a944f244ed90be208417e84dc899319741a444bd8ff60fa41b544b187da0da2191c32306d112461bb8ebf092209dc35b448990422172133c3df0ff6216a0e6cbfd0a063b6c51988950e9e1cf418941c383b615ba04bc7dd0f9e32a41a9403789c2280400589d1020239c41c1810d1246080c0888a43021203bc50c894b012e00dc526856709fe2bdc29085c90962174c20f81a3145638142138a591a060e746a289e918b21b4c2d4844d1fca29da0d1ca4d0ace07ec14d800b09c20a042ce807d06c604640a38bd7039a112c33186650912137c43386d10eea3ea40d1409785360a041018a19129615e42ed8acd15ee2934664851f077e3b6c04b8a2b0d0a0ee40d140978bb624fc2748421084e075453b8abb0e7a1e4a01bca010202)) (q (ReplayFast.packedGroup 6 0x95c277876d0be60eac341409b8f9a142431c407b8a7606340d34077802e141404c8997140217844d18831101a0ef2024c70711c1005e02483af002d01ce37885048093005c433807300920f7c1bc814307ba26d4317885f0472177a024c505002e01cc03d8a191296219c4e887e901a201dc0db8d0f009225c41ce89e90642026c52687f90c56217442f87b7100a208c4108cfd095203a452180a31b4e1c1c378866f0e923a7c55b87b3044208a410340a39486141478685910e9223c204dc8670fd215d4092809b10be028c0e88da7080a1c1c17e8749156e086c78c81548147219c3f481250136217c3b6857508160c0437887490f2e137c33486670b9237dc52185970bea17b4515814d19f9026e2ba88670c1a18bc4da840b03a2194c32b88a70a9605445218ab109fa36da024cd0f10ce07ec599840b136a18bc0518a4d00920e7c2ce8889148619940778f3080931d24378894b1456053c2cc8049148501de0688505002e01cc03d89d10fd2219c1e083d9119e27a419086f11a1e1a7c0b5862b00ee25c404d8359023204743f88a430e8e032c4b88a4301f228644a58505145623c43b48bca80ef27443f480770b2622120b5c8cf1a1e0f8c4e883d913d20c840fe83c1149a2e3c0618021044e28ac5268a430d3e1bc44a587490091034600b837f00e502ee3fc82f680f70344039801710ce14140fa839d02d61a7c12a81d103f602ec03d87f90aae217203dc07b0e8a1bc4131407b80f62a3a05dcda703f607443a286f10c56194c32b80bb04c72cc45f68b491016203440485e9044208a44ea892d12b6278408f8a7681771d1460c88f301761064539895a84ab141437880d100e6005c433840b0602098a0fac6f110ce07d4180825504c726d4317885f049b1db47b541f583ea0dfc20540d1849a06dc28287530522005c46783df07b20f04039886704c603442c582979e0e23ca131c2630a09034678f80d082d70a040b54291802e233c03983df07b20f04282862b049a06dc131c26316621eac4068d67171e2782131c7531e0e23cc11382519da6256a113c1fd0b3202d203dc45d00f505ae7f185d0829b39fc0df40e98b1617d407440a383f62ccc2c9862d0146053205dc6d90f721c1c13784d8816b0e143024073802e01cc05d816b0a0a06dc05a83df0ff6269411286f90616083e143824f1f8d02d64d2886713a202d442f876d11ba1b640df8707061621746d3843d104628ac67e84f31e1a199c2cb85910b920cd447d8a4282d706dc03980bb134a141450c860d0c56293437c8575044a0c2c3a482af087a3ba43d686b8816b1fa437c8a1910ce0f041ec88cf13d202d404d8321171e29341078359044e03ec08c87f1148502ee35e8505036e01cc00b82250ea6219c55b86d90e361db405d855710b502ee3a98a7306160f641ef89d5125a271405d864281a729cc4ca40cb8b22028204dc56301420202039c01700e606dc12880c313a2219c1ef837b03f6102c3fd819306563f1c7d5833905de293408c80b301a6032c0b586690c1a026a0b5c5630b32167452180ed1455026e0b78111155a290a039c1b704a2030c00b81fb0a0a26941a588671a9601cc1c080190ca205ac0a24073802e219c1318251134a14140db8d4b037e1d2418580c3052207ec50c894b148601cc04d859d04da29346f4860b0c563bb2131c251002e233c0db80c306960a5c1318a42852f06dc282874904a2269418580c3052228644a5801710ce01cc04d882d0c562932148cd0f002d09b60fd88670b3a342433284f3033633f2128c0170a0a09441ce8fe31329094612681b70a0a094428b846884c719440b54251844a23cc2f38e28849b0eb400b41e185aa19920dfc6d910421c1442d41b78d3e005a0c5c4f71a1105ae0fd85991a6202a424e85ff028d051636c88cf080d00660888599104200645d64013824a22842b9801281d318ac3f881bf0cc9039e149893c80f71aec20789ee801b003408688708093159421284ff1c0a01247308fb6804301f42ce8da106c5005e17c85050c2205ac01087fb04da005c3908a010ea63c1c4fb80e90de21d4c5988b49043607ca00bc0210ff605ac30882f900f6145c0738b750bee1f5c77c83a1002e18ac2c584230316093200bc5f702761fdc6b4879f002e2452073c07b04da00843fd861105f2039c074c62b0b5604ec1ba8915031e0fa45a840e784da00840b5861105f20cac1ba80e7031d01ee13680210ff6184417c850513ee0cdc5008b7500f618ac211885d05fe0fbc05987d906ea03a44208725181e0ab413884bf16ee199c17380c915e20a62074c0210a0a05ac13689f7066e28044ae8b7500f61f6421180f90b0217246a4872d059a23da03dc50505f218440b5802104da27dc19b8a0116ea257407c87fb13f20cac3ec8375018a051442083a1036e27c403d885d10b20fbc60780b30da209c427b8d730ccd01ee1ba832b018a1fec6b4860d0c5e02cc03d84f703c201bc34487d30a2a003407280e91c8a0a420f0c16302322ab20dbc37506561ed463f82711ca9051679889f881cf0c8c07384bc827f0fbc09f40c58ff612c2014c97906a900860b5895d0c220be41408505138e008413680c50e4200a2062c26d004205ac30882f9036e2dd42fb87d71df20e840628597028a18ac1a78475128905162cb8b751df2) (ReplayFast.packedGroup 6 0x145c00487e3008638042ce807d06fa159c77b829f089639a45d041598a0a002447e822500e61f8c3a486150ada2d247d2877915360564774408f86161414112800900e61d242bc802b005222f44738d2b0d32125c432862105b210b445c87791b92323c15989ff011d027e2828225013e190a0b9c0090a0a19c422441598c421eb42a483e7192d027e282874900e600242bc8f73005618840148b49199621e4671809f1551055e2f284e309710536409838f05560a941c8817502f230243ce830d0eb208fa089c009078e044a0a5c69304520c3479541438012201c5988504823b1fbc71d81f1064e1534152855e8227329c00440fb92661a147b482fd0f1103de409871481eb0e741d786bd000e27a206dc1a5000a036c526405b86420f1c0f8805b1a29034622a80bf878e2aac02981131175016e38f805a8053175c3aa811c8013002434f802881730f7c5a840778232052c5ca406b8db202b4382845a80d316dc0bd401787822a5c46740098052005c29e806b0616141437a822500ee1b6401480090a2e233403489d107be083a004c0b9002e01ac28286f50e9201a452185790bb600244b880f9039d002650c894b0e9208940a48008816b051c0b2406b8d7a14140348073017200a403b8017017e2a943a480f7129628644b889d10b0e076c3f48a670c4201ac51584e91b5a090c170839d13d20c8469088991106276c47c8671102a1a5c312406b8e9218842c381db14ce28644a5845d016a290c03580cf823204942668a4c816b1fa40ed85870bb603e46fb83bf01a233240678157044208a405a40bf817200a403b850500d2005c0398aa5017d036e2c781e51cb6036c0b789b5042a34e205fc74901ee0dfc36c80f51562375c08880fb145613a417087930f3a1db418080bf0692057c3e5835300e2085469c89af0aa20f8c43140bf9432252c10d8e710d321d0434a80d7085202fa07dc6d1040a34e418a815881eb03dc4e884e11432252c3a485db0af2060c0be83bf1456107c216842b1db61e8c526865d15ee0e74515807d0da2252c1bf89e901ea086c1af40f787be1e9a035c15102aa03dc078806b0a86222c339887681a31d243108579184a2dac34c869501f619cc0688e7b05d20bac75640d18af2260c0b5814d06b206b428d81b90c9102fe3398f3c80ef141447e850500d201dc014801701722ba405ec7490dbe252c4b88a190b0e076c0ca8ab709d205fc110808d073a36b412186210f261e7417089e90ede0b0c0bb89db0372071a05ac877017901de28288fd0d7a141436f806900520e0403b804d002e1d2406884e9156e086c370879d060202fc1278b8d075a2ba452180b51499034600b850500d201dc5158ae901730eb401440b580520e0400b87f90b1e1ff475d863111aa130425b40778a0a1d2412286bd08ba14143378029002e002c1d687490dba01a403b8b6304362ba45218daf0a8901de3f286dd0e9219bc2ed8579156e2ba41108229129628644e8817d14d60efc2158edb10ee234444a89ff0286184c22785cc80d30ebc014404f801607dc05a4029802e14140348077005202e44f8804f03a22dd42c1817312ba2d944fb81db0db21d2437b80dd01a105ce36c84e90e92160c37b89ed12622ba45008b751d3e18843c982e113ee1db43eb83830222069406e80d110b2075430688870c8a244c2e48dcd14a9013e4f884e90a0a1d242c186f713da24c4337804f156e2ba410d8221140202343ec86930dc218843c9879d05c227dc3b78301058e07f44ae81db04862af44ed80f102e606620fec383022202fc150834900e2085a0fac7cf043a1cd205cc02900ee01a400b8505017207465528a008173063436c86f10e9211744988b75017225742c381db03a227dc3eb81f513f20f4c5338a65138e047c746854301ee25f20fac7d70a12163441481f5112631da0fac7d70a12163422a88290aba22420e8c0b912ba06340e0c0f90bb6076c2c38cbf1d9605444fc860d02323ee41ea40b996ea063436c86f10e9201f40db89f70b3602e41c18111073e04d41d3899f1c0e0374100863309d506de140855900fa11744f689310bb615e40be83bf083e10ac21687a313f213fc57b838301de1f641d389d301ea086c1108e010692271c18f8499038103d607785db02861a5407a8a6512f9063622e89ed12620a040ca895d031a2ba450041958cde1bc43a4858703b62adc110869314ce18840ca8543107a03c40ab4195877232ba0c6c7d90cde1bc43a489ed12620e0c05b819513ee04442cd818c834f0cbc20b41958fca19bc37887490bb615e455b821b044208a40be85a907720efc215851f14ee03bc40b8349063e1eca05ec88b11ea01ac31280bd0c8d03d60e881dd032a059416982d102320b6c3de408b90f603d4045418d834a39720b5c9651bc505362c380cf0bf100a60f1802900ef1c5c03b41439a4e185c453411d885605f2068c4e91b5a223c3c94077802e01dc28240cb833a028e2f08fde80ef280470983a880d3265c00b850500d2089437c830b11fa1d24498879501461762034c71700ed00262bc86f90bb6148c1df820b0856332c2bb8edb156e239c004887714ee22d44458069051a0a24183826510fa184c4ff40a38c861d2437c857905b223f463f8cb9095e1b6433687ad13e21be469589ed12622cd416c871b049e)))) (q (q (q (ReplayFast.packedGroup 6 0x19406d40f38002029c3ed832d1022058206dc01317a5034e1d6878b017e219c34f874d01b60e7406940db8002120c05387db0da6090406cc6b3087e074a05fcaa50d3d02f600080a70fb6162c40c8160815b1a2c00040a594022edc1de409f80ba11ba02fc8b1112a017c187886c811f094c158408d89ae199a039cbff1229019e6218a00808b1f7c4078115076d010e6738d0113b5010618781d6806b049c0944009820604c441c40018a0a002401a80011ec900d6000869e8067019c4e84029938e01144e94027986a11c2000c143000100267068008800314140008027044a31fc6528468804f000422e800900e61f8c2828749004e00a4019894b14322694021803500822ac4521839d13d2204c03389d106561e9c0b182710d9e0f4c09d87f707821f1c425884d0eda183434184d90b56154c73889230e220fec1fc81e080cf27a41e381330ba900d600487e3000200a401989710b1228644a58027073a27a467683ad001201cc282874909d21e4c3b8862100ce384404689da8053009c000845d0a0a1d241c0802903f600cc4a58a19134a010452185990069010674f83ac8053009c1c0800108ba002403985050e92010c7b9803312962694014800b1bae2ac44e8811101b500ce1d780278002117400480730fc614143a48a01132e1f640138033008227dc2fb8043011e1e9c0b182710d9e0f4c1e081cb0f8e201441a881f03c6212c1f9876d01561a0c26c81ff0aa612ea047c0090a0a00044cb80270e92280401980c3008227dc22e89c7008a3532033c00900e605d428240458ed604cc4fc4043801201cc2828749129d010628280010e92280449889ed1d3e078a019c93113da11741c181e31d3e27dc2fb85990222100c4284027801201cc00084e90a0a1d243f187930ee20b843108583126227b450081e3016e02347088bfd191e3a3a000c00900e614143a48041000208941858027018611a41438f73008a046a013c0330a0a002400088fd00821f8c1c083af12962864515802713a2188c7e98a4d015602a402186271485010e2b382728067000402080090a0a00cc061867b08d100ce282800111fa010449889ed004e271c367832b14021f644f882810b3a0ddc11e803313ee17dc6bd811115c6125431d87b9050a0374760848d04221d943928476806700240208505000223f449889ed004e271c01789f91402089403987e30e92159c7748d2b0d321c6c3d7842b0ef2078c05b8c850366325c6088cd4805f0ddc19585c1168209d47ae40018d7a00bc0008041008628ac4e885550296141433780090eea01cc3a48ab70442312c34987950f2639ec130842b061a23b2017c001008200243f18043134a28ac0178a43073a27a44098321078e00cc0618b8f18660344526403383f60e7a017c0431456269450c894b0002010400480730fc614143a48033018616040b586d1011e2934092893d00ce00ba047c0090fc602fa019c51706fe1d240fd81090b3a01f4251888901b203bc7bf8e71006629342b38e1d15ee107c2e481a280870ebc000402f8b0237942258ad28003010450089f1132e1f6400089c7005e030c02189f702761fdc2cb85f7101e14cc06e822f04d210d43b282ad07421cac2d94043865600244cb837514021f8c2c080430f4e058c36882710396023c4fc83fd074e19f417f83f2811f1b447b486d7015a0bfc3c44043865600244cb8375140201cc3f185050e921dd455b896f0442029405b402f8012271c195899706ea2804282859d00fa04d411980b71d8627dc48a8043040609a40524001801228043ec89f1008201cc28287490002030c01789f70bee35ec04789f90ed602da047c9451f3a129a017c50500121f8c03980010082030c4cb89f1126227b450087490b0205ac3688609005e27e449e812515a6019e30f884717ae0f343ca830d192d00be00487e300cd00061a58a010fb2265c4f880410706167403e800113ee17dc0888a46800300245008997016e0f1c190881313e201f4020859d070604241a5893113da1f8c282851702261b4404789f9001a13fc2b38ae10896047424c8a0b07220b941b28cd5024e39840bc817718220b8c11480fd000200ba047c6d100fa167422a84ad091608cc251865b1ced01060048505017a23f40ac80f300820ebc4a58a1914562744526808f08aa23cc367858d151a136c2df890280830c2c04f8041008a3e1a079c0bd02b2141400488fd140227b449889f113f2023c4fb84db103a240a05ec50501e605cc50089a5145627442aa800b017a0eb20b9c3af01e6002403987e30a0a1d244f6893113e2265c4e3817d12ba161c31081e3016e076c5fe817319ca173c2e2417d8e9204d44fb81e3031a06da079c00900e61f8c282800501e605f44a58a191456293418880bf88aa02fc02b417d875e03ca0bac7791cf503ce004800500e61f8c2828a0113da24c44f889f906221154033c0bf016d00a6004807309d214143a487930ee20b6431085831d7200ac01484251d42088411488df14ee11cc44680f300cd009e1858505044a002403987490c86046c16c828d0d3212bc013414b8012141403987490eea19bc55b879502961e4a0b5c0090a0a01cc3f187490eea19bc55b854114d61e543c9869304420c3425584f1146a05ac47483cf10dd009e6ff80271eed010e4cb86d104e2) (ReplayFast.packedGroup 6 0xafa057c6cf014e116405782770e5e1e22000c27f00010b6e6a28000812f025c000429d92820002106c29d000102b6056820c85b3215400042d591ae000203ac07500010b4e056839883a7074c00042d18b8600020a0c141000107e60fc8000859b1e4400042c78f320002161c629000105b60b6800085470a8c00041ed83da0002075c0eb00010aee056886a856f15a400042b38d0e0002158c447000108d611a8000855b161400041df83be00020c8c19100010aae2d88000854b0d0c00042a18716000214fc6c100010a6618b800085230c24000428b8c320002144c6e900010a0e31e800084e728c400042658a320002131c69d00010986320800081c7038c00042318462000212bc72300010956141800084a70f5c000424b94e20002124c0ad0775042e0858000807700ec000403980720002122c659000109062678000847f32ec000423d89a2000211dc5fd000108e64a18000846f1e9400042338f620002117cec5000108a670f8000844f120c00042258fc20002110cf8f000108762698000842f14bc00042158da60002107ca9d0001082e5678000814f029c000420990060002102c0ad0ef5080e3508000840318d400041ff925e00020fecee5000107c6386800083cb309c00041e1847600020ebce03000107462738000839f195400041cb8f7e00020e3cf33000106de685800083670c9400041b19aa200020d3c31d0001068e27d8000825704ac000419986e200020cbcf130001065656f8000831b335c000418394fa00020bfcb7d000100c6018800082fb02b43474179815a27ca0bbc0ad112d05d661b800082e7287c000416b940e00020b1cb25000105863c3800082b30aec000414b8eb600020a1c6b3000104d635380008267092c000411b846e0002089c209000104263b0800082071aa400040e98886000206dc6ad000103563578000819f1ad400040a38d62000204dc67f0001023e1208000810b1f74000405f8faa000202ec4370001010e21c800080831c2c00040338fb60002012cce514a229cc6ec85e90e76010c189819700be331c0aa400f801e00944b88a010002035451580cf134a04444e880a70fb61a7c1c0830b00661b640208019010a170a020c00106161c0c4a587db09d2087c6c2879d0e6e1cf427383530692086c11b828d1a4a248c02e877f01ae3cea019c0010702033c4d280d514561c0c08880330b86043c10d8b668067000406789a501aa28ac38181110fb6160c2748005149a14242c786d519ae14e43548784804b003c019895d011e028c06a80cf01b600644e3899700021bfc18187e90db2029c3ed893113e21d3453989d3065a03cc10f8f6b00821f4c4fc876d013620bc12787ab004a0d5c1ad82eb0069036e380899681ab000408889e281470004047800f0066257408887db033a028c00c85990d8e000436080a70fb60d744e982490d6a3c4c3828a51056e172440740a381460262047c1c5011d033e0008111014e1f6c3698b250706090426880cf0d65023e01987e3100e003c4ae819d01aa271c64e899713a62d3c6298dcb1d9e0c841e3808e81ab00043608111014e1f6c3698b2507060e5426880cf834e0d22019c001001e029c3ed878b0db200cc1c083c311ae0064042c24b046e3624024c33f0fa500ce34f874d14e6004e1ce895a801f004c500800113a2052434f83ad01b62694019830b019e120c5158faf0002219c36c80a70fb6003c3e587d106a6110c08a8a071336042429c400f8002274405386d9073a27a419081490906219c3f487db01b2003c08a81051246012467e80e9149a04941ad824f0225012600080a70fb6208435b81bf02c2093c1e08c4d1499003e00080a70db203642418a2b10ce052406d89a50fb60d241ff83f5080206fc67e8f1316fa17d450385350a7612fc00787c90cce0214024862f01a9036600087db1046066c2f6850b0d35034e00080a70fb60362067c0010dfe1b6405387db01a61a840b6869d012e362406787d3102227a2019c14901b6040c000848302920e740194103934a27440028a4d0daa040c515870301a5040e081800081b7000405387db0da62c94120837f0d660d4c31a8e25087e0d24235826b0a5614c440d40cf80021bfc3f487db0b0e0abc069869d019e248c6f680d716f5034e000830b014e28ac399806518d61db4488828a817b000475183528027034c0a480bd023604cc06d8281070e0004552848313e2004c10d83031915004e00089c7090627c4032801300021f6c19680f311460d2206dc0010fb604d44cb80010906036c22b80f3031d04d600085e1132e09047428ace826700043608129132e0674009c0010c6a047405389c713e2274c032880d105e20c4374801313f210cc1a7412980021b0436c80a70fb61b4c592839506120c9464088230a1634bc2c28416823b076c2f0893f13e1046e64e897916fd036e00086d9014e1f6c3698241159e1acc057843f0e0a0afa05ec00101a6201c08d809918da20c424185c900520cb405e89c713e2036c4fc411b8002201c3ed899704822a2c56741138f32086438382128213193c384838882071a840b6892e81a7034c1d680bf073a040c35289c4820700041ce848301021bfc34f830b1da60abc3a1821f1d9e376449689d914ee03c45ee4059824a2d340a9845100b206c4283854c81b7)) (q (ReplayFast.packedGroup 6 0x7540ee8c69043e0efc43d8883169e02da06cc6d901e6265c49889ed0fd21c5c00789f70bb615e405b86ff06162d3c10f83bf1db60f1406c889513f23b6443b40f3811e078420f800f13ee176c01c80850af203cc28e84fd055a094c198841704c627c20b6c1e302cf003c06889f702ce3924500416781a20294068809881f7107c06740d1875e03441d680fb13a22edc0c040fb8fd203ec2bc85db077e2ce476d869f17aa252c4d2829b0616087c1ce89e9169e0f14441887b01fa088c2938acc81f7003c5218bb71d69034610a837f01f60eb40cb800f0e6e0e740b3800f148603440e4897082cf29cc5de89de81b3080c02f80a71266021c051c76d0549017602e80a281a30a0405640bf8db21c1c0b3403f976e277a002c16d138e001401f816d017e003c4fb85790fc60e9c0f187170d7a274c7c585db077e2ff449889f901a208144f88c690f4102fe00789f70af2029c10a808f032e06644e3800513f21b5406c80be82db0ebc01f413781b2021a01fc03f001e3d6207dc085001e029c11b823d011e09bc13581431a72105c2518263021a08a4038859f136a04dc0b2403f801e03ec042800f0daa05b439b8173148615e434f80d9053628ac274879d06162694047803e82e705b439b800f100e30b4479416d8a7e0214007816d1486252c50c89d10af205cc4b8869f031228ac0cb89a50e0613a41858d4100561e6c3ce87710e9e237c472831311a6114c5d485f1112a1bec6d64197810a023c1054189841a021a0b9c00f1486274450c894b0a7e08141d6416d99ee04a600788f281f70e5c67b851281b3029c10180fa810f1b54053820308aa1c64104400f810e036400740eb807203aa074c0a7029611e2043c0e9010d040e084814b190103a61d7800e810f0324007c12901d2040c1ef8033010e1b640078a1902221a7c112832b1e7e0ce408d8ed3073a04c44eb416784de083a0acc6b7040601aa074c159001e28643a68a7301d227520b1c58313e1056600789c9143206743f489d5101a238a081c103025327b4007410b8066044414f8ec08207040c019808706f6003c50c8111075a08944038f3f02362ed4004840c820704a400740eb8212052c7ba4087810e03ac043800f12be103c208803302da2814057810281b3029c06c810902960ebc2d78c8081d71b3c01c8033014e03ac084814b065616bc7ba40eb810e036601c80eb02160b62043c0d9010e28641d789ec81e713a437e803f842a029c01f40d9801e034e1d780c98076271a043c0d30822103c4af80d902b2021c0b380d901a6257c207841110560804502808101e6266406489ec810f059c36c80d31392257c14f87e9082a103c20984110066029c1008a0501021bf475989d508de01944cc8215045a021c0b1833b0819059e09480d282b3089c0478a0502070204081412993921fa40748f8a82072664079c70319bd03a61ce89ec81b3034c4e487e912be105420984111d6629b44ea8a0d01e6104c3f484151d662754636897881a720ac00740c990ce080410a80d2817f27c427486fd054502460e28c6d1979021e01981430366065a01fc20b0546050a012c6ff0881003e00780bf140200cc012803f02220894760829f0236362416c8811031e026201fc025007e2574053832b04ea1b3c0948091010e208438286ab058d021e04380330036065c2fa8945068a2bd2057c6cf06ea0992048c6cf04ea0cac053811b0432021c0488129015e072c35e818f0dfe0c0c079824d058d02be01986ef0bc61a444bc82c70e0e1c14109409182ce02ba043c0a70066208c2858c76807f00944ae807b06561b3c05381030252036401f81331b120b640ac8821076101ee08a861c807f01ec053832b0d9e03640b680330396063c40880f307d231dc286810b1b1203a401f87051c6a22743178188807f32041d184cb066600fc11582f5010d01ee053832b0d9e036437785e312f205642868d89039e03a4053832b0d9e036437785e302b21f240b680330d22115c0e5834900f605fc04880e30e0a1a0c13b8361016618bc431407b81d200cc01f8087019202a403d415980660b6429d8821032d04a60b6811d0131040e19586cf014e0a7c64e8129043a036405781591042042c0b940af832e3204089816a804b0cac019816d004a044411283771dde3b0422b811b1b120b640578103147214ea012c1c502da32744ae81c30dfe02043f1834b033a24c44e989f100ca009210ec11d02db00cc1258201040605b4131829f1b120b643cf8729057d070e367803303860dd44cb41c384ca1af205fc00f06561b3c1b980bf03860f7c7e3836b04ea08741128131124508761b9869f03861b3c1ef8fc704ea09fc515821d0d7a0c2c14d803305c625c20e1c21d0d7a0eb41b9869f0d9e00cc14d830b038628ac17189710222089417042e38102019465b41c3814e00cc15880430496080c113816d04c625c407d89231b122934082853b0b92070a170cf3f0236248c20d800884a3019438183730656076c0aa8b5b023203bc1b6890f1e7d02fe00783ad06560dcc34f86cf00661e2c1ef8fc706d609d413f80bf0222089409882850942126c4a484b7003102fe36783df1f8e09dc1b9821d0d7a0eb434f80330dfe02fc433839d1b4e102c1808251010232dc0328ed313b109fe019824b04c6362416c879f1042) (ReplayFast.packedGroup 6 0x14367802300be0ebc01c82d909fa00ac0f1805b014e3b0403381cf17ea167a02dc9f7195e30ba015c005004600e416c84fd0656017c1d786cf001e029c101826300b600ac029841f00c60ddc2ce824100ce040428a81cf050a01541d3806b84ea1ce2033cec1071a04c40e74063801e27dc617858101f21482029c1d70332018c0e7402b80b6008c02f826304420a84101800500a200e416c832b075e1b3c00780a701b2019c35e83030dfe00ac02983a700d621040a580630426073c794828480d70e9c1bb805f04c608841508203065600e436780a71076068c1608285026234bc1b58f7510a60b32015c9f713da24c401580b680cf003c1d789f7038230ba02dc1e300450146033806a8057176c2bc802b0399008e002806d00460144500805b001e01444fb822506ee01fc051808701320894042809301de245408d8ec08147003c4fb822506ee021414f8ec102be03bc04980998afa159c46286811449024e0078c4713ed01fe007805113ee179c5ea807e810f0ddc1958131097a063a03fc203044a0ddc1958085014e0a7c11d815f02860af4794841680b70144500800f03020146112832b010a1b3c09480510bce06241ef8fc7067209d40988285100a20c2028c1290d3e016c1ce832b124e07dc05480ab0d3e089436780a704061244491811b04ea1ffc10c87310425008e036800506561b3c007806b00a2008c5218a0112e226941b983df0b0203e41b5811900fe28ac032815280ff0cac36783df06e60da413a824f06d61a7c04282631246037c14d830b16863cfa011c06d001e01fc4fb85e7004623bc6108bd502e6311a011c00f13ee179c011883280ff003c03cc69f0cea23ca028c00f00a201ac04286cf001e0dcc34f878b148625c44d2858100f228ac37f8065061632da03cc78b12e201ac4d28079001e290c07c83730d3e0214367826300fe2bd4526892301ae003c52184ff040611744b889a50b0228644a58085014e1bfc18582af074a2b7433c841f02fa036c0a188c70e6e086c439887505520b2a03fc1f10b2209d448c892280f3003c52180f90b02176c0ed8b2b1a6e19345158a4d09be080c22a8ede80db0eb404c406b865602143678271015e072c1ba81f11965019e161807d0471016e51580598afa03b2029c6cf014e1c1c35f405180ce27da01ac8671046066c416863e80471cdc3a6823a800b001401a83af00b2008c36c80510e4203a40ac86cb00a5015639086d9007217bc0cd86650d462162028c72100ae265c0288c8080a71c1403582790599014637f87210072017c2f7819b1082028c42c4023806a0ebc02c800f13ee271c4f68931132e008c4f883a713a61c5c02881e28047003c4fb8997138e350437f89310fc6017c15081370616087c4fc84ff074e274c1e3805301ee008c0938cc7057605dc44a822300a901660028035075e00e402f80a70532023c0cb81e10212052c02c86d90e4202fc1d3821300b6018c20b8263002217bc0cd885d14f23efc04640638072017c697826080b7023c053832f0d19016601a8005075e02dc4e381970296352408182150072029c0f787c30125015e01c805f02123b32028cc6900b500d60028059015a03cc50089d100fe2694007830b0fd2290c14d8a191296015c4b8838103f60eb41ce89e9064201e45158c69043e00d410d811b02660d1c146892300a2018c06b816510f604645178358806b003c14d807f134a0c2c4e88a430fd201e4515821f00ae25c443381fb073a27a45a783ad18d215f419083811432252c04280a7010e293427f806d01de3dfc1a085b5158619e420f80cf0e6e02d401a812701120a9c16740b590ce029c1ad8359049e0f040ac8219058a102a036c381010a057c1a487cb06a60514054806d0169021e007862b0b26053c78686690cca0334305816f094a14c4071407980ae25c40fd838110ce01fc0078a43010a029c101859d010e059c03c8a4d0b92233c2b38b71037e107c1c480da80af274403f89a5001e0c2c3f48a43053628644a58581043e0abc1d680f919ce2f7444d8179169e015a079c0ad0d3e280203fc07f140102b600780ad13ee07ac2f38bd5015a07ac00789f7033a30844e940ad801e027e47983ad0bce17aa03fc197010a0854053808f0286130c433837f0d3e074c61a80f3057d016600280ad029a28044e889a5001e290c50c894b00b21a7c1d6829b061601fc5158c6900ae016e1e3805b06ca10843a7815680ff0e0404280a70406098c04b809f0436046c1468f7f00fd027e1c08085073a057c4f4843b124501664e889a5001e290c50c894b0fc602140618581075a03e414d8d4119ce226c44388d911fe016452684531a0e04dc5158065169a314404f898309c633ac3c78ac0829b05340c4c78b001e060662189f682e703e40b6c19d12b505360a683ad138d053664e814d075a25e44f6875713a5053600783ad13ed02b60b68a0102e6274450c894b001e290c042808f014e08540a1841f032e1cdc14087e3073a27a434f8321078e02b414d8365029905ce1d68a0082db2fcc0cb416790ce09b40c580f3919e06fa04fc427013d03662dc860681a31b542878252810f080c04280a703fe24cc043811b0e0a1c740a1400582ce0344002816d138e1fa436c80f30e2e003c4fb85db0af227b4498899701b200944f88303127e))) (q (q (ReplayFast.packedGroup 6 0x118a000c3af000100d600284a500d1006e0028775003500c6194847c804f0c2c011c0050dca1dd43f281db0b0e38bc46084e50f350086284819505661fe42c68dc080371394185879a8003001401f80230fca006c2ce81fb004e219c15883810d3e290c01a8a4d0ace000414788cf0816091c17982ef05da217c3068aad023205a47bf834706820792000c0050036009c158803500de0e04042803f10ce07ec2ce800b0082023c11e807d04aa2224000802105b62c241fb862f01aa0b5c42f4027800a00fc00d81fb0b3a008c50c894b075a0ac434f8a43073a27a43ba86e51026009c4d288dd061618dc5268c331f4a0f24306861b1f6216a43ca879b0e9e137c60888df0cc6030404485c9034203f40454027800a008c00d839d13d2204c0058f2113a1006e00280231432252c1d6845d12e201d400d8a4301f216043728027134a01541ef87fb0d3e0e747e3830b13d2093c15785b51f6216a46b185210cf230f40be4027800a01d4020837f011e30d44678023073a27a404b808506921a7c4b8801b148616041d680f90fca00fc2d480310ff6009c062836b149a02cc08c84ff03520a4c5564031808225c452180f913a200c4690811701ca037c0238a4d00bf13fc07340478b2218ac3fc855a8037001401f807510ce021401189710fca09142cb805f00c601bc52689a5003617d467e809b1042024c08a852906a61f4c3fd89d1073a096c092804680eb001401189711432252c01f83ad08ba021c52180f90b0201d44d286ed0d3e339c3ba830b0a5a0abc3ca8f850e9e23ac10388cb02fa148203ac005004625c40438a430b020eb407c80850082023c1ce837f012e27a41a48775102630cc1e083c713a2060c424824f06ce01d406f8116810f00140428023007e010c2cb8063134a1dd437288dd0d3e0adc1858115020a248c08d8f83036d008e011869f05621d3414b83ac806b00fc43381fb0b3a0eb431587f90cca3c3401a860a8047008c04f407f81f216046234015800a179c4038c33199a30540dc873b0e9603e42c084870029008e002803f0b2e008c037807f010e006a049c09b008600cc13989fb0fa214340e7816b06921c941fa885a810f17240218093022a041416d80868127010c6a18087851220ca00dc86700c6165c122804300660a0c3af81fd008a1f343e887c90a1a073c08a81b7010e024c279801a81271214773866a810f001439587250432099c42d83e104f901fe03f85c90bd501fe01f8597008a071411a406386fe016a011c03f0046017e2cb850902820914433834f0c561fe405085fb119e122201fc005007e017c1e18a4d010a0ac4521839d13d201fc1408063044a021c3fd83df17fe3f1c49182110cba3b02043c15b0009018e002828100c501fe1e1803f0562290c1c08085075a2694020808f047a025c7b682db03da050c07780fe80db1b94002405f800a00fc1e187e500be188c031c0f513a1017e1c0859500fa079c12a403f800a0eb401f8a4b0786252c50c8971149a298c0ed8063134a1bb4036837306561a7c02f87fb07be0da41b5824f02320e744f4830b02a203c42d4828714ca299c262405f83b6017a036c005134a29344e888dd000a049412d83ad03b628640b8835b0c2e05543bb8aca80c70eb41e18971007e29340428041011e0dfc04b834900b603bc52185db1a6d016e04780850462016c3e087c70f9e346c1a4405f800a28644a5861509ca192a01fc005075a117429f803f143225c43f2858703b6017c4d286ed00c6290c2ed80f902a2354c1df806d0696349c097406d94860eb450c894b05a62742031c005010a010c28481950566018c08a810513a2248c08d81b7098e12dc01685bb00d71fe4156405f9432252c29f83ad0082009c04b89d100be16340d8405f840a290a01fc3ad00be018c01f8bb5101a004a01fc96b073a34b401f402786560dcc020808f004d018e04280430a120654159858d0572041416d88f70b7612dc7f484c7042e06da02fc05f073a0eb42f08c05176e277c4e289d5125a0b4a02fc3ad000a163428482b90566041416d805b0bc201744ac8955000e256c5ea819c80bb0acc077858d0a1217840ed858717a231b43fc405b811e08fa02ac0051432252c4e8809d0d3d00be002874d0dca00ba029c5970bc61bbc0fe40519c820012017c8071c8e1dd42b78c010f260f341e7830d086100ae155804102260172012c7c70f9e026c7ba402394720652007ca43144639944b34005800a1b3c00780a70046017c01c83af05b200ac02d8025044a0e9c028872100ae1114029802f0e42017c01c82d90d9e073c1a38135180e019c42086c90c9e2162017c05f075e00bc1bb803905b2003c760815f1eba1454591815d00a90146195837700a21b3c03181cf068e301c098827706d62bec1f9406386ee0cac36780a71d8201ac7ae4025800a0144015802300b6009400781e300720b6427e83af13ee029c617899711de27c407c89ed1262018c390806d0b92352457b8705084627e2036c05b0046029c007800500be0ebc4fb803905b213f401581e300a200943678c2f132e23bc4f889ed1262018c39080570656210407580d10b7a1684361406381f2017c290841f0842077c68f8ce70a3e36042e9821b1b920a94067405b800a008c0f1800f075e27dc01c82d909fa15e42ed8a5d001e) (ReplayFast.packedGroup 6 0x11c186861f07a22f64017400b8002067c005805300021bbc0e589790051002e00089ed0dde072c4e38095120d00260008a00800727c4000c3af00020024479800b012e000c02c869e80030014005800f00060cac1b980c300020f7c3fd886706d60da41d780970232093c03e8a4d0dce15cc36240018016030c01b8001075e002c01389a480030014005800f00060dcc34f8001075e0e741d681cb143228ac52189e901de1dd4373857f102630cc7d283cb06de16a4683874700dd00de00287eb0016030c001837300020ebc5158081004e269401b8dc3149900de0058003100200da013c0050002002c515800306e6013c400813c80170014007800306560dcc0008027044a002c0fd80090f160f7c3fd83dd06d22ffc177804b05b609ec14e4009801e000c1b9811105a2166400482b7023600f2013c3ad004e01e203ec0050c5613b405d40278f16009c002800f000201341a780030ff60cac1b983df06d61a7c03e810519623f6c0c983dc80fb0014001837306561fec1ef8369001e219c0428f3f023604cc13d8d8905de0bf41ee885f0ca6195c29b40278f16000c3fd839d06e61a7c0e580b91da635fa007c00500060cac1b98001004e0f7c3fd8fc706d6093c08c800f00163eac35e8b290786025c063856b0d89003e01383c3075a000c3fd832b06e60f7c1b5811900022abc1d789711456076c03e86bd039602e406f892309d204ec007407d80ca0552007c57b001d013e00286e500060dcc34f808500020c2c1714027800a024404b804f000a000c000804d004e024404b8583075a0cac0428fab100204e470a83c107b623cc76085db01de1352027ce75018d009e0008aaf0122013c1d78005004e0eb40018085000225c41a682511349013e00283ad000600041d78971145618041a684e9006e15ec479403780060cac23880ab03960e7404783af0d3e0214284813b020a248c134871104260792013c3ad0d3e00044ce802712c500d62f685c6802f001425288ac8007013c05183af000a005c04c803510ce000c1408037009e07ec000804d075a024c044404f813200d4001804f002d018e002857d10c22dc433680fa809f0a0404f803790ce07ec1c080850002006408882d10b32043c363811b0266168c04180cd1b120cfc20586690a72215c0e340358786028c002801707860a0407a4017802e0ebc4e883c30069005e00183810d7a08f41ce808f01320214000801703f6219c34f82d5075e00d401b87c70f9620844118e9919fa248c14e817f009e102c46784f50635013e1628295043100de0028017006a0004026809910ce000c1c086bd011e0eb41d781fb05aa024c34f823d009e0f8c4678147006e38c2027c00507021af404782d510ce07ec000840b136a0c54317885f10ba303c26e878d02ea127c735403580060e0435e808f05aa027a00bc00301320f0c00b83af000a0e0435e869f075a0e7437287e5000228ac4a58a1913d2160c27483210026293422685a9063200d46eb859f0bb6013c32288cf0c1e018c76d849313b500d61c086bd011e0eb411e808502223ce43c681a50692248c3e580bd03a200d43cf84b6802f0f0c00183810d7a023c1d6839d0132021400088251456252c50c869f13d210241908013149a005c6eb859f09460d4c2644017813220941fd8409010a1a7c1c086bd047a023c0888f390f1a0d2449187cb017a07442a8889f10c5004e00284e90b06023c37287e50a7e06346eb85db0b520efc76d86450c9a124c0d788a9110e220c07e88ff10f6189433b8501067a1eca001c01301460ebc0028001002e0a0404c8013010e030c02580030eda219c042804d129628641da834f084623cc3e38823013a0a7c0d34017875e001404c8013010e025c061800100fa219c042804d14322694047839d06fe27a4190808b069e18ac3fc80a1014e02ec0bd80170136127c392801f088a033a053c00501321fe40428001009a1f2c3e488210692158426e80b11b51028600280990ff218ac433808500020134211885f0f961f241f183491b521582045c005073a27a43f28001149a11340928fa3078202843b6808a8143219c7e4885e810f004c04383af12e1021e1d7800500022abc3728013012e13a47cb8a1704ba1f9404c839d13d2348434f85a9075a076c1218a671e360612009c0990d4a029c009800501421b943f28001009a0e744ea83ad0d3e2f543a6882f1d9e179c3d488f30246021a050c6a50141029e0008aaf014e13a40568bb7075902b61d68e57154a05b2053c3ad176e028204cc78b0132028e1d789d0814300041ce89d881331e2c1d7839d00a227a204bc0010f01024e31587f90b2619947868be30c1502260028a2b11ba2694526876d04b60222045c005145639fc5264089800a1bac3f2844d0ae211fc1a883571f9a0f043d68a5310bd021e1a789e080fb00140268a8f069e01f203ac00506de01d201fc00500ca1dd4717844d1e9a00fc6df8f231e0a3b1a03ac005100e1dd43f28837199a37646e58ecf00e901f604088ef12cd01d60dc8c6680df00c478d4069800a1d34403856f1866333460a8305061a06e42d388871edd018e00284e90b061b947938a670e7e1e7202ac0050fd61dd416484e91b8a3e5c3cd84930e9e1cf41868a8113b6323c0d68dac808f001416e82df020d00fe00289f50f5a)) (q (ReplayFast.packedGroup 6 0x144390805706421af40478069074e003c00a8039010a010c420814b00b2005c0cd87c30b8e061c0de80a900e20232006c0090e42015c35e808f00d2003c01c801f010a07b403e87cf065e005c02a80110466052c0fa800310821db43c185c9002601ec016400b804a1af40348009016e003c00a8039010a011c02580510016016c0f6805501de01e4018802d09fa01aa005c025001202dc02883210d7a01a4007803700760054415801f010a1f3c1978055007a08cc001800b00320032004c01f00121d347698907005620ca00fc19d193a06ec03f80288027018c00f400b8026002a006c00d00150006000830280ff308400f407d8f1a002a03dc763001501e600f865d0015001e760800a800b001c002401d803a002a03bc1e9001501d62e0800a80e70e4c005407184ae002a037c00b00023d72007c00f110101a611e800a803300642cf40678a42007a032c225001501861b7800480bf002c5ff800480bb3eac005405b9d32002a02cc00119010156000891480a7329c002404f9586007a026c1610015012e2ed801e809313fc00f40478af2007a022c567003d010e3f28004807f1dd4002403d80e2002a01dc00113d900de0008930806b0434005403380321112018c51f003d00be00c8514805b00044fc402b8bce007a014c00113a5009e0258004804b00044e3402386ee002a010c001000a007c18186e50eea11943ca874f0e7a30446668aad12ea213a00fc8f30033002c002801f0b3200cc08886c7004200643f985f700460ecc29b84031316012c0e780eb01a900660008a0100020014005801f005200640138025126227b4010811100663b4c4e9832d0056271c1128ec10ff6046c5ff828480570014013830b0dca1d343f287950ede1ddc12d8f871bfe25e46ec882f1d9e1eac4ed8b3d036a0d6a014c027038a0092010c00b0222007c2cc8020804f002c00780010222007c2cc88810322265a012c00b00020014085819d138e001c4e940218706064200fc001000a002c01489f109d2009c025801f00421c5c4cb830b13da1b9402a879d0e6e068c01289c7044a1fec03940298016000401081110066010c2cd827313f6019c064402780160004010811103960322010c00100422802012c001004200ec50040238016166c0fe402183d617845ea8001019607aa00fc00102c5003e0a4800b800225740058021002a021400f89f70b0203e46238a0100721c8402b800f002e3204012814b10821724292851f083e13f4024812a801f0014000895d003e27dc00780150b0203e46238a010042002c05b85a90ff61fe44e389f91136017a00fc0050002003c00a80210dca25744f6800b004628043a6882f10661ea4404880b101a17242f489d306260cb4474802708ba165c0ca801f03fa27e44cb80ef0aea318467384f0804f001400086e50fca27b402689f1069e048c4fc401f8b2e06c2007c0011eca00044ae800f13ee01fc00a400f8002001414f808500421b943f2895d0016145c0078997004e013404089f100960d3c03281b3052227e44578dbb1902113420f84ab0b4a208c285819b0bda00d479181430492038400f82da804f000401b400f800a00043f2871714021b9400a802112ba002c013804d010227c41a789f9089a3c8c014800f138d00a60008005089a1f9449889ed024a379c6f280610a9a153c12f85ad037211ec51b4027800200ac021824505163202011c00100161c8402b8039004e03240a587fb002e3202010c001000a1b943f2895d13da002c2c3802113ee00540ed80f9197e299c2ed893f19920544247846d1d950086002800112ba161c005801503b600a44cb8023154a280406987fb005a1424010804d13e22d6c032807702a900b60008587154a28040ed8d5314ce24c44f689f914ca047c05b80050b523ec453b40238002008c00a4029800200cc0148aa5140200e406987fb03960cac09d87f7020a0b6c3e940298002008e38b80a4802b0004096400f8002002c04781f2801700040028015001625744f689310eea1b940078997038a0c0c0168a01004600a44fb858101f214b467382af0f361e54018873d005e2d3468f8f7119f20964259402f800a13c410388e90a3e174c1894029800a1b943ba82a5004f000401c80dd1df1003e00080050eea0054372802713ee25742c0800b01f200c40078a0113da1fac014802f138e0dd405b88130e8e140c68085a9199a1dcc63381d9056a151c0a8402f8002005401389f712ba003c5008051016d00a6000800512ba009c4fb8581001603e449889ed03b6176c1698cbf02a22e744e389f9023230cc1e08826804f00140008015038a280401389f100720214014837503961fdc1b7807b03f227e2014c001002a07140648a00804f000402d837501910056000800b12ba27b44988029132e009c4fb8f65000a160400a84e51cad009e00280010e2e28044038027199a18340178037808609142cb823505160ec4022402f800a000401689c70dca24c43f5804d010227c4301803f13f100a6000800b12ba00a44fb807f1ec900a600280010e2e28043ba89ed004e0ef468a89c706ea016c03a89f0804f001400087750242047402e89f8801732740058001132e0c0c0cf856f0009002e0008c9d12ba002c4fb819f001f000400287eb12621dd440386e30ade01a441b8ed31f4a) (q (ReplayFast.packedGroup 3 0x1dc0394001800a0094001800900da021401f82a5000203bc037811b036e02dc20f8053009e0f0402e802c8003001c00280250656008c00f8003000200dc01d800900da02141a48075016e086c016850300420a32003c005004a01941958003050200dc01d8015001200e4036801f010a011c025801b0ff6017c14282ad023613f400380ef006100160018009000a02da001c009003e1af400783a7011e002c19581cb003a03bc0378049008a09a4033804d03ca107c001822f00c20314109400b8016009435e808f00d2002405b808500a21c8402b800d006a0b6c008883f01aa033c0208032802300240058025016e) (ReplayFast.packedGroup 1 0x40038005004a0194195802300060a040048039010a1fec390805f050a0ab402b801705b6046c02c80eb005e03540d5813f004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482341 : (runProg 6 (evenMask 217) (s2482341,get4 s2482341 0) p2482341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h32 h56 h58 h60 h64 h90 h94 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3041 121),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R Z4077 u32 32),Z808,Z808⟩,(R u94 Z1644 94),Z2372⟩,⟨⟨Z189,Z3324,Z189,Z189⟩,Z970,Z1864,(R u121 Z2523 121)⟩,⟨⟨(R u90 Z469 90),Z3767,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1182,(R u57 Z2070 57),(R u56 Z2666 56)⟩,⟨⟨Z632,Z3968,Z632,Z632⟩,(R u90 Z1432 90),(R u60 Z2239 60),Z2843⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3142 121),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z871,Z4103,Z871,Z871⟩,Z1723,Z2404⟩,⟨⟨(R u7 Z315 7),Z3425,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1022,(R u101 Z1898 101),Z2577⟩,⟨⟨Z499,Z3898,Z499,Z499⟩,(R u57 Z1248 57),(R (R Z2141 u58 58) u170 170),(R u37 Z2719 37)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z3992,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R u94 Z1530 94),(R Z2273 u124 124),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3205,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z905 90),Z4134,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1757,Z2444⟩,⟨⟨(R u7 Z343 7),Z3610,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1076,(R u101 Z1936 101),(R Z2615 u179 179)⟩,⟨⟨Z540,Z3923,Z540,Z540⟩,(R u94 (R u90 Z1320 90) 94),Z2177,Z2760⟩,⟨⟨(R u71 Z739 71),Z4015,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,(R u101 Z2317 101),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z159,Z3262,Z159,Z159⟩,Z938,Z1822,Z2482⟩,⟨⟨(R u65 Z418 65),Z3666,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),Z2022,Z2650⟩,⟨⟨Z579,Z3947,Z579,Z579⟩,Z1372,Z2222,Z2796⟩,⟨⟨(R Z779 u32 32),Z4057,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1588,Z2345,Z2999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3110 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z821 1),Z4084,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u94 Z1648 94),Z2379⟩,⟨⟨Z261,Z3351,Z261,Z261⟩,(R (R Z994 u28 28) u148 148),Z1868,Z2537⟩,⟨⟨(R u90 Z478 90),Z3811,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1194,(R u121 Z2093 121),Z2683⟩,⟨⟨(R Z647 u69 69),Z3972,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,(R u60 Z2243 60),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3150 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4109,Z883,Z883⟩,Z1728,Z2411⟩,⟨⟨(R u71 Z320 71),Z3449,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1030,Z1905,Z2583⟩,⟨⟨Z512,Z3905,Z512,Z512⟩,(R u57 Z1254 57),Z2150,(R u101 Z2734 101)⟩,⟨⟨Z705,Z4001,Z705,Z705⟩,(R u94 Z1534 94),(R u37 Z2284 37),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3232 u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4141,Z909,Z909⟩,Z1763,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z365 71),Z3633,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1940 101),Z2627⟩,⟨⟨Z546,Z3928,Z546,Z546⟩,(R u90 Z1338 90),(R Z2191 u171 171),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z746 71),Z4036,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2329,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z163,Z3300,Z163,Z163⟩,Z945,Z1831,Z2486⟩,⟨⟨(R u65 Z428 65),Z3690,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1148 7),(R u56 Z2028 56),(R u56 Z2654 56)⟩,⟨⟨Z595,Z3952,Z595,Z595⟩,Z1389,Z2227,(R Z2802 u120 120)⟩,⟨⟨Z791,Z4063,Z791,Z791⟩,Z1592,Z2349,(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3117 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4090,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2385⟩,⟨⟨Z284,Z3372,Z284,Z284⟩,Z1000,(R u37 Z1875 37),Z2560⟩,⟨⟨(R u90 Z482 90),Z3824,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1203 u32 32),(R u121 Z2106 121),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z653,Z3979,Z653,Z653⟩,(R (R Z1470 u30 30) u157 157),Z2254,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4115,Z894,Z894⟩,Z1735,Z2420⟩,⟨⟨(R u71 Z330 71),Z3500,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R u37 Z1910 37),Z2590⟩,⟨⟨Z522,(R Z3909 u32 32),Z522,Z522⟩,(R u121 (R u90 Z1271 90) 121),Z2161,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z716 7),Z4005,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1540 94),(R u37 Z2291 37),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u64 64) u191 191),Z141,Z141⟩,⟨Z918,Z4147,Z918,Z918⟩,Z1788,Z2464⟩,⟨⟨(R u71 Z369 71),Z3644,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1101 u30 30) u150 150),(R u37 (R u7 Z1971 7) 37),Z2642⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3938,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1355,Z2203,Z2770⟩,⟨⟨Z758,Z4048,Z758,Z758⟩,(R Z1574 u32 32),Z2335,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z181,(R (R Z3316 u120 120) u124 124),Z181,Z181⟩,Z952,(R Z1843 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z441,Z3746,Z441,Z441⟩,(R u71 Z1163 71),Z2033,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,Z1393,(R u60 Z2231 60),(R u56 Z2808 56)⟩,⟨⟨Z797,(R Z4067 u32 32),Z797,Z797⟩,Z1600,Z2359,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3132 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z4099,Z859,Z859⟩,(R u101 (R u65 Z1698 65) 101),Z2392⟩,⟨⟨(R u7 Z304 7),Z3386,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1017,(R u101 Z1889 101),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,Z1220,Z2126,(R u37 Z2710 37)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z3985,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u94 Z1475 94),Z2262,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u94 Z3197 94),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z901 90),Z4129,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1752,Z2434⟩,⟨⟨(R u7 Z339 7),Z3524,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1062,(R Z1931 u166 166),Z2594⟩,⟨⟨Z529,Z3916,Z529,Z529⟩,(R u121 Z1279 121),Z2167,(R u56 Z2754 56)⟩,⟨⟨(R u7 Z725 7),Z4009,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 (R u90 Z1544 90) 94),(R u101 Z2307 101),(R u121 Z2932 121)⟩⟩,⟨⟨⟨Z155,Z3258,Z155,Z155⟩,⟨Z924,Z4156,Z924,Z924⟩,Z1814,Z2469⟩,⟨⟨(R u1 Z389 1),Z3651,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,(R u101 (R u71 Z1997 71) 101),Z2646⟩,⟨⟨Z573,Z3943,Z573,Z573⟩,(R (R Z1364 u28 28) u155 155),Z2218,Z2778⟩,⟨⟨Z769,Z4053,Z769,Z769⟩,Z1583,Z2341,(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨⟨Z185,Z3320,Z185,Z185⟩,Z964,Z1848,(R u57 Z2506 57)⟩,⟨⟨Z453,Z3754,Z453,Z453⟩,(R u71 Z1171 71),(R Z2060 u120 120),(R u60 Z2662 60)⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,Z1425,(R u60 Z2235 60),(R u56 Z2815 56)⟩,⟨⟨Z802,(R Z4071 u32 32),Z802,Z802⟩,(R u94 Z1635 94),Z2368,(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3050 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z4078 u32 32),Z811,Z811⟩,(R u94 Z1645 94),Z2374⟩,⟨⟨Z190,Z3325,Z190,Z190⟩,Z971,Z1865,(R u121 Z2525 121)⟩,⟨⟨Z470,Z3769,Z470,Z470⟩,Z1183,(R u57 Z2074 57),(R u60 Z2667 60)⟩,⟨⟨Z635,Z3969,Z635,Z635⟩,(R u90 Z1434 90),(R u60 Z2240 60),Z2847⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3143 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z876,Z4105,Z876,Z876⟩,Z1724,Z2406⟩,⟨⟨(R u7 Z316 7),Z3427,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u101 Z1899 101),Z2578⟩,⟨⟨Z500,Z3900,Z500,Z500⟩,(R u57 Z1250 57),(R (R Z2142 u58 58) u170 170),(R Z2722 u181 181)⟩,⟨⟨(R u94 Z686 94),Z3994,(R u94 Z686 94),(R u94 Z686 94)⟩,(R u94 (R u90 Z1531 90) 94),(R Z2274 u124 124),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z906,Z4138,Z906,Z906⟩,Z1758,Z2450⟩,⟨⟨(R u7 Z344 7),Z3611,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1077,(R u101 Z1937 101),(R Z2616 u179 179)⟩,⟨⟨Z541,Z3924,Z541,Z541⟩,(R u94 (R u90 Z1325 90) 94),Z2179,Z2762⟩,⟨⟨(R u71 Z740 71),Z4016,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,(R u101 Z2320 101),(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z160,Z3263,Z160,Z160⟩,Z940,Z1825,Z2483⟩,⟨⟨(R u65 Z421 65),Z3668,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),(R u56 Z2023 56),Z2651⟩,⟨⟨Z581,Z3948,Z581,Z581⟩,Z1384,Z2223,Z2797⟩,⟨⟨(R Z782 u32 32),Z4058,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1589,Z2346,(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3111 57),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4086,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1657,Z2380⟩,⟨⟨Z264,Z3352,Z264,Z264⟩,(R (R Z995 u28 28) u148 148),Z1869,Z2541⟩,⟨⟨Z479,Z3820,Z479,Z479⟩,(R u56 Z1195 56),(R u121 Z2096 121),Z2689⟩,⟨⟨(R Z649 u69 69),Z3973,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1463,Z2250,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3158,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z889 u26 26),Z4112,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1729,Z2414⟩,⟨⟨(R u71 Z321 71),Z3469,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u37 Z1906 37),Z2586⟩,⟨⟨Z514,Z3906,Z514,Z514⟩,(R u121 (R u90 Z1265 90) 121),Z2152,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z710 7),(R Z4002 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 (R u90 Z1537 90) 94),(R u37 Z2285 37),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3233 u64 64) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z910 90),Z4142,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1765,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z366 71),Z3635,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1941 101),Z2630⟩,⟨⟨Z547,Z3935,Z547,Z547⟩,Z1341,(R Z2193 u171 171),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z748 71),Z4037,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2330,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z164,Z3306,Z164,Z164⟩,Z947,(R Z1839 u164 164),Z2487⟩,⟨⟨(R u65 Z431 65),Z3691,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1149 7),Z2029,(R u60 Z2655 60)⟩,⟨⟨Z596,Z3953,Z596,Z596⟩,Z1390,Z2228,(R Z2803 u120 120)⟩,⟨⟨Z794,Z4064,Z794,Z794⟩,Z1594,Z2354,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3118 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4091,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2386⟩,⟨⟨(R Z294 u69 69),Z3382,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1002,(R u37 Z1879 37),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u90 Z485 90),Z3825,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1209,(R u121 Z2109 121),Z2700⟩,⟨⟨Z656,Z3980,Z656,Z656⟩,(R (R Z1471 u30 30) u157 157),Z2256,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z895 90),Z4116,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1737,Z2430⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3501,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),(R u37 Z1911 37),Z2591⟩,⟨⟨Z523,(R Z3910 u32 32),Z523,Z523⟩,(R u121 Z1274 121),Z2164,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z720 7),Z4006,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1541 94),(R u37 Z2294 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨Z152,Z3246,Z152,Z152⟩,⟨Z919,Z4151,Z919,Z919⟩,Z1791,Z2465⟩,⟨⟨(R u71 Z370 71),Z3645,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1973 7) 37),Z2643⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z3939,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1358,Z2205,Z2771⟩,⟨⟨Z759,(R Z4050 u32 32),Z759,Z759⟩,(R Z1577 u32 32),Z2336,(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z182,Z3317,Z182,Z182⟩,Z954,(R Z1844 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z444,Z3750,Z444,Z444⟩,(R u71 Z1165 71),Z2048,(R u56 Z2659 56)⟩,⟨⟨Z600,Z3959,Z600,Z600⟩,(R u90 Z1421 90),Z2232,(R u56 Z2810 56)⟩,⟨⟨Z799,(R Z4068 u32 32),Z799,Z799⟩,Z1603,Z2361,(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3136 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4100,Z864,Z864⟩,(R u101 (R u65 Z1703 65) 101),Z2394⟩,⟨⟨(R u7 Z305 7),Z3388,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1018,(R u101 Z1890 101),Z2568⟩,⟨⟨Z494,Z3895,Z494,Z494⟩,Z1225,Z2135,(R u37 Z2712 37)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z3986,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1499,Z2264,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u94 Z3199 94),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z902,Z4130,Z902,Z902⟩,Z1753,Z2435⟩,⟨⟨(R u7 Z340 7),Z3545,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1070 u69 69),(R u101 Z1932 101),Z2601⟩,⟨⟨Z531,Z3919,Z531,Z531⟩,(R u121 Z1280 121),Z2168,(R u56 Z2755 56)⟩,⟨⟨(R Z728 u143 143),Z4010,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u94 (R u90 Z1545 90) 94),(R u101 Z2310 101),(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z156,Z3259,Z156,Z156⟩,⟨Z926,Z4157,Z926,Z926⟩,Z1817,Z2470⟩,⟨⟨(R u1 Z392 1),Z3661,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),Z2647⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R (R Z1365 u28 28) u155 155),Z2219,Z2784⟩,⟨⟨Z771,Z4054,Z771,Z771⟩,Z1584,Z2342,(R u121 Z2980 121)⟩⟩,⟨⟨⟨Z186,Z3321,Z186,Z186⟩,Z966,Z1852,Z2511⟩,⟨⟨Z455,Z3755,Z455,Z455⟩,(R u71 Z1172 71),(R Z2061 u120 120),Z2663⟩,⟨⟨(R Z620 u5 5),(R Z3965 u32 32),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1426,Z2236,Z2821⟩,⟨⟨Z803,(R Z4072 u32 32),Z803,Z803⟩,(R u94 Z1636 94),Z2369,(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3105,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4079,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u94 Z1646 94),Z2376⟩,⟨⟨Z191,Z3327,Z191,Z191⟩,Z982,Z1866,(R u121 Z2529 121)⟩,⟨⟨(R u90 Z476 90),Z3774,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u56 Z1186 56),(R u57 Z2076 57),Z2676⟩,⟨⟨Z644,Z3970,Z644,Z644⟩,Z1437,Z2241,Z2850⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z3144 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,Z4106,Z877,Z877⟩,Z1726,Z2408⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3430,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R u101 Z1901 101),Z2579⟩,⟨⟨Z503,Z3901,Z503,Z503⟩,(R u57 Z1251 57),(R (R Z2143 u58 58) u170 170),(R u101 Z2729 101)⟩,⟨⟨(R u94 Z694 94),Z3997,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 (R u90 Z1532 90) 94),Z2276,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z907 90),Z4139,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1760,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z360 u136 136),Z3613,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1083,(R u101 Z1938 101),(R Z2618 u179 179)⟩,⟨⟨Z544,Z3926,Z544,Z544⟩,(R u94 (R u90 Z1326 90) 94),Z2185,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z742 71),Z4034,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,(R u101 Z2322 101),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z161,Z3293,Z161,Z161⟩,Z943,Z1827,Z2484⟩,⟨⟨(R u65 Z422 65),Z3670,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1145 7),(R u56 Z2025 56),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z593,Z3949,Z593,Z593⟩,Z1387,Z2225,Z2798⟩,⟨⟨Z785,Z4059,Z785,Z785⟩,Z1590,Z2347,(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3112 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z4087,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1659,Z2382⟩,⟨⟨Z267,Z3353,Z267,Z267⟩,(R (R Z996 u28 28) u148 148),Z1870,Z2547⟩,⟨⟨(R u90 Z480 90),Z3821,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u56 Z1198 56),(R u121 Z2100 121),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R Z651 u69 69),Z3974,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1468 u30 30) u157 157),Z2251,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z891,Z4113,Z891,Z891⟩,Z1732,Z2415⟩,⟨⟨(R u71 Z327 71),Z3488,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1034,(R u37 Z1907 37),Z2588⟩,⟨⟨Z515,Z3907,Z515,Z515⟩,(R u121 (R u90 Z1268 90) 121),Z2154,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z713 7),Z4003,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 (R u90 Z1538 90) 94),(R u37 Z2287 37),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3234 u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4145,Z913,Z913⟩,Z1773,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z367 71),Z3639,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1099 u150 150),Z1957,Z2640⟩,⟨⟨Z548,Z3936,Z548,Z548⟩,Z1352,(R Z2194 u171 171),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z749 71),Z4039,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,Z2332,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z178,(R (R Z3311 u120 120) u124 124),Z178,Z178⟩,Z948,(R Z1840 u164 164),Z2488⟩,⟨⟨Z436,Z3694,Z436,Z436⟩,(R u71 Z1158 71),(R u56 Z2030 56),(R u60 Z2656 60)⟩,⟨⟨Z597,Z3954,Z597,Z597⟩,Z1391,(R u60 Z2229 60),Z2806⟩,⟨⟨Z795,(R Z4065 u32 32),Z795,Z795⟩,Z1597,Z2356,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3123 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4092,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2388⟩,⟨⟨(R Z296 u69 69),Z3384,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1003,(R u37 Z1880 37),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u90 Z486 90),Z3854,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1213,Z2112,(R u37 Z2703 37)⟩,⟨⟨Z663,Z3983,Z663,Z663⟩,(R (R Z1472 u30 30) u157 157),Z2258,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 Z3188 94),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4120,Z897,Z897⟩,Z1749,Z2432⟩,⟨⟨Z334,Z3505,Z334,Z334⟩,Z1054,(R u37 Z1912 37),Z2592⟩,⟨⟨Z525,Z3913,Z525,Z525⟩,(R u121 Z1276 121),Z2165,Z2748⟩,⟨⟨(R u7 Z722 7),Z4007,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1542 94),(R Z2299 u173 173),(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z153,Z3247,Z153,Z153⟩,⟨Z921,Z4152,Z921,Z921⟩,Z1799,Z2467⟩,⟨⟨Z386,Z3647,Z386,Z386⟩,(R u94 Z1111 94),(R u37 (R u7 Z1974 7) 37),Z2644⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3940,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2214,Z2772⟩,⟨⟨Z762,Z4051,Z762,Z762⟩,(R Z1578 u32 32),Z2339,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z183,Z3318,Z183,Z183⟩,Z958,Z1845,(R u57 Z2499 57)⟩,⟨⟨Z447,Z3752,Z447,Z447⟩,(R u71 Z1167 71),Z2052,(R u56 Z2660 56)⟩,⟨⟨Z602,Z3960,Z602,Z602⟩,(R u90 Z1422 90),(R u60 Z2233 60),(R u56 Z2811 56)⟩,⟨⟨Z800,(R Z4069 u32 32),Z800,Z800⟩,(R u94 Z1633 94),Z2366,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3137 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z865,Z4101,Z865,Z865⟩,(R u101 (R u65 Z1704 65) 101),Z2395⟩,⟨⟨(R u7 Z306 7),Z3390,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1020,(R u101 Z1891 101),Z2570⟩,⟨⟨Z496,Z3896,Z496,Z496⟩,(R Z1231 u120 120),(R (R Z2138 u58 58) u170 170),(R u37 Z2714 37)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z3987,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u94 (R u90 Z1527 90) 94),Z2267,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z3200 94),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z4132,Z903,Z903⟩,Z1754,Z2437⟩,⟨⟨(R u7 Z341 7),Z3551,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1072 u69 69),(R u101 Z1933 101),Z2606⟩,⟨⟨Z535,Z3920,Z535,Z535⟩,(R u94 (R u90 Z1315 90) 94),Z2169,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z733 71),Z4011,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1546 94),(R u101 Z2313 101),(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z157,Z3260,Z157,Z157⟩,⟨Z932,Z4160,Z932,Z932⟩,Z1818,Z2476⟩,⟨⟨(R u1 Z398 1),Z3663,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u56 Z2648 56)⟩,⟨⟨Z576,(R Z3945 u32 32),Z576,Z576⟩,(R (R Z1366 u28 28) u155 155),Z2220,Z2786⟩,⟨⟨Z773,Z4055,Z773,Z773⟩,Z1585,Z2343,(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨⟨Z187,Z3322,Z187,Z187⟩,Z968,Z1860,(R u121 Z2516 121)⟩,⟨⟨Z458,Z3756,Z458,Z458⟩,(R u71 Z1174 71),Z2064,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R Z621 u5 5),Z3966,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1428,(R u60 Z2237 60),Z2824⟩,⟨⟨Z804,(R Z4073 u32 32),Z804,Z804⟩,Z1641,Z2370,(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3106 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4080,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u94 Z1647 94),Z2377⟩,⟨⟨Z192,Z3328,Z192,Z192⟩,(R (R Z992 u28 28) u148 148),Z1867,(R u121 Z2532 121)⟩,⟨⟨Z477,Z3810,Z477,Z477⟩,(R u56 Z1189 56),(R u57 Z2080 57),Z2677⟩,⟨⟨(R Z646 u69 69),Z3971,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1445 u124 124),(R u60 Z2242 60),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z3149 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z880,Z4108,Z880,Z880⟩,Z1727,Z2409⟩,⟨⟨(R u71 Z319 71),Z3443,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),Z2580⟩,⟨⟨Z509,Z3902,Z509,Z509⟩,(R u57 Z1253 57),Z2145,(R u101 Z2732 101)⟩,⟨⟨Z700,Z4000,Z700,Z700⟩,(R u94 (R u90 Z1533 90) 94),(R u37 Z2278 37),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z908 90),Z4140,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1761,(R Z2457 u176 176)⟩,⟨⟨(R u71 Z361 71),Z3632,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1088,(R u101 Z1939 101),(R Z2619 u179 179)⟩,⟨⟨Z545,Z3927,Z545,Z545⟩,(R u94 (R u90 Z1331 90) 94),Z2188,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z745 71),(R Z4035 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,Z2325,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z162,Z3294,Z162,Z162⟩,Z944,Z1830,Z2485⟩,⟨⟨(R u65 Z424 65),Z3689,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),Z2026,(R u56 Z2653 56)⟩,⟨⟨Z594,Z3951,Z594,Z594⟩,Z1388,(R u60 Z2226 60),Z2799⟩,⟨⟨Z790,Z4060,Z790,Z790⟩,Z1591,Z2348,(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3116 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z833 u145 145),Z4088,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u37 (R u1 Z1666 1) 37),Z2383⟩,⟨⟨(R Z269 u5 5),Z3359,(R Z269 u5 5),(R Z269 u5 5)⟩,Z999,(R u37 Z1873 37),Z2551⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u56 Z1201 56),(R u121 Z2102 121),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z652,Z3978,Z652,Z652⟩,(R (R Z1469 u30 30) u157 157),Z2253,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z61 u130 130),(R Z61 u130 130)⟩,⟨(R u90 Z892 90),Z4114,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1734,Z2418⟩,⟨⟨(R u71 Z328 71),Z3496,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1041,(R u37 Z1908 37),Z2589⟩,⟨⟨Z519,Z3908,Z519,Z519⟩,(R u121 (R u90 Z1270 90) 121),Z2158,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z714 7),Z4004,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 (R u90 Z1539 90) 94),(R u37 Z2290 37),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3235 u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4146,Z917,Z917⟩,Z1787,Z2462⟩,⟨⟨(R u71 Z368 71),Z3641,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1100 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2641⟩,⟨⟨Z551,Z3937,Z551,Z551⟩,Z1353,(R Z2195 u171 171),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z751 71),Z4041,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,Z2333,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z179,(R (R Z3315 u120 120) u124 124),Z179,Z179⟩,Z950,(R Z1842 u164 164),(R u57 Z2490 57)⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,(R u71 Z1161 71),(R u56 Z2031 56),Z2657⟩,⟨⟨Z598,Z3955,Z598,Z598⟩,Z1392,Z2230,(R u56 Z2807 56)⟩,⟨⟨Z796,(R Z4066 u32 32),Z796,Z796⟩,Z1598,Z2358,(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3124 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4093,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2389⟩,⟨⟨(R Z298 u69 69),Z3385,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1006,(R u37 (R Z1888 u5 5) 37),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,Z1219,Z2117,(R u37 Z2706 37)⟩,⟨⟨Z665,(R Z3984 u32 32),Z665,Z665⟩,(R Z1473 u157 157),Z2260,(R (R u56 Z2882 56) u184 184)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u94 Z3193 94),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z899 90),Z4128,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1750,Z2433⟩,⟨⟨(R u7 Z336 7),Z3506,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1056,(R u37 Z1913 37),Z2593⟩,⟨⟨Z526,Z3914,Z526,Z526⟩,(R u121 Z1277 121),Z2166,Z2753⟩,⟨⟨(R u7 Z723 7),Z4008,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 (R u90 Z1543 90) 94),(R u101 Z2304 101),(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z154,Z3256,Z154,Z154⟩,⟨Z922,Z4153,Z922,Z922⟩,Z1813,Z2468⟩,⟨⟨Z387,Z3649,Z387,Z387⟩,(R u94 Z1117 94),(R u101 (R u71 Z1988 71) 101),Z2645⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z3941,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2217,Z2773⟩,⟨⟨Z765,Z4052,Z765,Z765⟩,Z1580,Z2340,(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z184,Z3319,Z184,Z184⟩,Z961,Z1847,(R u57 Z2503 57)⟩,⟨⟨Z451,Z3753,Z451,Z451⟩,(R u71 Z1169 71),Z2055,(R u60 Z2661 60)⟩,⟨⟨Z605,Z3961,Z605,Z605⟩,(R u90 Z1423 90),Z2234,(R u56 Z2813 56)⟩,⟨⟨Z801,(R Z4070 u32 32),Z801,Z801⟩,(R u94 Z1634 94),Z2367,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3138 121),Z35,Z35⟩,⟨Z868,Z4102,Z868,Z868⟩,Z1712,Z2401⟩,⟨⟨(R u7 Z314 7),Z3424,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1021,(R u101 Z1892 101),Z2573⟩,⟨⟨Z497,Z3897,Z497,Z497⟩,Z1235,(R (R Z2140 u58 58) u170 170),(R u37 Z2716 37)⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z3990,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,(R u94 Z1529 94),(R Z2270 u124 124),(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z87,(R u94 Z3204 94),Z87,Z87⟩,⟨(R u90 Z904 90),Z4133,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1755,Z2439⟩,⟨⟨(R u7 Z342 7),Z3608,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1073 u69 69),(R u101 Z1934 101),Z2613⟩,⟨⟨Z538,Z3922,Z538,Z538⟩,(R u94 (R u90 Z1319 90) 94),Z2170,Z2758⟩,⟨⟨(R u71 Z736 71),Z4012,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1550 94),(R u101 Z2316 101),(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z158,Z3261,Z158,Z158⟩,⟨Z935,Z4167,Z935,Z935⟩,Z1819,Z2477⟩,⟨⟨(R u65 Z415 65),Z3665,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),Z2011,(R u60 Z2649 60)⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,(R Z1367 u155 155),Z2221,Z2788⟩,⟨⟨Z776,Z4056,Z776,Z776⟩,Z1586,Z2344,(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨⟨Z188,Z3323,Z188,Z188⟩,Z969,Z1861,(R u121 Z2519 121)⟩,⟨⟨Z467,Z3757,Z467,Z467⟩,(R u71 Z1175 71),(R u57 Z2067 57),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z626,Z3967,Z626,Z626⟩,(R u90 Z1431 90),Z2238,Z2832⟩,⟨⟨Z805,(R Z4074 u32 32),Z805,Z805⟩,(R u94 Z1643 94),Z2371,(R u121 Z3040 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482341 ok2482341)
