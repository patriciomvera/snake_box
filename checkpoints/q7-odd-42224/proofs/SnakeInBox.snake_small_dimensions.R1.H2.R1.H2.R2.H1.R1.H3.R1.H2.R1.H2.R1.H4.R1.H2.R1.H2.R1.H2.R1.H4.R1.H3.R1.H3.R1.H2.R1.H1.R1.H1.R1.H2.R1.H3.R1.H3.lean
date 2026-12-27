import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2479497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (lf 16040452267) (lf 53332287332377) (lf 16980549845)) (node (lf 1204243) (lf 9076653868811560468630) (lf 1008928926708908190) (lf 1148555360443678910)) (node (lf 2214846487) (lf 7084410014100092207262) (lf 9076870067985174806694) (lf 10470088732)) (node (lf 56628003282983) (lf 1679437) (lf 9298240007368015970476) (lf 13087604776))) (node (node (node (lf 1368199) (lf 1695830) (lf 1368199) (lf 1368199)) (lf 35737416572945) (lf 14967070931) (lf 139654554501302)) (node (lf 1237015) (lf 12953542829) (lf 123709890961617) (lf 3326223)) (node (lf 14966841503) (lf 581699) (lf 132506789404841) (lf 1106006)) (node (lf 57727112241161) (lf 1712335) (lf 9372022478413690945710) (lf 11543371820))) (node (node (node (lf 94568470151309) (lf 131955623329876) (lf 94568470151309) (lf 94568470151309)) (lf 106114751733905) (lf 68725718556701) (lf 17114833147)) (node (lf 48929945346057) (lf 35738356244535) (lf 15504007331) (lf 3326257)) (node (lf 106113677910169) (lf 1630279) (lf 16040943787) (lf 105563317338136)) (node (lf 58827831877675) (lf 5839167571) (lf 1085498367919587504) (lf 12214517814))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 139103053717709) (lf 16980549869)) (node (lf 32437673631771) (lf 106115691405495) (lf 61029942616163) (lf 3293535)) (node (lf 1368227) (lf 1044953874766020744) (lf 132507057873069) (lf 105563585773596)) (node (lf 15906218125) (lf 14564368581) (lf 2056437) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 123709622493337) (lf 974951)) (node (lf 1466515) (lf 106115288604825) (lf 53332690051105) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 4362584112) (lf 57731273498665) (lf 11543830572)) (node (lf 127004935774371) (lf 14027432133) (lf 69826572574823) (lf 11274993704))) (node (node (node (lf 9739988966106397196292) (lf 15302516836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 91882494649641645491191824) (lf 16846119067) (lf 966744)) (node (lf 47832447049751) (lf 16980074669) (lf 8302034753247350751392) (lf 3195163)) (node (lf 35736342749213) (lf 1630403) (lf 15638241449) (lf 15301927012)) (node (lf 57177356419080) (lf 1712209) (lf 508967238281003088) (lf 123156845821996))) (node (node (node (lf 647199) (lf 15301640278) (lf 647199) (lf 647199)) (lf 7084346957107568115856) (lf 123709890978005) (lf 17114816747)) (node (lf 48380189523976) (lf 35738356211759) (lf 59930430972003) (lf 3227975)) (node (lf 123705863938201) (lf 14027382981) (lf 68726792478821) (lf 116558433779736)) (node (lf 129205167022243) (lf 14295916691) (lf 1085497268139327664) (lf 131953610063926))) (node (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 531454995955236886) (lf 9298154428528259072156) (lf 2089087)) (node (lf 120409073868947) (lf 106115691372719) (lf 4353927054535982596134) (lf 3228009)) (node (lf 11476983971) (lf 876623) (lf 139104396091621) (lf 10469687324)) (node (lf 7449485359) (lf 52232641470487) (lf 2056439) (lf 12885549120)))) (node (node (node (node (lf 106663500726406) (lf 16107044931) (lf 106663500726406) (lf 106663500726406)) (lf 35737416622121) (lf 6376104027) (lf 8523800663)) (node (lf 10537345171) (lf 549473243359494186) (lf 436900847076114464) (lf 3350935)) (node (lf 10805829783) (lf 12953575609) (lf 62129454227497) (lf 12886007872)) (node (lf 100617059360931) (lf 15906480325) (lf 140203907735783) (lf 131952670539816))) (node (node (node (lf 11342585993) (lf 16912449615) (lf 11342585993) (lf 11342585993)) (lf 132503030849705) (lf 51133398294557) (lf 8523849851)) (node (lf 100615985504407) (lf 16980123805) (lf 1013430876934635680) (lf 3227943)) (node (lf 35736342732817) (lf 46734412128261) (lf 7315742763) (lf 16912449543)) (node (lf 15637749927) (lf 132506252353741) (lf 508966138500743216) (lf 138550008840236))) (node (node (node (lf 1302673) (lf 17046683734) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 121510733455517) (lf 16846119099)) (node (lf 12416393367) (lf 69823350956063) (lf 59380608049250) (lf 3260747)) (node (lf 123705863905425) (lf 14564335813) (lf 68727060930637) (lf 126454038577176)) (node (lf 1417261) (lf 414379549934633028) (lf 974899) (lf 13087752250))) (node (node (lf 11879456909) (lf 105015642742935) (lf 69825498701911) (lf 572024230268092478)) (node (lf 1286173) (lf 140200686117023) (lf 131407143526599) (lf 3285391)) (node (lf 15369347241) (lf 1794253) (lf 139104396091565) (lf 131951865233436)) (node (lf 7449468967) (lf 4353854988144777674774) (lf 2056419) (lf 123158187999296)))) (node (node (node (node (lf 319495) (lf 17047249022) (lf 319495) (lf 319495)) (lf 26941055115281) (lf 14967087323) (lf 7986667575)) (node (lf 10470228114) (lf 12819325099) (lf 123710025212065) (lf 3211535)) (node (lf 12819095707) (lf 12953526433) (lf 132506789404901) (lf 1695879)) (node (lf 8486285992611741450374) (lf 663631) (lf 140203773485231) (lf 102266124582956))) (node (node (node (lf 24740957921293) (lf 14227783764) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833321) (lf 53332555767837) (lf 8523833451)) (node (lf 819742003734659206) (lf 138551351525532) (lf 15504023779) (lf 3326251)) (node (lf 53330676293649) (lf 15369609413) (lf 15906726115) (lf 92369177608216)) (node (lf 15637815465) (lf 15101206673) (lf 132507192074417) (lf 13087719478))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 123709890928797) (lf 8389607516)) (node (lf 12416393353) (lf 69823216705583) (lf 15906676963) (lf 3227987)) (node (lf 8264866511433774596240) (lf 1044953874766020804) (lf 68726792233005) (lf 92369446043676)) (node (lf 1417387) (lf 50583441154116) (lf 811091) (lf 12482953274))) (node (node (lf 11879587985) (lf 9076653869361651925158) (lf 140202833862875) (lf 140204310388959)) (node (lf 1319069) (lf 140200551866543) (lf 9076870068535266394278) (lf 3187075)) (node (lf 15302230184) (lf 1794243) (lf 130307497500845) (lf 100066832859176)) (node (lf 12819243183) (lf 48934106603545) (lf 1859763) (lf 138551351017536))))) (node (node (node (node (node (lf 286739) (lf 704579) (lf 286739) (lf 286739)) (lf 12819226791) (lf 5973385241) (lf 16443547861)) (node (lf 1812127763) (lf 106115288719529) (lf 1144037465621381278) (lf 1148555360443547838)) (node (lf 4228128799) (lf 9371810785588751483038) (lf 1908841) (lf 11274616839)) (node (lf 56628540153895) (lf 6241755205) (lf 9298226494919463764140) (lf 11274936360))) (node (node (node (lf 1630343) (lf 15033172047) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 16846151899) (lf 7986815065)) (node (lf 30238650343447) (lf 12953542813) (lf 123709890896033) (lf 3211543)) (node (lf 8191210140627843104918) (lf 680003) (lf 15638257833) (lf 15033171975)) (node (lf 57727649128457) (lf 1695943) (lf 1974385) (lf 13892943916))) (node (node (node (lf 112161730035853) (lf 138552693194836) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607913) (lf 68725718491165) (lf 16980599019)) (node (lf 48930482233353) (lf 35738356244527) (lf 15772442787) (lf 3326271)) (node (lf 123705863954585) (lf 12027664488512300269574) (lf 9224444023324234498218) (lf 13087473688)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 8892402629997261095088) (lf 123157516910646))) (node (node (node (lf 2214731789) (lf 139653278580836) (lf 2214731789) (lf 2214731789)) (lf 279253416822489110) (lf 139103053717661) (lf 16980549853)) (node (lf 32437539397651) (lf 106115691405487) (lf 61029942616103) (lf 3318163)) (node (lf 1400995) (lf 1044953874766004360) (lf 139104127639781) (lf 13087506460)) (node (lf 3288719403) (lf 14832804037) (lf 2007267) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 15301640259) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 14564368537) (lf 974935)) (node (lf 1728659) (lf 105565532897432) (lf 53332690018337) (lf 3187075)) (node (lf 4228112407) (lf 4362584096) (lf 7584161895) (lf 12214255623)) (node (lf 100617059377319) (lf 14832771277) (lf 110620845065368920025317422) (lf 123156577386536))) (node (node (node (lf 9740061023700435124228) (lf 15436734566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106114751783085) (lf 9224371956933029675162) (lf 7919698008)) (node (lf 84023517438318590189256710) (lf 16980074653) (lf 1013431976714764448) (lf 3326235)) (node (lf 53330676293663) (lf 1728707) (lf 16175145129) (lf 15436144742)) (node (lf 57177826205704) (lf 12396644407632502292496) (lf 508967238281003056) (lf 125355869110316))) (node (node (node (lf 647215) (lf 15435874390) (lf 647215) (lf 647215)) (lf 8855234388183685070992) (lf 139103322218715) (lf 17114816731)) (node (lf 48380659310600) (lf 35738356211743) (lf 57731139264581) (lf 3342663)) (node (lf 123705863938193) (lf 13356277897) (lf 68726792478765) (lf 10201251864)) (node (lf 837765199746654370) (lf 14698569875) (lf 1007735) (lf 138550679928886))) (node (node (node (lf 5436088337) (lf 138554572243056) (lf 5436088337) (lf 5436088337)) (lf 531458844581478422) (lf 9298167940976408625308) (lf 572024230805094494)) (node (lf 837756402579759250) (lf 106115691372703) (lf 4353900032388126785574) (lf 3309933)) (node (lf 11611218083) (lf 12175328519692063703106) (lf 132507057823949) (lf 123155772080156)) (node (lf 3154468903) (lf 4353854988144777773126) (lf 2023651) (lf 13893107776)))) (node (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 6241869851) (lf 8523800631)) (node (lf 14295441555) (lf 549473243359494170) (lf 436900846807679008) (lf 3178761)) (node (lf 12819112095) (lf 12953575601) (lf 7047258153) (lf 1105987)) (node (lf 127005875298467) (lf 15906611405) (lf 132507192058031) (lf 138549740404776))) (node (node (node (lf 11342651529) (lf 16913129596) (lf 11342651529) (lf 11342651529)) (lf 132504104607919) (lf 68725718605853) (lf 8389615723)) (node (lf 100615985488019) (lf 16979959965) (lf 6913040483) (lf 3309863)) (node (lf 53330676293661) (lf 55531042021381) (lf 7449960491) (lf 16912539772)) (node (lf 128105521160359) (lf 123709085556881) (lf 132507192107241) (lf 139649520484396))) (node (node (node (lf 1433745) (lf 125359358771296) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 139103053766813) (lf 2072701)) (node (lf 14563877015) (lf 34638576148527) (lf 57181383442500) (lf 3293515)) (node (lf 123708011454617) (lf 15638077637) (lf 68727060930605) (lf 131951596797976)) (node (lf 59376849494058) (lf 50583441154130) (lf 1007715) (lf 12482895930))) (node (node (lf 10805715081) (lf 135802505322663) (lf 69825498701855) (lf 572022031244836926)) (node (lf 50579682598924) (lf 105015911309487) (lf 135805726941383) (lf 3309935)) (node (lf 11544101026) (lf 1925325) (lf 132507057627309) (lf 138548935098396)) (node (lf 7449600047) (lf 1777753) (lf 2056403) (lf 125357211287616)))) (node (node (node (node (lf 581639) (lf 14227767375) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 14832853203) (lf 17114783975)) (node (lf 14228324498) (lf 12819325083) (lf 123710025179345) (lf 3244303)) (node (lf 14966579355) (lf 12953460897) (lf 15638257893) (lf 14227767303)) (node (lf 8486322024707295297670) (lf 647239) (lf 140203773452463) (lf 105564659515436))) (node (node (node (lf 24740957888517) (lf 123159530176596) (lf 24740957888517) (lf 24740957888517)) (lf 106114751766673) (lf 68725987057741) (lf 8523833435)) (node (lf 1253401) (lf 138550948757660) (lf 15772459235) (lf 3178801)) (node (lf 87046200935750735069642768) (lf 15369674949) (lf 16846266603) (lf 94568200896536)) (node (lf 8560118009301034123400) (lf 16174948497) (lf 132507191877809) (lf 12214460470))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 139103322218701) (lf 68727664902236)) (node (lf 14563877001) (lf 69823216705567) (lf 15906676933) (lf 3277149)) (node (lf 8265006124671624773776) (lf 972891882010476680) (lf 110016382146554406048989228) (lf 94568469331996)) (node (lf 1450157) (lf 14832804051) (lf 679987) (lf 123157785346106))) (node (node (lf 14027071633) (lf 9076653869361651925142) (lf 123710025195679) (lf 140204310257855)) (node (lf 1286285) (lf 140200551866527) (lf 8781695141208057757862) (lf 3219847)) (node (lf 1368103) (lf 1925315) (lf 139104127393965) (lf 102265856147496)) (node (lf 16040468655) (lf 6510288983) (lf 1728691) (lf 139650862661696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 6510288921) (lf 2023543)) (node (lf 1237139) (lf 106115288719513) (lf 1144036915530023070) (lf 1148555359906676926)) (node (lf 6375612447) (lf 1581121) (lf 62129454243941) (lf 11275395112)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 9298240007367613317292) (lf 13892911144))) (node (node (node (lf 1122313) (lf 15034081376) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 14967070875) (lf 7919698008)) (node (lf 47832447000599) (lf 16980123835) (lf 123709622460577) (lf 3227927)) (node (lf 1318945) (lf 811075) (lf 16175145189) (lf 15033491552)) (node (lf 26391030841352) (lf 1827023) (lf 62129856913457) (lf 116559775957036))) (node (node (node (lf 253969) (lf 139652204838996) (lf 253969) (lf 253969)) (lf 132503030800529) (lf 105180088500219139439820828) (lf 16980599003)) (node (lf 17593863946248) (lf 35738356244511) (lf 8634112179769926238370) (lf 3350935)) (node (lf 123708011454623) (lf 12027736546106338197510) (lf 1941613) (lf 10201194520)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 1085498367919390896) (lf 125356540198966))) (node (node (node (lf 2214731785) (lf 131956831289446) (lf 2214731785) (lf 2214731785)) (lf 531458844581576742) (lf 139103053652125) (lf 16980484317)) (node (lf 50031738724379) (lf 106115691405471) (lf 57731273252903) (lf 3342687)) (node (lf 1466531) (lf 647245) (lf 130307900350637) (lf 13892812828)) (node (lf 3288719399) (lf 9003002018649834406084) (lf 2007251) (lf 139650460008506)))) (node (node (node (node (lf 1597587) (lf 15302418532) (lf 1597587) (lf 1597587)) (lf 26941189365801) (lf 15101272217) (lf 974903)) (node (lf 10403111059) (lf 101717040758936) (lf 53332555800609) (lf 3195139)) (node (lf 6375596055) (lf 35738289045536) (lf 7047274537) (lf 12214919222)) (node (lf 127005338443943) (lf 15906513101) (lf 132507192090855) (lf 125355600674856))) (node (node (node (lf 92919001391241) (lf 16107044943) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849709) (lf 1810525) (lf 852056)) (node (lf 84023517546408279781031942) (lf 12953428125) (lf 1013431976714698912) (lf 3178785)) (node (lf 18143888220177) (lf 1859779) (lf 1080992019110461608) (lf 16107044871)) (node (lf 11879653543) (lf 15101206733) (lf 508967238280806448) (lf 126455380754476))) (node (node (node (lf 9961593105864873607174) (lf 16107044950) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 450611) (lf 123709890977949) (lf 17114816699)) (node (lf 10805780631) (lf 69823350956087) (lf 59930430971973) (lf 3195211)) (node (lf 123708011454621) (lf 14564335815) (lf 68727060930661) (lf 123155503644696)) (node (lf 1053937981860438178) (lf 981901281160872082) (lf 974947) (lf 139650191573046))) (node (node (node (lf 9731940489) (lf 139654083887216) (lf 9731940489) (lf 9731940489)) (lf 135802505339063) (lf 1826911) (lf 572024230805094462)) (node (lf 981871590655615122) (lf 140200686117047) (lf 4353927054535982366758) (lf 3211631)) (node (lf 15369314467) (lf 1695949) (lf 132507057823917) (lf 125354795368476)) (node (lf 7449468971) (lf 4353854988144777773078) (lf 2023635) (lf 116561118134336)))) (node (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 6376087579) (lf 7986798679)) (node (lf 14295474323) (lf 549471593488007194) (lf 123710025212121) (lf 3227913)) (node (lf 14966595743) (lf 12953575585) (lf 7584161833) (lf 1597575)) (node (lf 127005875364007) (lf 14832738445) (lf 140203907735727) (lf 139649252048936))) (node (node (node (lf 756688309946753158) (lf 17046683727) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751766697) (lf 53332555767885) (lf 8389615707)) (node (lf 711652314142883974) (lf 105565599924380) (lf 7181475939) (lf 3326247)) (node (lf 35736342700049) (lf 11953940561512599404548) (lf 7181459499) (lf 17046757502)) (node (lf 12416589993) (lf 132505178579089) (lf 132507192107217) (lf 102266795671606))) (node (node (node (lf 1302663) (lf 126458870415456) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 123709890928845) (lf 68727664902236)) (node (lf 10805780617) (lf 34638576148511) (lf 59380406698052) (lf 3342667)) (node (lf 123708011454609) (lf 14027366537) (lf 68726792429645) (lf 138548666662936)) (node (lf 59376849494028) (lf 48384216547396) (lf 1007699) (lf 13893058618))) (node (node (lf 11879456905) (lf 135802505322647) (lf 105784551419033653416149022) (lf 4686022498755334094910)) (node (lf 10805813403) (lf 105015911309471) (lf 131407143297191) (lf 3342703)) (node (lf 125355869667490) (lf 1794255) (lf 139104127590605) (lf 139648446742556)) (node (lf 11879702699) (lf 53332287348821) (lf 2056371) (lf 126456722931776)))) (node (node (node (node (lf 1122439) (lf 14228774996) (lf 1122439) (lf 1122439)) (lf 35737416605713) (lf 16846135515) (lf 17114783927)) (node (lf 14228357266) (lf 12550758555) (lf 123710025179297) (lf 3260687)) (node (lf 12819095703) (lf 869299194036617376) (lf 128108608659625) (lf 14228185172)) (node (lf 1384489) (lf 778319) (lf 8855513644349823500462) (lf 11543273516))) (node (node (node (lf 42334217674757) (lf 125358553464916) (lf 42334217674757) (lf 42334217674757)) (lf 132504104607917) (lf 68725987057693) (lf 8523833403)) (node (lf 18143619768329) (lf 138551351410844) (lf 15369789603) (lf 3260721)) (node (lf 87046201075363972919787536) (lf 125908377247941) (lf 15906726059) (lf 100065759117336)) (node (lf 32438747504683) (lf 132506252353681) (lf 132507057660081) (lf 13893025846))) (node (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 123709890863261) (lf 8389492828)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 9003074085041039229124) (lf 3211615)) (node (lf 1335331) (lf 1044949476048404616) (lf 132507057873125) (lf 100066027552796)) (node (lf 1417357) (lf 14295916741) (lf 549504032302579762) (lf 125356808634426))) (node (node (lf 14027202705) (lf 9076626847213796245654) (lf 140202833862815) (lf 140203773386943)) (node (lf 1810589) (lf 140200551833775) (lf 9076843046387410583718) (lf 10200743943)) (node (lf 30239321546787) (lf 1925339) (lf 9298240007368016167084) (lf 105564391079976)) (node (lf 11745452199) (lf 5973401625) (lf 9224480056518695862450) (lf 1597519))))) (node (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 15101272277) (lf 1040503)) (node (lf 1269907) (lf 101717107875993) (lf 1843297) (lf 1148553160883421374)) (node (lf 2080595991) (lf 35738356162593) (lf 7047274597) (lf 11543085063)) (node (lf 100616656707747) (lf 6241755149) (lf 1957999) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 15301640271) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 14698569883) (lf 966760)) (node (lf 47832446984211) (lf 12550774941) (lf 1013431976714764496) (lf 3277079)) (node (lf 18144022470681) (lf 1614019) (lf 132506789388457) (lf 15301640199)) (node (lf 57177826205734) (lf 1958095) (lf 62129722695729) (lf 11543429164))) (node (node (node (lf 647185) (lf 15033172054) (lf 647185) (lf 647185)) (lf 132504104607889) (lf 105181121531399715726917660) (lf 16980598971)) (node (lf 48380659310614) (lf 69823350956091) (lf 1876069) (lf 3342661)) (node (lf 106113677893785) (lf 1035941177349128326) (lf 68727060930667) (lf 13892780056)) (node (lf 129205167038635) (lf 14698586323) (lf 1085498367650955440) (lf 126456051843126))) (node (node (node (lf 3288473609) (lf 138553901154406) (lf 3288473609) (lf 3288473609)) (lf 531458844581576726) (lf 9298167940976811344028) (lf 1139548161054703836)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 4353927054535982596166) (lf 3228003)) (node (lf 1859747) (lf 745551) (lf 139104127639725) (lf 116558702215196)) (node (lf 4228259887) (lf 52232775720983) (lf 2007219) (lf 13087801408)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 35737416622125) (lf 1794139) (lf 8523800679)) (node (lf 12013756563) (lf 1531963) (lf 436900847076180048) (lf 3285391)) (node (lf 10805829787) (lf 4362469408) (lf 7584161893) (lf 12483354682)) (node (lf 127005875314855) (lf 14832738501) (lf 140203907735787) (lf 126455112319016))) (node (node (node (lf 10268844169) (lf 16107823216) (lf 10268844169) (lf 10268844169)) (lf 106114751783081) (lf 68725987057755) (lf 2056315)) (node (lf 100615582834835) (lf 16980123821) (lf 1013431976446263456) (lf 3277089)) (node (lf 35736342732825) (lf 1613893) (lf 7449976939) (lf 16107233392)) (node (lf 11342766217) (lf 16174948557) (lf 508967238012370992) (lf 131952938975276))) (node (node (node (lf 1187975) (lf 16912449622) (lf 1187975) (lf 1187975)) (lf 483379) (lf 139103053766869) (lf 16846250171)) (node (lf 10268893321) (lf 69823350956079) (lf 486445941139456068) (lf 3244363)) (node (lf 106113677861009) (lf 15638077639) (lf 62129722662957) (lf 125354526933016)) (node (lf 1053944578930204834) (lf 1744981) (lf 974931) (lf 105565599039546))) (node (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (lf 105015642841255) (lf 69825498701915) (lf 572024230804963390)) (node (lf 981886983818403986) (lf 140200686117039) (lf 131407277777095) (lf 3244399)) (node (lf 15369347235) (lf 1679555) (lf 139104396091597) (lf 126454307012636)) (node (lf 4228243495) (lf 4353827965996922093590) (lf 2023603) (lf 12885606464)))) (node (node (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 4501428942933745877018) (lf 7986798647)) (node (lf 14295474329) (lf 12819325107) (lf 123710025212113) (lf 3162383)) (node (lf 10671579287) (lf 12953526449) (lf 13282160193960349040680) (lf 1105999)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 140203773485287) (lf 100067101294636))) (node (node (node (lf 1155085) (lf 17047347326) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 68725987057749) (lf 8389615675)) (node (lf 819738705199775878) (lf 138551351525548) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 53330676293657) (lf 14295867589) (lf 16040960235) (lf 85772107743256)) (node (lf 11879653513) (lf 16175079633) (lf 132507192107185) (lf 105565330604086))) (node (node (node (lf 1433735) (lf 131956428636256) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 139103322218709) (lf 8389607532)) (node (lf 12416458905) (lf 69823216705591) (lf 59380608049220) (lf 3178833)) (node (lf 7084274890716363292816) (lf 15638143113) (lf 68726792429613) (lf 139648178307096)) (node (lf 11879686315) (lf 50583239802948) (lf 1007667) (lf 116560715481146))) (node (node (lf 14026940553) (lf 7010591510958326464662) (lf 105785658223678075989245982) (lf 140204578824415)) (node (lf 1286299) (lf 140200551866551) (lf 9076870068535266394310) (lf 3252619)) (node (lf 15302230178) (lf 1925327) (lf 139104127590573) (lf 94569274638376)) (node (lf 11879702695) (lf 5973401685) (lf 1859795) (lf 131954281152576)))) (node (node (node (node (lf 1237127) (lf 704591) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 14832853147) (lf 16577781943)) (node (lf 14228357272) (lf 9224227823600260169882) (lf 123710025113761) (lf 3293455)) (node (lf 14966579351) (lf 565315) (lf 16175145191) (lf 704519)) (node (lf 57727649128487) (lf 909391) (lf 9372026984762365821102) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 68725718556749) (lf 8255135803)) (node (lf 48930482233367) (lf 1564735) (lf 15772475619) (lf 3309873)) (node (lf 123705863954589) (lf 1026937276964839618) (lf 16846282987) (lf 102264782405656)) (node (lf 32438613270563) (lf 8855446076609906966672) (lf 1085498367919587536) (lf 116560447045686))) (node (node (node (lf 927837191354318982) (lf 131956697071716) (lf 927837191354318982) (lf 927837191354318982)) (lf 837769598262853778) (lf 139103322218653) (lf 16980599021)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 1892455) (lf 3277151)) (node (lf 2886000675) (lf 1044953874094915720) (lf 139104396091627) (lf 102265050841116)) (node (lf 1941677) (lf 14832836821) (lf 2023669) (lf 126456320278586))) (node (node (lf 7674638256168252833928) (lf 9076653869361651826838) (lf 140202699612319) (lf 1148555360443678942)) (node (lf 2214846491) (lf 140200551833759) (lf 9076870068535266164902) (lf 10201653272)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 11274838056)) (node (lf 12819226795) (lf 6510288981) (lf 16980549861) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c13c49db8c1618aa4ecc5cd09a5275e30687cc8d9f1b3c1b549d5825e0c2a4e9c43907a5122624480c693a305ec0d349cf880204dc06349cd842e0c3a4e5c21f061d272619783d8938f088c18749c58a1e18b244fc89f09b926ee32088510c82206441b895707ee182c4dd856f0aea21b443189c38a1e18aa4ddc6410c8e1f9412789ba9383090c2e449bf8a5617224dec40d12b126ee1e083f70c1618bc2f885e10bba18ac47a84cb0a060cbc26e88629323190440c883712ae190c2f985e1132126e60c382788da31b6c347c36b0d1e1b424dbc17f05a60992449c5ff0be212ec4498666936b196c2e984d0915b050c45649b38aa6221a4d8c017003209a24d6c61f107e26a61fb884a934f13444d2c5d30cad268628489958306069a36bc3930a7a0dfa345c14f04820a2418e43ab80d6069c0f7804d0d2e1a2c36b83aa9307045403c805e93030cf41f240b788f2051417884ad0d06107c2f7861d0576048c14f80b700160732480c5910c36171c4c582f108fa1a1a47ec6410972165c2b184f90d02150c0c4818d05ce05c40e548cd8b1e22ca3bac983132a1dd44c048b38abe16fa44cc6070c511dd63b487630e020ff41fb87370ece1dd43b8850f0a2a23f23bac3f70ece0ff439b89a10c460fcc3b585030eca1d8c38089a50eda144c3ac8775098223323bac7010ec61d941fb87670ed60edc1f983fd0e6e00cc1b18337134e0dfc4d489010eea22643ae861f050e22cc27c81bb04fa164c122898f8162017a480c61b0b22263c23c867e91331dac1f983fd0e6e0edc3b283f70ece1d8c4d3889913621d8448082cd135926c60a984b092031dac1db80330c6212c40a880d7120126be092830a935b19bc1f389ab849a099a4d4c7630e02062446649a7812616343b187010022062427c861b0eea16fc2a2855f12fa1dca4d2c4b90c060cec26e856b0aba22641bf89a3878e0f924d0c3f30ed6140c3b287630e021dbc28585070ee21db41db8769068e0fdc1ac833b0ecd267e2168658933b08c402f499b89c619b24ccc55d132f12ec26e4981930218a24cac9810c520fec3b448fd91fa1d624c9c591031e13e247ec8fd0ed9264644b898c92571904495498f8bc217cc4428455131b0cdc1f2498b848e08cc02f49898776017a4c3c6070c4d26162ea83d29307189c4c0c60b0ed125fe291834692fb18c432b467387820fb2338c6730b9619c24bdc63d052125e62ca82310b8d25de10281fb037525d630982d704cd25ce43f862892e3080c0dd496f867613722d4c5890b5125b6366836a92d70944160829292d3187413d496785f20bec02f49658b9e18a24b1c7f30ad21fda487c3ff0c510b8e171890e92c311c4337495f85ee09ea4aec18b05e609da4adc0970f0d25661d684b092af190c322837e92ab183447849538c1620e24a8c45f0292253e1db840d0961250e3068628923f182c314490192021c043b9876b076e050c49b891f1286017a4a6c2ef05e2017a4a5c16103752526170827a928f062c02f44eb896613aa4a2c2310375250e11888fa91d323a43bb49418c1a189a49fc4b909b924f647a87889277182c3c449398a8a170a49bc2390ae2172249ac4a7096204540ab49338c3a0bfc13d493187220e3c333492f8c161d2a496c6410ccd24ae2c8868092530aa43f049278c361a0a48fc3b706c20e8c02f82310376081448f4925801605da491c64d053d248631885570cad247e1db85c309b60d8a48ec6370cb1246e1eb85d50cb12466313850f0ea5245e0c3825704f92456176861d0d01244e008832706520d7a488c4b30a0e134a487c2e500bd24160c5890505d224362f7827e9217061c12b8276921307e4483c11300bd24161748276920708bc0c581ba92030e841d1836091ff08bc02f48fd812605b400848fb837605840bb48f9876e0d8c1f184b091ef12f446648f587ee0f041ea48f3876e1722478c3fb0c5123be28786268d530e442e446a38d461bec35448ed91da08d411c87f691db1e6c12187ae91d7002c04e48e9855e1e4a473c79f0e122332472c7ab0e52203441e816b1199238e21c83ff07b12006400801091c30f042ee48df876e0d8246ec0f10569236e1fb862891b3142c31348d78bee0f9246ac71d103a017a469c3b7096123462818626919f0fcc31448cd81260042465c7d10e1e0042464c7f302a6214a463c40d02a60372462c2430b81230e12185c69183046c07648bf85ae19ba45ec04d06d61a6437d86cc91770b3418448b98972147427c48b7825e0c3a45ac46d0cd522ce0b28259002122c62a28656915f110432c48ad82a2017a455c24d113922a61218141063900ae026802b0d2e1be434946a18d961a4602686910d41229e0b4819a914b05140aa805e9147151432d48a187e618aa44ec6171139227e19783d4913b060c132489b848a00b40dd4899889211541bf468d879617f2002c005009a1a3437d8698912f113c230837e912b0bb417b82b49127112c22d837e912312cc268488f88ae199a446c37d08d1222e1de82450b8d22262838626910f18dc32b46bb809a089c34b86f90d752216324864b06fd220e0a5813f00bd2206290818f03750dee1bd801090ff0fec202874a90fb20e41fd883a90f70fcc1fd883910f30cec1f2487790ea2174285885e90eb143c283886490e70b04438c21f0611) (ReplayFast.packedGroup 6 0x275e30389d694cb0ffc201874c94c718344874a6187fe297e1fb884694bb182c30687c0948315cc2e24a3f948228fa52dc07f072a00fc234433f864e0cfa52cc5031281295e2168a2294ab147c529c5910b8d29460788468949f1e24526c60d1497144c3154a49885a1a1a521c7b70c1a28ec31440b7816e290a523c9850cb1251e13d82790162251a521ca43148b181c3058850948718a41fb842d1446214251fc5c70b920e4c29b837e924f051c0a9846691470afc442c5870cd91f461c7838b06b1196e2c388b489db0f041fb83d288d70bac174805e87a310b436b40b7943610b423580b71146249c32d87d107a21b5c3c843d18c1a10b45168753105e204c3978153081a21341e083d107160ee4442894d049a1834216840d07a2125c34286830b0e186c432850d09d90f46257846d109a0fdc1f5862b07a20d04281832f06b11f4636b87c88cb711ac49388a3016e286c3e8865b049a28e63e089db87ee276a32dc65303a211ac4938a1b016e228c51c87d1085a0f3c32d8525148a2174304862b14170fdc42444ed8c1a18ac1fb89b1030622742768269034e06a4190839b0686042c033820d0d41196e52183b71416171c2ca865b0e721bfc146873d0ea2229451f831c94170edc1058a0b0e721cf44ca875094870e9c1d287bd0f0a20ac3428a3f857e227251cc61b0b22147c51f8a43147212e41d18a02948b155c4da4a438b22186c51f8a3906da0e841bb85830b7d28fe010802309fd28e62c88901077a125c51f47d19472290a32dc58f074e054c2168653076e103450584af0b9210642a2839308d20dfc32d82a30c6e1f42521c5030e721bfc3a3850d0ea20edc4804a398a06054c51c83a70b1e0edc2068a0b095e172420c839306fe2906193832906b128e61db8a38947f25343424a3982a628e41d28a3d881a12ba51cc5031416171a513c94d08fa1a12505c153081a12bc23e898b003a008c1b04927914602dc23587e70fd61df43db8a390c1a28b43fb8a3b0c56144c28687f30fea0edc30d8591124e19fc1c9855d08320dfa451c46b1416289c21688a305ee24743e749278a0614342df85910fe9228e23580b71416289c51c877d0c3a10b434087ef11460fdc2c889270fe928e6216862f0cb1289e30e83cf02a60a14176831d144e17d413d80b114720e9c1d28684947307442168653147a1c544c586d71025289e176828502a60c7430e86830d02125c24a81fb148201d406e80fd010a0272505c61d016e11ac50d87410e720bb43a3874303a210b4329874b07ee1b5c3a98a3d0d0216443a889278a1a276a05bc46b1436074432980b70c3a249c3a187410dfe1d1c1768283141628f43414a0b893211f418e88ff848223fa493c2871472054c176868b063a090c117853f092e1254520453f8c3a1a1434183a70bea14fc13c818f0b39223617e82ff00bd1a1e1e083d28947182c3f740b7816e11ac50d842d079e1a1c49384970942128c0e8842d0ca6228c1448a3f05122234028802d141522361d08a27129a08bc07e888c8d0f02dc50d842d0d0e249e36b87528d0f02dc23581d1085a228c0a982890d0e0904117840d1481223634282bb111a1934493859c948312bc1d2847d00be28fe00f801d01b9228e3fb86d78aa61972343c6530d0d02de2358a1b03a2194c51c8243016e1a1e0a98a26883f00b403f40b7876e090c21686530dfe1d1c39e860d0d0e02dc17382ef0e7e229431b84af07e606cc45185c8816f1cf430687470dfe1d0c12181d1016e014c0aa8685095e163c1f981b30b920e4c442837f0b061a0c226841f0bde0aec14f816d03991a1e3a3874308321d2c1fb81b30b92171c1c9858f06fd06ce281862a816f090c05b8499083211f418e805f0b2a25e42e281b30dae082205bc0b70d0b1a1c2f48684816f16542c7805f016e28f6326888508ba0aea05bc2430a5617241c9837f089a02da513c289063a0b9c5134a39885a28e451dc3f70fdd28e61e983c10fdd22361b9888c946f0edc2df4a35874e0e842e34a3387820fba518c5570aa6217a517c18d0b3613e2516c5150c4d28ae25c84f69453149426e446b8ca60f3c07e846788d60dc42334a2781fa0aea512c5cf07a5288e3188658944312e45014a1f8a1a1e2250ec70f00bd286e201842d12cb25941e94a198c52172c32c4a178a82073250ac59309f1284e1228a11806206ea138c2710375283e318866e941b182c4e14a0b81ba021405c4a0987f6247a503c18f140b00cc0dd46958dee1a52501c61b0b2213da500c61b098217f24ffc5e90bbe27f62b78666920b0a0c48249fb8c6e27e621e86588dab1b541b549f78a6e171a4fac401019527ce0bd828093e3093413449ef8bda0f924f6c44f0855241e13e827b0406241a4f5c5e904f127a6052861904cd278e11d822b00bd26462a68656912f19044dd88451322190444b885b1376101c42246998d3201324abc3890b91225e3208837103226ec4228957066e19044f48863106e190c40c89bb108a225c4ab864713c6140c289850f0f2a21b42b783af072e24dc2e480fb04860ad24f1c64113c61d5c202862c93d319044f18757080a20dc40c89bb108a255c2f885e10aea0cf426e89e78a0618b24efc15313bd27961f9862c93c719044dd8845081626424f0c0971089277e2f985e1081212c41c483e493bb)) (q (ReplayFast.packedGroup 6 0x17fc2b4866695f3100c44c8af895872c145614b0b843206aa584cac10ade1fda583c5710af62c02582c5690aea2c06417800f001a0042561c85f105215bc0078ac295f32be42018aff0a262c042ff8b038c52182c4244b018a2626ec20186670c52182c42485691099124e2b8849295ff100c31646738c1619ca57ec3b709592bee3d785690f552be62018a8a93e70afc4f94ab98e8e190c3228ab895ef29943144aef82660c2a20bc431082d1b6e1638aba892715dc42f421386560cb42fe41ef842607bc0d3444787320e74249443187a60e0c1ea44178d1e1b6c22343c3878603942188aef082d2bd60d1830e95e71b7423a4af188062262577c3c308220f4a576c103020a19ba575c39f073a19aa191c323064a1772573c78515cd2ba6163866e95cf003c00686e295cb0ac43ac4a29867228a2571c3390a361372570c2c713a92b7e15f85870d012b063f58ac095bb14044154adb858e0c2a56cc137061d2b5e31e82c70b112b5629b859c95a7021405a4ad18f7a003c0068780959f18f42c44acd8c7a13aa565c32f09a52b2627b8205158f05840cb496183f616724abc1db12ad1b2616383088c23088c18445898c222582275c60f0b1219b2190c69b0d920c82244c617030614242754401814a0f0420087e709120f4a239c119024210aa237c46f08e622f2562c7a30f5e15bc55e4ac3801a1ba2560c00f001a1d8a55fc04d0de71bcc2c54abd801a003c3704abb842e0c2255cc00f001a1d0a465c00f001a232a55bc00f001a1bda400c00f10012ad60de8004954f014412549ed8c2609924bfc8530a261e2a4b6c2150a8e22f2372c6910dc9248e2cb84bf0a85204e409882491fb1d0c1fe86fa914f1ee4202874290f321fc42383fd0e992066328842a902f216c1fd885090270fec410480f84aa0bdc491480d84ba096c1bc4809805e0eec03f48058c0621e227fc24d04c913ee27d85eb09fd03a607483789003003438043ab82060eaa3fec51d11f91f9e30c8aa680231cbc00847b98e4a1ee23cfc7330f3d1d0e37f87428f031c343c047638e221d8a380c71d10011bee39086fa8df31cac37c46f78e021bda374c7290dd11b9e39a86e68dc71c1437146e18e121b8238cc64513d91c561d1897e86ff1c641bf46c58e2e1b12194c02306510d1e01088a6868b0e8c1a3432187360c821a1c39b06850c86190834486870c841a1437f8e2a0dfa007c00f06fd0036006837e8023204c00847b9901200423cfc81700211d0e3a180108f031ee400847638fce004237dc80500211be640780108def1d8c00846e9901a0042373c81900211b8e3c080108dc31e7c00846c58ffa00421bcc37900210ca6194801086570cac008436f86de0042193c32700210cb619680108d871b1436146c18d8a1b0235cc6c50d711ad636286b48d571b14355436b8dc60daa026c6e300991b6637186e0896f1bdc25b43c58dee0f12369c6f70dd11ac637b86b08d4b1bdc35246c98dee1b2234fc6fb12d91a5e37c8696896f1b9c25b43c58db20f121b5c6d306d5013634f804c8d2f1a5c026469b8d3601321d5c3990755251e1438946947f28d451f48fd8c3623f2366c39f0d9923de19688f695671424448402b802a00aa43dc3ff10f52a9e1fc8aa693bf11544ef4893865a224a558c60911b12abe304888891530a244544a138a56284a517c61b145d2aa60a9894e93db0f1c4f64aa58a0e22424bfc32912fd257612a895c92eb09444ba49038506240a0c2c01903090f1619183c4896f0c9425b4335863e0cd22c5c39f0b1511de1ce847688eb0e7423a4029802a00a21a2c01b06890d0e00d8342815b005c05640ab802e02aa533c3a114cd2a8e17b8aa293070e944c14035803a00d21dfc3a1077d02d600f80b48173007c05c48a783fa229a0ccc021033116761d3859c832f00840cb419b8042066a43eca6110f90f3619583cc8b3f0e9c2cf44c5865a1312242c3a5090912061d2848089070e94241434786520d1a2d0c3a70b41285e1008a1694d72a945548a6a955b0ee402f4a9d85da0c72535ca9d07ee1dd42208a6a955718c44574a9d953a1dd2554c2a114752a9e1e080a507d91a7634e804c954b0ab451d4aa38c3a19343444aa18a26145442f4a9f87fe2592484c079121119563188654953b110450c4a9b8882247251dca3b094618a254cc43715092a5e20186288de3100c4a146ed847e08b402f46cd86d6162c36686fb0dd91af620683b70951119e35e86f10d5d02de05b846715271e9c521c60b11b5119e52180fd1526076c2334a9588062592233c467085a0a8448e8a7f0e7d29a600f80210e6a18741404a5b8a7e1a0c0c589278bea09e2234c5f504f5119e32983cf124e0a1418e83cf0ca629a4234846714b611aa549c42d14762862548c5950b892a3e31385130fe528763ea8a1c951b14544c34a8b8a2a18b2544c609150f142c3124a8587fe2862541c17110b92a06173868494ff100c50c4a7d8a8a171253dc17b037529b62c885c08d5b013434b86f90d59290e05b8a6d148529e63148a7787ee100c3a54a6d94ba29b43148a7587ee1e9a539c5970d0129b652e8a6c94e30e941d084ae94df007c00e88c694db10b4150862907ee29ae48e87d894d3001c04e446986da0dd42344a5b881a249c1dc802f14b61064257469d8de21a72533c38b077d) (ReplayFast.packedGroup 6 0x14dc2d040b3816609ea5e2c11701692f0e23c864b0d052f0612b819304f92efe19f8358956f18c44fc490d897205b419484fc8ecb1d9455b4277921a09da5ddc5d50cd5234e00788d297270f2c043842a971f003404c48d3801a0dfc12f82129153101c46947e58c66152432b470f8c121326283862a82b32e3c0ac427f85120904117846b00be02c413f41598c4e1f943ed8bbf09921f3c07887d50e1e140c283850f0fbe1f8412181110f6a289c39f8289006606ec0bd818d09fe0afc34588a900bd04461218283031e187c4408a13006611ac18e827f022205625c8c43d080a2862513c4050c511f9626487cf0fca289c5df4afd8c362eea513cb8f0faa1c3c31386290a06141c28783f30fbe1f841db824311e62e4c2b7855f0b26232c452844b09611f965df84c90f9e131c3ea870f0fc62e4428185070a1e1f7c3f083b7048623cc5c98a55144e16342c987e50b062294303839315f9289e3e787d50e1e140c283850f0fbe1f841db88f3172629542b085930fca22943038a6b0c521f5c1f98a2709612db62198b6c977f1dec2898b90931f187c4c74bbd8b1e2452495c641171a186c495898b05de26225ddc59b05de1a02264cb8f09921f5c31488f987ee1f62264cb91099223e439f87d91773182c5d9c3fd0c5123e628787e10a261dec2818bb311f12ebe2a285c8974b2e3c5d248f9971e00cc5d7840b11f12ed614380b101b92ece289877b0066102c28787e10a0e1f7c5da8bb11766082c52e8bb7850e22025dac5130ef600cc28787e10a0e1f7c28187d50e1e26745da8b8f175d2ed61db8b3b115a0cbc2c9893909a92ece0a18bae976304941874acb95960f92447c601111d13a60f481e509d12eae0c7861f050e09e2264c4b30fbe13242918bab0ef513262e684c9175f1f6c5d2cba50c512eb630d892a975717345d344c997561f841db84c89757173447744c989921f8c2e6830501e20ad449b8ba98ef62e9e2898626974b0fec3ec4ba380660d82264c5d30cae13245c84ba18ae20ad25cfc519173b12e45cdc5ff09b92e662c684bf09f12e5e1a08b64972b06bc1ae4b93876e171a4c4ca55171a2622510c51914412e463138b8f8c161f624b7c60312dd2e362c8861b0cfe04843404b8b8c122e262868626944f1f5422a8449119516e6123898b0b72289a5c3c60d0c5502f605e830a970b082c45d4b83847217025c0c55312f92dfe319854b0cad0fe61fc8b7e82fb0b34507400582fe05f40024b7f814a03222edc2690bb60fba5bec2cd0c2613fa592cb250d992dee32c8657070a10bc3674b6386120c3c5a182c9027222f2110c22116c52de615f830a96ef2b4c13f4b7583be17225b9c20b061d224621b8a228a0b14144484b718a8a25f244fc4b9113d2dbe2178b6d8c6a19622a3c54716d925b610a896d117a2db6319865696d7095c30f819305012da61c7833e96cf021405c4b6587820faa5b1c139061d2d86259818309d12d7e13e8b5d84b2095c1944b5b8b9216fc0fd85a0956715145594b51849a2d425acc0a5018d2d5e2a785aa96ab025c15a4b53822a12125a8c2cd11392d3e04485fc969b04cc1874b4b897213f25a4c89716192d1e3da86370f952d1614f82a301d92d0e165812b061527d609b89f49683080c1028680839b07f40e64b3f81962cf600983d49293184c4a441cd82d207324cec2451339252612682cd04cd1a8612a8948830313a427381810d420d0a59dc3b706c52ce622a83b109612ab625584b108fa2ab259ac44908f212aa597c5d70cd9263e142846b04f209ec0ca898e9483095c12c8326876b08fc1da8a408b33166434046ab8aae1342298c29301060a44149853101ce1aac36a4b2b8aa6195a497c223116d247e1fc86868e3b2cac28a850d0a26140c55c892f0e9220f441f8841123e20ec1db871d148a2bf646784b08e3b0edc38e881d0b22240459a856d0b7d247e202891f107124be57e892e96070fcc44c4afd8a2a14342018b3914fe2c0c314860b148a140c42383b715fa0e94425872112012c0e289850d0a2a2ce453f8b0308062cbc3144a7f886e29fa597ca450c16140c4238b2f0ada212c2c88a369607100c5814b39880618a4305884c966f179426e4b2f8a06182c52e8847109612e42c88b2f14061b442b5855d07462bf423c800d06512cd65978afd0ad6157423c8800925f29dc4978628966710dc32c44cf899e1fd2598c5870cd52cbe30d84b90b2213e42df85c1077a07dc1244b2d88da283a595c6bf16272bfc58940ff858a0c2c07f8292965307a436644cf876e295225ac4b5099d26de12889b6962f09440518b16964f163c324867e964b084416783088dd7147c368c61f0982064c27c46bf8e9229dc316455b85ae19b2114c6bf04510dae2ad836b0dd51116368844492d30bb44b44b23820e0a4a590c9b10e152c7e413880b0e4e22f258dcb1b0e712ae655c8739163b1e1c58dc403127618a209ac135061d2ae655c8b1990861d54201891f109d2c5e16a8266962b20cc007800d0f3d2ae655c8b150a26143428a883d107e21042ff8b0d0ad212e4321864515c6200258ac749162718b4588c3fd10712be62028a8a900320744004ab995f22c4c289850d0a2a2c443a787510ea617c42f08ab90ade2b8a589c987137629dc3168b118a2614543a78b0d0ea52c3e289862c961b))) (q (q (ReplayFast.packedGroup 6 0xb8a02fc05b00bd20de02d8882906712e42b6896e9057193412d8a0090530ac404c482580ee01f40dd4821800e0262211c4230bf9071e25f864f038d20761d3884890270ac443347eb8b9a14445f947bd8ff22f9c3b046a3886e2892073c5cd01cd031e09280c681cf153c28884d08107020c07386a301591e8e5b8896e8b0b124c3d8856d10d50e9e2e58990874b21242bb87a6874302841bac25504f9016e51a805b103a236c410405d880618aa02dc05b104201741ba882507f62834409882880bb0fcc02e862480b7016c41983a1074a115c20384a687470b04184405d86ea142c287882b0b0a20a202dc3a30f4620dc02d87eb00ba0e941d3860518921824306882b0f7a29c45e447478a162e1a1d1c7470f4620dc1ba8a890c4a20ac287861b074620a23a3c74710410e8e02e83a3074e12e428e84f6902701741d183a10a52313a3eac50f130d161602e851d0b0a0e8c1d0833b17291d1e02d87470fd51e162d3830880bb01743c243778a1e250202dc37500b61f5431b8377132220a21bbc377105601743c283a3074e147425c84f70c362a8a1bbcbcb06ee016c409437786ee20a25e5cbcb06e90dde02e878506ea154c1bb4c578a16261a62ac503130d016e02d8aa3906e1e8e318837500ba1e1432b854d0aa620a41bbc1710f45016e1d383a515460c1402d83750c0a186c46c882a86db142c4a0429583860a5202ec37506ee01741b68375132220a451683a3074e1814304882b0972146c27b4bc985da1a22540c55108df110c32e437798a61ef202ec3770f7a01743f5883306ea145415787a30436069c4c38183150220dc415861b17910dde02e87eb06ea14544c38377106d01764198c550f7a017415f846f106e181c516837488df0e941d386410c3a1a22198c33108dd31561ba8c538a2a2502515c133138d20be1e4832a832f05a40cb405d8c220dd202dc05d00b60e941d38685179219341804375874e0e841ba882f145616fa628c50d12813136057827c988b0b045774b8580521a5434d4a2b8a0620bc313860914552b7609c8690950317a42f883a3074e05ec0c18adc94e30e8c1d385f10bd214021bac37511a228d630588209457147c4154377874a0e9c626437586ee20bc1ba83a1074e171c1058a35145620aa51ac8290a2627442c24a2b955e20a2465c513130d0dd61bb8545105e0e8c1ba83a70ada2bec3d1883311961fac10b8a35106e22ec5c587bd1056187c5154a35874628845c5882a919725f441b8a811027221c3ea474787e60ff4409874702a629c21bbc82f146a15b44148785170a3114557882a86db0dd41bb83a506da0e9c31b863111962a8c41b4b85905e28d43c2823907420e9c5c24c4d85da1a12624c6090c1a312251aca350f09312e10e88bc989320ac0c787bc946b312c41783a1074e28d43f58243170b06c42e34a35905e312c51a88290a4e314251ac37706da131c2c18a35106e313430d8c48946b181c444882b0a42063c51a8b850f7931460d68a34989720bc1bb836d1896160c622882b0c12149c1d183a10c520fcc26d8358989f0cec1ac4c4b905e0dd41bb8c4b158531363208bc898973114624c82b188f1514552460f8c1e2222622c5210b09036e06d803495030e941d38a8093db09444f64c43857e0c22135caa10f21098e13585d104c52dae05b87ec81a3187c0c98b6b01a209e2620c7870a2620f261fc075006930f622c84a8869f0d3c27c8344987718c42c44c39849a27a261bc5090a22219261ac5cb0cad27b616b89ec986717d45e74c318b8e0e342e04a538a32294a0f9c66f03e619aa617c55f15a130b620288989857218c16687c4887710ec32e4c29854e1f5a613c56b0aba2c52612c28504f51ab6356813a984716542e043f58ae6158458a41c7838e15842c6854287a710e41e083f507a53086327853d053d2cde2fb8b36983f225c3008bff889e199a556c021004613ea2c2c3a3074e13ea2bec57d06e616124b6c22512d9227e28d889e83df14440f740058032001231fca7115590f0e31f83c288df0e7423740b3800e02ca483cbe3120d2f863018bfe973f18745f04ae389722b8a514c56b145119ce1fb8672958b2c145624b078ad22e7a582c567160d2bee2b18b048927124c57d49238c92248a55ec7a31579232e3ea88ca8e2b008c38a434580460d1260ec5e90bd607fc1038542983705a40cc4c198832121260bc08501b9305619d835906be01dc01a4c1382da1b9a608c56912dd303e10d81a6981b151432e4c0b80a200b4604c0b901b9301e41b800f001a1b9a602c29f022e2d12601c2e104aa09e2600c52909b92ffe19d89978a52265a5a5c51d1695243628e890c95cb2b943c94bfd82e21e925fdc16d0f3d2fe643382b10edd2fde15787a697eb21240b887a697e715342684bf185621d725f7c4c1031213e25f6c0950e852dee3f28b7a97d709f408e827897d3193417b868097cf0acc3cd4ad3823e2b4a282c54f0a0902d612c80b497cb1da415687a697c7007c010827c97c3062c17e82789373095c4dc4bc584b21c02046c08d17892f7e22083d297bb0e4419f4bdb8fde087c3d34bd98fda087c3d24bd78fea087c3d64bd584ae09643cf4bd38aae221a5e8c24f0bb92f3e17785950d012f3615387369797153428240b384b211ac059805e97930e9c1d2867e978f) (ReplayFast.packedGroup 6 0x173c20280bd033a04dc4fa89cf061e2cfc223830b00ce2b7a2e8c9530007000c04145b98bf2063c5ae84fc867b02b413c425f8112097a001c003148a02f405d86050c16297443c818f05da0a0c13c85e70bea17ec19a8c5f138a2122001c60b0fde000c041c60b0c12212a001c0830c1a182c05d8879103e200c42388b11092271400140838c16020c3f74335897202b42fe40838c161824041884b017a291416fc5210b222ab43058a5d109e19045d68b8d05fa26744c4429588c21a8a062c2f704aa0a02056c18f16ba2d2a041c60b017621e4423884d017a182c316850f14022fd2022c18b00bd000e09b80bd033a181c2e585d115b20c2c32b865911fe2dec3f281e7070a155c21786a50daa1ae436086c3044e011403382df018a02b40418003052902f649d80bd148a229405e833510260cf4522860b0c0e21243058605178618244258a5d103a1aac28985cd0fd6317c42685f50b220ec4534888309a216e453e481d8c92207219eca45067a192c324860b10260cd405e83050d56274c05b8c6293a7204c3058a45067a192c32485f30bc202f419a80bb13a620e42018bdf0ed2053438e49d39892313a19ec0bd066a29144098305067a02dc30589d318c7115441c433d817a0cd4522833d0806182c304884b1516317a19ec33d114b0bb452e433d8c16182430386050d061a0452e884b13a620e423e859b067a180c20383e5076617ec53488a4989f101c1f243b388aa12c41f283b30bf629a402f4bf788aa101c4ac4bdf8b9e2f7a409c335017a204c522860b109e190430586091096212462f8bc981ce2fda409c60b148a204c305884f140724bc4e9c60b0c12181452e884b05da24545e185970d5524be2ff845b125d1aae006800f0df50cd63058335108d1a8e006800f0f710cd635183350806173c4e987748d47182c423833515321a8c30586ab1027190442746ab817a1aac30488128d571a8c19a84030c1a02f415887cb187e2f22351c0bd0c0e0ac443743358c1620e430586a3066a1dd45c888468d47313c05e85cd066a1a8c429897f0d560ab43d44335989e291419a86411405313e52283350c9619242f88609189e2154202862d0a0614544b788650ad615b462ec00f02e5313e52283350c82182c57cc8b1109d0cd6522860d0c1202f419a883b107e1efc2028c3f1516210219acc5d066a29143068609017a172c57c88550f86214c61f899110ad2be662e8609080a313c2028c5d148a183457c8c63161e1f12631c405017a30fc587885e98bf182c52e8c3f1099317619a860b0c1222c44254c49867a29c61bf800d001e0c9a19aca45066a29c4501ca0310b130fe2c889149407280c4304a718c1a182405e86a310aa1f0c42982ed175a215c0738a7097e7003400786f88d4710143058c48866b291430580bd066a1a8c4274bc9951621aa351c60b017a211c20286a294ff180c230892f8aea24b240ec59712291a8e306860b0c12181c05d8a8b0c461f1c43289150ad22c342c78c1f08c2278a311c33b160e213219ac60b0562213a061c247077628fa05ec60b0f12182c3f78a45017a29fc06184030176182c304883910960cd4458881c8187188c201860b0d46088c497884f0ed20acc3d38bc901860c3a4afc25512bd29fe3058609017a29145458a7f186a2bd62a2884b109a0edc0654a7f948a02f454586c78c161824302884f14ba212c42686410a3e16441db86d1116619fc06584790ade003437d43358c12182c42683b710960cd406588490a8a144c4d346a38c16213c305860910722974425884d080e115c28f8bad076e164445482fd14aa129c5568982866b20e4426840706760edc292836306b20cd41a24435810a026219acc3f14a9032e2c8851f0b7d02f630588470196101405e87ed0efa1a8c2028c5d0c121fd420285cf07aa0cbc5838a8b0fed02f6202860d0c12032c52285cf026e0cd43c187870f1e1de453f8b3f0f2602f43c684350ef60c2c18782c513ea079c033802a886b0bdc5d689c50f2102f62e78137080a2cfc3818783098e28944fa8435061e019c05e43358196182c41c8137080a27d457a862c817b273c1ea83350d8e02f418781e702161a42065c93b17e6032c3f987f11407101458740cb8c16032c42341a38a3e280a065c137080a18b406581a315b12fce3048bf318be2164458885498bf182c62f87ee98c319346304c5f826e317a630c2550bf9317e30586091096131c28d84b912de22c41878223042e1612458c5cb0a3612e4458896e98bb2c3c3f94b098fee157c5844c5b84b21ee25f9cbf3127531662b783af0b7d313e587885c97e702ec304860b10f2212c5f98c49961e21225f9c33b160e2a2c4264be7906e18fa351c7f90d461fb25e5c01f004209da5e4c21703552e3e2c884f895bf042c0f3802a95471f2c157879694e3216415787a8946b16bc56f8308940304dc4e548ff8b9627e202dc05b11fd09fe02d827e93c7016c5c748d380b6234a059c05b0165044602d81109313016c4c445b980b616e2495c05b1255263e02d898e933b016c4ce400d80b600324c5c05b13c5003e02d800e88d7016c235490980b62422446c05b1119259e02d8966929b016c4a6494780b6251a376c05b0dd9241e02d89069203016c4c5489380b6224a456c05b1159229602d88a49107016c48042e380b6)) (q (ReplayFast.packedGroup 6 0x282438a415b86ea056c13b4ae9812e280a483c033050e14a40b6836106be244c52080af01ba01ec4834adf9412212256cc01f0042015402b8bcb06ea0c0a56bc3bb06c129860928ada948b2b643c546c7948a1b1c42a8ad710b2298441d86270a0625fc25c87a295af29143c586c710aa2b5c56cc6270a0625fc28a84b91822215a56bca45107629865308898948b2914556c8f10fdd291652286c70f1e28d43c3809701261d64371813304ae2de40684a45955a2824314887d012e2912556c6c7140629f450486270a261454311884894fb282442546c78d8e29ce5c5878a8d8f27645398b8b0d8d29ce501809714e628245224a739406025c50487890ed204cc4e682a90f4d29a619d852506b129164278ab70ed128d61ff8898944b14343164a0390fa22624fac2a70eed277e43e862893b32e2c3be493394121e22497c6470c0217f247fc0910df1056e089815b060522c6185830900d2083c35648a581221ee22d5c6250a0e1fcc0b685aa808b2f2c0228276903b18f457447cf83fa306a3c0c89910b5019603286ac8e2b243c41c46c78ef62b5c3c4402f803a00ba2e6c2070a0116265b68b7f139a1b5409481310d210e863f78471031e187c2c485d50c7a0fb41d087ce8b1311c40c7861f0b1219ac15f858704f217e4280432187360c822e5c217034d128e04b84a28b5f187c5e041f383e61b34335453183a205ca268c0910f3d128e0488700876704cc4e643ab8aae269a1d3cb230a61000e001808281cf05b43c0400394ba039c522860b000618143a58789050e0eac17683a68757182c073878900061d2c3f783ab057e063c14380330a46204c0dd43ab8c16039c3c482870c0a0e9e4fa89b9015e1bea081c46105bd039e52e8103148a0bb400186070c16039c1d3860517861d2c1428bcb02a60c74499881d0b96213c355884d132221241d58839115e2cac5f243ab82a60bb45e1881d0812277c624860315fa1a0c23e83b2874f297408180e7148a1904501860b187e21345e4884881cf2974522810305da28941428bcb0c16181407385f50c92192c61282790d5602bc0c9836e81cf040c5228c5f0a2a039c43e862c81cf182c073884f0b96040c5228c5f132222c442442df801e2292073ca450206190457e819d0c16000c3028a5d18be1d2c42382ed050a30fc28a868317960504157831d0f4e092c028848108321084073862d109217fc43d41038206182c001874b081a0b7a081c60b0fde0b7c5128103148a182c304884f074e182c2e584a3107222bc3b481490b9629742438a450c0a1964216843f075612e428d84d08757182c38f8a450b0e164442682230a2a184418783ab0b5d134655684f9032a18fa251ca450c16182445883a79092144c1d38af5134d040e16f8653148a182c38f881f094620e426888490a26276419981030d8d134652286410c1624bc3f5884d0a2a088c522860b0c0a0c3c51a81250752184425782bf08f2274c35544a385be2914320860b0b9a223c2a284a31092144c26844a385be2914320888f0c1624bc3f585770ac61aac4268bdb17622cd216fc2df09450cf604b877485bf0cf4512860b10920b7c43e8b0e85bf182c4238715109e23fc16f4715948a182c04b876902662d341858223057e2eb4426433d867a182c530884714d21c544274a69948a182c54587eb10990cf630587ef0c1620e419e862315f10cf651282230c16211c305833c944b182c001874a94430ffc5874a01850e063c5af8b4a93eb0a1c0c7827693e70eec52a4933987e24042fa80b11265274e3248a72939f0ac404e4953848e17224a3c18f04fe06ea49dc093065105060a7814100bd249e2908b82914b00343a1489f85920854184488b801a003c3744883812e2102440c99d110114462cd850083df16fc03e85c08207144411181ab00060c3c3088065020607bc5c2481384160c223f5ca210ad22c1c1a480ca8e2b172c59946c397c622344a3415b80a6056a30ac74b0c2a1d42360cbe3111a09e413d81950162017a017c02f00bd173e18489f3034916ae0488762867b0c3c09982df812e1da205ec18f0679000e04182df0006291405e80bb0c0a29740c782ed050616ac13b827908fa02d22d5c18f05da0a0c493868285bf020c52e82df148a16ac05e818f0c1602f405d85cf0c0a213c41c8a770c5a0f5461a84cd109222e40b885910f4e154c42645018a021c5427c45ab948a0b7c05e818f0006182c2d5884e8ba3164427d45ab8c1622c442485ab0b220e9c42645ab8a46182c45888490c0a2ab427c85f1074e21341db8b8d111625e402f42df817a063c52285ab05fe17442d582bf0c16194c05e85cf0fde0b7c41c884d080618b4287887110920e942ff889e8ba316ac30580030ca602f405d860505be213422b87ef057e101c29185d10cfa12ac253812507720c340ab82b317b5174630084570c8219fc27c84790bee12fc1f289310d5516ae30580030c8218145d68681178621342c385970d5624bc424850f0b56223c57f88388b5715142bd8bdb0b55031e2cb84bf0a01000e00186090ba2031c41f88550806289421b843917f1031e30588470ba218340018405018e1efc512843708721ae65f887ca818f181405e818f148a1744176828304f217d413b801f01421014341811f00b6031c18e45d18c16211c30585d10fde) (ReplayFast.packedGroup 6 0x27d64fa8984979b2f3439d49858c0e19a4182815b130a1d224fac9f5107a32163038c3591b621224facc85059a0b1c15f860713ea1f5c3df8b798c4e09542878c41185e21024fac2cd13ea2de43e58921186927d630385d5058e0afc6458c89058e27d43cc89870a06141c28987df0ef6063c1438239140927d615f8255185e2aac4c3851313e9322e30385d5058e0afc4908c898fc609546178ba70f25321e12a8c2e990b1d243aa82c70e7e248439d8aab17992bce575869f15e607ca641c0f9115132061f28a71866e29c263fc83d12421e9263ec0f1057931ee0288484885f10bc2a5c5590a961b5263cc56b09b931de32885fc98eb02543dc4c7381e20262638c52b133a252a627c14317692eee0b582b48323064413b4271850e0bd4179899d115a017c016827101b91846318800312fa19645b6866d070a14bc3088abb06d50f5e2368bbb07ad175e00188bb061613fc03481e50bad30be2068287006627745be4c1b824a27324a3c63d128d2f7e2b78c2e97af1eac049816b0dd12f460b580108deb1b445f646b584a227b44bd866d03e214cc372858b0d6a1bd25e1c033081a2bda5e0c0f1013d28063038a970209084e0078212820b000c082463b805e0d6a082ca010c76261424385a3178604142ea45d78bae1ab2082c77510e20acc1848215020928062d185d5178618ec5e045d782022bb42eb82668dcb094431e8c1b13d918ee5e18309061604a410a8225140226142438bc3148a261c2d286710cda175c31d8b6107ee11d459086e4820b29143cc870702092f0643882ab17bd04160828bc0940329e450085a317860c14184820b130e140c2858a0702e22f5a500c5a3189e2f0c18482230ef618f433685a50c4d0416185830900d204122eec20f0bb90e6630f8398866b180c19a49f18c3e280230bc61713e11b0e30e86c2882f18c420b417d800605f24a3c00317a10e66141894680d70e6403543358c3e0cd238ec19d0e392d86001862893e314245b046c3850e1b0a360c61f0d8116e62f785b88643000c4f8401b80360c8256bc03115ad02b62f780ac98c3187463040d184ae0342419c519106531be001890e9357000c4d544ff800613fa636c0031459280e2438a02852b115c14a40c58c3a03124afc61d12bd274e30d89d2818f186c0634585898e16121fac57107e9309e2b48c26832f07f40cb4c4f8c4e2f0c2ea8305189e29e4184850b0a060aa45eb4a07850e140c503887697af082c1438a0717ad313e28a8c4e98d3145439c4bc3859a2f0c632ca430f812f0e1638bc314861f625e1c25518ca0afc53c828713ba189c521850b10951ed6098830e8bab17543c2ca43109d175663386310f0a2a5c16682c70c6231a42ea87b5115e2e045e1875c8bab0b1c15f897d0a9a23642ea873f0fbe1f7414380bd8c3e02f22eac2bf11b217543144c6b8c3e09e23c2c6270f0a195a2eac3f7079e09544d68a77050e09e40c7884a882f18e431d85d5082d31a66328c6791b62132632ca2d18c718a4032c3f70f11005600a806498bf05c43d84c5b843e22da627c2a910e21dda625c575157927d64fa8758986b1e5c55582a70eb9041608286ac98370a44609c15f0309304655582a70ed12f8e22d866696fb0d1457b4b57843e2d5a5a8c0dd031622b2186c13106192cfe2f5854295ef14ac46f4a65810e0a7a4eec61f13b9261633483cf060a299249cc5871271105e20b8984864b0c9418f84d5101517765bf8c4a878b0f142ee4ae9855622dc3b54a6582b629943a48c2d107529960ad8af69407101453287489337155c32e45cd8126304a0adc15b167d05f6166899b16f9056e0ad8be30f861fc4501817d12822ba44298507012e1dac2e682cd0e46208c0ce87a916fa0c2418581e5043a04a434d81770d6205740c24ae982da2ba2364c21f0d912c9610585c6948b0e7c1ce867082fb2f8c3f8878b02b61f0c1668807148a21643188b5102fa25f4511866d0a5e0e142088611164929165018be30f162e2c522885497f325fc4a04be397c62ab2497c4c104b624ba5faca09109d2f8e4ef815b17c62fc650487c097cb144c4a04be3859a2bbc19e4bdf85521d6a346c25d0d192f262af880097870a9c3cb4bc18c7a19ba597c1e503d22cbc132430d843a0c325d8c1f104c92e0e6208626852b113c14a4add82562b725bdc2cd15dd098e00b801904c52b2656484fc80d701ac3564abf873e2afa199c33309a52de616682c70f69172e0c185ca967f216c40bca0910a1056e0ad88170c511b1e04886e68b9b05ac57443a182d61bea0adc6c7050e233c1d08725167e187c0c785cd1132189c43e809702b602bc0588b5f1102215c287885282b7056c06e45cd831e187c3928287005a2de405780b10f72017c2e689b896f3187c2d78b7398b609f259fc3a10d8e233c42a862910fa0d140198af91112214a574c0930f711c560b687b88b5721dc31243a18d8e0a1c38a85ab0fde0fec1d045ab8d8e233c3fa83450fde0fec01985ab0ec20f4c3f68af915d116ae1fd85aa95d313243f9471595d22cfc38a4b5f831e187c4864b3f8d8e2d2c59f45cd898217325a5c3fb11312cfe0c782870ed204cc313850300662dcc0dd471594121c54444884a964700cc57c4715868a1b1c467871500662b7c57cc33b0a520d7a57ac0930df52b5e2958ad68e2b)))) (q (q (q (ReplayFast.packedGroup 6 0xae45c88a2d0c9a203c3f887f709221edc15f896711560ef452987f482cf059c652c50318c7000c3134aad880a18aa0b3c167099f000c556416798c605b40b2816702c605ac16c87f1099e025c15e82b50c8e115c20480970fe6199c2a28aa50fea002c3888033194a22b40a180d7145e31c43fd87d50fed3296388894f096212ac3fb83b90baa143c14f898712ce1fea631c7630126133e652874085b3000c2f086030c021fcc3fc8caf05b21d8c0bb8093012a076c0ec81df0e821d8415c8cad172212443fb87f1057e133c3fd86310cda161c63142d9995e180c3f986010bc605ac16c8cab0ff532be00186030fe62e9c3be4cad8a9a327a16cc7f902c205ac3cd8557154a1fd46548c9f0fed07b616c829103da19b2267c7ef07fa18ac28384ce99571e6c49087f8995314845c7c61b171d329e2bc856500193296001862919470ff43f74ca1800623ba64fc50f134d32761b8837d0afd326e1b8837d0b0532662f685df07db115c1f243eb87da0fac054801a9327187429089928a2306342884c978c362b225edc73907fa1e2216ac7e516fe1eaa086c2d5021a26aa5d9c1510282056a4e1c403138504be0978bb3192a1f0a5d9c12f0c1a2ebe05d89d590f218a24bcc30b017e26aa097c12f1772213a097cc93025e04d65dc87a6825f2974097897917660c1438f884d17b6207c4018134825f2974097897997661f02097ca5d13aa04bc5d9872112f21da24eaca5d17661c841db852b12f21da44ea82c905960c3c5bf820b043a2ebc64b420f8592083c1844c9794ba195c32e86350c521dd41fe84430a8132562028b60826b227c43882cb0269324e3198c8e992315ac2e44c8f977220e2646c43d0cb929960c789dd0bf213f2248c25d14c911de23b8490990f10b401b80f298f318dc4c84c678b1e317e29585c0931b0fcc4c649798a560edc203845912f131266248c78989f0e4c2c043878c822c3209ac5530cba195c09a838703a92f9e15f887092f325e45f34b058b1e150a562cb05158a157c3d74c35884212125a8c00316a130be2c88521133a20942e34c11877626fa5f1c61d00be22342cd868096f310b42764b5188061322596c55f12451396272862a95db15bc5f14aeb98721aaa50ac9430f9126b6351855f10ad261657d8ac30abe217a4a8c113060123e6018835c88ff11fc34148c185ee09e2449c56b0a4a16fa3c2c45b0af624b23b9c9310aea2e723aec25b0f3d1af616087ca88cb15bc232892c84270dfc00682128d6b1dcc22e8858888f04dc223463388062d8209ac6350c6604d22a0c81f0a8104d645e896d02690f5e4ce83d68baf182c5b245d5884a23022a0c8030e3e22f221fc43f0ba907362a081cc8bab156432e45cf88da1f9a129caeb0c6220c20dfc253037e25ea1ebc03100fd09c60f8866c82fb11b40f940e79916261403280e702fa09c43c242cf8c0e319a138c0f10bfe0c142b483b70a4a224c2df85c909ba161c0ed832f056a082c1db840d0c8e199c2168607061e04941eb84ae82fb181c5008c6701ce322c4a8898481cf181c5bc8aab0c0e17540738a23130a322c3ba81490c0e10b459686bc81cf0b1c073889907ee1f6460887a681cf039c4c2848702fa2aac55d87830c62181c3818aec82fb0b1c0be88f9113105f63188271155622641fb82cd0f8222641fb86070baa019429280e704aa1e2410b83f7059e0b446458065130a121c38f8b8b135a212c4e684b90d5a005403085cf034a007c058817b142a017a073c0650bae317c2eb8c2f0c0e17540328527191626141db8b511132039c3ae83f70c62067450086070c4e05f435a87d88ebb181c3cb82391271175e2eb89f51131175e4c286070baa30bc243875d0bae26142438c350eba1c2c3188607115e2bb61858aed116130d66458065130a2d461438527081a00cc57b8c4f02da008c4ce8913037602bc5a840e781ce1d7631882718c0e2baa073c985090e30bc64586070baa0194293827101ce175e31888af04c6175a073c0e701222aac3ae4271990e1034019827100462bda617c6070baa0b3416382bf1916261444c83f70fb2321c3e04bab94ee259249cc63112fa24e4336413b82da0caa032c13b185e1e1c5d5883d0e36206c3a48065130a121c3038669060a1f544208c350bae1efa61ac6270c52141c41f803319192eae09d874900ca2614617883d186a181c3ea8bab108132361f98287135a2b646278880986b1e1c41e8607186a1e943ea88410472189c283883f00662edc23387be98c70edc29585c2986b210c490883c985f04ec465883c827704ec6424bab8c4e140c5d5495192a21dd209dc785027601944658c8b130a30bc2958bab876e10345d54c2f8c0e318a5d5c3090616082c092894f089628fa3c2ca0103d32d841fb884c8277019446589850f0a181c5bc84870c0e18c4500830906162484034866d15da07a409d4b7991b6213a233ca4504c6181c184830b026204a459786ba844f14ac2e3413b844e119c09d478595561e124fac3f7109d019603282bf059a1efc3a482c70fae20f44c2860716f1019616680650c0e1d7e31483f70f81019650089f5058e261464580650fba1f840ac89510ebd01963038c35130a322c12a860714020afc5d58c2f0c4e18a4289806497570954303862704d62eac43b4c8b8c0e29e2644ca2310c1) (ReplayFast.packedGroup 6 0x102430084570ec221942b8866710ea298459c47618f5a1d463b08c628cf719ec3a84a8f85421eb2537c56317c127be2058b2292db0eec029852b0b8e2f1c60849598506090c54e861d0d16050461986c291ff05b447f4937848615a4057890502820c74608846a926b180c47b8c0d09b924c6292896e917f144c5e1878e916b18f445f41a1876e101c53440c98342032243ac6450c862fca439c6370c621f7c17388689043014403a8c0881cf039c41f46f9812605bc37c448d8c1a189c31482c104a2183413282670c6e195c32c838507460c2c0f285a7033e01a405f8101091a1aec3568b6d0bb90fc631980e6803711b400d83f0885f196421786568f6b16ac42e47618b461c2628a878f02e221da33dc0030c520ff442545b987ee175a2d5c51318c5166629085b913b9151e31e829312f603840718ab4815709a4132810b015503a6074875089df151c5b68a81117a25b43da434f8bbe27ba14bc6490b310a2e591816d0651031e00188d112dd01ce2038897116a24dc03984570c02223c043837f0ac624d2043c4570c02101c4988959075a30d41f2407388ae1804203888f052e01cc04b8093010e0ad4063837f126225641d68c9902a203541ad836300460d1427789670d01031e2b180c70286035c0a880cd01da257c14589670e1a1cbc1bb8728818f14dc29c84b109560ee42ea828b0cf6259c397870900421ca41a78505018e1caa145c5370d0217bc610408788ae101c300888f052e054c5fb837f0ac614dc043828902f1021e203815308ae12ac23e8093122a02e425883b914de03744a6835519321a02039c4570c02101c03982b10ec20a2c1bf808705de0c54410863e85170ac422b8601080e24c459a4087911e0a5c29b89d30d02326419780870e761d4c3a785050ea1021e0418545010e21d426b408790920ff42d54073810e101c447829708ae1804145861d151e22540394087880e223c14b80870f0b04d439d429788ae18043c2856706fd021e07b81d108ae180444780870ea62b4c39e887306ee1cfc3a782ab0ec1021e0e884570c02223c2038ad3010e0ad407c84b109562fdc23e837f0ac62bb44e98296960b0ff43164aed8a6e14e433d830116820d3c063829790ee18b41fe8849109a14144254087911e115c300840705560a5c2f78c99066e02641bf8007010e308433d8b0512cd0a5e30082ab08ae223c2038073052e2bb459ac3e507920262582c3b9094d2bb619b83dd06fe14e42fe4073911e115c30084070d061a0423e853706fe24c44ac83ad02ae014c0398ad506c613bc1ad4ad38c3a2a3c15a889512be2b4c3414a8f8c3a101c07c809509622fdc1dc837f0a6e1a04446800914a723f45b049e39942218a49bc457080e0f1c402837d06e222d444b888f0afe0aa4159893508f22cd438c8b930132050c075493590c6328443648b588ae101c44b8601111e2bb42af88b506ff0dfc007800d064e0cac1f248b5880e225c22b8601076e12c444780f90ae215142538115161a0f1c23c83e50e6a218c19784d509ae12cc28188690a261e544ce85c70b2622b4492455b8c7a156a0ffc68103fe150a454c59117d120de01283f890330eec2e346f58c9e17f209dc00b013103a6303862712c62cec074813b07e6140c40c86f508ae278c37f882f0e9e143c3a98593106e22a240cc73712c62cec22b89e30a06294c3a7850f0ea60edc49b892481d31d54318899f12c62cec4c389e30a0604ec30f80e90e6e2fb45f785870eaa18c41f986070dfe20bc3a7850f0ea6164c1db8837116a30f2074c96316761d544c389e30276063c2818a530e9e2c1418283f301e2143c3a98a8f05be0f1c1db86310c0e1bfc4be854512421cec11c85c31272161c33582c708da1cfc40c816b01d104ee30386270e7a0fcc59d8963060a19a437f874b18d6115c09d89e3105e1d3c1bb875315ae0edc6418934905f20140b6882e98d709343aa82cd0c0e099c1f38a0e8277140c37f845713c631ac1e48c8b0ea6143c09d874e9917115c1db88a9186b129c08a8c3498d7115c300880507ca1d3c1a483770ea624dc45480f912492cee43c889894a7294c407874c94a7258c0788a5311320fcc04c83c9100924964928098960b258c203850f0ea60edc529850301e20c1419b8b3b006224d2233c2cd08cd2a3e5cc858d0bbe17b430f84fb07ca0a2c04c834b001606ec11c817694a7258c216845714461d524f1c7390a06144c634874f0ea612e44b784070aba15ac40283c705bd258e64587489183095463542258c3a2302084c2db052604243374215844a08543564103889e040a491cb6d06120c2c094896c901f28243a547fb8c3a09e4509888c8ec3115c203888f100a158c2ba83c713c50ae649189d302c60ade14c81ff039503de00181670efa2a3c0b3877d000603dc54687f70c4e140c28687f509720cec4b78b070a8a25f43fc40f782ce1df400180f70126025c3b184bd02de058c15e8897145a1fec26387f712c6307c53f8b05158103de3fd87410572025407e80f70ec605bc0b181650ec21fdc1c382b70c9a203c14f87b7057e09344f487ee8ec3059c3be80030a2a0b66651862a85731d043fd81670efa0b640018099001605cc0ed81d903be0ae444b87fb183e29fc496888f15820f8c3f884bb155a140c26e42b9810e1d8400187110ff2)) (q (ReplayFast.packedGroup 6 0xde41bd86690c0e056c30288b98c02121c204829506fd22a629583bb11f1229e290851b031e13ca1f6c0070e860c9c19583f30806229c380860107d922062ca82ef0d0921de10d899489bf137c4b6487589be2582073c8c101cd21ce45480e690d3325c07345118a22039a2ccc59901cd219e4c980e685730ae407348659952039a42ecb8f01cd215626f8ad4909730bc073483f97c6039a419ca6501cd20ae59680e68ee71dcc07347fd976e039a3facbef01cd1fae4ee80e68fbf24bc07347cf96be039a3e3cac901cd16be2d780e68d831b04073408389be020a3dac8b901cd02b605680e68c47188c07340bd817a039a30ac4df0c291eb64f980e68f1f249c073476f9102039a3b0c9d301cd1cd649f80e68197032c0734335866a039a0d1c1a301cd1cce3f580e68e5f30fc07343998732039a395c9f101cd140628080e681a30344073472989be1f3a392c82b01cd1c8641980e68e2f137c61b41c7838e039a389c90d01cd1c4657e80e682230444073470d89be2d6a382c98901cd1bfe5ce80e68df32e6407346f7975a039a375cb0701cd1b465c680e68cf724ac0734621931e039a30fcae301cd186e53680e68ba31bac07345a18da2039a2ceca2f01cd166e52a80e68b2f1ff40734195832a039a0c6c18d01cd13d627a80e68313062407341938326039a2c9c59301cd16462cd80e68b1b165c073452d8b1a039a278c4f101cd130626080e6831f063c07345238c36039a290c52101cd147628e80e68a3f148c073451b8c3e039a28cc51b01cd13f628f80e6868f137c1a3419989be066227dc4df0b39066e26f819a89f313ec07344f789f2039a279c4fd01cd131627b80e6897f137c43b44b98b22039a1bac4f301cd0d1626f84c4860712fc073426d8972039a062c4df0689015e26f85a080ab137c29640238a32039a00fc4df0c4100762ae85be801314345c34007800e250c00f40078012001c00e87b907f61c8200ec057003a318c1f98054803b0fcc011801d0e0a318c28185150cf5015e004800706ea1c0202ac503004600741af833b15ee1ca4287872e803f1c3402b80c5051e007c30e80550ba20c0c5e587350012001c30f80e711322e2c13688fc803f007c2e8c70d0012174437c86ff0e421bdc5b046f98012001c308c0bb14a5007e386801f11320024003866915b2181c3b088fc803f0024003801f0e022d841bac3f70e41007e1ba872500e6007a1baca090e41013e28689da80431434315401f8e66013c388870d0042007c3088277057e0bb439a8721003a007c1ba8c3b118e1c9237bc01d003e0fcc1fd80dd02a61c92308c70d00121746003828514a5013e02783758012001c529404f80061c840048007009e23c43dc404f8e1a1ccc06283050e42015c02a804f0e261c5c0048007148623541ba873515b20b1c14380970e0a1bdc2d8c8cb0c210dd6027805700aa1c84010870d003e290c46a83750e0a0a1c13b82bf0df10dd600180230042189c5c58a2d0a061cac2e8872e84db0a1c38240c58e1a015c02a804f143a09b400f8021018a1cd412a828105c2181c1ba85b10ec3056c14387050c0e008c00e86270c522a3428183f30cf7237c39745b1803e008406287350012001c3b0426d8e1a007c0108055009e015c50e80c50b620afc170826d0cf51d8647e88988cf71cd400480070ec61c8433d8a090f7119ee00480070cf6294c37cc01d003e10244d780dc8cf70024003860587e21c022d8c70d00aa013c02b8a1d0e4216c400f8021018a1cd42ddc3fd113116c65e5861f01ce181437f828717121c12073c5bb14fa215438480e70fea1be433d815308ae12ac23684b1075218040018aa900e626f4432866910ea212c3338545054a1f7c31e88b50cde1f1c15f8285063a082c43b85b08df329f442a867b01ce1fd40a9876110ca253c21686f9107e219c33d80030e560f8c3b7878f0c4e140c289893510b91dbe53e8855085a039c3fa876110ca219c33d81530512090c3b7831c8ec3168c37c883f0cf6000c63686270f1e21dc1a289ee8df3219c07387f50df21f7c3da8865151e29f442a80e70fea19ec0a98709016e1eb43b08873170221a2439c47d09551d8607387f50e56016c3b047ad8cf6039c3fa8a6b0f5a154c636878f051229f442a867b01ce1fd40a9865710e60c723dac0e7016e29f442a88bf0cf51be607380b70f6a1eb437c8a7d10aa19ec07388bf95521fd23dac0e714d51dbe43986588e130fcc5b046f993662192073c6f914fa215433d80e70292253c22c85ba8df321940738c630a2a1e3c43b88ff0cf5039e18280e7057a1dbc38488bf0df21ed245fc0e710ce20fc22089a9148d1ed63c78a830cf629f442a80030c4e0d1445f46f98cf61be43da47098e1221923b0cc6d0f1d1d4622084ec8e13039c18287510579039e2dd80e70c8e1c24434876110ca1f5442e884b94fa2154447856308ae19ec2048087100a0f1c5f9476181ce29f442a864708ae19ec2048b0d10ba232c3c7803316f91c262dd8a7d10aa19a403940e7860a19ec3ef80e703a22d542ddc83f1486212a073c0e70f5a318c384886481cf039c43487ad14fa21543208571111e20fc33d80030e5626a431585030ec222b451b88f30cf629f442a872b0dda16ec23e8a3c946f140c51b4761845a308a073c7ad0cf602ec53e885501ce) (ReplayFast.packedGroup 6 0x11be0018631141e19b45bf8a2312fa10441c286cc8667148c25c8680839330c42c140bf80060c24185820f0c522dfc0348101017e1a444588b6d0daa152c23741bd84da17f206fc4b90cfd01b642c84e903920ccc03687a90fe2151c06f8c630a1e06f4429447f915a11fc02f41bd878e113c088c7091009037e3c5844f0c8a180400188570cce2c3415882a50a8a214c3ed824f154a19ec088885b0f8618f416b89ed052625ec06f81bd0382304c38c86b108da1bbc2c586748a8f0f1c22786450c02067463688570cce2c342a2885312fe1192036c06d07b5135e2ba861e8987158c28e873487b7000c4ea42958c020a54640406d8666072442c84e900da0f6c42b817915f61494248896e87bf0cec37543db80da04721a1c643060614b42a1411d80060d0a036c06d14e201b43d4811d07b50cd628d818f066a0f2438943db8fe209d442b832f07b60cec42943db8a1e153c26b411d8c8618041ef866707c601b63d487f10f0201b414a811d0f860f6c15f84c307be0a240198be110a62a942a7885709fe090c2958a7a89870a543c0811d0f8609d442b89410a1e29bc42942758a4209d21edc781023a1f0c20583db12810f7e2a28563154a214a1edc29507b6141c2858853130a2f821edc50300660d8c13a868b14cd09d6121855f0a5a170208ec3df023906fe0df8546823b0f6c14a82890c02024c3dc84c304ae17f408e82e908d609d40a0802d01b90476144890b0162033402d831c80db1fc43d487810c020474495859f0f86244c2f683c908160a2c42987b900da141428f459f8c02167c489492b935a199a2cfc3c91282143c429827f88160a2a08ec7f10f521e0430089fd125617b41e4836f10ae0dcc0b688530a9e0474552851e823b215c2a7893f00da02e45528059023a047c3fa86830b3d01b61448187137209fc174846b129605040368077083d24fe2a78289138a2a941f987f5006625dc49ac14101b924ae300891388160f923c0c6010be6190c14a870907c90cce0e487f1055e2162180c4c10a36095c2fe41c989d221640e4878b0666000c18043338c02168c19985450ad2157c2b789ad10a625fc14a83c708cb18b41f983e5065e135a199c78b060a18045c583330f52119442d86f7125a0a5423182b5053220aa199c78b17160c1415487db0666216c3208523097213f40f743338cd224ac1994465842e0c14001866902b61b6c3a68ae90fb5072618284e900062164489878103921dac49a84630b461804496838708ca26b442983c70966141c4f28aca839324fc18280f1056a168c1828601000625840ad866912b2214c259850703920a54496856f135a18b41e383f315950726182800302b6191c2af858f0a56102c01981ef0bd6024c2a181c911a925860018b3b12b2214c28388790c55256642d8569070e2f8414a493f85520acc3b582390ae218043ed892b125a319c14a492b860a000c42d815b15c21d323c0c859060a244c27487810ae224ac42d8959113124ae320892a8f030c1449f8959127e18044b0892d0f01258649f8305052a190c495878092b3000c4ac82950c8621e40ad892b8a4624aa4acc601000624b40ad8878929f18043228bfe927f168c18280030ade26b449f89350c8a0c1437b86d111e60ad43d688be927f31d4182800303121304432893590b6056c59d491389d2216449a800312261474136893f12dd244e429800312252536205882e927f18a448983f310a6158c14a882e926f0b14094830a926b000c46c8856925f1bdc36888bf11e61eb2495c4b90a4207ba493c5030a0e148c0f7491391de215a180ca2d10ad07be340867f0b8207bc09088bf03f22234180461b8a06141c30d48ab8512000c15f89ab04ca02840bd82ef115a050401680dd03760fcc4f348a388d60c72003c2ed000d1c5e2ff856312591b2e05882768ab7000c2ad44e990fa2d82244c2870fd50d0e516878a86670acc3b541e78162017a051c8a304f1019e3c8882d0e5a1c5c05187910e2e12cc416872d0666060c126800304d222ac08589a10352079c0338b848147060c2598003064212240d380a501460d0c36584e90352009c348490d8482107a2bec1d10af9242612d825d0021001e0038958920f001c49b4901800e24d247fc007176520be003882e8ff7001c3fd484b800e212a41fc007107d0f5e00383d691fb001c63848f9800e241a0a0c00702811dbe003876e8733001c1cc405b800e016a13fc00704fd044600381108e0b001c382467b800e19ea47bc007148118fe003863e8c43001c31048f3800e2672406c0071019237e003898a864f001c193432d800e0cb21bcc00706f12356003891286f7001c1bd432b800e0caa1b7c00706dd11ae003846a9183001c484488d800e223245fc00712cd22b6003894c8ddb001c3764743800e24022eac0071305160600388ac85c7001c1714491800e23da02fc00700bd0a763f087f7054a0a8c4358771053a21042208c0d10d50a763fb87e105ce0a741528003054219344268bb911e21d4c34088570a6e054c2048c4f0b020e34258429d8fee1f84152886b05461dc4426875110821fdc3f082e7054a21345dc8753000623c442b85ed0bde0a842be8409100a313c61087f70fc20b9c29b86850fc20a743fb82a305ce193424885d48b9714342e54605800e18443a1830506de))) (q (q (ReplayFast.packedGroup 6 0x12402380730a820e6e1ce839b0b711a9e25384a5022a0554351c05f0e861a5e2c985c68d27103431fc1530949184e16b86e487d718641f545ed8512241a0f6c63d03d9042631e81088baf0c14535459d80a2212a2cbc371189102ae20580aa852b0e6414a43d780a20f5a2c0c52b0d2d135e0a7890c8987184c45a44b1875e224a257c3990d4d121e02988fe877f121c1df4481890e1202241c487090500962578024895312a401244ad895a0092255c4ab0049129e2538024894b12c4012415182a200920aac155004904fe09f80248287050c0124145828a0092226c44d0049112e225802488931124012415382a6009224ec49d0049103620680248937126c01244a18942009224fc4a500490ef61de80248933127c01243b9877200921dbc3b70049125e24c8024892b125c012447d88fa009223dc47b004911e623c802487630ec4012445588aa009222ec45d0049116e22d8024875b0eb4012445988b200920a4c1490049052e0a5802488bf117c0124457892a0092204c4090049101e22b8024829b05340124399880e0092145c52d116501ce40d800311a206840398303010e0a2c41340878ac625ba039c0730f06000c0438ba7104d0a2e0018073174e1e0a043c60100e61e0c0d0826d088e0cec4b786b10dd615dc32283c7105a05cc28a830112821eea039c003010e01cc145881b119e20ba145c6a316c101ce0d08087088e01cc001842d0516206c26b86b10b2e20d454a87450732130a26bc1a1010e0a2c40d80030896130e4878024888f17fc26b428b8bfe0cec230844f02da130c2f64073810e17fc0d080030fd201cc01284470e8a1604487881b08160cec1458461089e130c00645818fd201cc01284470e8a021c4a68c6f103501ce04385d700e620d43498457105d01ce04381a10bae09b428f86690b3a01cc40d86330e8a160431f842d0d462592358c00f0bdb003436245d7873a0e6c00183f3080e207c5b2881a810f021c012800311e2207a043c08716c10e660d0851f00660e62043c5d70342147c1f985ed0066021c1ccc39905121eec46382a5014225d43e945ed8e8a0ff440f40878fd2175c0d080bb00ca021c28d85ed0f75021e24386a701261b1433481a1010d1a9e2f986430c8a0a52043c51f0fea021c447853711720f1c3ef80971775175e039881b0bae1a8e1fb881e8baf01cc40d839d0736175c40f44e78a8a221a1cfc2531069068600181a111b220b20d0c1a117161e0a0d0c39f09660684413439f8006139c4138507073d139e273882d0006142c1cf44e789ce06843c14447880a111a34bc2430b3d0686293800303421d1434b8025121e18a440d83f301551a5e0d087450a4e103401983b7018a0d82349c3f1103517b61668a448343000c5d781a100062a5c40d41a1818a0682273c0030a1a0e7e1cd839f09cd16be5ec884088d30f1c1bf42698976031a012c269004a11a208ec3af019500962f6811d10ae1a4c39080248a1314242d7411d84d20472349c83b1486211a2f6c26914e516be30486268b43304462387ac88ff192c23f4599850e162a134c00304d21d34012816b0f7218a4049887c8b1702bc4af4589840a066a1edc25918990b164bc862884d302ec1ed420d84da24c20adc51b180502fe0cc827880db2f3c36887430e0900963d4806d041a216c012892110a500963d4802507b608343e1885b0006056c05f828504d20b142c4426987b6083442d806d0c62002c049883b114a09a22c4c5af0f7102fe03680af017e248442982c58e2a29ca05fc2c5017e156628f8558858b01b431882c50cad15660198398858b146413680030a8a25bc4ef420d87b600943e187a9041a0b1405780b10ab21e2c6368857097217443dc45598ab21f3c429455980da155c2ac89a68a8f0a1c2a34559850e143c42b854780661dba162c20d004a1f0c30e83db058a11a4143818f122e2dca234c97f18c50b16106806d004a1f0c1ed872b0f1631b442b84b908d2194c01185a1114a0af200ac21715760b0c16281a5139a221c00a85590b1111a630e828505da11a43974269915e1daa106c7a900da1c24348820d10a5086628389a6841b031401287c30c3a0f6c47c8a72821717d461240bf80da214c4bf83aa8053063c1418a1308d61662012c94310fa00a41f98547004a1e2c2938879015700cc0b6809311a900a63d480bf0a8e214c03682bf0aae1a4432b89210c5e0ccc42d4025833a2fe400186290f5202fc2a38a5f1076180c1f98a59004a09b40368931145215142ae86a3078e09c44024025849a000c41187230a1a060c0048995035209a410c820d004a042c06086970d3a1a4c353858b07ee000601480010155162e1f9883b067603141af454780da1ea442b85530a8e327c429454790ae1ea4636878b0006151c31483f30b15151e1e8806c84e310b432e40bf80da1ea4001824d04ce13fc2a382710d22214c0bd8823100e1c8c05f87f10bda18a2348c557154917b655888570a4e2ac442b824310f2167e1448a0484e301b400182710aa619743138629085a143c1f988530b1720bc43e427182f601b440388570b16216c318800304e211ba2c5c06d1046201c391852310ca17c405f87f104862f3c382454789fe05ec126806d0f52000c403878b113a31b40bf885708de216c274897f0c4d13a6011826d10b9) (ReplayFast.packedGroup 6 0x8743c38823116b2abc41e4823991e1d243b3816d09450b0e45a8b60843b22e43eb80030c4e2e2c31485070f0e0fcc41e8823058608745fe4823969a0c2418783b7058e04944118025108a11f447942c38f0e1f5c49b80f10b460c1438d820b10460c2c16186bb117b074415a4823824a04cc1db839d004a129420c882291732ac442048b596221d222a5c14b00bd0ae62b182b88877152c21d48b388f2037a458c44b08b6200226fc24509bd0a5e0fc81f5167e0a5a36cc52b048628fa309c45b0ccd1056128863d0c260a4c35984150db211d208ec4b909fa04740f7864b0c922002452c2ff08fa1a0a451c239137d22763038a0e91270fec41c488f8dda171243ec14502aa017a43cca0316c1206e421881b10cb011c586485b8ade2f2242cc2cd12f1215e18287e890a70edc1b0484b877a009224fc3bd093e228a423c5730ac2200241dc3f3004920d6342861d111a19fc59383b50c9620021cec52b073920c637688f30f4a2aec3c3482d88fa19f4413c8f30b8d208e2ae856b1001207e4d284d48a83146c2a044338866206e032852f96222262219ca23098e18c400181d10ffe14bc4be836b08661d9c33782c7185114be31887ff0822195c1b5c3850a5e0daa3f4c6070b62189a3efc44b08b60e6a2d8c50d033a31041368515108216c4514881b10021fb428186b1076e1f7c421897d0a8a137440f82bf059a0b1c3df87d70a36095432881a10bfa0a7c1e587e8903f140c286819d18821454420826d0b6228a435883b70fbe210c3f68607102624e240dc51510821fb4286819d1882140c2d886b1076e14b42ae85c304160c2416388070fad1f7e0238b0d0516112c40045b18d621fb40ce8c410bfe210c2ef850d04da140c3ff86690f421d243ef8143029205443b3805f0b62164c16684f7032a1efa403c26d0a5a26642ae864f0a86071c37287e982c60c9a3efc63f033a140c286840d0f5a1c5c3ed826d14ae1c5c303850d0a2a10341db87ff0fbe140c0ce8a23081a0edc25487670c6225f41c287e88fe3164c2e147e98a8a11b42ef87ed0ffe19bc33582cd058e161c29787bf0fae13dc2e181f3054e06542078c7b04911f7e318897d16da288c1c2842d095211b4335852f03e51f6e20683b702a6295c25247d3803a129401284190d5518fe0ce85030a1a10343d687170c7e1f0e1fb88988c7f0edc20683f10fde02dc31f47178f4206743ab88170e2e000c63185030a1a1454436840d0c521eb442283f710a11eb6136860306761eb23ddc85107ee278238bc5ab10c511a65c589d7145a21b440b87a10eae13f420689d70c52189c289886304da21441fb88450676180c38b8999145211a440247b9876e1a8a3d0c7a116c11a8e0aa81450d451e8620183fd10721e841fe840507e606745c58851151a261c281826d0c060cec42687ad8e4228a44cc8c5d0f530f1c22488048f430ff442889870f17144c424474590da100c57f89bb0a06143428988630ad22c34136842d06d10076296801c8e2f11544b784490aba301a06fc52301bd1bbe22a844915a11ac650488388a67011c2ff8a7f080e1c5c109436993922e6a023c369112e191432186470be217fc214839b008e05b40b785330efa2a3451487f68a670fc43eb87870db61e92023c0470852197c2ff86430c8a225c30f839a808f10a402386430c8a225c1cd865f0be217fc29986b10ef914ce44b83818a1a261a023c429112e190c322839b0702197c1b486470c5e1d14023819d084605cc01189570dd5011e30386ef049e0b1c1f887ff0f0e05c414882930cde19b418484150a662f645944015808e00520dfc047037d10be023842e891b011c2464215808e0852277c04709dd1e0e02389228a97011c2a545b1808e16c220bc047082d177602385dc8d77011c35d4781808e2b72356c0470d59001602380048ed7011c5b143a7808e0e9a0c0c04703011d3602388bc86d7011c1b54445808e1112347c0470d1d1a7e023869e8d3b011c34e4699808e1a62026c04700991b3e02386ce8d37011c34d402b808e00aa3a2c8970c8619141cd865f06d217c42ff8b8b07e21ac43c346ef87e21f5a214c6430c8a10a40ce82af0dde3172391c3b109491bbe5c584468853197c44b85f10bfe10a419c8c5509b91b9600581728d630ce46004541831e1ed2214c65f0c8a190c2f885ff001a003c57383271801109e02c8aa688470fc41cfc787151a21021cdcac1001a003c30243698cbe17c406343678842108a0d0c427085217f2039c6330e75012e0a2805e80930edc1ac4047903e011c1cd881a808f000c40f88f100e6012c4138723008e0684372882d076e01243c183670b360e7a1b3c23906ce1e82024c3b70342011c03988310a26012441a80cb0a8a269a1b3c073106223cc23e892110690d9622a84a484a71d0c51f404b8dde1c8c3018399067614944cc804b0d62115446b8a288097106421083e4809301cc129404786d20d9c1b2804b0092011c30585408e47068403986ef07321c5427e83b7094e009422486b1147e14b4460881f0d0a182c1cf4715876211542534705877a22b2377c82d0dcb01cc418836906ce0d940258049008e0e6463185150a1e1e0c58f882f085a05c436b87a08dab1464136896e80f712ac03d84a68d8b101c2dcc3b7094d0e761db85c880e70da41b383650096)) (q (ReplayFast.packedGroup 6 0x23ec15d80470bfe17b42fe84d90976199c07280e1150e24aa072ca8910d9038630480e1150e1f82070c609049e18f4275872d10221dc43d781bf12f607b433788e303820cc2008c2e105da0afc0c385590ca6175c15d86c70022288c21b80fa81030a1c0c58141035a0c72003c287000e240c0a0835303721c040408259015e03744b480910ece03841b7827681c321141f9871b0ab2182415f846b05c201843eb824f0c7a13ac420829301ca038407d8acf0cda07b431284e1078a1a6a1b7c1ad050e0c721a9c28702c2252c02d824185d61b2a0dcc09312060504143840b176a235402d894a800f156430482870a0606e40d8852b0a520314120840b01260d4c1ad83a9072a001c1b783bf0b521bea1dfc55902d61a2c15f82e1077e127c2a785590c120614315454f8c12153c3d385a987f6189224fc86310be2b343ee43bf954a218c2d4885e86df11ac1df836f07160d3c4dc43958ab20314205835b02a60ee4235830c83bb0a1c0ee4007850e0bb430e8277137202c41bc800686a7024c20585290a56140c193835302d60e542ac86090c4a06141fd88490a0a1e9a1cac15307c61292120c52b0a5220e4420883d072a0a1c2ac852b0a52054c35980af0e0205ac120439587f62832120c841107a14143d240078c3a0bb4003828714b60c74240815283bb241449a40fb88d609044828141050e127c20f81dd01f60e520d7c287035e00b42358276872b010c1ca88ce8d6700cc20680dc89a30ac4268430d850e0c745da805a80231b1c048863109d60042162c419090107c643087dd0f5628c4443418587f621320aec86910d6260c0f4884112da1d4c049815d0f92000c0088257030a262431341858812131c3d48491130a031a0aec1f105820574162875282bb07c4127895905822aec3c8872d128207a44208003012e248c3b8815d04ca24dc184830d03ca0134359818502da12fa0f8c1e9108221a443589830fc2191c38481f10b39262613584bf140e1224392c20b188507c6434886b03d221044c181f110be1ea44c241f1931221a4435895903a207a442089830006131c55786270a0609ac0f887c90a36063c392857f06e20eb419b829506c60f2401980988e4b0c0c29b850087bb0dc41d684a516a6129a0f8c4c7000607a4420886910d6260c4ac862704d6140c3148aaf03a2180442683fd03e21d4c43680930066148c00887250fea0f7429b8363075a15fa4c4c869055621aa4acc95912fd260e504884c90d321a44bfc75312db000c314896787fa21324abc1510286017a434c1e91082025c0f48841000621a43e4895903a2259c3c889570c060cec3138b8b0a0609b439a86e50a8a221c4be87e110da0bdc63080d10655259e0f48841050e258442f8a3112421a44443886d031e1f8417b80e692c327bc062843292b307a442088838f5e24340f488411106255e001826b0c4d25361e4832a90d321a41828653057b074415e49498772017a4a2c0f902ad24fe2ef867f0d06223445f820712a124ae22d844b160124a60a883b900490da61dc84a48367000c0d9836890d321a4426488382de248a434ca090f5e183413086290c4e0fcc1fb83fd10821d4c441886d10d224ac281879104d6143430187a9067609b41af892909b924ae3d7860d0c520fdc42083fd121a1d4a434c50300661e44135850d0c061ea419d849109ba21a4494c16f194e0ca2491c0930021245e28180ab097d244e4d584ff01520c2418581e500d21aea486c09317a1220e3d7860d059a252444c83e7141e130c494886a83e30b3461c87530c1a07c43ba862907ee220a0f8c72d12820b343068b61135602a41f384ff0cde19c4186863909c607c455f4907876e12b247fc39911af0edc25248cf86e20ec425681210909231e35184ac910b0fdc4a14847876e16fa395cbcd0e7d16264a585888dcf054c18e415b8506063c0ad451d8a3a1ee226ac3b70292103425244cd89aa211c3d984cd108a1c5c3ca872b02d61b9a423c55709a91336001844112361334313472b800618a404987570ba70ff442844d5934e144c3ca8503195a21b400186570cba18a42e9843d07e613541db8851065e1cac1b1483f93ae189a41ac44b180d20c629583b706c5208e0c68944903714840c786f88e5700cc1fe875688471434289842310c5167630084070ccd108e44b85ff1692008c3b9844b118e301a110cb4304421a6c10882c9061108760ce8c410b6213a442240158fae000c10e80151082108c422859d0d8328b43c3459d8a46005464787490b3a0afc16087bf050e12244dc8bc48b3b210400186270a1e167441e442390821f5c21182c70c7a1b0416287bf0e561f3e650883c8e57000c4428540858b000c16246c180ca0b1c2cec17110e21e92219c72b015e1f3a08ec8f110710056358871b0ffe04744218433108a12e424687bf0b3a323c00a87a5106a11e4360881b0c920ec44004015833a000c38d87ff002a05ec2748b829037211c41188348d8312e43688333107e0afc1de8abb10621e9442385c48b3b1e1c1618867031e0a1c2fc859d0d8110ce08e88430c6e168c18280030e361ffc3f482c70f0e12343df866d0b0e10cc2a08c7e823b0c14329811d108a1fa440d878711621484463c3b70515047629184b90c8219fc23c885b023922e62958048904711f4447421d9716) (ReplayFast.packedGroup 6 0x19a425e8c1f044a163c03987990c8e0c14008879709a61eac4938940897b01cc3cc87af0c8e124c2d58777155e24ba1c3c58f0a860a6434042b58f521e9210ac3b7004901ce008879700e61ec43ce8707091901ce0088797058201cc622875b042a0c2c09b8394842b00443cb80730c1a243c3d2407389a201cc3d982150f5e219415a87a506bf18cc03242b5842a1ebc00887970582088e185812511fd085603987b3097a00443cb89410b4a156a039c2230f4a01cc206830504461e9431984bd056a00443cb82c1051e1c1c1858125095611b43d386730202237410a4223897a0ad4111877700221e5c4a0850f0f560e6441742b58c821ebc1c387ab056a2b1423c84db06be1e9226dc0df0a0e00443cb860d0f4e13661fb862a856b1ebc320828f060a16743d282b509aa01ca268c28f060a117c15a44bd80220e8c3cb425b897a096c2fe449f8b2608221a9c46d095100460088b6085d710b40d94277808e06f2008ca75002100ee28a877680231e9401d83530f6600443bb8a8d000609da008c7b300220b843cc863d057e077427582eb0f5d07760c7851f03b90d4e01d87b300220c1424f84d10f620d4c00388ed05060ac439d8c2d009610d448244d38c022194292833b08c2113c4cc8abc89a3127c01d87b309a20d4c008830511da1ebc003873b0a8a30b41ce43538f4a000c01d849f04ef09dc3d7420d8a26143410687aa84ef1ddc31383530f6622641f985030eee2e2c13b87ac89a300ec4be87b2893f00ec3d980030022189c54688d90a1e1ddc28d818f0f560a0c0568278807700ec00880070f0900ee01d87af18da1dda243c05b00950f1600188a107c900ee3d283c5007511c6440887d09590f5e3a185c4807700442388abd07ae168c1768003060a121c3d5849f066624545c586290eee0fcc00388ed050621fc01d449f800617c44688596890f0044557872f0be2219c2d5877688e319245de43d780220bb400185e10c060ccc44487aa878b004430e82ed0006192c341847904ef23c43d342258c022b1455e813588c2199a008c3c5085a09dc3d280110e7608943d781350f5621943d88441086e13543ad43c584ee1e9453a896484ef08943d781350f5609dc3d8858510ca11842278abd097624c21d0c6030a4a0cec2058805133212441e38597157909de3298c7d00221cec04b875a802308943d781350f56004400186330f4a067431386291716140c1f984050f5908960018a2d002104d62d5801180222d82082c64d0665004600883890e75004609a8777050e00440c38225020a1eca112c79b0eee00440c388e707e21e92082c58b0dc100463bb83a10f5614a41d087ab0eee0a1c09a8105002202bc1df401192ba004413b41058eee0a1c1d087ab026a095411287b301761e6c44d816d0f5e1b8408280930f490efe0b686e087431ddc143813504aa1e6c0198aaf031e147c2448725037504d63bb879b026a1e941f887b3077e01cc01683f700660e8431643bf826a1e943bb8073005a1e6c1f887b30c3a1eac21980c511f2282420643a18a1e141c3d780e1048a1ff209ac13516aa1cea1cac0970e750e261fe87a686df11b4238835f880e0e642dc43538a261eaa0dec5ff03790d4618186f4867f060c19043318ac6312a186c0a5064106fe22789a28077165443e804b115a19f44254039807600e412881be85eb0eec1eb42eb89be11aa025c2eb00960c72175c155063909ce1cc84a484df11ec25641e789820cb20eec28305d611ac02d8a108343068421541b984722dd20d8c52b019d06be23c81ad889612b207dc4fd10b90396281850d10ba2a82070c18f0a360a1c361888d0bf209dc28881e6819f00cc2068852805b038442480cf065e24440d68257030e03943d3802d050e18745f580e11092001c3f785470982213428780fa835b03840d6817783a205da0d6c0cf065e0384424802d0c3a0a1c3d381ad04b20f6c361818f046e12cc0d78391071206c42e48a0709a506be049833e835b0c9c067cca5019d03ee280858716ad039601682870c3a0f6c1d040cf805a033c07286c2819f03ec426803301c2212414380cf031e20941b183f31389033e01980c5019e0d7a07dc02d050e039436187fb115203140c740e584b2095c37d40e1805a10cc0b680c501c2213407288a90d86096437d40e5805a187421980c511f214a447b83510d86091426d85c881c300b430e8433018a23e4067c3f3151100b600387ef10a2034c0168961109100b64288b03000e1fbc4288607005a23bc0ae402d800e1fbc42880d3050e00cc01687d915b6318c0928507176a1dba016c02d0162095400387ef050e2bd40678187044a2144070876f086605743ea884881c32abc070402d850e257c4ae88510c0e2bd448582f500be00b424380dd050e257c581885081c305b442440d387e220e2008c2f500bd001e00380cf035d001e00882870482016c0dd800701c20ffc06940e181c207740578007079e02740a9830d08d603f41b440e187e60044143824100b606ec069c5030ab202063048624802302040088559018a061c057832703620d7a040c0d300230204143818b028203741f980070ab2182400880e102e20abc264886081c3001c1e78187050e062c0a080dd01020044268809d011611ac030827304de0b8417682bf07e606b40d885590c12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a40e0875312c60cec0e9421d8c1e03a20e9c3f3018a21fc45c41c198ae03a20cfc56d002105fe40685fc82cb212452787c0827b0edc1d0410d8c021184496403d8d3a1abc09e4039830606742818513085e00e4550803d10c628241db810d0fe61a8c0b2842d191205ce22d828b0896222a0b2ca09076e11d447f84ad0e9e173c620410d8a2600e401e8863033e22ea053c35f188101b6291806c807b00e4550817b0306140c42e85f10a461be4217819d021a31044a183f307f60edc2cd833301be079c46084a508f211540064039885e145401e81830a0600e405388851081029e0ae80a7042221b2053c26d12de139c14e403d830610bc281817b033a029c01e821d1412134201ec18304da05ec281885d007a1f0c21740a7830609b40bd850310ba00e4217819d12aa1344053810d0fb61e843a4410d910a10ba053c1830a0609b40bd885d007b09842344039830609b42178515033e140c00c8173102221ac11e8841007a05743fb80a70a8a161415282b10fc200e43ba40a787ee011c2ff82eb0ccd00f60c184470a2a21b4281826d02f6148c27b858d1602103c2c884f3068210bc11e884107ee0f0402385ff102218340cf817f003209840ae87f7055e059423f80110a8a0a7403083eb146607540e9810d014e0704002803d0e9908f6136896f15f625542334173847a060c281842f033a05cc50484d1084718cc421441b889a106a0b9c18304da05ec281885d085e14540ce86eb02e60cec3a28844847b060c136817b0a062174217819d096e1bac19d8173108a31bc211417390ca111c2b48a09076e134c22585c90fbe003c11e8172896f1d544378a0909a2210c1fb8843096e292423a44b790860fc43fc442f8a2a144c281818302f610bc428878b109a12dc42786231072111c2b4826d10ca10b406987ef03660fcc1ff83b70d461f4a25bc1830a2a05ec4268513085e214425b874b0c1a140c10888390c520ffc31f44b782f6060c2898515085e1e8223ac3b70d2500e616b803887d31b3c366868f096e19d436f894707d211d201cc03903a9134e1db801c89a30e643d642b3856600420b7c16f002112f6007800d065105960b28666854f0a9c008443b8c661d3a217c84909d221320d2cb7f085e18d421d876a800300040d2448b8e9618cc41c43d387a6210a243c1dd0fd5114e3f387ca82e305c4008419b9296066a20dc41b08b61ad220dcb1508be1d921ecc47d00490a8614486e6815b012c15086828147150428d818f015a028a1dfc30b061e0b2c2ee43a192ae00921cac25105ae25ea1c4c47d090d0cc611e8010855311844fe42a188fa016a12fc2a1002107e61548010837b07e434041658836011c15283310a4606f40b2825e86630abc00885190dfe0cbc152844f0896114c2168ba50662200c38f87c110a21da441c82d70072130c1ec848b01e50cc6504844a856b0ad450480d2856b2114521885083b714942ff8047081a0edc33385c90b7e112c22d81fb1582255c2c7828b004a076c63d8249018a033a156c2ad002107f650b81cb03fa13da13fc2af0a0a00420f7c2af002107262ce86430c8a0e6c44b412b825604e434c416192b61d6209fc6d10a4612e42e0874303dd01ce09f854a80231e9c00880728223109408d848081f70cec28c8734809321f425584a508fa252201dc5a311da317a008c1110f6600443cb80490f6200ec4a084d30f5e0cec32086010a0609fc28a86ff0a4609b43bb8331077e0f1c5a7403b80921ec408887b300761e6c3d58c630a0e143c33d87ae809304443d980490f56194c008879700761e6c3068179195a23b43d7852b0b42189c45685070c361d8425c81c880932d8408887b300221e5c306833b0c4e140c024842d0712240439d404987e620143d385f707921b841fd83bf02c201243bb80fb18da1eba088c1110f62318c281803b0f3609fc15a87ab0a1e1ebc25e82c9880e1ee447f42b586761bfc19884bd08cd09fe28585070f5e134c3d5411180221e5c4a081110f5600ec28182110a1614343d78777015623b439d8b71192a0e72108c26d0f450126281850b018a1ebc19d8399009104463d386531412318c263803b0f36140c28785070a261ebc3bb8243076e0e641ce86a319361b6447f403b96c200ec54987a50f4e0ff41ca403b8f4e00ec039ca430f4900ee3d380730f3200ec2f085f30c9e194455e8a0908aa29c41cc83e480771d6c3d3870700221e5c01d87ab06ee18344aa811106120c2c034812904fe0844489427f974e1aea088c0110f2e00ec3d5811106ee1ebc30682bf059a1ecc5d38777066604bc06281b10e7500ee3c282c9056a024c1d08c6304fe00ec3d742b58676180c25e82b500221e5c3068455157a12ec2688931132e1ebc516877689a310b40888c0d0f6112f625e8b60856b00443cb860d0c520ad425ec3fb0f4d0ad615a8b6088cf0e643d442b587e629d415a42c995261e92112c2c917610836165826682232a4c3d280110f2e083411280730f32191c088859d041a0aac3ad81330c02199c2278461157a2f844e3877682230834008879702220cc4112c3770f55044610685a306e20df422783c7022215fa106c0730f320aac3ad80110f2e08943d9820d092616ac233420d80221e5c11287b30f5e01cc3cc82ab0eb625041068466844b1ebc03987990c8e) (ReplayFast.packedGroup 6 0x236c42844e18066138234ec2a70ee90a8e1518774819f1a743ab8c95019d1a7606787170f2a1f3433dc00311e200b205ec2830179033e2d487cd0e2e1e5433d8433018a2ac42bd8527019d024604887748cf7218c33d85a88d3732842bd467b8cf61c5c3ca87cd00060a1c01686270c52236c281850f0a0e0fcc422857b0066101c1db87fd11fe129c41185d48d1f0aac3ba468b98b605c233dc67b0b5316a43ab467b90de1c5c3ca87cd000600b433d8863099a1dd404b88db108919ee38b87950f9a00b4437896102da21143a886c70ee9116622c87748ce70ac43ba42b385661dd2327c399055e235a0a6c14d0ee9191e283850f097215ea31fc5030a0e143c289857b077a12e42e3461b82aa212a30ac52b1031183e22a84ac8bdb25f4318866d113a10441b545dd83ce13122ebc3ad0949174e30e88a48b9f0ec464845af901a0a7a2d4c5d316c116860cf849109b90836054820c834b1e040d2458b87122b9a086c669183e04340fe4585857e2aea2c1cbdd06b115fe06b84a484b311e4573419b833606ea05fc00b04b202fa2bdc02b0f2107f600781fc87c70f8c5b445798bfe15d422d892c8aef1efc319873c887710ec41e41fd801a294a0e8c39107260f920dcc1d103f900460dc80108ae7074464e41f183a207c215cc1d1057115c644780108adb228c008442783a2109a2b3c1d10b5d15960e88c5c8ac3074437241c7838e00422acc7210021153e3c780108a97074462742b783a20ada16ac1d105a914fe6538010825f074409741cd83a207321fac3f5002114d646f80108a0329ac00844eb83a2285a272c6ed002113860e888fa807f00fc00841d783ae004211fc23f002108b61168010845708ac008404383a2010a0f0c1e10021121e2b380108863159400843f983a2160a1f7c1d10afd08d611a801082eb07440ba404183a20102124c1d10491092e0e8824a839707440e543e98af200421e1c57b002105e60e88178839f07440e742bb83a20aea1e0c56100210e262b98010854315c4008423b8aee00420efc1df002107660ec8010846f08dc008423984720042056c23b0021009e0138b0a81431834286805c805700ac150875280570e24015815d0fee0a24050886b0782193417380ad030a0f0a056c5230e2202b21e1c15d0fee001c50a43c190da25f4631850309d61dc431888af10820e241088a31121a00421c4c15d0fee0e2443582a500550e26150875309d61dc41c48917072b151c420438985421d4c0ae87f7000e25043e442a180562424050886b09d61dc45c882a110da259c44c42a182ba1fdc1c4850083d70cec511897d085a151459b81c0814300ac0ae82a50fed00ae4c184f301421f2400384eb0056096404c402b89e602843e4802b03d60a846318487129a0702150c4f3000e13ac09d41eb89e602843e4838910da00ac2168407144621aa050c7e109d6094401584f312da1d4c1448153014221b4093c4e112e9028605088ab054102860a98409046a016c15d847d080e12aa015c8410a7e1bc4420853f14c613cc3a98289014221ac42087e10a7e0944275877100561834408884d07ee0f0447a83c30c5610c40f5886d1376148c3888127015907ae31e82d713da25d41ca894703d6057c05484cb0a6a0fa2093c313115502863f084eb0ee22a6c420402b908200ac1ff89430a7d00ae29f88410fc213ac3b8819d01421d4c201884d07822d6461c83f9025a049c1698b3d0055028642084f30a7e18340a982890d66213405083f707820c8427283ee8a8f1d44426453f90821f2427980070a2318cc3a9438985060bb45cf83890a7d121e14184bf090d13ae275897e8a03259c50a44eb89d60a24279c15d0fed13ae04b884118de13ac0ae87f7000e1f240a380fd05461f84359840d014225d44368049045e1b9a275c15d0fee001c3e48147057e26ac270c0a10d65137e2eb8010838b071400844db81260c9a055c5290155134e1fd87c082d705ac00844d18f6e00b43be44b7876e14942e4447f87ee0022234c44b08f216e2217c83d012e1db2114c04d0451103e146831c8353115458a40c1818206a21f5c80f04790ed6557887287472fb439b41dd81d21d0205ec1dd017908f61d18003047a1d4c313862918d2143c1f9874f105e29dc3a443a3885a101c5d5874885d718040df42af876e13f4351423d83c61d5c0748741047a0abc43282b1124908f61db823d05d60e8627e828a85d7101c3a482eb0e7214344ed874a85d708f42af81e30eae03a43a0829d84860e720f1c1e3053a08f41db88cc853b0bac2b7855f05be11e41d084710e8206bc32085710b460a7439e861d0cfe1a0c2ca807311290e862b7855f05be11e432085a3077a16d433f86850c3a22b439e829d0e810bae32081e3027e18242ce83a083c7190433481e30abe16743a5860b05d5078e32083a30a060ed406f860903c50ed633484790e960b7c305856f021a0baa1d1c4fd0c2a101c11e855f074319a4175c74905d6140c53b862a85d71d5c1db80cb119a29dc31585070e9e08f45a4429d81d21d5c3a9860d12e6157c2b782df0ad21d3c2a2864108f22a9406f41e38c560fcc2dc40ff84a20b0431b830b074601a414880ff03c61aea11ec44b08b60b7a10ec3b50021074e2af856f073507061cc880481d3226407481c107021ce20e0c21d0e9e)) (q (ReplayFast.packedGroup 6 0x3c006832703ce0ca445383b703621aac5ef835d106e08f2089c0210b460436283898505390086010810d0abe190c2ce800b019e08f4303805d162218aa086c021010200840868285000e054c158855f0c86167400583b7081a1a8c02c824111d60662086c55f0c8616744a080cb94721efa040c3b7074101b6257859c804307bc036819d0c5a0fcc010823d02a6009c22d8564804f0fcc46b402180422bfc013831911ad009e20388b0804301b4010800b019e181c040845b07620ac44ff886503de01ec1528775019608f4013862b07e60ff439184a7109221f418a831b08da05642e2863d0b0e164c10286170cea12cc13c870b05b60602065c45b08e90206007800d010218b423a83ec8103101c22f800d013901ee2f385f50ccd01b603689e508b60ec40058723094e0514242406d95ce090c1ce8021804215bc007800d07da01b403d8b8717bd01ee2b7800f001a0ca419682a10ad2229c0ba406d8ade003c006802107da0202010c56f0042216c0d1856f001e0034193832901020edc27e840d06b1008620384090c020dfa005c00b00f600842b780cb021a11e4355806d160a11d411e410d819601ec2388705021901b632085a31586141c03640cb8cca0086320859d0016008421682151161008603d847500f619042ce81e300420edc065847108fa1d0c2e4839d0a0603d657f878681970edc03d811310fa06bc010800b08b60a74573404982c622c2010c1e30c8216741db80cb0106012441c83fd004101261db807b0226032c0ce86410b3a194c02483f301ea091c2e48503037a115c55c41bd80f6002c238816393b61bc207ac07b10fa06bc005864100be11f42e9847108b60024568404980f60edc089804901e9044e1198a9081eb017c43e83d8809301ec1db800b00a6091c02485c90de2140c4ed407b8c8203d4089859d02c6116c2bc83b113fe1c8c03d86ed037a045425c895700be03140f1843b15ae142458e416382c6190408980f50016003c00681fd064e0ca414a847d052e24b42ef83b705310a5e005816301ea07f4006800f064e0ca414a847d092a19040898297053318ec0dec595037a171214bc295092a002c089816308fa2b0430e85230cf22b442e2857111e6172c57342958016058c32081130b3a200403d842d042b13b4378407b822603d4320807a82c7044c07a864108f2112c03dc4ab00f624fc496411382c6044a0ffc00f001a07f457383290361058e2b780f50016058c36285b9089622c40d1c00f001a10820b1c479001e0034355832b07ee0a54400411382261c3c2b7856901ea002c234888a822715bc005864101be11e4007800d065a0ca40d140f5801603d423c81130ade054620681fc8227190407a8457161a126c1f9859d081a10ec38780ca81eb0edc07a410d8c821a0c34285df0b6a24b207ac3f3001603d425681af085a116c20386f10d0e200207ac3f30c8203d434186850b2a1874092895703c618cc1cc883916b215da07ac16301ea002c086840902a222c4256410d81ea0fcc00586410226043404d88b105ee2c3425687bf0876230431f8b86822703d4029864101be002c2a285690ade0a840fe81af00e622f40898aa50875044e14d871881eb002c32088bf02c6026c203859d081212b42b7811302ae03d438c81fc82c718cc0b141d78a0e2e1a0b1c40d0479002e320858f0abe002c33f85df125a058c25081d682c7163c005868502c6186c45641638abe163c320800b0cfe1a142f585430532307430e89510429026e00a87ec801719042af858f08fa07fc2e2829700be01d40058457013620ac2a180c509760d6a04dc09b08fa163c2af81ff0b8a190414b88cd00be01d400584570a460314292835a813711f42c7855f03fe19042b8868102c60ada005c58f0abe07fc2e2847d0c821d0c2b8859d125a178c2ef85430d020e1c15b88bd0016135404d41ff88fa157c3208495077a24b402f85e30bbe07fa0ebc6410abe171414b867f0d0a17ac2a1829903ae058c0e5435b87c60d6a378c44b08b61aaa376c56f08b6171439189ff037a1752372c00314f11b8600187ef11b61fb2210c3f70df5106e5b587f884b303c420d42238e861b9a053c50f0a0e15ec111851b014e1e4c12c80cf10e60f765e9877a84b3029c4908792837f112457340a78446143c2bd83b70a0e140c18284c70516096433480a70fbe1804257839907ba129c3c4839b084206fc1808899064e0ff404987388447143c2bd83b70a0e140c18284c70ef21b94370828b04b2029c3ef822284b3033c44b813f04b2037a372c2bf059a0b0406781050ef51b863c9850f0af6141c184820b0b362484067459b876e166a2eccba10b39132e45980ce87ab176426583d484b315bc12c46df879e03c4263809d0d9b002c0bb46cb898e033c1e7835f14751b1e0ce81788d872aac3fc46bb982e208235ac8e1109d1abe0a487748d47129460c80248b9b2adc19e45a9887a0cf2277c775099b227c54084ef05961e0a156c2ad0ee911962a98170819f033c2d4438f8c02199c2a28464819f033c38b8794819f000c06785cd10c5033e067886f099a1dd400187bb0c51033e40b86af033a15ec3518863019e0984001883f0c52140c28383f300660edc418828b071e129c252811512ae23cc34b438f871e20d2357c9e30d47000c2e6c5cd108a) (ReplayFast.packedGroup 6 0x33a097c12f195a0572097c21916c20ff432b862f0c6218dc06783330fb20afc17b89790f81035e28986530c8e166c11c88f301ae04ba0e9c5f513d5073e636885e8393073c0e487dd10921d4415141cf83921f741e787f3021a041454c80cf128219342868aa10666166c11f88be83931c9c40581c9091a1fca0e4cc6d0c6e2ccc18280b710be000c23a874f1092068c02e410592822a841308abb12820afc1608c2b0a1a04143ee41c5821a20f40e2886100160ac41ff8775087225920e2c43b107a2244086883d06be02dc23a41bd82661dd20d7c593040613e20d1c0390619065e1dd89528323113c43240d3832e150a036c5030a1a144c28a819100da034c136833b12de047423381a30dd62fd20d1c46710d62824311411d930a309c43540d38a06033c2868191042201b606986e1019e143428a811d034601b416780ce80db033c2868515023a068c06981af055e0edc25283f300d906be05b842d001613b442741a390820edc15781a3160612920d1c00b14ae210a08ec0cf0c0e047451a80ce83231454289850d01a6033c0ce87f30322068c6428c408347033c42f800b10c20abc52b88fe8323033c289860701f723c442440d3819e143428985150c0e034c0d780fb10be064443088f1001506460678b4b019e202c42f8305021a0e641db81910fba068c0db833d0f421d3a0dbc6310c0e295c16a865714462db41c281f308da306c25441a390be0edc18280cf021a0e64318880b0c0e0a9c3ba87a114ae195c5118b6d01d217b41b582bf0cd611b42548957032a08b40e2849e8323033c40581818db60b1c30381a281f7145418284f3019e034c0c081910a1a180c07d8c271412119a0d9c2590ee9060606783050302033c28681b2836b095463b41b38c062dc407d41af819e034c0d787a101d2282428a850d060a140c0c0830509e6067420487ac835f034c06785150a26217c6158a090016218440586071576068e2f68a2281a7033c28a85130a1a140c426884904da068c42780d3067625bc2a281af0c0626642b586ab08ce2264646887b08a21dd20d7c33b0bca28a41e389990d55068e067850d0a26212428a83050c4606020c8c30503030fc42d84177860214c2084c2d712ea27b408481ed0ab6130c1f384e3082905d63018455130105ce0ca84f682cf129c1d6837f1001058e4178788827720140b783c90df5043e0b5878c81f318a431383fd0a1e212206bc47d05fe1a1204fc0c5036102662c985c0803f073c104400b8132002c00f809e81ab100c5884099856201e2010c6df0f0d007e010844b08ea01e2005c0790042112c23a83990042112c432864500f2002c0678607047a0ac41e3860106fa10d41db88ff02760264253814502aa0c6418a82af01120d141b3801f008a058c315838f012f0ff4424407981f2008404b837103920a8403c844b10ca043c11e809306f223fc06b80d5024a050c4e688fd0f1a1de40538940821f002c06780f900f2043c44c814987fa1f02087c85916c103e60108645012e0f1c22588650fe60e3c28981670ef9025e03c80210896219400580cf021a043c032835f01761efc1668c39091501e600580cf16060084225886506e2025c05d807903920a8447f80f9027605da03cc0970016033c010844b10ca01e41db84a708da14bc303835f08061fbc5828503172e160a066c5030a0e1a5a04bc00b0042112c432823d019a025c0b940cd8042052423d823d0016112c4328645076e1a8c4ab81730126176417980cd01ae06441bc41738346033a03cc3b700f20084225886506e207240b984fd0b910526010844b0b71020629083b7036200cc2e384f5037501e60058021089621940a4808100f2082c0c087ed080605d41db826f11e50606067835f002a0aac0c041498042112c03c88fe810301e4010844b11fe002c0678021089621940d140799182002c06780210896219403c80bb12ae052411681f5117a020420481a3821a0194087c6cb0fd90206010844b0c8a203414f84250b7101e6010844b0c8a020403c810f022a129c21585bd0bca199a03cc079128905d63f98b0f0ef902061f9800b00db226406740218016033c01081d300da008400580cf010205d43f487ed01361e1c1ce80650556082c0c0c8b70ee905d601080810016033c365810c810305d4010800b019e219404087de82eb002c067802102ea21942b4845f080e1f7c3ba818107e22e2c3c384b7036a05b40db837b041608c445b823d081a255c60b41818ad2002c06788650fbe12ec203842d0fda076c11e8403036505d6010817506e6157c0e48173801605cc06741758016033c010839b0ade01b40b9caaf021b1fcc1af883c80430084281800b0b4604340b181730a0e143408989850f0e0edc2ff870d13320cbc49e41738042043428181730bfe07bc2148773010215920b9c10d004205d422d81730a26020457341738a060edc0b94175821a00840b18c410a06002c2d18175130a01ec1db82af010211d425685c91116233c424823d08da121408f831713fe1f9c13d87c482eb043401081631882140c0058513076e0abc0408475095a2b9c4678789047a11b4242811f0ade27fc2e4807b062e09ec3f3877882c7140c20388650592044e283850d0f19043601085a3021a044c01085030591044e0108503022609d414e856f10b6))) (q (q (ReplayFast.packedGroup 6 0xb72187c3b900fd0c36168805e860302443b1414b82960bcc25640df80be0314479852b01be22a2113c8f3044d0bfe1e0857085fb0a9c16d42fb876e23fc29584a7022a04e447989f714e10af614c85be81e303c415e42f981e222f20abc0f102ad0276078809c808703c4021404181e20102076c0f101d903ae07880ea81df03c4077414b82961dd217bc45d0ee90bce2268774807f00fc3ba40fd81fa1dd20a3c1470ee90bc62318774812b02543ba42ef8cd2120a02bc66900ad0bb63348484819f1a2406742e78cfe033a16ec683019d0b6e34080ce85ab1a1406742d188fa033a167c58d019d0b2e17c80ce85930bec06742bb85e2033a15cc2ef019d0ade17e80ce856b0bfc06742b18b22033a155c2e7019d0aa617680ce854f1654067429b8b1e033a14cc4b9019d0a5e33b80ce852b19f4067427b85ee033a137c523019d09ae32580ce84d3192406742658c3a033a12ec64d019d09663038624848b0b74597424187fa2e1a11fc6030b41089629287ac8443008c403420d8c320832053c513014d04f6206813c80cf00ac03342198a3620ca10bc5ff0ee5085630389c2842307bc0dd42098ca21a32101c60105510396122861480db039403641f5881a24a200ec0230039021e25d8086823b131c08e41f3850a09020f6c51b103507962af834283b700ac13541d586be00520dec3f1002906ee00a87ec8093101c02441a5800612fc0bfc3fd0c55018e44f8079043e21c40ea830f0596018c0d286ac82c7093400182c10c6e24744b5888704ce104c2a883a680e701cc3ba415d88aa07f203cc00300f218a209cc479019d01e603c8633002a02ec18283f3080a0ff40ba815d027205fc09d855318da09c40b1801482ff119c19d8407100a0d3c2fb85fb018e14cc2b185750736033a09fc89902770ff4427407980f2035e04b8b6080f32d841fe840501ae0c14650815d00f2213a09cc467026a04ec22a826903f904de22481fc826b0fa421881fc825704ac09a8139026e2d8209cc135054232844ac413787fa0e9209acc950b3904ae095844f000604d411d82a112321d3a09ac0e9019e1804496412b8c0204ac0fe83c3026904ae24380030b3a289c1f54001800201b44a04001800225042898ade80030934306826109d205ec2ac8217061e04dc09c8b210442282434a86a50001038623d805e81bf0ec435440a381e20aea00cc60306e6165a00bc01700320c84385409b98de0052045c607103901964d8826503ca04aa00ac6b1060a019400a8ab1192613cc04f874880d70db43df4065802a2e2c3c34015860a022c27980a300d6005400185ff1086019406787ff0e3631b4314878702d603543a481bd01be1efa045c0a30a3201ac0708065019e067c09f406b8146005404587870bfe01940678c930e9210cc3df824d0a32000c42180e10a461ffc38d830510721ac404d84f30ace05fc3da8587041a154c266830f041e01ac2d6417f8312037e25184ee81370ccc1db882d01bd022e0708065019e0c1463684f30b0a0cca00ac305013601940678523014609b40708305002a13cc514808b100220341b380de8117019406780a3060a005427987330a32022c403401580061b04051851901c209b403280cf0a46076c0f6880103761fd438083cb02fe00520f6c0a302e2028c03280cf0572022e051851900ca033c291858d0fea1c042a087bf0ffe1c6c421848d0fae0974045835083b7028c28c861f06720e34649874900660d8c358840c837701940678523014606ec13680e1002a20342fe83cb0e2506ee03280cf0b1a028c13680e10a460c1427a81890e02076c40083cb0375076e28c861f06720e345ca41bb8bfa097404d40e180ca033c32680a3008e210c324864b10021f5c2f084e70c3d028e051883d060a1f3c27980e1188222d40dd83ab108506ee03280cf0dee00544a082f70f7d038641e8aaf01c21efc05181bb19261d2441e88430aae183418287cf09e6207c197862900660fcc358883083770c143e784f300ca033c25c86410dee005436888bf11e61852070c3050f9e13cc41e8065019e18741da80148147028c6208c62814720f4051874901c206ec2838065019e0c144a087bf0b32026a070c0a30e92038441e41bd8a460a1c0c783db037705ac38040e180ca033c019851f037a1efc143818f01c208dc0dd41bd860a06f41bb84f2837b019406782390d62166a051c1db108607e400a4065837a028c03281db81ae20f2051c0a30c0e035431440a381d2261c0de8631060a076c279866900da1e1c3ff84c703c61efc01682870c0e282404f80a283c718c430382cd0cb217b43188607059a19b412684ff044a138c23741db8c0e189c0de86310c0e1454285878708661efc16688bb0b4a19b20dec1bd1086076c3eb8669060a07e42b382b5001506f64218607060a261c0de883d00ca143c05d84f30016280c31441bd9086261c42b878703b61f5c18281bd001613cc28588bb0f7e10cc11e868b0d1d06f642181db0fae0aac0de830e83b70c14147809a82eb180c233839906760edc2928a69133212f42cb85f702e904be0018637049e0c8a06bc0d716c20ff440140d780060c1464a8b6107fa04bc2a285570aaa15342a484f3076e189c28185130a0e1e2406b8239019e18c449c8a2303b60b442088af283b70edc2cd85c31662) (ReplayFast.packedGroup 6 0x143c279884f07f60edc045866d05d2161c40985c285d3030c1f9846d135e12a2087c33d03b90346303830501d2002c279810f0c4e0754005830500f20774049860503f212fc650821f060a01e40ee887111760afc06887c4821f0c1400584f3021e328436487dc821f0c1400584f303aa12bc174812b01262a34087860485d30c1400587d509e503a6174807901d10ba60ea8adf067a28241748b7b0f810ba65048607005a2e9c499428195de0c24005821f0af509d6061829c83eb030c01285c508320bb414a41a7898e05e209fc29b05a20f5a08dc7d1177d021600584c70186046c421813f053207543fc829d109e02143c9413f81860cb208dc00b018611542248b150a5a0cb2061c00b001e079c061811b027e077208dc1e70016003c0d385a3023a218406187f903aa232c3c9852b07320edc01983e306c5030e0058393034e079c58a85370b4604740078607038a1e4c0618459108627d40058a4b10c1030e0d381e70016168c08e886107262c5429b81c50f26144c31680c302761d52061c1e70016069c1fa80a30016069c1c98a5107320edc0a9802503ce2c5429e853b0b4604744308545018607d43a1809302361d7414f41f5834e079c005839314a20e641db85a3023a21842a281f5147d030e17180c303eb2a9427e41e7801e15142168654834f069c2068419076e00940a98449001e002c0de841a834f0bcc2248bc082a303a43198014801f002c00782a702a21064224813d03ce2c620a8c00f0b6e14dc2d983b70726054451f400f801e112420e84cb034e07d45bc81ba83eb003c224841d0996106416a81a7076e002c0e280db0576072c012874303ea171c281835704ea078403f41a78c12031424581b1143e189a007c545085a002c007865d109d05ee16a82d10e85003e14083b7001e0bbc2e3817b048e1d0c0e582d105a905ee1e0853b062e05ec28682e882f70edc2e3820b0a720f0429d826f09ee0b6c0bd82bf034e144c55d87f2862f182c18b81170f1a1df40538626862f0edc2e3860b018a0c5c0d881130c4d0c5e30583b7062e089c16882d5118200941f98399099210ea18bc60b022605fc39c42ef8a060ba63058626820b1f1408287f28517099415b82da81b721f415c80da84eb09d415580a30c5a116406a83f70e9109d618e82db04ca0a32007c28107261514216888b001e140c00589b51629003e007800d064e12f41db827485030edc1c9855d0a4a12f4007800d064e09d60a8835884e3099419140db892e036c43e425984de0b6a0f3c54504e1079600582ab0396028c1de81e109ad072e15d82b900bd071629583b7118506e6206803307c620c208bc52104de0b9c16d84950242209a020c07b099609bc02040db854e0b5206cc26b04d2222a04cc26505cd015e23582e906260ef402b85c68113099415482dc810b144c4ed407b84de17c41358269008312f42624035803e09bc44b829900430b6c15d874305720d0c02f401f89fa0a940f78673013221940108c59003e01ec02088c5006901ee27e851b0ba201ec25e800d0bb901ee18181b903c900d60058041006a190c333860106b500d601a80da8083002c2af800d001e282437d401f804207bc15284fd06fa01043a183430b8e017c00f807b032e13e40bd808480f70d6c005401f832a1744174801e8083002c020811f022e1c641ad80b100f50106028800b01120f1c020846b06b5022602c86450042026427e800b08e6010404480d90465065e1a4834d05d50366205814105d60d2c1a480dd062e171a044c645013211cc01084fd09f205ec152800b0c0e021428d84c50bf230944b9408580162d841fd84d313da1f62020c021013213f40058653010a01041ad851b098a17e46128ab8810b002c1ad851b16ba002c1ad8c2500f501060cb800a8043026401085b5075e14b4432867303de00d4366809c806b18043338645001a0dfc2058c72804314b404c867309fa002c020856f0cbe19842db802103960364042808907c231cc1ae800d172600d402882ee81130084339852d008215bc32f866101b212f41ba84f1078e0712042c37f078e31cc5c9808501120bbc0288473022a00d418e8361051a0dd427a828081b3072c01080410b6e198432f856f0b2614b404c88650ce607bc27e800b08160504021837f012620241e381e700be11cc18e80d906c213d41a841cb80420104330865f0ade19cc27e81cb04b2102c5d14259801608ce43f8b60839714b425e837509ea13c41e38581038b17f40448c728043002c010819780520d6a0b4c28909c1008604c88650ce607bc0e285ab004101ee61683ea808314b404c867303de13f40058653032e01ec1a28041157218841ad40db90022b9c510888a8083180433385f30c8a29c41f280db06ba12f40208396813313f4005866506be0f7c230844f013205a4145834511161aac57383fb0a26096204cc233013105a61d4800b06be113c230842d03de0a940b481cb03ca1aac1b783fb091d05a6005835f089e1184260800f04ea14b40f285d102d22fc41ef800b14120ccc4a0435f885a002c1af8a9f10710d7e504800a86b7282441c8a630f810d46001862714120cca1a2c52113810d0e27e8818866701b43c4432f8fee002c3fc432d89fa211a195c0f70dc10c8e13d82da819f097413d80ce86430cf40dd431b88da)) (q (ReplayFast.packedGroup 6 0x31b442f801b00120aa40bd8265066203043a78aff107a0e641db834500da04e4153829b10fa222c08fc45511ad030614286e68013006c3c6800110c21f140e4883d073231b442f835f076e01b408f874f027a0024286818301820cfa09ec3b709fa0cb40f386a6823f0edc1cc800108ea0d5c224834b08aa04fc445406d8002218419885c503ce0f041c4811f094d006e3c6800110c21fcc03c874f003631b442f8c6302260b0420683b705320cb40f384a512ae07dc14585f100d90416168813c80371fcc3c680150002218440587270f8a133442f810500361f744a08113058208b40c041f188b223fa0f1c265029a0aa4141831d0486016c16882dd05aa071e2fa826910ea1faa0cac00110c228c44be4015832a1d3c64a874f00f21fcc0a6843b08b223fc00a412d848614841ad401580f21fcc00a80010259065619e8370825b0a8c0f8411183c6250201fc33d0135006e00081c710c1005600d80790e9e0cf400d803f0002218400a84370d3a24743ee403f803601e43a7833d003601e43a786af000221841828015021a1a743ee8637025a1f140ca81f918da217c01f80d907120ec425682d1052e15c201fc01b002a01e43a78305021a044434e87dd025a1f140fc8c6d10be099435782db05ba0a9c168805f09ca00fc40441f980f21d3c3c68a4300590656000899f10c10446182810d00f21d3c35781110fba04b43e282b5056e017c01f819510be1394404419580f21d3c00185a318da1e3411b8a070c4d04b6182810d002a0004430880b04c2058c0ca4111860a043400a80790e9e1abc000886105920b2c13d805f0f8a00fc0e4878d046e0ee420f401b855a1fca000c01b0fe604b4000865300d2225c03c874f03f21f14132821905f204cc12a827b04e20b744e6878d050e26e408884eb053d086600d87f3025a026c1e78079085e1d3a0fcc12d12860fec42441cf843e2d32096c00100361fcc03c874f0016217c09687c518c6140c550850b0f1a0a1c43882bf09122d7410c412d825a1e3400d87f30002002c42f865300d2225c03c874f1282140c285840d006606941b7883d0b3a15cc1f78a71071a0d8a0d2c26f059e2f9c16d412d8016073a093c38d0afd000600d87f3024e026c300865300d2225c096885f0926253c333846111160a6c000823918bd0006329801b0fe601a4096885f024e026c249894f112e1804333846111160a6c3c680010f8a099416d82e7056a0b12000cc51000104b60fc87dd0566006c3f9812700f21d3c515878d188a19ec3e241278566194c00d87f300d2225c03c874f06de20f42038409012616740fc84870786222c1e38139085612ac0a180ea823f04e4445401b95be0dcc15287dd0036047c06bc0d70e9d047e003828902a6049c3e2401b823e197c152867300160dcc1c2874f00361f14141808906a20aa4168884900b60694158804a80371f74005884900062c5c12783fd034a02944f48b5904de0afc169812d00360b721c2c11f0cca0dcc003828902a60e1441e8409012612ac1688c0b00b6072c18e438586e6054c1448673079e0dee019840d182e02721bac2ab05b50dce3c680030c4e2a840898034823f047c1b9864315be167208fc37b08760dd40a98385000e0a24331840d00661acc2558c17023e02e21c2c3750f1a002c42f883d14162a2a1bec5890b810dee1b986430cce10b441e84ed10910dce1b7883d0c020dcc44584610cce17cc4c68b6086e70dcc322837b0cce113c1ba437b8c020dd6637883c86e719142ce8371907a0dbe5058b6086cf04e404441f583ea12921b0c4ad03ce17121afcc5105310d7608882d486b70a642e38c31077a0d321a9c50d0c9d05ee550850d05820a640bd434590be0b7438a80d88613073413c41c78f8a202c393848c8303097414c826f038e132c16d888b05920602160c19d0a06044c1db82990b8d06563e2860d10be1c9c07f83450582243c628850306120edc14c8b248303087402f408b81161fcc001852d0c4e140c289877d0fde282400581950ff1022e001806900f207740c08ba7011614b43c489210782153a045c00303022e9c034862907e6189c281852d1412065438185030a5a168c1db808b032a1de405380ff038e1dea0cac3b712420f0411c85c28117140c001851b03da1be40538195038e255c5d4808b14ae0d4a0c0c00300d218a41f9862703aa168c40581e30f8a07b43c6878b14120edc19e81b70302071c3ee435782a600921a8c2a904ca0b6a1a6c26f0532072c03dc07b06150d2e061857c835311240d443498d7a1f8a1a2c9410f890c6e15f831a86670b346314323848e0c7218bc30b05b60c74158824a86170a6416d42ef97aa1882176c2a906390ba63c98861059a213c30582e90156136442142e9909e0b345828754859b091428788610a2a1e4c05588430a16213c1fb843312861f2a163c033081a0a240a98c1717f509164278bb90ea908366378842841732543aa415b812a1e7a068c24f049a1f8c0ad87ca80d303444308987058e1f8c03c87550a26141c3c98069057e0b343e58255091101a628987930a0e0c1428784f300f21d5442780330a061cc4303862914120edc1858309041601a43fe87cb041a19b4337858705d2170a106c24d0c72181c1068267048a0f9c02686f30ce10b1e3038305058e18f444c86270a06) (ReplayFast.packedGroup 6 0x2b429a822b05de02c40f9819904ae3092071c7790e720994154828502a603fa060c0a700de000428980c10e7a0aa4656875301c6051443e813101b60a9c1a882d50bc217cc1358269093a12641f282df072215c2071c00100de0aa465687530a260c1431683f301c60b540c7808909560a6c3a4826b08aa0b7a071c3f3027229dc1db8749094a047c08282de818301bc00080e3195a054c28980c10812041c16a84ab02be0a1404482ed0bea09a4056822b066213ec310415f8f920a6c37741078812054c16881390a6a0c7414287c9023e041c56840c182a60c140af818f0f7e210419880c0831f000c05b88a10955057e0a982d10a6a0c7414280ca81c7144c15582a9168e264431687c907e6038a053c179014d04de0a9840d0d2612ac1d68139162904be19e884281c70aec3a180e2814f01bc000812f0f2603e40a980a7026e057c4218409031e31440c0418f831e06a4255418f82722c5422a85d6830309bc13482cf05b5057e4fa8a4c826f03e40a987310c1a0c1415f82ab0576072c15c87e30a6a01844db89ab109e02a401e83b9005e1a4c643807e825f01bc000813701f61ce46568153081215ec19880e3023e04a416a84ab053606fa094c11f02722b9c083c10511fd038e0a982bb0252072a026c2d5095611542248c51059e2c02009c5e10be609a45808a7108aa0f12002c5130c1a0c1415f82ab0396018412681590c6e04bc149829104c613fc4d589b701c6041c0af804d000a08a435b81ab0386004c0c0413780de0c1400080fb0f0e1ce405b8cad08ea15ea098c1530d7d04a61de81f482470ee4349406d853201b4051411587720d92076c153050a0aa418e8265027a028c213825d04aa1a8408a8367015e03b208bc26f03960c5a085c2d1024503fe176853505a202c4085808880eb01d435d40a7855a01ba04bc53505a212aa037c001014e06dc19580790002029c0fc81f70eaa03fc39e806f04ca32841d586910056140c14c818f03da13dc1cc832d0bc617dc0e883f880df025c6568c630056141c0f6806e812f0674395828f026e00ac1cc80970a560edc11c8073054e171a07fc1f70eaa07e41e7832b02520cac0fb87550dfa07e4053819d00020ddc01580ff0e7e318c28381168253098400080170aae083c3f2865d0cae0c9440f8635070611141df869f026204a208bc25d076e09bc14c81e7002a045c17385d511fd06e60dc802a83f306ec37281f78002029c650802b155e062a0f3c2990a42171a0e4cb670d6504a60948698827f0edc09f839c8373297447741b7801606c6650802a832b18cc0dd418b876e0a6402c82268313143c1d541818a9212d20aec60b0c1a1342086c2990a9d037e6508000814f000407d80df0002043407d80a70ef9043607d877d021a000407d87890c1605742bd86270a06141c14c83b700b213942e3415d8c1623ba09bcc790e7d01be1cc83b700de1c5409b84a680df04e40ae806e82f7002c2528049023601541674157856a017a08ac26504ba01b413d8309053d01be47f83b7022a055c09c806f02f60a6c0fe8a7107120e5a0bdc2ff043a07f2082c29b05a2125417f405980b20412088c40d11ad043603c87388213144c1d540fb8b56000207cc23d0ea9037e3c9800b0d35029e05383aa812f0edc01284a505a204e417b80c303fe0a6c2b8406d84ba09c200ac25d05960bf2004c4fd068630c41a64001800603ec00a809700022184004810910be01b400a8097000e1d3c00180f8812f005403687f300f21d3c1438033012e06c4062851b031e1dbc5ae80b104f9025e04b81950011025e00a87f300f21d3c0048bd702190056004800110c200543c6809718da217c555883d1446261c2168352812f000443080090c620054001880b0fe6043403c8b8b130e0e643a78c6d0a062a844be8a2314ae2db41db8545036e0dac335846d0952050c4ab84e50fe101b6004800110c21f14036809701be0654084c97d0a8a0a72073c1b908e9025e00487c500da093400180df033a25044a18109012d037e00487c500da0004430878d039231b441e885f14ae0d4c4a0409784be1f72036c00110c2000c40587f30c4e044445d85a712f9002600a8001001201b404b87f3050602d4176823500b6028c168825d011102d61548283000e09940a2887d0316241405a8278812f01b400480150002218403c874f005a1d4441e8093012e037c42f81b1018a0a642e886e881bf000443080790e9e0a1c558818f13661f7406bc27b01cd025e036800900f21d3c0008861002a00b43a888e480db002400088610f8a01b43f9809701ae04b414e81c5076e079c29b82a707f221f406f80d985a212b206bc0030c4e12fc13780d70f8a025c03687f30012000400a8289119200cc20686b30146305c12e82ab05ba0b4405c409780da1fcc004800110c2025c14e81c503ce0f041c482a7111621f409c8906812f01b4004800310be318c5b08503097e0fcc04b80f90e9d025e3f98235051223242cf8033182e0624374406d80f21d3c004836f107a102403689410a0600cc0d88831066e03640628096827f079c2534097876e0a6415e811705f501b60008861002a202c39384cd10bd006e15889568013005400080030f1a006c0048265055231b40bd885f00da04f43a780970c5504f61428223014602c4350406d8f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x37c01582a1155e043200bc00517ea012c01380050002030404d8c63046600ac11c833d005a000c21e802b0a0e0a642818261049a32342a285490aaa170c1d4862907f6005c5a18b6f10061a7c3b586dd009a11da016c003141218a401684d2809b0c1c032404b899e0012024c26f061500f603c877c805f02543084027800a03ec499400580de001444b800b004e00ac0f7802f10fa0c540338505000100be013803d000a002c44b806f005e1674024831d00b608bc16882d505ba2154137404980de00140178407004e0004005802b0396047c4e2402f80de001401e8027005e00040f7800b0056225c0248313009500be0378027000a08f401e8001001600ac0a981ef112e00bc024c31d00b60b4407f402f80de001401e8027057608f40a980070391009e01e80050016225c0378027005e0994044835105a200dc001804916ee081402a887d00be047c315404980de001444b802f01120b441a8803d02a60bb40fd805f00fa01340378153000a01bc01e802f05da225c04482d106a207ec02f807d001600dc013862d07e612940248181018a05ea026c409080e1292017c06f000a225c0138001054a07bc0058037005e01342ce84070c0215cc5828061109a21f4282806785620962030c8970016029c06d404d805e0184002402f80de001444b802703de00f4005823d02a60c74213802f0812101c0498075094a02e402f80dd03f60d541a782da805f01bc01e8027000a08f40a9831d001600dc000889703de0134065811704fe019c420402780020014037803d00160afc15482bb03960ae418a8313006e009c005803700fe101c08f8b0502c9009e11e80270812101c04984a5017201dc06e4027854a19cc18280cb047a000c0ac802f13b6009a03fc0d5019609040b2404d800a08f40378155007a103403a403d800a002c44b806f000200f40158283009a0a94188831900fe167420386010ae6029e28289c504de06041f988d3071a129203fc06f000a00f4144823d00c3002c030404b80962c4a01ec0050016225c037803d050a0d4411e804d06320154030859d0a6e0fbc1c6827280c300dc5894055800a101c03780050552002c02a8181006e012202ac06f000a225c044849508ae002c02a80c5023500f614680050212013444b8001007a018416e403d8016225c137803d0a0a1f2201ec00b007a14142ce8ab30af501860848005001600dc026889705b601fc03080ca80ff002c204859d080e049c29b83ee80c30004002806f0212225c16d82d1001600dc026803d03020ac4024812300bd013600281ef00dd00f6005803d0a0a210201ec00b0a0a019a01bc0010a1e076a017c251017601843c388390e3629341f98267136e02a401e802f077201fc64384a4804f056400180bb00c21e2438f862d13560fcc4db802f077201fc2528037085a03cc080803c800b01bc002802705520a0c05a82ed0486016c16882d5038e0222013c00100de001401387cb01ea04a409880e3009a054c18e824300b600ac1688104809b1f2c0a6831d00b60b4402680a701f104c609480f5000201bc00280270f96183411a831d0096054c0128754825301bc002802701ea072c15d82bf022705543e5884f1872072407c40f5804e1f2c000806f000a0a24071c04d0ea9012e287804a809b04ec0268243138a00aa026c9c5170e012e07a802a804f038c002806f01be00ac121804b000a037c015806f063201bc1218001025a182407a862b04ea009a025c04d0095038e071806f039605540028113077a09d42564113800a06c400040e380de0aac08980a3022601bc0e58005052a04e415d82a905560afc0008129026200ac1de80e3043a0bfc575412980de0aa40008129037104c663c815882530aec02d81cb077a171410e82ff03ca0b7a08fc3f306d1044e0378005052a000408981c50055044e0c482ac82130c4403741058146097407fc2dd0a0a09ba053c40d01fa12aa026c2a7038900160028003014e1e4c0008513004b05fc4274005814e01bc0008005004a01343bc82a9195a15ec1db80ff05aa0a9c14c887d10761c3a07fc2d10e861e2407a8b04809b000403780ff020a013416a86910531013603782bb0e860132082c1890af503fe30682d10f120ff40c4857b0e8618ac07ac5030a0e0d6a012c0250009036e582884c804b0424000401382fe2132002c0a7017601bc00280130af60cc4012804d05aa0a9c14c829b10fa044c207808904d603d457383b10c1d013603782a903961de40aa83bd06c20a6408982410f11009603780130af61e2415680250ea21e1c1cc8128804b04e4168887d09320a9c2b882ff0b15004e000878907fa2832002c0a701820134037800501120004134826b0bc2144c57f862d07e6059c07f802501b6004c42040ff87160edc580404d800201bc05380c1009a126443e82d1161e0ff442682a7055e2acc2b8404d8006144c315813907e60ff406a884d11fe047c08286aa800b000405d806f000a03fc16a813110fa103c19887c90a262bfc526884107e60132098c2a70562041e62887c881ff02ec16881390a6a103c43e849917ca1f24153857105fe0e2456840058002001403740e3877a04e414a821d05fe2b42002c513055a18b40028148818332b400040a78002069c053806f01c6030407c87cb02a609941548285063a) (ReplayFast.packedGroup 6 0x14174416b858e000200cc019000105a60c8800082cf05d40004135826a000208ec11d0001059619a800082bf08fc000415d8b9e00020acca6f0001055e2488000829308ec0004143896e000209fc1c1000104f60f580008277096c000413184ee0002097c6d50001011e02380008253150400041278a3a0002090c4670001047e1128000803b0074000411b8442000208bc4330001021e0438000822724c4000410f888e0002086c7b5000104261368000820b1bfc0004101842e000207fc519000103f65cd800081f7240400040f58a7e0002063c0c7000103ce258800081d3305400040e795f20002072cbe10001038e613800081c305bc00040df90ca000206ecafb0001036e2ae800081a3158c00040cf82da0002066c525000103062b58000817b15d400040bb89ba000205cc0050a2d02d625d80008157067c00040a98a4e0002053c569000102562ff800081170ce4000408986760002042c52900010206301800080a709ac1b3404d8002180c1e381b4807b1564000403b817a000201bc0ab0001008e000860304d604e422483c70341007e0b88000802300041368023003209bc14c834d09ee014c5634005898e0006000801101d20012000c011099e007c0f78011141200dc00f800104be056401b801113f6213a01bc081000a00dc0dd810f000a30b4008403780220f3c04480850023004400f803700760ab40dd403b800a00ec00881d5003e140201dc0050022075401d8037003e1ef201dc081006f0004026803b00221e1c01e8c63006e039c161403b8076025401e403b81160014303800101f200ec289805c8077022c07c80a9014e15ec005803a8153007c01e808b01f2000421680a70af6002c19883b70f2615b429583f503c22bfc28380cd055e231c17a80e0814f022c07c8005042a0002045c0fb007a022c04ac01f09bd022e01e80010116141c01b803501ce1e4a045c01f007a022c4a08aa28117001c474403d800a00440ea81bb00022aac3ea832e802303ec0084029910e1dea008c0df01520c1401e857b003e001400080950a0e022c05a801109ca050c47f40118af602a40028305014e000404a8507011602d401e8399002200a419e40b5889211540ff40298af60edc3bf80010a0e140c00286070c62288c4be87e516da110c2a285c30b26255c01440a9814e02a43be403d814e1ce401e80a98af600441cc83b7000a000463185030a0e295c35340a78af6007c0538409006620c40b584da814f001405381dd00f2029c00281dd0b761fba053c57b003e08e400280110c62181c1cc81c50cb604fa04ac987000900462bd800b0f26007c1db852b0021022600f8c6f0422210a042c43714460012040c01f055901a61448033182e273a026c8cb0009007e06f801e8077247c427402d829a07c2014c17d0951007e01d802d003e0014303806901f20cbc0148037002500a607c8001034e0edc0058001053a14ac2a280c3154a193c4638029108611b4025c453109d00b601d801f000a01a4197802d02f200ac00382430512002c05186e7057e0b9408982e2803f00b402680050002181c025801f011202044448034810330b43aa401f8096007c04a404b800a181c01b8626803f00143038627000a000428185070a26007c0258792805b00ec363857b010200b4053800b01f21e4c00080850016001403487f901a202a432788428153002c40a80050002181c201805d082e0f5435a40a7805a0204002857b014e007c10540a7800a022664a81dc810315ec0028069005a022400587f90f26090c1448080811300b42bd8005012a022400f86b914c604ba04ac00500d2133a044c00715c901f628d813d05c2028a026cab70009012e1218168807700044908004802f03f423a40058002001401d804d002e01f421e825f123a056201dc0010b5600ec000804b0006005c0028aad0a0e01bc01b403b80961d540258017000201343c98007051208d4001830511de15ec0378aa50a8a00cc2c0803b0a56162203fc26f06060b3c27b407d809a0ab400b407785320cc4004404d80020014025804d0a260eac03ac62d07f6213a030c26f05320184051406f85321e4c121800880c309741ba404d809600046508017000200b42bd804d04ba0a64004824307ba1e4a026c0170af600b4010c29904de0082025c02d002e00d401b8001000a32840c2862c809312040e680ce807f1f9c427402d955e000200bc0170095009e4b8819a802f00fc00b80050002073c01380610465009e013807907d5009e013802b000a000401f8017033a00b444b89410a0e012415f8280807f001401f806f0e8210140268027000201d44e287f680eb1d0420288970b4601d40dd860105e2199c584870f078e148414c804901ca11cc113805f032e06ba03ac741112e01d43db8b5105320124072828b02ad01d63a084010fdd01be002803f00f2203a01fc33d007e009c0ce815d000a06ec1ff806f006e1892037c1bb000200fc0268027000a01bc3db8027050e099401f80330602061c12b8beb11f901be1ff819d02ba225c29581d704de0a6402480e505ce1fbc236812100de017a01fc03f000901be5b28341035d0136002804d0465019603c873c809b001402680170002018604d8bf50b52266a026c005009a015664a8740809b1fe41908a990009005e0138001002e)) (q (ReplayFast.packedGroup 6 0x1e4c4fa8a8a80930124020805d0a8d0106084829909fa0edc079801d008101760248751145a1e22024c0010376002402f403f800a003c011819d007e0124000818b163100fe011803f00021efc3a887c0807f067401f801f0882250448d8b7f16da1b5c21f80b9063e1b4c367403f807a00040dd812d10fa00ac00f894307e61b5c06a842d0e92048c18684aa800b003c0118005007e1f2c00088430f2606f43fc8a8d10d6213c1fb84ed0c5a10b40d184750ea900fe000803f15561efa01fc0010c6200fc1db80ff037a0cac511894300a310b41f986a6807f22bc02f4005800206f401180510f961fe40008843033a05ac00280f90056049c12183b70286030c256846d007d0146000800f0c62014445781ba80a301440158b81003d014628f802300fd003e000802300a2018c02e81bb0dca1abc00081bb0dca032414c8111001e0cb2064c4f318da000403d81ba80bb018c028800300460ab4182800100120324421879310d60b3410d805d0eaa035c04789d100c1035e09b812303960602064c009029a0c14000805f016e032463687c9109a0fdc3168039034613fc3a982bf081a1a4c0c084ab075a04e458040c9800201ec02fc05f0f0d023e17982f7036602dc40040638002023c0288023055a018c06480d382ea11d41db801d036503261828001019202dc23a8b8103d103263c38c6d0fb62102031c0510006008c0008063108603e43e5879300ba068c4274063860a03fc03180b7019214441db87090d4d0326636889908061ce2031c2a300c502ae546807b94861e22037c3b7066202ac2e44063800201bc3df4051833a008c03d805100c602a40c584f3000a00040dd8c65000206ec51d8a431006058c3ec4063833a02a434e818b09e6001400081bb00061b843af855316c20fdc38f880300c502a600080878dca06ea028c02300f600240438051054600ac15686e5000226cc3eb407b80f6024e000808f837a1b8203dc0010046021c151807b0aed021e0a6851f05121034040c033182e033c46a407b8a3e01ec015807f876e0a740618b030d4d01ee037819d000a01d63188b2b09bd01be00087d70e920b5c61c883880cf31bc3c38c531081002607f8299001203cc123834c80bf31b442040238006008a028c19d00de0126002802a807b09bc158805e8047243c010c0010d61006643c8001815205b400c80010112102c07f810f010e0bac2b240198032008400080f10679008600c80a9007a00842798c6d025e038409080f50dc5008600c803d09e601441994019804202a4011800100320cf4076816c8033008c01082a90032012443582cd00e90126011802102da01241548019015200a44c1401984de042414c84fd003201ea024c2a900020a14137810904aa013412e80d70d4202bc05880491809017e0c6810c8043008402f808e80c303fc03f402998da154c014405f8002028c19e402180c2023c01180210152017c19584f300ce024c3e54067800231b43bf87030ef2133419e405f81520424000826f0812020412e81530556060416e806705a2159408a805e80c3023c011800100c201443e587f901260d2455d80bb806e1e4a049c021019221aa010c26f021202a4040802080c3023c01180510f9618340bf800100c20cf2047c023011d020604083c7041204ec1bc408f803e09bc000810901fe1f1c070893a8047042409e851b0046024c054832b01761e4c36d87e3009a023c010c081021213f400c8020817702ec0b38b8109e502ee000812f0b52151432a40a9806e0002049c02302f200f4047c17109e50146000808901fe16a407d4023800204f414280070a3605e4177879300a2053c5fa840901261e7c12b819304f22a3443583bd048e07d2000c02307d601e41958023000207bc02381650ac220a2011c003011e02a40118739145a1d4c119816680471d5401180010252059414c825d0ea626cc39f40a9811e1d54000851b021204bc2a28135009a221c39f408f80f20cac0b68c95000200ec0118053055206040978167073215842b2854b071a31cc0a684a4804702a40bd402182361592000c0bb04de02040848001008e08cc11e859d017a034403c80f7054a19cc469813900460b7438c8119011d000601080010eaa04bc090811d000a213c1fe8a8a8043000405d887f025e0084166862c80431d5403c87f910d60474135802081930b344a040bb827a02a60088407010204bc0908399021e0196068837e802330b440740018ca604f405d8233000201943db801101a50296054802a8003000c0008011065601e44a0862918d20fcc08f4011819e25340b3813f07a200aa000c00300020044137810901fe1f1c1a080a518da2f6c31440a5800615ec3a9884d07fa02942ed80c9170d00060ce812d019e15ec000894d02de197205dc233027a03fc09080ba81a71de40088c6d0f91023e04780ea8177038400f826f021202043e3832901ea02ec5388269059e034c03f411f823e13ca09ec13d17ea06160b8816710d505fe43582cd0c4d05f604980e10f3d04f60be817b027a1f2463680370ef104f60bf813d128105fe2e6817a82fb05ec2e6816682f705e40ba817902f61d520adc0cf02b505ee6168166827b140c09e417992fa1514097417590d605c6166898682df10b409f413b8ca204ea0b6c1df025d00062328000800b) (ReplayFast.packedGroup 6 0x9c4204015800a010c023809502420e6420380650b3900360068bc10ce60012006c009001a260a009c001020e15ea004c089000a0334004400d800221fc5444009808e0254053820301fa253c00440058002004c011800d002a005c00287cb004a210c00d884f10d60fdc3a34025800200dc0b3879310d614340c18c0f02f9004e006801302ea006e0008023018a006a011c001001a008c435850b0eaa18240124023801a00540b38843000200343aa840300461e4c013c50d15fd008e00b801500761d54011829d038a04940a2887d02aa038c1008205040e213c5ac87cb050601140e980a3011a16ba009c00d002a0612002c153000e0a1415480ed04ca014c176825f045602b429a80b3000900360068013000200b45588001004e005a016c001002e005401b8167156200042bd888301da041a009c00d00022ac40008015002e004c013c0c5072a006e00a840d002e11d41db80cd0fa20d5c20c8a50802700040b383810af5003600b8bc10002031400a839902ce00340ce80e90a0631b4000808300261d4a006c001018a005400b8027003610b400687890e720ff450c400d802a11541cc81210112005c04280e706b200c424a81cb05aa31cc006853701c9009e00a80170c62267c00dc13f079231ca00ac015109e005c1e98001002a213c1fd8233006e006a00ec089005900560108233002a001c00b843d003a2a143c3401d8002005c1198015000e0a140ab8ab704ca0aa44fc862f0c6e1dec12a86a11806013405780b10e522d1200ac001010600545c48000802b08cc01c801d0002005c119801f00660a24042843d007e1b5c0158581048600541a38027033617bc2f480a312ee0d7414f403f8c6222bc3584039806e24ca016c0cd02bd00a60008b8b003b31bc3c3401580020a240038243014600540cd401b944a1e4a00cc00117222e2c39c4017803200a419e840d029a00744218017003600b4435803900b9005e00e81750032005c0144039803200a4206814d010a0a24040401d80320074014402d881a11d41db80cd00b2094a00ec021003a1034182816708ea0edc17986d9016e1e1a014c02900021d5401687930a1a2c14427403581160e5a016c75502b6108a011c167076e0a7442180c301c612b409c846d0046012a014c021003200e41568029163605340f1863100462cac2bd4029855a00d43c3802d0af60a8c014403d819e0e8a01dc0cd00dd00e63728001006a1e1c3bc802d06da15ea01ac0010c12053401a88d90af500d60b3829d076e030c06d80c1095a129440083f3113204e2011c0010506021414e824301b6015c18e4019846631bc00c80219716000200cc019003b003c2bd401982c2033401b82890066090c4a580910e01003e5588000801317ac2f885f9016a084a002c0ef0162042a000c021003a001400c81170012011c04a80010ac20cac04d81bd081a003c1e681768043007400280090292000402380950a36042407f810f020a038447b832702620f2c10986e1037a0b3c0ec8542803b001400c8009003a045c00081ef0ac2027200cc0a90012001401d810f03de008415481810032014c2b24021800a002400083eb007600d4319839e803b19cc004c0050002008c00481bb003a0cac04d804109e6045c636807a803b024c004c023000a0a14004802105520074177814f064600e200ec007000200f4076806d003900f6003800100ee017c2208305016e0a1407f803d02822a14176840d012d008600480050046001c0008021007e01f40ba8aab00bd00fe07f800100de00fc421886b109e0b344ed403f800e000426f805e80430024000820d000210f454c88931431007654c805e8013008c002801d0012008401cc33310d5008607f803d00120aa40a38285000e0c14000802105da0ab40c0824b011e048a010c009153200e200ec023003a034c0008a351085007601180050042007401f804918da07a2024c0750af500fe00e8039800e00e200ec147060a000408883b7003a023a010ca990041008e01180a8807b146c08482b102e5008e002802300121b9401d80398002017a011c00102a200e401186c30375008e01c8023000a00f4000884315e203e201ec03b155603fc000805f076e288c02888988073000401c81bb0c66077201cc023029a001401d8039000200f407c8a1b157100f60a880b70e3a2c6a01cc00110861e1c52b871c8047000401188910415008e64a8748803704e417984aa801f09bc023844b027212ac00d82e6800b008c002800f007e00e400580c8807300040dd800318ca00040dd826f049a00e420688db007a0004137824d003e00e44ab800b09e6010c02387ef034a1bc43558139095500e60dd8047047a00e42454043808e025405e8612807f008c002800f008603fc08782a5007e072c15c815507722b1c01f826f008e0254084806109ee234c14a81ac808719cc0f780470a3e00f4080887d054a00fc15d81cb00b6010c018830e807f09bc023809505ba060409c88d2807327a418d87e6801f000401180050016003c0dd84f3140228ea007c023000a003c0058001007e002c000839f054a02ac2bd884d0fc227b41fb8039170d00fe06587790a2a1f22007c023000a19cc0078153051200041bd400f8046001411e80011925001601180010006003c002803f00820124435884300bb))) (q (q (ReplayFast.packedGroup 4 0x1c00f800f97121ce2006c001156200140048013065e003400281bb08821d0448f848a801b000400287f7002600240dd8741001e00443be80a10f6e00341db80150186030406d81fd04d604e404c84ad054e01ca00ac005076e03340a185bf05360a9c1248071002a2b0417b8034802b04e40a54011800a1fdc0098009014a0014005841b001a0edc00885c902ba171c06d81fd054e04e403989068027001402a4011846223cc03980d8801f000400286090e82007c3be850d05b100360008005001a315c279400d800a07740ca801102cd002600280f6800f038401740058002002400a8005001e004c2858987000200340048285000e054c00a80050ce6011c154826506a20bb40fd80bf0139004e000800b0af62104027884c801f00043048009002a00140f7800f0a16004c00b80cb0c560fdc43b8788802f000428587bf10ee1e1a009c00d0012054c206801500d20012007c00100161f242bd884108fe2132004c00f001a002400980070051004e2058157000a0224175801680130034004801318de01ac000401380261f240158066802700a400080cd000a029c144803304860df42c040098002003400280890816055c00482eb0026142c0638941017a0344568401781ba031a006c005001a08f40008005002a2ac4000800b0af6) (ReplayFast.packedGroup 3 0x2400281ba80130004558800500220024636800c8013003400480130766003a006c00f002a002409989cb001a001c0a48157018d005600284f3001a029c06f816908c2005457380b50225005601b8006801b001c00680ba8027001c002801d09e5003e19e8006801b00040038609067a10f43138503000e022407d4007800a021c0028001000e2ac40084007800e003400a8245001e04cc00989cd0e72272c00284f301be05640814015800a001c32980f1001f00043048013001e004c01e400780022ac4003401380f20032003c005000e00460b384f2800f00340038245008e04aa003c007003e0062003c0010c12)) (q (ReplayFast.packedGroup 1 0x26c003800e801b000400289d9001a001e002800709e50036006800515321fe2005c001001a002c304890e801f0034010807a800f001c04f8000801b) (ReplayFast.packedGroup 0 0x60014313850b000100160028007001613ca003c009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479497 : (runProg 6 (evenMask 217) (s2479497,get4 s2479497 0) p2479497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h107 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1171 71),Z2236,(R u121 Z2978 121)⟩,⟨Z387,Z1393,(R Z2430 u107 107),(R Z3259 u128 128)⟩,⟨(R u7 Z710 7),Z1600,Z2646,Z3898⟩,⟨Z924,Z1905,Z2803,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4117 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1199,(R u101 Z2313 101),(R (R Z3050 u107 107) u124 124)⟩,⟨Z493,(R u94 Z1528 94),Z2472,Z3390⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),Z2680,(R Z3924 u107 107)⟩,⟨Z980,(R u101 (R u71 Z1988 71) 101),Z2858,Z4006⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4136,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1225,Z2348,(R u121 Z3132 121)⟩,⟨Z555,Z1554,(R u121 Z2529 121),Z3551⟩,⟨Z790,Z1765,(R u101 Z2742 101),Z3945⟩,⟨Z1032,(R u57 Z2067 57),(R Z2907 u128 128),(R Z4042 u107 107)⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,Z1341,Z2372,(R u94 Z3202 94)⟩,⟨Z602,Z1580,Z2595,Z3755⟩,⟨(R u82 (R u65 Z840 65) 82),(R u100 Z1869 100),Z2783,Z3965⟩,⟨(R u82 Z1121 82),(R u74 Z2158 74),(R u121 Z2931 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1177,Z2262,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1437,Z2439,Z3263⟩,⟨(R u7 Z720 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2651,Z3902⟩,⟨Z947,(R u101 Z1932 101),Z2811,(R Z3991 u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4121,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1206,(R u101 Z2322 101),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨Z512,(R u94 Z1535 94),Z2483,Z3443⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),(R u100 Z2689 100),Z3928⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2011,(R (R Z2880 u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4141 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1229,Z2356,(R u121 Z3142 121)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1558,Z2542,Z3645⟩,⟨Z797,(R u100 Z1845 100),Z2758,Z3951⟩,⟨Z1067,(R u121 Z2100 121),(R Z2911 u128 128),Z4046⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1365 u28 28) u155 155),Z2380,Z3211⟩,⟨Z644,Z1584,(R Z2616 u179 179),Z3795⟩,⟨(R u65 Z849 65),(R u37 Z1880 37),Z2790,(R Z3972 u107 107)⟩,⟨(R u7 Z1139 7),Z2183,(R u121 Z2935 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4095,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1187,(R u37 Z2278 37),(R u57 Z3011 57)⟩,⟨(R u74 Z467 74),(R (R Z1469 u30 30) u157 157),(R (R Z2459 u64 64) u176 176),Z3328⟩,⟨(R u71 Z736 71),(R u94 Z1633 94),Z2660,Z3910⟩,⟨Z954,(R u101 Z1937 101),Z2837,Z3995⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4128,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1215,Z2336,(R u57 Z3106 57)⟩,⟨Z525,(R u94 Z1542 94),(R Z2487 u128 128),Z3501⟩,⟨Z772,Z1730,(R u37 Z2710 37),Z3935⟩,⟨(R u82 Z1000 82),Z2051,(R (R Z2885 u64 64) u184 184),Z4015⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4146 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2362,(R u121 Z3150 121)⟩,⟨(R u74 Z575 74),Z1563,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3666⟩,⟨Z802,(R u100 Z1855 100),Z2767,Z3955⟩,⟨Z1076,(R (R Z2138 u58 58) u170 170),(R u57 Z2922 57),Z4052⟩⟩,⟨⟨(R u71 Z363 71),Z1384,Z2388,(R (R Z3235 u64 64) u191 191)⟩,⟨Z652,Z1589,Z2632,Z3823⟩,⟨(R u82 Z903 82),(R u101 Z1891 101),Z2794,Z3976⟩,⟨(R u7 Z1148 7),(R Z2195 u171 171),(R u121 Z2939 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1194,(R u101 Z2304 101),(R u57 Z3015 57)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 Z1475 94),Z2465,Z3384⟩,⟨(R u71 Z745 71),(R u94 Z1644 94),Z2674,Z3920⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),Z2847,Z4001⟩⟩,⟨⟨⟨Z261,(R Z4132 u107 107),Z261,Z261⟩,Z1221,Z2342,(R u57 Z3116 57)⟩,⟨(R Z545 u107 107),(R u94 (R Z1549 u90 90) 94),(R u121 Z2516 121),Z3525⟩,⟨Z778,(R u100 Z1750 100),(R u101 Z2732 101),Z3940⟩,⟨(R u82 Z1009 82),(R u100 Z2055 100),Z2892,Z4037⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1277 121),Z2368,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z586 74),Z1568,(R u82 Z2574 82),Z3701⟩,⟨Z806,(R u100 Z1865 100),Z2773,Z3960⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z2926 57),(R Z4057 u107 107)⟩⟩,⟨⟨(R u71 Z368 71),Z1389,Z2411,Z3254⟩,⟨(R u94 (R u74 Z690 74) 94),Z1594,Z2642,Z3866⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1898 101),Z2798,Z3982⟩,⟨(R u71 Z1163 71),Z2227,(R u121 Z2943 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1172 71),(R u60 Z2239 60),(R u121 Z2980 121)⟩,⟨(R u1 Z398 1),Z1425,(R Z2433 u107 107),(R Z3260 u128 128)⟩,⟨(R u7 Z713 7),Z1603,Z2647,Z3899⟩,⟨Z926,(R u37 Z1910 37),Z2804,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R u101 Z2316 101),(R u60 Z3060 60)⟩,⟨Z499,(R u94 Z1529 94),Z2476,Z3424⟩,⟨Z754,(R u37 (R u1 Z1677 1) 37),(R u100 Z2683 100),Z3925⟩,⟨Z989,(R u101 (R u71 Z1997 71) 101),Z2859,Z4007⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4138,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1226,Z2349,(R u121 Z3136 121)⟩,⟨Z564,Z1555,(R u121 Z2532 121),Z3612⟩,⟨Z791,(R Z1787 u36 36),Z2748,Z3947⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),Z2908,Z4043⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4157,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1362 u28 28) u155 155),Z2374,(R u94 Z3203 94)⟩,⟨Z605,Z1581,Z2601,Z3756⟩,⟨(R u82 (R u65 Z843 65) 82),(R u100 Z1870 100),Z2784,Z3967⟩,⟨(R u7 Z1132 7),(R u74 Z2161 74),(R u121 Z2932 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R u100 Z2264 100),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u74 (R u65 Z422 65) 74),(R (R Z1443 u90 90) u124 124),Z2442,Z3318⟩,⟨(R u7 Z722 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2652 60),Z3905⟩,⟨Z948,(R u101 Z1933 101),Z2829,Z3992⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4123,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1210,Z2325,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨Z515,(R u94 Z1536 94),(R Z2484 u128 128),Z3449⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),(R u100 Z2692 100),Z3930⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R Z2033 u36 36),(R (R Z2881 u64 64) u184 184),Z4011⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4142 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1231,Z2358,(R u121 Z3143 121)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1559,Z2544,Z3651⟩,⟨Z799,(R u100 Z1848 100),Z2762,(R Z3952 u107 107)⟩,⟨(R Z1070 u69 69),(R u121 Z2109 121),(R u57 Z2919 57),Z4048⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4163,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1366 u28 28) u155 155),Z2381,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z646 u69 69),Z1585,(R Z2618 u179 179),Z3816⟩,⟨(R u82 Z891 82),(R u37 (R Z1888 u5 5) 37),Z2791,Z3973⟩,⟨(R u7 Z1141 7),(R Z2191 u171 171),(R u121 Z2936 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,(R u37 Z2285 37),(R u57 Z3012 57)⟩,⟨(R u74 Z470 74),(R (R Z1470 u30 30) u157 157),(R (R Z2460 u64 64) u176 176),Z3351⟩,⟨(R u71 Z739 71),(R u94 Z1634 94),(R u60 Z2662 60),Z3913⟩,⟨Z958,(R u101 Z1939 101),Z2839,Z3997⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4129,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1217,Z2339,(R u57 Z3110 57)⟩,⟨Z531,(R u94 Z1546 94),(R u57 Z2490 57),Z3505⟩,⟨Z774,Z1732,(R u37 Z2716 37),Z3936⟩,⟨Z1005,Z2052,Z2886,Z4016⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4147,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2365,Z3158⟩,⟨(R u74 Z576 74),Z1564,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3668⟩,⟨Z803,(R u100 Z1856 100),Z2768,Z3956⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z2923 57),Z4054⟩⟩,⟨⟨(R u71 Z365 71),Z1385,Z2392,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1590,Z2637,Z3824⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u101 Z1892 101),Z2795,Z3978⟩,⟨(R u7 Z1149 7),Z2223,(R u121 Z2940 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1195,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R u94 Z1476 94),Z2466,Z3385⟩,⟨(R u71 Z746 71),(R u94 Z1646 94),(R u100 Z2676 100),Z3921⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),Z2850,Z4002⟩⟩,⟨⟨⟨Z264,Z4133,Z264,Z264⟩,Z1222,Z2343,(R u57 Z3117 57)⟩,⟨Z546,(R u94 (R Z1551 u90 90) 94),(R u121 Z2519 121),Z3545⟩,⟨Z780,(R u100 Z1752 100),(R u101 Z2734 101),Z3941⟩,⟨Z1021,(R u100 Z2056 100),Z2895,Z4039⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1279 121),Z2369,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u74 Z587 74),Z1569,(R u82 Z2586 82),Z3746⟩,⟨Z808,(R u100 Z1866 100),Z2776,Z3961⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u74 Z2150 74),(R u57 Z2928 57),Z4058⟩⟩,⟨⟨(R u71 Z369 71),Z1390,Z2412,Z3256⟩,⟨(R u94 (R u74 Z695 74) 94),Z1595,Z2643,Z3868⟩,⟨Z917,(R u101 Z1899 101),Z2799,Z3983⟩,⟨(R u71 Z1165 71),(R u60 Z2229 60),(R u121 Z2944 121),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4088 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1174 71),(R u60 Z2242 60),Z2999⟩,⟨(R u74 (R u65 Z415 65) 74),Z1426,(R Z2434 u107 107),(R Z3261 u128 128)⟩,⟨(R u7 Z714 7),Z1606,Z2648,Z3900⟩,⟨Z940,(R u37 Z1913 37),Z2805,Z3989⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,Z1202,(R u101 Z2317 101),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨Z503,(R u94 Z1530 94),Z2479,Z3425⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u100 Z2685 100),Z3926⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z2866,Z4008⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4139,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1227,Z2351,(R u121 Z3137 121)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1556,Z2537,Z3613⟩,⟨Z794,(R Z1788 u36 36),Z2753,Z3949⟩,⟨Z1051,Z2086,(R Z2909 u128 128),Z4044⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4158,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1363 u28 28) u155 155),Z2375,(R u94 Z3204 94)⟩,⟨Z609,Z1582,Z2604,Z3757⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1873 37),Z2786,Z3970⟩,⟨(R u7 Z1135 7),Z2164,(R u121 Z2933 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1183,(R u100 Z2267 100),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z424 65),(R (R Z1444 u90 90) u124 124),Z2448,Z3319⟩,⟨(R u7 Z723 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2656 60),Z3906⟩,⟨Z950,(R u101 Z1934 101),Z2833,Z3993⟩⟩,⟨⟨⟨Z184,Z4124,Z184,Z184⟩,Z1212,Z2329,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨Z519,(R u94 Z1540 94),(R Z2485 u128 128),Z3469⟩,⟨Z769,(R u101 (R u65 Z1704 65) 101),(R Z2695 u124 124),Z3931⟩,⟨(R u82 Z997 82),(R u100 Z2048 100),(R (R Z2883 u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4143 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2359,(R u121 Z3144 121)⟩,⟨(R u74 Z573 74),Z1560,Z2553,Z3663⟩,⟨Z800,(R u100 Z1849 100),Z2764,Z3953⟩,⟨(R Z1072 u69 69),(R Z2112 u107 107),(R u57 Z2920 57),Z4049⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4164,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1374,Z2382,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1586,(R Z2619 u179 179),Z3820⟩,⟨(R u82 Z894 82),(R u101 Z1889 101),Z2792,Z3974⟩,⟨(R u7 Z1145 7),(R Z2193 u171 171),(R u121 Z2937 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,(R u37 Z2291 37),(R u57 Z3013 57)⟩,⟨(R u74 Z473 74),(R (R Z1472 u30 30) u157 157),Z2462,Z3353⟩,⟨(R u71 Z740 71),(R u94 Z1635 94),(R u60 Z2665 60),Z3914⟩,⟨Z961,(R u101 Z1940 101),Z2841,Z3998⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4130,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1219,Z2340,(R u57 Z3111 57)⟩,⟨(R Z541 u107 107),(R u94 (R Z1547 u90 90) 94),(R u57 Z2493 57),Z3506⟩,⟨Z775,(R Z1735 u36 36),(R u37 Z2719 37),Z3938⟩,⟨(R u82 Z1007 82),Z2053,Z2888,Z4034⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4148,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1274 121),Z2366,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z583 74),Z1565,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3670⟩,⟨Z804,(R u100 Z1857 100),Z2770,Z3958⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z2924 57),Z4055⟩⟩,⟨⟨(R u71 Z366 71),Z1386,Z2404,(R Z3237 u191 191)⟩,⟨(R u94 Z681 94),Z1591,Z2639,Z3825⟩,⟨(R u82 (R Z913 u66 66) 82),(R u101 Z1895 101),Z2796,Z3979⟩,⟨(R u71 Z1158 71),Z2224,(R u121 Z2941 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,(R u101 Z2310 101),(R u121 Z3038 121)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1481 94),Z2468,Z3386⟩,⟨(R u71 Z748 71),(R Z1657 u128 128),Z2677,Z3922⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z2855,Z4003⟩⟩,⟨⟨⟨Z266,Z4134,Z266,Z266⟩,Z1223,Z2345,(R u57 Z3118 57)⟩,⟨Z551,(R u94 (R Z1552 u90 90) 94),(R u121 Z2523 121),Z3548⟩,⟨Z783,Z1755,(R u101 Z2736 101),Z3943⟩,⟨Z1025,Z2057,Z2901,Z4040⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1280 121),Z2370,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z597,Z1571,Z2588,Z3752⟩,⟨Z811,(R u100 Z1867 100),Z2780,Z3963⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u74 Z2152 74),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4059⟩⟩,⟨⟨(R u71 Z370 71),Z1391,Z2418,Z3257⟩,⟨(R u94 (R u74 Z697 74) 94),Z1597,Z2644,Z3895⟩,⟨Z919,(R u101 Z1901 101),Z2801,Z3984⟩,⟨(R u71 Z1167 71),(R u60 Z2233 60),(R u121 Z2945 121),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1175 71),(R u100 Z2260 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1428,Z2435,(R Z3262 u128 128)⟩,⟨(R u7 Z716 7),Z1614,(R u60 Z2649 60),Z3901⟩,⟨Z945,(R u37 Z1914 37),Z2806,Z3990⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,Z1205,(R u101 Z2320 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨Z509,(R u94 Z1534 94),(R Z2482 u128 128),Z3427⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),Z2686,Z3927⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2872,(R Z4009 u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4140 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1228,Z2353,(R u121 Z3138 121)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1557,Z2541,Z3641⟩,⟨Z796,(R Z1817 u107 107),Z2755,Z3950⟩,⟨Z1058,(R u121 Z2096 121),(R Z2910 u128 128),Z4045⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4160,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1364 u28 28) u155 155),Z2378,(R Z3205 u128 128)⟩,⟨(R Z621 u5 5),Z1583,(R Z2615 u179 179),Z3769⟩,⟨(R u82 (R u65 Z847 65) 82),(R u37 Z1879 37),Z2788,Z3971⟩,⟨(R u7 Z1137 7),Z2177,(R u121 Z2934 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1184,Z2276,(R u57 Z3010 57)⟩,⟨(R u65 Z430 65),Z1447,(R (R Z2456 u64 64) u176 176),Z3324⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2658 60),Z3908⟩,⟨Z952,(R u101 Z1936 101),Z2834,Z3994⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4125,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1213,Z2332,Z3105⟩,⟨Z522,(R u94 Z1541 94),(R Z2486 u128 128),Z3472⟩,⟨Z770,Z1712,(R u37 Z2703 37),Z3932⟩,⟨(R u82 Z999 82),(R u100 Z2049 100),(R (R Z2884 u64 64) u184 184),Z4013⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4145 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2361,(R u121 Z3149 121)⟩,⟨(R u74 Z574 74),Z1562,(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨Z801,(R u100 Z1850 100),Z2766,Z3954⟩,⟨(R Z1074 u69 69),Z2117,(R u57 Z2921 57),Z4050⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4167,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1378,Z2385,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z650 u69 69),Z1588,Z2626,Z3821⟩,⟨(R u82 Z897 82),(R u101 Z1890 101),Z2793,Z3975⟩,⟨(R u7 Z1146 7),(R Z2194 u171 171),(R u121 Z2938 121),(R Z4071 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,(R Z2299 u173 173),(R u57 Z3014 57)⟩,⟨(R u74 Z479 74),(R u94 Z1474 94),Z2463,Z3382⟩,⟨(R u71 Z742 71),(R u94 Z1643 94),(R Z2670 u36 36),Z3919⟩,⟨Z964,Z1957,Z2843,Z4000⟩⟩,⟨⟨⟨Z247,Z4131,Z247,Z247⟩,Z1220,Z2341,(R u57 Z3112 57)⟩,⟨(R Z543 u107 107),(R u94 (R Z1548 u90 90) 94),Z2511,Z3524⟩,⟨Z777,(R u100 Z1749 100),(R u101 Z2729 101),Z3939⟩,⟨(R u82 Z1008 82),(R u100 Z2054 100),Z2889,Z4035⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4149,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1276 121),Z2367,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z584 74),Z1566,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3689⟩,⟨Z805,(R u100 Z1864 100),Z2771,Z3959⟩,⟨(R u94 Z1104 94),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z2925 57),Z4056⟩⟩,⟨⟨(R u71 Z367 71),Z1388,Z2408,Z3251⟩,⟨(R u94 (R u74 Z684 74) 94),Z1592,Z2641,Z3854⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1896 101),Z2797,Z3980⟩,⟨(R u71 Z1161 71),(R u60 Z2226 60),(R u121 Z2942 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4116 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1197,(R u101 Z2311 101),(R u121 Z3040 121)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1499,Z2470,Z3388⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),(R u100 Z2679 100),(R Z3923 u107 107)⟩,⟨Z977,(R u37 (R u7 Z1974 7) 37),Z2856,Z4004⟩⟩,⟨⟨⟨Z287,Z4135,Z287,Z287⟩,Z1224,Z2346,(R u57 Z3124 57)⟩,⟨Z553,Z1553,(R u121 Z2525 121),Z3550⟩,⟨Z788,(R Z1763 u66 66),(R u101 Z2740 101),Z3944⟩,⟨Z1028,Z2061,(R Z2906 u128 128),Z4041⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4154,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1282 u90 90),Z2371,(R u94 Z3193 94)⟩,⟨Z599,Z1579,Z2594,Z3754⟩,⟨(R u1 Z823 1),(R u100 Z1868 100),Z2781,Z3964⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u74 Z2156 74),(R u121 Z2930 121),Z4060⟩⟩,⟨⟨Z386,Z1392,Z2424,(R Z3258 u128 128)⟩,⟨(R u7 Z707 7),Z1598,Z2645,Z3896⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),Z2802,Z3985⟩,⟨(R u71 Z1169 71),(R u60 Z2235 60),(R u121 Z2977 121),Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
