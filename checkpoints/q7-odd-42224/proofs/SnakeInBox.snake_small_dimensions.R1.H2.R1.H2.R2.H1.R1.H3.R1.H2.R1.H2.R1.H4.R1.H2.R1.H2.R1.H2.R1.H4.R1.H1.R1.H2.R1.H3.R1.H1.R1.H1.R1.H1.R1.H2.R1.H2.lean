import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1862802 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318121808009) (lf 14698569883) (lf 3391851)) (node (lf 3288473609) (lf 1482805) (lf 1957999) (lf 10201096216)) (node (lf 18143619751945) (lf 35738356211759) (lf 8255135803) (lf 12080242740)) (node (lf 123705863905425) (lf 1794243) (lf 3375401) (lf 1695844))) (node (node (lf 4630618117) (lf 1351106279510409228) (lf 140202699579551) (lf 3449251)) (node (lf 1220629) (lf 7010591510958326464662) (lf 1007735) (lf 105563585773596)) (node (lf 120407194837147) (lf 140200686117023) (lf 140203706269886) (lf 117659958689846)) (node (lf 24741763391523) (lf 5839167571) (lf 3506485) (lf 139652339056726))) (node (node (lf 1368199) (lf 1450033) (lf 1603338648727093284) (lf 12080021511)) (node (lf 46732801122309) (lf 106115288703145) (lf 135255098540210) (lf 105564391079976)) (node (lf 6375596055) (lf 11806492703664705503264) (lf 3383707) (lf 139650460008506)) (node (lf 98967322140834) (lf 12618104422856248672278) (lf 3342661) (lf 98967322140834))) (node (node (lf 10470137988) (lf 1466419) (lf 1908841) (lf 1835015)) (node (lf 7822230220957683957892) (lf 11585104749883086422042) (lf 17114783975) (lf 548908)) (node (lf 18143888220177) (lf 55531042021381) (lf 3375385) (lf 1835075)) (node (lf 127005875314855) (lf 15101239449) (lf 3359067) (lf 127005875314855)))) (node (node (node (lf 1597573) (lf 8560118005452542083208) (lf 1567303803656044572) (lf 3285391)) (node (lf 10805715081) (lf 1387137825643986964) (lf 13503516619794991923246) (lf 116558433779736)) (node (lf 1261025489527685128) (lf 69823350956063) (lf 70927023595583) (lf 15033860148)) (node (lf 8264866511433774596240) (lf 647239) (lf 3522857) (lf 17046683727))) (node (node (lf 11074084997) (lf 7449485359) (lf 1859683) (lf 3187075)) (node (lf 29139004465171) (lf 9076653869361651826838) (lf 1007715) (lf 13892812828)) (node (lf 51129505521691) (lf 140200551866543) (lf 3195139) (lf 136351656640566)) (node (lf 55528894275619) (lf 14295916691) (lf 3506487) (lf 17047486590))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 61029808136231) (lf 12482723847)) (node (lf 117108525670547) (lf 106115288604825) (lf 8121147479) (lf 13892911144)) (node (lf 10805829783) (lf 12953575585) (lf 3178765) (lf 13893107776)) (node (lf 1368103) (lf 9076798001593970114710) (lf 3195211) (lf 1368103))) (node (node (lf 1433745) (lf 3557187603) (lf 66527500738601) (lf 15436144742)) (node (lf 47830433718291) (lf 1581243) (lf 16577781943) (lf 14227767340)) (node (lf 10625473221738958618640) (lf 12027736546106338197510) (lf 3522841) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 2040033) (lf 3277149) (lf 8486322024707295297670)))) (node (node (node (lf 1597587) (lf 32438613270563) (lf 12913148743045081579550) (lf 3359091)) (node (lf 1543675923) (lf 12148056213) (lf 140203773452463) (lf 126454038577176)) (node (lf 10268893321) (lf 69823216705567) (lf 115457138711704186097745982) (lf 139650057355316)) (node (lf 6644129827) (lf 1695943) (lf 3457325) (lf 14227898452))) (node (node (lf 13221798021) (lf 11879702695) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 29139004497941) (lf 101717107974297) (lf 811059) (lf 10469802012)) (node (lf 10477894764999764770828) (lf 7084410014100092207262) (lf 3293443) (lf 12482895930)) (node (lf 55528894308389) (lf 1744981) (lf 3350935) (lf 136354877866086))) (node (node (lf 11342520453) (lf 106114751783081) (lf 131407143526567) (lf 1105987)) (node (lf 99516071190661) (lf 9150449853405433594008) (lf 8523800631) (lf 11275108392)) (node (lf 12819095707) (lf 680003) (lf 3244303) (lf 12885721152)) (node (lf 56628540137507) (lf 1843415) (lf 3391829) (lf 56628540137507))) (node (node (lf 1433759) (lf 3959840803) (lf 136904835915945) (lf 17046757502)) (node (lf 84022336846697872777953286) (lf 1581213) (lf 206716776947830) (lf 15435874348)) (node (lf 123705863954585) (lf 1712327) (lf 3391773) (lf 17047249022)) (node (lf 57727112224777) (lf 1794139) (lf 3514795) (lf 57727112224777)))) (node (node (node (lf 872488965) (lf 26941055131685) (lf 123710025195679) (lf 3252619)) (node (lf 82814444134824463330082835) (lf 11437512784544503578662) (lf 16040927409) (lf 10469343260)) (node (lf 32437539397651) (lf 106115691372719) (lf 140203773386943) (lf 13087719478)) (node (lf 15235063971) (lf 15101206673) (lf 3375413) (lf 15034138710))) (node (node (lf 319495) (lf 16040452267) (lf 1603338648727339076) (lf 10470088732)) (node (lf 46732801155093) (lf 136902151184567) (lf 2023635) (lf 11274649640)) (node (lf 4228128799) (lf 70922862583841) (lf 3449251) (lf 15033909306)) (node (lf 55528357404677) (lf 117112082825364) (lf 3522881) (lf 55528357404677))) (node (node (lf 24740957921293) (lf 12953460905) (lf 8781695141208057757862) (lf 14227767303)) (node (lf 117110136348821) (lf 11584834533905444192282) (lf 17114800375) (lf 12080021548)) (node (lf 1318945) (lf 1728707) (lf 3391763) (lf 1695939)) (node (lf 100616656707747) (lf 1761433) (lf 3359063) (lf 100616656707747))) (node (node (lf 1187857) (lf 12550856883) (lf 1908905) (lf 98966247473176)) (node (lf 118209782161559) (lf 35738356244535) (lf 8523833451) (lf 102266661453876)) (node (lf 123705863938201) (lf 630851) (lf 3359011) (lf 14362992726)) (node (lf 97318121824421) (lf 6376087579) (lf 3457381) (lf 97318121824421))))) (node (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 122060489244826) (lf 3211631)) (node (lf 3288604689) (lf 1387137825643986964) (lf 69826438324327) (lf 13087473688)) (node (lf 10330320810210796666888) (lf 35738356211743) (lf 2089087) (lf 13893009460)) (node (lf 123708011454617) (lf 14631420098) (lf 3408169) (lf 15436734566))) (node (node (lf 2483200005) (lf 1433647) (lf 8265145767599913156766) (lf 3473785)) (node (lf 15944596496403) (lf 9076653869361651925158) (lf 974947) (lf 10469531676)) (node (lf 120409073885339) (lf 105015911309487) (lf 1148553160883421374) (lf 15033876534)) (node (lf 29139809902627) (lf 6107603027) (lf 3522869) (lf 1835108))) (node (node (lf 1630343) (lf 35737416622125) (lf 1892455) (lf 12080701492)) (node (lf 86321931657363) (lf 101716973658265) (lf 2023543) (lf 11274838056)) (node (lf 6375858207) (lf 1441222253865205792) (lf 3178761) (lf 12885450816)) (node (lf 92370051022980) (lf 12618104419007622332438) (lf 3227975) (lf 92370051022980))) (node (node (lf 9961593105864873607174) (lf 3691421747) (lf 66527500755045) (lf 1835143)) (node (lf 1237015) (lf 94905178124557991190806554) (lf 17114783959) (lf 1597484)) (node (lf 35736342732825) (lf 11953940561512599404548) (lf 3408153) (lf 1835203)) (node (lf 127005875298467) (lf 2040021) (lf 3178845) (lf 127005875298467)))) (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 1826911) (lf 3309935)) (node (lf 14026940553) (lf 169328347742228) (lf 17114718439) (lf 117657945423896)) (node (lf 1261025489527668744) (lf 34638576148527) (lf 115457138711704186634747998) (lf 12080414772)) (node (lf 2617548835) (lf 778319) (lf 3309867) (lf 17047347326))) (node (node (lf 11074117765) (lf 4228243499) (lf 6913040483) (lf 3219847)) (node (lf 46731190509587) (lf 9076653868811560468630) (lf 1007699) (lf 116558702215196)) (node (lf 51129237069837) (lf 140200551866527) (lf 3227907) (lf 139650191573046)) (node (lf 29140078370853) (lf 14698602707) (lf 3522871) (lf 15435874404))) (node (node (lf 9739988966106397196292) (lf 35737416605713) (lf 108203214782563847118798918) (lf 12483354682)) (node (lf 117110136283283) (lf 136902151184553) (lf 8121147447) (lf 116559507521576)) (node (lf 12819112095) (lf 869299194036617376) (lf 3195149) (lf 116561118134336)) (node (lf 30239724216359) (lf 15101255893) (lf 3244363) (lf 30239724216359))) (node (node (lf 1695889) (lf 3959873587) (lf 16712016103) (lf 16643981319)) (node (lf 30238650343447) (lf 1532085) (lf 16577650871) (lf 14362001452)) (node (lf 88521357631641) (lf 15503909063) (lf 3195163) (lf 16643981379)) (node (lf 1384489) (lf 1843353) (lf 3342685) (lf 1384489)))) (node (node (node (lf 1597603) (lf 58827831877675) (lf 12913288357382577569822) (lf 3391859)) (node (lf 1812111379) (lf 828761849185206420) (lf 1144045712428351662) (lf 136349643374616)) (node (lf 6789122479188201341064) (lf 69823216672815) (lf 115457138711701987074490430) (lf 102266795671606)) (node (lf 87650737709102135901454371) (lf 1827023) (lf 3522861) (lf 126458065109076))) (node (node (lf 1105927) (lf 12819243183) (lf 15504007331) (lf 10200743943)) (node (lf 46731190542357) (lf 136901614297269) (lf 679987) (lf 126454307012636)) (node (lf 10478164982626875768844) (lf 9371810785588751483038) (lf 3326211) (lf 13893058618)) (node (lf 55528088969221) (lf 1531274456545771588) (lf 3375425) (lf 139653412798566))) (node (node (lf 92919001391241) (lf 11879702697) (lf 131407143297191) (lf 1597575)) (node (lf 117110136316053) (lf 9150449853405299277976) (lf 7986798679) (lf 126455112319016)) (node (lf 12819095703) (lf 811075) (lf 3260687) (lf 126456722931776)) (node (lf 56628540203047) (lf 16711950551) (lf 3473749) (lf 56628540203047))) (node (node (lf 1695903) (lf 12282405043) (lf 15638257833) (lf 85772107743256)) (node (lf 84023517546408279781031942) (lf 1482909) (lf 206716307161192) (lf 16643981356)) (node (lf 123708011454623) (lf 14027382921) (lf 3522845) (lf 14227767375)) (node (lf 57727649128457) (lf 6376104027) (lf 3228003) (lf 57727649128457)))) (node (node (node (lf 1409359877) (lf 26941055082509) (lf 140202833862871) (lf 3375481)) (node (lf 10134659219) (lf 11437512784544503578646) (lf 1908945) (lf 98966515908636)) (node (lf 50031738724379) (lf 106115691372703) (lf 140204243271902) (lf 12214460470)) (node (lf 11476983971) (lf 1712273) (lf 3391797) (lf 14362116182))) (node (node (lf 581639) (lf 12819226791) (lf 1603338648727339044) (lf 11275395112)) (node (lf 29139004465157) (lf 101717107875993) (lf 2023603) (lf 98967321215016)) (node (lf 6375612447) (lf 1441187619047604256) (lf 3482023) (lf 12483067962)) (node (lf 55528894275589) (lf 1761367) (lf 3547567) (lf 55528894275589))) (node (node (lf 24740957888517) (lf 11879653521) (lf 9076843046387410583718) (lf 14228185172)) (node (lf 117110136283269) (lf 11585104751532957909034) (lf 16712130791) (lf 12214255660)) (node (lf 18144022470681) (lf 1859779) (lf 3490067) (lf 14227767363)) (node (lf 127004935774371) (lf 16711868569) (lf 3408215) (lf 127004935774371))) (node (node (lf 1140957193) (lf 12282388643) (lf 7449960491) (lf 100065759117336)) (node (lf 118209782145171) (lf 35738356244527) (lf 8523833435) (lf 105565196386356)) (node (lf 123705863938193) (lf 745539) (lf 3211559) (lf 1835087)) (node (lf 101716705222823) (lf 104576584825608357357961242) (lf 3539301) (lf 101716705222823))))) (node (node (node (node (lf 1204357) (lf 8560118009301034123428) (lf 51133398294557) (lf 3244399)) (node (lf 9731940489) (lf 169328347856932) (lf 69826438324271) (lf 10201194520)) (node (lf 1261025489527685140) (lf 69823350956087) (lf 70927023824991) (lf 116560312827956)) (node (lf 123708011454609) (lf 6241755205) (lf 3424553) (lf 16643981391))) (node (node (lf 4630683653) (lf 3288719399) (lf 15101321377) (lf 3506553)) (node (lf 29138736029715) (lf 9076653869361651925142) (lf 974931) (lf 13087506460)) (node (lf 837756402579759250) (lf 105015911309471) (lf 70927023808577) (lf 12214632502)) (node (lf 55528088969251) (lf 5704933395) (lf 3359031) (lf 15436873830))) (node (node (lf 1122313) (lf 35737416622121) (lf 57731273252903) (lf 12214255623)) (node (lf 99516071190675) (lf 136901614280873) (lf 8523817079) (lf 13087604776)) (node (lf 86441664369572614550798358) (lf 12953575609) (lf 3211529) (lf 13087801408)) (node (lf 98967120789636) (lf 12618104422856248573974) (lf 3342663) (lf 98967120789636))) (node (node (lf 1187975) (lf 3959857203) (lf 57731273498665) (lf 819207)) (node (lf 17044108140563) (lf 12819325083) (lf 17114783927) (lf 647212)) (node (lf 35736342732817) (lf 116561454579844) (lf 3424537) (lf 819267)) (node (lf 6715398561535624495238) (lf 1745049) (lf 3195229) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 8560118009301034107016) (lf 69825364451415) (lf 3342703)) (node (lf 11879587985) (lf 12148170917) (lf 16040911023) (lf 15033630744)) (node (lf 10268893333) (lf 69823216705591) (lf 115457138711704186634747966) (lf 126455917625396)) (node (lf 2885984291) (lf 909391) (lf 3391789) (lf 117661971955796))) (node (node (lf 13221601413) (lf 7449468971) (lf 7181475939) (lf 3416479)) (node (lf 46732801122323) (lf 106115288719541) (lf 1007667) (lf 117658213859356)) (node (lf 18143888187405) (lf 140200551833775) (lf 3252619) (lf 105565599039546)) (node (lf 55528357437477) (lf 14698569875) (lf 3359035) (lf 16643981412))) (node (node (lf 9740061023700435124228) (lf 35737416572945) (lf 108203214782563847118798886) (lf 12885426183)) (node (lf 86321931657349) (lf 136901614182553) (lf 8523800679) (lf 117659019165736)) (node (lf 14966595743) (lf 565315) (lf 3162383) (lf 117660629778496)) (node (lf 56628003282983) (lf 1761493) (lf 3260747) (lf 56628003282983))) (node (node (lf 1302663) (lf 3691405347) (lf 1908967) (lf 16644104312)) (node (lf 47830836387863) (lf 1532061) (lf 2039929) (lf 1835052)) (node (lf 123705863954589) (lf 8486466157489704943750) (lf 3244315) (lf 16644595832)) (node (lf 26940786663433) (lf 16711950489) (lf 3277151) (lf 26940786663433)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 123710025195735) (lf 3506547)) (node (lf 1812127763) (lf 1499191) (lf 1958121) (lf 139648178307096)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 115457101795695841518534718) (lf 105565330604086)) (node (lf 11208532131) (lf 1958095) (lf 3178801) (lf 136353669906516))) (node (node (lf 73735) (lf 16040468655) (lf 126459072495778) (lf 10201653272)) (node (lf 29138736029701) (lf 106115288719529) (lf 13651140118577370775602) (lf 136349911810076)) (node (lf 10805813403) (lf 1581121) (lf 3350935) (lf 116560715481146)) (node (lf 29140078338053) (lf 1531274456545771540) (lf 3408193) (lf 139654620758136))) (node (node (lf 11342585993) (lf 12953460911) (lf 9076870068535266394310) (lf 1105999)) (node (lf 99516339626117) (lf 1531963) (lf 7986798647) (lf 136350717116456)) (node (lf 14966579351) (lf 1614019) (lf 3293455) (lf 136352327729216)) (node (lf 88858040197222780681601030) (lf 15101255833) (lf 3490133) (lf 88858040197222780681601030))) (node (node (lf 1695919) (lf 12148170915) (lf 2040041) (lf 92369177608216)) (node (lf 100615582834835) (lf 105565599989916) (lf 206716776947816) (lf 17046683692)) (node (lf 88521223381137) (lf 1712325) (lf 3490079) (lf 14228774996)) (node (lf 10920940892388331929636) (lf 6241869851) (lf 3375461) (lf 10920940892388331929636)))) (node (node (node (lf 2483101701) (lf 1351106279510458404) (lf 140202833862815) (lf 3408249)) (node (lf 10403111059) (lf 11437512780695877238806) (lf 1712305) (lf 100066027552796)) (node (lf 10404368998033204142098) (lf 140200686117047) (lf 140204243271870) (lf 13893025846)) (node (lf 15235080355) (lf 15101206673) (lf 3424565) (lf 126458199326806))) (node (node (lf 1122439) (lf 16040452263) (lf 13134550210374361710628) (lf 360455)) (node (lf 46731190509573) (lf 136901614297257) (lf 1859763) (lf 100066832859176)) (node (lf 2080595991) (lf 1441222253865320496) (lf 3514795) (lf 126456320278586)) (node (lf 99517145063587) (lf 52232641470487) (lf 3178821) (lf 99517145063587))) (node (node (lf 42334217805837) (lf 12953460881) (lf 9076870068535266164902) (lf 14362001415)) (node (lf 6641530511650192507012) (lf 11585104751532957909018) (lf 16712130775) (lf 12482723884)) (node (lf 35736342749213) (lf 1613893) (lf 3227927) (lf 14228676692)) (node (lf 100617059377319) (lf 1843413) (lf 3490135) (lf 100617059377319))) (node (node (lf 3288473613) (lf 12282388627) (lf 7181459499) (lf 102264782405656)) (node (lf 7895918115861830975622) (lf 35738356244511) (lf 8523833403) (lf 12080144436)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 3227943) (lf 1835215)) (node (lf 97318121824393) (lf 14967070931) (lf 3359079) (lf 97318121824393))))) (node (node (node (node (lf 1335429) (lf 8560081976655523119240) (lf 51132995575837) (lf 3260783)) (node (lf 14026940557) (lf 169328347856916) (lf 69826438291503) (lf 13892780056)) (node (lf 1261021641035644936) (lf 69823350956079) (lf 70927023824959) (lf 117659824472116)) (node (lf 7084274890716363292816) (lf 5167947789) (lf 3457321) (lf 16644694136))) (node (node (lf 4630814725) (lf 4228259887) (lf 123709957996704) (lf 3539321)) (node (lf 46730922074131) (lf 9076626847213796245654) (lf 974899) (lf 10469629980)) (node (lf 1286173) (lf 140200551866551) (lf 3187075) (lf 126456051843126)) (node (lf 29140078338083) (lf 14698586323) (lf 3408183) (lf 16644833400))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 61029808365607) (lf 12214919222)) (node (lf 99516339626131) (lf 136901614280857) (lf 8121147495) (lf 11274936360)) (node (lf 10805829787) (lf 12953575601) (lf 3227913) (lf 12885549120)) (node (lf 98967322140804) (lf 14967038151) (lf 3162443) (lf 98967322140804))) (node (node (lf 1302673) (lf 3557187619) (lf 66527500754985) (lf 1106020)) (node (lf 30238247673875) (lf 855786745484361882) (lf 16577781975) (lf 1695788)) (node (lf 35736342700049) (lf 1630279) (lf 3490073) (lf 1597540)) (node (lf 8486285992611741450374) (lf 16711852185) (lf 3244381) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 32438747504683) (lf 69825364418591) (lf 3482023)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 17114718383) (lf 10201366552)) (node (lf 88520954929289) (lf 69823216705583) (lf 115457138711704186634616894) (lf 136351522422836)) (node (lf 2886000675) (lf 1712335) (lf 3440941) (lf 15034122324))) (node (node (lf 13221666949) (lf 7449468967) (lf 6778806307) (lf 3359103)) (node (lf 15944596496389) (lf 101717107974313) (lf 811091) (lf 15033663516)) (node (lf 51129505521677) (lf 140200551833759) (lf 3285391) (lf 13087752250)) (node (lf 29139809902597) (lf 8043744303020015894674) (lf 3277119) (lf 17046683748))) (node (node (lf 92919001325701) (lf 11215841098488869093392) (lf 131407143526599) (lf 12886007872)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 8523800663) (lf 15033761832)) (node (lf 10671579287) (lf 581699) (lf 3211535) (lf 15033958464)) (node (lf 56628540153895) (lf 14430150809) (lf 3342667) (lf 56628540153895))) (node (node (lf 1433735) (lf 3691405331) (lf 15638257833) (lf 17046683655)) (node (lf 47832447000599) (lf 1581237) (lf 1693423836756623464) (lf 819244)) (node (lf 106113677910169) (lf 1630405) (lf 3277083) (lf 17046683715)) (node (lf 26940786647049) (lf 2039961) (lf 3318163) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 11678343330) (lf 140202833862875) (lf 3539315)) (node (lf 3422740499) (lf 11437260579116744491030) (lf 1958097) (lf 92369446043676)) (node (lf 32437673631771) (lf 106115691405495) (lf 140204310388927) (lf 12214362166)) (node (lf 12013838499) (lf 1843409) (lf 3244337) (lf 139652204838996))) (node (node (lf 188423) (lf 11745452199) (lf 57731139264581) (lf 10469212167)) (node (lf 46730922074117) (lf 106115288719513) (lf 2023651) (lf 139648446742556)) (node (lf 2214846487) (lf 70922862583857) (lf 3416479) (lf 117660227125306)) (node (lf 55528894341157) (lf 1531270608053633044) (lf 3440961) (lf 55528894341157))) (node (node (lf 11342651529) (lf 106114751733905) (lf 9076870068535266394278) (lf 1695879)) (node (lf 117108525670533) (lf 67624193450027) (lf 7986667575) (lf 139649252048936)) (node (lf 14966841503) (lf 1630403) (lf 3326223) (lf 139650862661696)) (node (lf 88859811084653856798556166) (lf 2040023) (lf 3539285) (lf 88859811084653856798556166))) (node (node (lf 927837191354318982) (lf 12148170899) (lf 16712016041) (lf 10200907800)) (node (lf 100615985504407) (lf 1564735) (lf 136905708339384) (lf 100067638165556)) (node (lf 106113677893785) (lf 1044949476048404616) (lf 3178785) (lf 14362001487)) (node (lf 10920940892388331913224) (lf 6376087635) (lf 3391845) (lf 10920940892388331913224)))) (node (node (node (lf 4630585349) (lf 1351106279510458380) (lf 140202699612375) (lf 3424633)) (node (lf 14161240211) (lf 11437512784544503480342) (lf 130857454665904) (lf 102265050841116)) (node (lf 10404369013426501148690) (lf 140200686117039) (lf 140204243140798) (lf 116560447045686)) (node (lf 1351717) (lf 1728595) (lf 3473717) (lf 136353804124246))) (node (node (lf 1237127) (lf 16040583343) (lf 1603336999258325028) (lf 1105964)) (node (lf 46732801187861) (lf 136901614297241) (lf 1728691) (lf 102265856147496)) (node (lf 4228112407) (lf 1441222253865320480) (lf 3547567) (lf 136351925076026)) (node (lf 99517145063557) (lf 12618104422856248672326) (lf 3227973) (lf 99517145063557))) (node (node (lf 9887797112474236461060) (lf 864788446912512144) (lf 9076870067985174806694) (lf 14362402902)) (node (lf 7822122132367603810436) (lf 11585104751532957843482) (lf 16712130743) (lf 12885426220)) (node (lf 35736342749209) (lf 55531042086981) (lf 3277079) (lf 14362894422)) (node (lf 127005338443943) (lf 16711950549) (lf 3539287) (lf 127005338443943))) (node (node (lf 2214731785) (lf 6863008549520194945170) (lf 13355992209000575549482) (lf 105563317338136)) (node (lf 1253401) (lf 69823350956091) (lf 8255266875) (lf 13087703092)) (node (lf 106113677861009) (lf 1794255) (lf 3326247) (lf 819279)) (node (lf 128105521160359) (lf 14967070875) (lf 3408231) (lf 128105521160359))))))
set_option maxRecDepth 524288 in
private def p1862802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb61ab836c89270e5424942398472085a46bc31d069523561d080ef0781154e2a980628a47139429147fd84d2099c0d7852a8a5314a400045ad8c6216b2301c2ab03f60b4a119c08d0465172620b851e8aaf18c42ab437d86fa12242e4862b0c051746272841d0a3d168e313861d0b7618b42d185d10ffa0a1a469c03f008219c427282aa81c3002c01f8003007a038408948bb8e6622ea468c67503621a3a2bbc0630a9a18a42bb45538c12154a451c4c51145233e0d886ee919b0d9c1bb48cb8992132c390436586aa0d92464c46d0916127a463c263099611a40d885d8918b1f94278485787420ed207bc2a5054603dc42b4899898a226218cc31b063201da415c1b703561b4212bc2571055230e196832f00ed23060e3861a917f0e541c7849e917b0e841e141df83be124422b48bb8c9601da45cc25b116f015410545bf8c3216fa2a3c6190a8d22d6270848b08a922ce3d084d70e5518461438611076922c6278861d0c5a174405f87fd1121173e2e7837c8b0710ac232888f0b0610ea457c10b0b360a1a456c265050d20be15382a5047620ba3eac7d509e122ae12387d2915302e408547dd85f209ac19d87dd0ad1229e25583b481cf03ac073852c914b06c441b47fd89660ed2310c1d90ff915a607784d70535159631085648a7f14fc2b4454f8a9e018a311c59b021517662ec84f28b0f188c2c3453b8a76161a3f0c26b0fc116963f284f28a83169423185410c3613ca40dc1e105451f4e3e984f48c1f08fc24f45f789920e84279881b0769161631085848a6f17dc29b861d09e6128c252843d0c1e0eda07dc0fb054d228e265872a8b97172c1be48a182c60cfa2fbc5d10bee22722c1c8290b05227e0e481f4913b10f425783b691370bdc1514899898e1eca44bc0b9076d224644884f08b9b0764151452f86fa14bc2e6489589ea041431285678be2159a449c2650fd9073e26a81cf053122463de8286911f11940e781f48ff3098c3fc45d98f7a0a122d7c0b90515071e31885d88383070400381c682ff05fc12b82c906950c5603183150aa618242d7488d874e0ee2443c41b0a351f06262852509e11aa644386af07a21ab426484f10f821adc29286a10d620e5c35286a908c218e423484630d2e1acc12c849f091a0e0c44687e9084d223635486390832109403b8055011e0184016802b06ee114c10347c1910e1abc23086a90c721ac423484630d2e1acc1cb8873091613843e0851d0a36055c03b488b8916222620b851a910f1abc27984c90d5a131c35984c50d6e130c442c41b1107122c28d425d8d521a941c1425584ba095403b45c7873601da293c5270b8e0df2440c265050921fe215843a90fb11cc1b6415182a20492289c3a10781144628984a10a2121ee27e82da90f3129c256850e90ef1f4414248758e1e06c43d64873891e094c24f4235847a08d4105487189a20c3414d486f89d60a921e4c36b079121b62e4837c90d70d0c19585b5094a14dc2e883b690d31394152432b8fa613c2194c329065601da433c41b09c6147a432c30d0ead210e1f2884290c70c9c152486183ba0c8c150485f89921e6242ec3ef0f4d212e425868890b70f943c74321863e0c8403b485984160654106485783ba01da42ac611076d214e1f1868890a3207c1a145718c5a15c2427c343109b207c145484b87ba1a32424c1e10411211e270884589161472421c3eb07b21e3c2ce87988bf317e427786238a76188a420c2f906751f4e3e98342907f0be439c483d87d21a3241dc1d904f60a9a41cc7f3051120de1318288906b0c74272851c8c1f17e430785d2906712ec154483183b209ec1504233846620be0a58076905b094c03b425184a2077410545738a7e15ca2c8c60f0b211efe3df85f69057094403b48298c5a17da413c2ef0e9d205640a86748b3b0e841db456b8c5615aa2c6c62d0b19163e2ce86210b1d209612c86de904717dc29b88218c3a13ca40fc7bb0b6920761db881b8f8e187240cc47904111d763ae8014902f196c3ba80768e5f1cbc3258014902b0fac367481388f2204612c820a901f13643f1480d87b21e7a405c7a30f5e1e6c404c41b09c6146a403c259093d1f8617c87e08b031f6c2c048058536200e08288018b4a18c42b047ff80c60df42a7862b0b911ff615182a702a603f23fdc4d909ed1fe618287df8fbe0cf23fbc5b3067916ae29f85aa8c5f18c4317461f8c42187a3fac24702c60d0a3f9c53f0b451fc624b84268fdf041c2cdc59b0c5a158a308c53d0b41155e30884b482df09640b7834a8a87018c026854d0c52150a29ac0630a6a155a3f6c1ab05091fae0db82848fd305cc0c280768bab168c279853f0c4d14f629e85d48fc711dc3f147e7873a109a3f2c7db0c351f8e16284f68beb135421581ad039e10ec22685f50bfb18c42fe47e189aa091c0e7833b0fbf0a643eec5b30fb718c42d241c3800a003c0e147d9833210d23ebc47709ed1f5619f87d38c3e18842db452d8002018c294862b0a9d14ae000852d0a551f462cf87cf8c1e17e23e6c3ab07911f2e13182868b7314fc2dc47c9863a0c9c17a47c78c5a17423e2c06700d20cc23e1c00106fa14ac30c85ca8a7314e42ce47c1873a096c24f47bf8c5a18723dec61d0f7718b42cd459580c6093c2a686290b291ee60bd816d00ed1ede23781e10415) (ReplayFast.packedGroup 6 0x1eec29e85910b6a0cf417d88cf07d20f5c330877b0dda1e642a7822107420082467c1ab119d214601b8035020d152e428873b0362213a010c54b112e00841c3805e90a3214445648878356213a43fc307061214c2438c1cb10e20fa4384487191aa16ee26f82b30b751db6381876c8ebb1a64359875d0d611fb60d6843a8ebf038c0834759813603f238cc1630d5d17d638e80130012004430945c3838e15822ddc47509ed162e232887e87f30f4c34641ed8a6216ec1b44199833213020e5c58b03961cb439f87350cfa1d6436e8263017206ac14485990b42167c3ed85670a7a164436e82f10d3e07b439c4283801223720f6c1ed07a61cda0e5c58b04d60a0c3aa87950d26072c17b830d0f6a1bcc17782f10e1e1ad405c81ab112616642d0859f0f4e1f6c2b3853d0b22219c0f6879e83971a4c3aa826b03961ed437982ef0e1e224c2cc87db0ad2073c3cf87b109c6122c44387a683971a4c26884fd0de60bbc38788930b321f6c2d6862f0a1e072c28642cf80121d7a141c58b107a21c414182f7061a0b3c3cb86e909b21474240848b0f2217d43c942cf861a0bdc140826b01720b8c2cc85a10b3e1f6c0e385670a7a164416783f90356170c38c81ed89ae03bc3a2829d020e07b411045c385e21adc26c851d0d62170c24085f48e8b0e8407783b5025e04121fcc6f509b2147c205862b0dd6219c37642cf852a0b3c3ab84d90a3a125427b428384d61fb41fc88e90f2e1ba426c81ab0506169c0e787450f2523a613582e30b321f6c2b4871891cf092402c82208e330fa4305c3d70f31170e35b87450d650fe613583f90dd206ac14185a70ad21c62141c7bb05060bc405886aa87f313f4268826b05c616643ed85ad0c5e15a4287850d0c16072e26884b703960944075826b039e15a427e887b05ba084c24485c307f217b420848e38dce002447148df802217ba3f6c28104d60a543a582cf0fda1d5c26c84f705c616643ed81cf08d61d4a3f6c4d1017209ac17186a50b3203bc3ed874d039e137447287528edb004c00880090c0d1d9e0098011001218223a2c46b091613dc1a2851c8b17162c3ca86930e7e0be43a280b9115a1eec2da88e10de51d162c586930f2a1c3c37982f30ed9162e3a282630b161cd433e86dd05c6091c2cc87bb038e16d419e873905ee0c143a084d90a3e219c205862b0e6d162e13182f90b161d9c17187ed0dd11d9e17c85990f761f6c2da856911c2182e37583d30dd9162e33b88e10b6a1eec3f642e381720a1a10ac4db11c9018e27e850d05c608b423d80630c161222000c0010b1608523a2c8df0e8a1b7439a876d0cf91d1641e88db0ece1d1435548df91be0bcc37c48df91be0bcc33c48df85f209ac17986d911c216cc3ed856911bd239623584f691c7004400985dc91c3091c19e48df87ae1c1a46ec01300221cba318c0130c61236e1f486ec91ab0fa4391487187d21d3c436c2ef0e111dc62b4862b05ee102c28f476d848e1d9c39f86b502c61f743b4c79f07a21e9a3b3c3e907ae1abc12380b302c60d0c2db85650ec7041407787988ebf004c00886148ebb06b443f47598e5a0bbc37c474582c6091c3ee87198f1a0f4c3c746ff89a20a62371c7a308d21b3a362c7610ef6198429646a584c618e414386838f76169a173c279064e0b9a32dc26704d214aa32bc42d0aad194e21785568c73098c14d44b784c60a6222cc459096e1172318c0110c5118b61aa83b88c57135c46a40158cc6005230bc6350c2d185633686148c27191c30946098c9e1822303c6430c0d18a632d875c8c03197c30045f38cd217ca2f8c6390be117be33385ee8bcb19c42f245e18c7617822eec63f0bb918661c888708707195c1c1435780860d5a1b6c39106d916c632b85b086d30e241a783688707194c1c1401380260e0a004c009070500460088382802b1d8c00a46178d06005230ac76d0029184e38c80148c131d1400a46078dfe0052300c75f002917ce3b480148be31a9400a45ef8ece00522f2c7710029178636280148bbb1b8c00a45b18eb200521c0c38100290d5e1ab801486b30d6400a435586aa00521adc35b002914ce2d885328aff16c42bf40638bde018a000c5ef0001170e304860688631864218457d8c3215f22aec6190ab916ee30c85c28b2718ac43645298c5614a22c4c62b0bc9152e315854a8a9b18a42a645798b7616222bac5bb0b251556316855488ff18b423f45518c5a15420a2c5f1028902662f880988ab717c42ee43fb8c620fea0c9c631032512d630a84b48ab3185c25a45558c2612d223fc60108fd10c62f9843087f717841fd41938af2064a0a2c575028902662ad80988aa3156404c40638aaa018a2a6c54d00c514c62a88062800314c400045338a66000207bc2bb01ed039e01b80e68ff313443fc437d871a0df22fac4650be9150e01a85428ba30cbc2e8416f859205ba45cc4791171077e27081de91b30e9c201487d88c621fa438c35710f9218613c886084a309ac43841d5856a094201cc03903a903c601b80f083af00e40eb443186a610c21b1c34d06c512261c6848888230e2c20844138716104a026c0350099012e01a804a86d300ec1b440f3806e03ca291c3270a4503f601f80fc83cf01040f341e5808207920f4c04103d10ebe1ac83ae8fb30d6c3ec443586b610d2211c3930845)) (q (ReplayFast.packedGroup 6 0x66c10b482d84b620b2468c855051102be02380af021522860588286913b12b4286486b84e60ac4153486981da03a4296480b84da09bc29447f5835a160a3e9c55b0b511d7613982928c63131426485fb8f5217de1e887a08b9f0dac3cc40d5885a1fb2063c0d5018e18a22dec271085e15522c9c5cb085e14aa122c245060e0cf20f1c4e90866078c22b458d90521f1c1b081b311391286126816706850f2618e8868834b09dc309412f86a20d341d9405d885e0692010c02100ba1afc25086cb0cea0f2435d826501721b2431d8891098a132426584c70dae1b3435e86d3091604bc3674551863a219a1e4c2ef0d8215441e487c08aa31b5c368852788c6072c369848b09c2146c20b86ce89431b2c33a84f50793189c2dc87f307921b0417781410d750f260a086bb079220f447643c98dae0bcc34b81cb11420bdc17c86cf0d7a105c17ec4e50a3d068627383c8825f106c3f388c30a4104b625584ff0a020e142e7410189fa09ac16e405d8042017439a810108d21e42080c68909ea189c2dc87f302021c1444986e882030bbc179874b0dd21fd435540638eea18c202ec02100ba040433e8063098a13bc31385b90fe604b433c88930ced04b6177867f120619da031c69500c60406234868e80c713d431387f30d1e018c33c826511a20a12031c2ef05e619fc33b8673035a04042fd862700c50406123868d0b7215d4470834304420bdc096812f10ce17dc34540638876128c277405d8042017439d846909ea018c31386f90fe606c42d7406385de0bcc39686dd0d3e091c0b187d280bb040426284f10c4e16e43f9805d08d20504385890505de20f43a8405d898a13c431385b900ba02e4059890503421a6a02ec4c509e2189c3f985b900c605040d0869b0db201743854063898a13c431385b905de241441e82fd0dbd017626284f10c4e14fc27e861b0c3a1f1c1fd88fb10a218bc02e88290aea06b444e835f06c206b426284fd0c5e142c2d6887d0876239c03142fd898a13c431385b9107a13f430d861d0f8e0fec47d853f10a218bc02e850b105215d42d68751035a227443e843b11ce0d7c1b08063896212bc21685930ca6153c08c830f00c504ae3c080130012237a080c12b017202cc08084690e160bcc3584101816e029c05980b909ea189c30e85b90af220a425086410dfa1c0434d82f10df61b6447a88e1048e0bf408044a18eba2402095c4a108ce11a4095870b04ca224426487af0f56122c40544a1825613d431387f30282128438844a98992144a250c4f50c4e1fcc0a0876d0e12105c0f8c397084d04ae17782f3095211a4358875108d21bbc0b1855106860cac43585b30b6a16dc25384a1094a13241a685ad0b1a1f1c2b283fb070a0ed4085804703e20d8c2de8221043a04ac10982dd0a4e0bdc3bd878910ce1dda2a8c2470ddd12a617784f50c36189c30e85b90a7e1f1c414885111f6243c48087470dbe1d3c3a881ad113a10ec1af83610962128c25484af085a0fec32981190aa203a41e8874c921f1d740b188a106860bdc17c82470db61bd437684e5121b147c20b88e28ebb0bcc35b88ff11c20bdc423875c83430bc437d89030db104063e981670202153c0fb81a10a5106960d2843a9217099c13481af121522560b18894921714ac43f49098092059c0854907870a23ca482c8ff1202240e17f88e0821300dc01a810892030bbc17986a091ff0bcc34c48fd86b20d6c26046538b9e149c29985bd04e2194c1b14385876a0e141db48f38a5e17a420445e391e615342a985e30bda10441d0859d076a0e1420443fb8746046c20288f307f523ee1a8834d076d23e612081f491ef057c17e833e91eb091417d833c80bb13f4478805d020923ce1d183f30769050605c88ac80bb13f40a0805c91e304e409d850e8a170e341c5850a91df0edc1b085288043008407286d491db0bcc34b41cb8d92002400980110bc103961f486ce80b711d446d4021839600843ca86930e7e1ca402d870f01ca1ed427288f10eaa23bc05c8265050e1eec2da8787067a0bdc47648f189ca1e1c18e88ed8a3e1e9c20b82ce81cb1c3c349879511da03943aa88ef848e1bca476c70f04ca1a4c3ca80b9050e1eec2da88ed0eaa0bfc19e48ed8d261e54072c0b904ca0a1c17886b50f4e1eb42d0853d0b3218bc3f984fd04ca02e43b58397084e102c1e8879f0742133c44b83b50ab2143c2858385080a10ac216830f06f90176188850e80b71cfc349879505de0bcc3aa86f30d6a091c0b183430b6a16dc2c6856501661e1c3c2866b0ed61eb416781ad07e2088410e88e700ba016c108820f0426173c299853501ca0412475c4cf0f3d21c621d81f50852072422b40218396008439a871f09be16ec382826510e21d2c46d84610dd206ac23587910f260a14215859f0f9e10ea438c7350e0a09943c888710362207c14248718eea1ba447082f705fe1e5c3c7851f082e18c60048630907b0bfc4504021839620f4438802108ea152c46d88d4813306ac2d7859f0b2216844738221043a017402d809891d3088410e805f0426149c2a448cd919a0efa04cc0b904ca084410782130b96173c2958535074a0464072809891b7137c15c84f68ecf1d243b3454b87d21d3a010c021048e236a010c0b90a96057c0b38163004223761f48738804302e445685a10b3e) (ReplayFast.packedGroup 6 0x7943c18391898e24a20f2c78108d207ac1c8839503ca25743c581c9098a161a035c07303d601aa0ffc5d501f507ee3ee878a80eb0c7429040738d920e3c1ca87450bf21de43c3837f02560cd403a86e700e616c4343870280eb07fc0fd88be80e701d40398393072a1e2c49f85210fba138419885230f051a1e0db81c9098a1494341878308de078445f871d04821fe22d8c47906fe22fc12081f90fee24fc34385b105e60972343c39100ea0e5425e827304ea11540f445b18f1614942628335039201d4039829305d60284399833305fe1f7c38e81e103b20a943c180e30136118c2d880d1112a1a1a3efc26b0fbd1fde0fc8241066a07241bf807500e60e4c1ca84bb09860a4c17582f30e660974411871d06620be4135852105321e2c3ed85250fed208e26184e503b21e2c29287d112e21a1a3e8c16306551bfe13183050dfd17e637389750f060dfc09585230bf11d66411859e8d07118c4b945f98e661a0c3a489750f0601d403985f90e061de43c384c708c61f4438e82af04e61f743c583330a4a0a8c15084eb08f21d640cf89728eb3082414980570eb11f76272893e8fa3118c399874900ea01cc1c98395052a09ac17c83310a421e2c27e85251142186c313861d0b5a16e441482db0efb0cf410c887c8ef30fa43be477582c61f722fcc42b036e17e43e8843a8d070e3c1ca86828e8b1d24341c479100d17e60db838f072a118423188070f0e1d244b7891707de0f5c38e86870ef2098c49383050d05148e215837f05d20bac17687490e0609740db85230e3a249c2d0859f0ace14f42c887cf10fa10ec3c38461117e0fbc1eb83e304821a1c3bc87750e8a0882291c393072a148c48b878b0f0e1334231887d0a4a17e2035c07500d60e3c1ca825f093d25d6237895c92e717e443e421d848e06ac10e4971818a03442d8458b8362162c3e8c7d1110121de0d888770b1525be4ad896d872a0e4c28d878a92d71c2c35d84690e1d223e09f8104903f1e4405c868e8b03207c3e5429f8b02223a14bc29f094e0a5a4b4c6cb0f2211a43ca49678b3604124b2c4cf0e0d258e05c8692909f02c40b1884e858b0b144884961861a1bfa05dc0bb0cb523363258288907302e41da458d816e1632411c7cf10f906d60da865a8abf20e431341a584ea0692079c5530abe03ca0d7c7af060a1c920d1c1af034614aa0f2c4e108b211542198835119a07922bbc42b10461fb20b4c57702d12006400829a8247048c2014621801a18824afc041008611624aec391072a1162329c34d0ca5178e1c585e28e8b02cc3a24869806e21a21fdc50107f5247e270891e8c43003c310482f929220ba450c4cb09dd03ee13288a081b313ac07d40c781b2031a141c73305051866021861886db010c1b6473f91ba1cfa4a9c78b0012254a480c263017224024adc4d90fa525662b485ab0ab11f4e1f487a88037006c3e9495781a225560df82928d071a0c2b449538f16004c00885e4864709e40ee8323054525461ef868c82a70a9c0a982a2929f124c24f494d875e13024a5c2a90aad0ea61d4894b097e0a4a4a5c1bd037e0d624a4c03f00820a9a2e6c2050052082a13dc27b0b99053e0f082a6813b02740a7494784c21552243c4cd060e121c2864945886e155a4a1c36506ed25061b085428a9b07242a6493f872a0e4c28d493d80aa083249ac2eb05de1cfc17f8754829f053c07e483384f60d5a22ec0bf01621a2207dc27d01f50a8641982a0859f1e1c167436b89ce11cc1b5845c8f9b0e043008357007e138c3e6493180260044004838304fe23f23dfc3b7095e10e2325c4a709621efc27945518aa21ce22c9c4cb04c624c2154c42d0b25062612c82b503c213a43db88b900ae0c641a582a9029206222a8c9350e5a15444a088dd0e7e192c27948cd89c224f2325c9350e5a24fc2a8812711ba1cfc399864b08c2118c39e839704b224bc24686dd05061fa40db83eb07a207c433e873707ba102c20c80b10e6a01dc14583a100aa166404781c700c200b446649418c4e1fcc36e81b7051602fc1ee8734927f24d439688dd0e7e1afc23481b1127e19f405887390aa213cc31387f30515154646e873f0992132c26287370e2615443a0458783ea161c279493f87d61ce2422c92d09c2211412a831f0b8d1efe3df843a927b124418f851c90930aec424493b8b6a16dc3dd861f050e129c278493981020c5249bc2bb0f6d24d619a812705020bd20ddc1a90376196c294893381520a1a498c1b70bb10b0612c82c1040924be1cb849e8b8f23242e3892d89161384495c51b02ae1472494c82310f9249e1318284924b0904105492381de098c05c87ef05c511de23b87fa92431364235891f8916211445a845d086608ec0f2491d89660f0a053c0a7016e14a248dc1590225246605881630c47188c145491789be0af43eb40a58a9e14c4294865b014a0a1a2a6c0450415152604880f080bf15342a4805e922713e4489491587420efa489c4fb0ffd162e0d8858a9223136c23884f6921f0d8c29985c0920b0efc3e385da92030a2c341829c91eb02e435247f5848e1fd2476c5570b31239e1e085c30209188613a82af0c41237e26c84c0846f08ec11e851c833708dc0cd40b5816a1f4c08585630f761f1c1448027112d23460dd82888fa7007400f88d0842f15a43e9862a8337))) (q (q (ReplayFast.packedGroup 6 0x1ea438487c10c4e15e42dc86cf0f4a119c330877b01fe049c3768525048e23840d58823048a0c240fb807f02d1025e274809704e60ac44a4878303c2044443547838e9e1e0c3d486cf0f821e0c3d48525012e1fa631385b905d61fa43764823848e0d0a406c0e309511fa64818738812f1d3c3c187a90a4a1c2427886270fe616e43f480969013154439d47e985760784274805708e62124105819f04820a1419e82611135025e3a78783012e216a3efc65d06560cfc126c24d10fd19760ae81650a61068e0d180ba815309a405488908abb0cf40418168812f1ea4292870909e2189c3f986cf012e1abc2a4c0bf051604ee0d887a2812f149438484f10c4e16e436782450c36071c330877b08860a5407f83d90f3204ec195833f049a0c2443f81ed0aba025c45e413b824e149427886270b72091433087610ef6110c07f813b02d2093419e82ff05da1ce209dc52509e2189c2dc82450fe6186c3178309027623c4288887909f222441428489015a068c30240f18016000c00a40978a9203c404b889083db0e240f64491806e00ec45e865c817702ec142411182a6044424847b9857624423c1c7a7057f0afc27488e48c63091c44345cd837a06fc30a4029805200c41bb44cf8f2e133c3c643f991d61ed21eac08b12ca1c42045c08b07f213b426385cd07721a441ea87a48ba306dc37644a38012004c25145cd8b9a174440485d101160f6434645d187f21324045868b07d6217c1fc45cd8c620fe2253c39b1191115e34987b5099e203222ac7a9099e1e621e3c51b078e11521fcc3f908ae1ca426b879f0116129c34944d3883e146a251c0110c2d0fe622b83ef011619ec26b83f90d15115e2e6808b09a61a4c2518457094f0f543d344578f4e022c34983b9057619b426185d108ae014c248c71d0f6d115e0f082bb01ee01dc25e849108ad128e26985cd05021b5443a87ad0946129c26187a7050a167c3e7882c81ef252438180f689a70fa426987b90f05134e235808b0986134c27b45cd8b9a1f7c3da84d10e511f7e3f483d30fbd1fa63d484d10e451f7e45984d1099e1c823dcc3db01161a3230cc8b900ed17362e6861901161a4c3da84cf07aa1e7a30cc7a70b9b0fa426185cd09ee18641ed846b0845186626185cd09ee022c23585f88847108c26684cf0f3917e634a84cd0d21173604584d3857e1a32072c31d0a3d022e04580e509a60f441dc458388f224ba269c08b09a6160c1e888ca8b07160c07284d308421ca407284d70f3e122c045841b0986146a22bc45f0c32115a269c08b09861ee42698885117e1fa2269c0e501161ee414085cd0cda1c0c1cc85f90a32134c21345f98986208a2e6c0e50f72022c26185c9059d134e0bd87c88843228c3da43b98772131c264879c87731e7c26987b086df12f40f0845b0b9a20ca0f1c36f0771022e3ef84c70f4a132c39187e90bf222fc237848b12be0a0426181e103c6108428d825b083e127c0458009038a081a45fc46f0916257c4658847125a0cb438e85c6913f0c9c13c82aa912b077403b483384fa20ca431c0090022004c30048458022002400980149013122c404482f84f2218a3f4c7b90fd220bc42283d10fd1211626484c70986232c3ce846d0916078c28d841700220024300482f894e0a0407286d510ea1fa43dc87ad07ba1e5405c82890b3e1f3c25184c3105b10ec23287b10916208e28d8417059d1fa63dc87e90fbe1e3c05c84cb0e46131c3d286cf0992129c3d186e30b9e06c4144859f091611b4423853b12be116419685c7039223e23fec89f05411fe623688b48fef09e426047e9879a217c3efc0e50f4d1ee62fc858301ca1ed43a4c4c90bed17e62c187a888431c0c28f851d0842152e247807689ab00fc02082a081cb1ee426180e511c9108e3d984d30f41039607282bd084503960728422894b1e9426a872288470f5c1f4874881cb1ee407282b90a960fa425284a70f0202e4171859f0b42159c484853d112e0e1447d85910bf213b414084c30f461dec0d8836107ae211c245892d0a360c9c37687c908461cfc12381270fbb0fc447447b987ae0fa43c1478b8916115a3c0c3e307d21e3a3bcc7790f011e1e3a782b90e451e0e3d284d30f311de626a87788f031c9c26b879c8ef3134c39047498f32135c39142579056233c35c406b80d6095a3a2c06b1261062603581888b8f01ac2e3473380d6211238ec06b105900260358008802301ac008401380d6004a18cc06b063108ce03582328e0701ac461432980d60ca2190c06b064103de03580f68dcf01ac417425580d60952364c06b0fd101de03580768d0f01ac3dc45f98b061f4a2d8c3ab0805048e1d581228b0716c42c145c587d21e922d8c3d7099e0fa43cc4583898a133c3b4452d85fe0cfa291c279054d10be17c833c872b0d741bb43938a6617121c7c0ef11e9062e0c5852c817702ec145437f8a8e012a0c9c42f032507ee0ac802083cb1ff42d74075814e153a039c26b12c101ae035877900e61e0403a87490dce06b43c38781048e079423687830b061a0c38e852503f5079626184c512d901d63c0806b08c21de43c3807306fe238c0f2807508da1e0a03ac0750f1613142bb41e58f0211843c3871d099611b42bb878280eb0e4c1ca807480d71de43c3807300d61e04234838f072a127c12086e7035a) (ReplayFast.packedGroup 6 0x2ee05d8027050d07f625581fc84df058c3ea420190160a6a0fec385122507e60b180b3020907960b3832a83af13e427d805f8956017a05bc15f016d06fe13182e2831f0fa4079415785da1a6a06cc5b901b1040e16d80f9831e075a06fc1e505c5009e013865a81b31fcc25082e3121616ba04dc09b09d2078445c80f881370bcc35a80b3126a0e5c36a847907ca09cc07f85030762026c149826f037e037c45c80d906da0d941bb80450402127c4a7848100e208fc27a818701c607c4081840b0ac218bc28a40df83ba07e44a7409b85e60ec41cb847904e619b407f850305220ecc038840d01be026c20784eb06da253c1b2837703fa0a840ab814b03e11036017840c881f019c04d82a50dce055c0f8440d872e11e4028840786ee0f441b643b388f21c7410681dd0409083623c871d127a01da05ec36d06ed02ae41487c70742251c1d0859d0766028405e80ab080e101414982a904190f9627e83a585d61cfa1c9c4e904e607840a982a308de0bac1998069072e03e607c82a302a61c743078076858b0e5421c426f8b9a1b52136c42b08ca1fb20c5c4e9103503ce28183350762062a05bc1670a9d00de01b80f2808f02dc023418b874a062c1f2840d072602cc0b1843d088e1c8c3768487058a1e943f184dd0f321e8c1d080ef0856041447385610ac615942b38505081e1f6c3e385b7096a0a5c1db833b04de09b40e9836104961b12243c163088e1c8c19f85b70aca1f8c26e8762888f137c3f1443d8d9e02cc0b185bb0e461bb4123833b0b6e15941eb8762881b062c200c2f30d5d0f960c583a50f4e14943e086270b720bcc17586af107a1ce202fc907114d006600c805e876b0d4c1a6843f0ec9062e0c58708874b033c346439385fe0d8e17588dc8317062c3a74047808e042a0c5c78f015f062c067868d017219843b0877b0dda0e4c3578719074a0c141838723122e1b3c0d586310516141c2cc85a107ae159c29e8799015e041448483a110ae167443480e910fe0e1420282670b7e252c1b143a581720ed41d1c2470356213419d411d87460e9408e43b5876a1b3a1c9c12705da1ce417f826509fa1a3405c87a3036e0a2c2cc85ad05ba21ec10783b507261b3a1dac9170e460e3c3054393817206dc14585390b6e168429e85670cc21dec12389090676057c29a83d70bd61e641d0885706a30e141fa8408868315c402c8130836b0b8c0da85ae8317062c3d3429f86c2225a0e7c5450099062e06785250d1a1dec3b086610f1e02e427886270c3a16e43f9853f0f8e050439c8891051612cc44b80270cb60bb438c833f0656042c040887e803b020400e80a482530d441a6875b112e1a02048c0230c72024409440cf819e1ea20b4c29f039d04a619e833f096e020c112818a819f0f940674101867e04dc06140cf87de033a062c277018a0a4a067c78f0e9e00e43918305037a1e9c29284f10c36189c30e87db0b5a18bc2dc87c707260e840b487090682028406783b50d5e0bac19f8739025204021a0c2c300ae0c14175873909fa09ac03982510a1a15540e480e3088e044c3d2815908e624941a041698e9e149401c872309e2186c3ed83050cc21dec07f82630c7205a437f439387b21e620b4c4f10c4e16e419e833f112208940418137017e05a20ddc54f0a6206ec05d40c181820d8442a80c111a10da61c6838b0a2106ce2c0833e834706cc0d14325817e1f2a126c39306d106f61f780390e461b3c3a783050f4e149427886270b7206f2106c19f087906f647086ec83470d8421e4175860a0bfc389416b836e0a2a088c5d1051503e601f804100da01bc26a8523066503461328110815310041d7407f8b721fcc03f409785d61c2203fc07f034609a4499407f848a197419f824d068500e63d4803900fe0aec26f87d6807300e403f82bb00ae025c06280d100fa00540ec8818812f025c03f874f00721e9c29287a505761d740cf86830f4501f60de81bf002900e63a787a70a4a19843b0877b012e1e9403f870909e2186c313861d038e18bc2dc87f30ae61f1c01c80e301f21e641f2878f09521034207816b0d5e02fc05488ad11220a2c42184ad04ce009c243852b0d8a15b432e811f068601f4098416b8e9e149427886270b72186c31786610ef603fc09382ed0e7213f417f852d090e1572066c4630f45030e19f833d0106090c0b440398f4e1494278861d0f8e189c3f9861b0c5e17f433087610ef61e940f5829507b21e640b580a1115a1ce41f288430f1e0e841da838502ea030c35780a9080a224414584ad0962099c01384870a5614cc29485cb0b8215ec24183630072118c22640c3819a030a0bac2bb10c2198c0ec8831064a18620b5c7990f4e1494278861d0f8e189c3f985b90c3617f433186610ec21dec15d83e500ae1e3c08983a102b214b439c886102d61abc05f88b1067e0d0c421889105160e1420282f70482009c258865b033e0a8410685cb03921184241844c82d705d40b540c3818600520b5c16b00ed18b61ac862c82eb014c0ba8112909312a4416c8c109e11fa6050891a89eb135444a82a080ff1ea43a783ef0d9e025c3d2807f0f4e149423387e909e91f7e481878385d61ce203fc07f10b90446476888080ff1d3c04b87090f521dec3b086610d9e14943e086270b721fcc03f86af0152068c12287de80ff)) (q (ReplayFast.packedGroup 6 0x20ac2d7407f85d600e429284c509e2189c3f985b90c3618bc250824500fe0da419e833f048e057c36c863d0dc2037c298407f8072131429284f10c4e0bac03f82ed0d4e1a8c31b80d90d3501fe17580390a4a131427886270a7e16e40b180b3067e0d0c084810b010206f435d86c700fd06f601c8525098a13c4313853f0166058c08585b906861fcc12381ef0b5e1b62047c055011d040615783b2817702fc05d80ae8187030c05483eb0d1d039e0db821481a30bac39b40c381ce030c05483eb0072149431986850cf606f406886730cee0bcc33c81b7124e166429c87db0b6e040424340d18072131429284f10c4e0a6c0688678853700e429284c509e2187441486270b72186c2d682eb0cfa19dc27e826b02061df443d41bd80721314292846909de0a6c31340c3837a030a10ac0bf0515030e01c84c501ce02a429286330d0a1a3c10a867909e2186c313862f0b721fcc0688677036e030c19f8285095a23c2068c45d01a10a6e2dc80390a4a238433b4215807213142928503066a0bac33e867709fa0854277861b0c4e18bc2dc850d067a240c24082410b0619d210ac46308d21a4433a82af0725074e00580030c2d06f61f580a881cf02a41f58039098a0bfc292868f0cfa0bac33c82ed0ce6117406880db8c4e13c2068c7f3037a0a2a057c3b7096613aa054c039098a140c19a80cf01e61a22023c2990536074c0e880e68073036c3d383dd01b61e5401c80470e520c1426880f301521ad4179870f071e0f443cf40a981b61ca426880f3060a00e4057870f04c602a2057c03901b61344079830505d61cfc13580a987a2141c077879e808f036c3ca87ad0f0a19ac3b580390a061e9c1e8879f07f20e8405480470e1e0a7c05c85af0b32168429c85ad038e159c29e85b71072225c1c28361015e1ad40eb86f3013605640f8840b078203a4176873f04ca034416e83f50551026e3118105067603b404d40af874200e42d785a10a7a225c1b080b90a7216dc2b380db0f0a058c48c81f9067603b4379809b81020e8c1218542808f036c1cb80390a060cd413983e505d60bcc39f86f30d6a058c02386d5055e11e404d4047807202cc0b183a101b61e14335876b048e0cec2d985b50b6e1f1c2de8565076e0e141fd81f91212011c07488690ca60aa4107848508fd02a606d8795015e1e9c1e8879f0742140c1fc8397007203fc19a82f706720cdc28480a90e1e0a7c05c85af0c46239c2cc85a10b3e011407181c70a7a14ec48a889706ce0d741bb846108f21b5416987fc815f036c3ca87ad0f0a1dac01c8503066a0f9c387808b015e02e41e8879f0742085414f83cf0b5e16642d085390c5e14f42db81d7067e143c0ac840b03e10a7e163870e842b036c3c2803905fe0c24183873f0de608540b180b9036e18c42d7884f12321684125853d053e150a1f3c0db0f5a1e5405483e705e61ad21f3c0db0072058c059833f0b6616d42db8565021604143d380e30f8e18bc05982730f0a19ac3b5850307a20f943cf83f90a1a0bac1d088570b3a03a439f8385080a0d8432985bd090a120c43487b10092053c36a43db8fea1bb206dc3d707c60fa428180da87ab1e643d187230ad21bb42d381b70f76249a0c7c1b11101036e22a818f0f1d032e06d80cb00290dfe07787db038e0dfa0d9c0b109f5035e0b180b10365032606480d700290f3e0b180b1109a0cfa1bfc91d0ad10b1e3d681b70de50afe23c871d10b106ee0188354807306ec34980390e1e022c281833507d6033a117c37f0cb9034627e80d0842b0bb435a41bb807206ec19a850307b60fb41ea80ce837700e40dd41bd836e19da0ddc6790116063c4294039850206ec2818335007208540de87950e52134416341bd842a0f9c14081bb042a00e428183350e3e13441174039850206ec2818335057e06f43ca83cf07c20fe401c41bd857e06f414081bb066a0f9c28186cb0f720fb43c984cd00710afe0de8693088e19d20dec28103760cd40f58215057e1e5428183cf07c20fe40de42c787c2033a15fc21503d60a040dd8503066a0fb40de83e707b6133a117c3ed019d085614081bb0d12254434941bb8a0606ec22b81bb09a2133428182150cf21bdc15f870c842b0b1c10a822e858f0b1c159867a845f17e41ed8422820709ac3ed85ad0c5e01cc43d850d045e11ec08184890afe18320ddc18f0d260fac07941b589d207841554037827a025401b4133895a142a02cc309037602cc0b181b50ada21fc02c81310266047e202811e8a570bfc294c2f30d3d148e157818a829f0abc274814e8a230abc4374507900207e2273c4d10fb618bc44e856881530bfc1d2409f813e02a21a6c009002623f2081c26b09fa040c039407b85da1a6201ac4c700f5006601a801881ef139407b40bb869a02ea232c4d712b109be045826e81a3022c06843c789ce0f1a1a9c4c90fa101ee2328576803301ec00c42a986a60aa227dc08b0d4913e604585d889d7022c44840f7857603da1b7c4bb06dd0e3e26b838e89bb131c34144d3811624020f6c03b03d912de1618956896b13943fb4487811618e221ec4e309a5103e26c851c881b139444f426989ca20ba0d2c273034906ee0568269050d06be18286450e2e1c6c18483070a0606ec0d7407f817e1fcc1458309060e01fc36181bb0da101fe03f81ab0dc1) (q (ReplayFast.packedGroup 6 0xdc013895b05ee147c20588e701de04943914075804e00dc4ad82f70c16219c0fe4027812e02e4045828105ee0ec407f82150742050c0c981630672076405b84eb09e20994313861d0b461fcc3e38129015e0e1401385e708120fcc03a80e3033601fa05bc1d909ca064c0b38163012e02e410a808b074204fc0a182f70f0a1dac35a851f08160bb439f82fb0282099405b85350b32168430885890b5a071c29e8513070a04b4204855707ea0b840c8886901821eb20ecc1930672025c05c81d909d6098c13841d98326058c35a872905f20bb439f4193842a025c17b811f032609c405c83a10116139428f840b11ce038c423819b03b2105c39c87a502821e8c3dd84631041076607f8335077602e41d0808b09ca147c20588e701c6066c423836d0a3a076405c826105c622bc2d080450a7a167424b84950729076642384e505020a9415582d303b2238c095800900220a0c0db85f304ca118c27c419b89ca147c206829f07fe066c173429f84f213940f74271812e0bdc42387270e4a118c36d8245836e06a632584f8824b17242fa4083823e022c05c8143024a0e241c580828327025c10a811f0172022c1d0814305ee1ca4272851f0816239c07180e9048a1cfc0a082650b3216842cf80b5038e14f43e78915070a09943b5878501160bdc42387b10f5a10ac2ab84ff0a020b5c3e181a90326111421d4245881a066c17383ff059d0856122879f012e0bdc10a808b037e1eec30e84f3108e1e74231879a848b0bdc114c86709c6147c20f8844824b02e4045803709e213ac49d81250685089e0df8599038e1f6c131895b0ee104e616982a4824b189c13282270a7e04e449c88a881a3107c2d84097812e0344384809701a2049437b84e505ee17243b6421d857a11da0f3c4e50a3e09141554125812e034417c84d701de1be409284d909c21c3c386815785da1a6c0fc85670c4a13cc231870a824b025c06882f90df20bdc077851f081618ac2ef853f03f2055a068c21d024a0bcc27284c907420eec17b83b101a21c6428f851d0816211c24781e701c6239c05986ae83cf09cc15282ab055e08a2068c2f709ca13241d083b10a3e102c06880750a260ce40e388e70c3602cc35440d189ca09cc17b85c90a3a0eec07182a505560abc11e80d1108e079a092c12505d6093e41f8722824b09c425c803705e6087417b812505f20c0418180ef053e0fc420b8403022a0bac127869f0e62192436e841302c602cc0fc85ed0ac60d042a9429f85f20a6e1758282824b0eec270836d09720ec4323872705d617d420b84030e4a148436d8497092a123c01a84270d7a051c092807700aa00144a1427185e60bdc28f85c908160bac2fa824f85f203bc315869f0bbe14fc0fc41ef870607ba10ec3bb05ee0ec410e824f01c613941d083bb108e16ec179851f07721ad42058270849f09cc27282a505560abc423851f048b08dc114c1e7033b003c0ce84c107fa0eba10ec21d048a13641148728848b0bdc1dd824f0742147c179840b048a09c60b180b311cd093e4238778848b1a74114c2f90749087607788d50e5103460ce800f1299025e04b82f905ee034410ac72109ca1e640fec5c910c5034604b82f710ce034438441fb85e61c62068c2f705f20344139803711a6138c28f841f03df00441a640d190ce1c8a04bc2f701a2025c39c40d190ce034438341d782720c520dec1ab043a163c2d741af871602aa0bac08b069e24140944143877612442e18850827f050c097409f85ce027c25a41398272223a097c139027e239a08fc0b9037e0426077896681b30e8405dc0ef11cd02ae1c489150eed025628f851d083a152a047c71d011d020e264882d122901d6264884880b3102c3154027804e16ba01bc0390a4a1314278861d0f8e189c3f985b90c3618bc2d68037012a016403f82ff09fa050447b8369067a0cfc28686410dfa1b64041822901b2037c03a407f8df216bc36e81b70e75016604a803700fe07ac01c8525098a13c431385b9107a02ec02c86f8812b025405582f30c6d02ae01c8525098a13c431385b9006e0254295833d0c3618bc19f808302be23fc12183690c3a1f1c2d680b70b1202ac084837906f610240974109814e14a406fc271042221ea055c36911f6036204ac03700fe07ac01c8525098a13c430e87c70c4e14fc2dc8163016620f40fc833f0686042408588fb0e62038c17b8309060e05d404081fd04e60abc0a785110e761cf439b81330856118c0554037806e0bac01c8525098a13c431387f300f6055c2d781b705da1ac201bc2eb05aa01fc0f580390a4a1314278861d0f8e189c2b9853f0fe616e40b180b303f202ec19f83430212042c07182f7060a0c24183808101be09e40da81af012a0164380854f006e15ac08f8856826702044a040598072149426284f10c3a1f1c05988fb0c4e14fc0b181090b720cfc2b987f30c3618bc171813300b106be0598131043616bc38584dd0e19037e18281af0ded02ee01c8525098a13c430e87c70c4e14fc3f985b902c602cc19f83430212042c18483070102093c2ca859701761c0206cc4c503ae178c287407f8072149426284f10c4e16e41d8807f0072149407f80d901be1afa06cc0390a4a036406fc2ff03f60cfa06cc6dd03f6208a03fc0390a4a131427886270fe60bac03f86bb0d72) (ReplayFast.packedGroup 6 0xd741b2807b00521304080839f076e175c3e385b90a7e187419d810b09e607cc36984630da102de27281ef04e609e417a40b5866a0254036818703e2105c1c1409589ca025204fc08309ca009c0598127059e105c44183d106da1ec43cf866d09ca0ec420b85c903e21eb428d832f0e06125424b80890f921bcc1bb835d06ca167401485d302021f3c13686d48107020c1e888cb013e02d439080b70e4e1384245851b082e17d205bc71b004e02cc0b180190e4a118c36d84f3006a189c30e85b90a7e1f1c19d81f90216167412180ed026502d60138163119602cc05a8027003202dc135873d0e6e03bc0fc85610ace1f6c0578625052e111427940b7804e02cc0b180190a0e03ac07787770e6e1e743cd84630dd613cc3f0861b0c4e18743ed85b90a7e1f1c41482990676042c3df82250265027e0138163119602cc00c809f0e361c841d0872505d61b6c37b81b70b5e168429c85670a7a16dc1db809b86c2026a04fc0270166058c04f80b589c2122c28d8417016a0e84431409f813e098c17587070e1a03bc0ab40b58816105c05d8862813f009c00c850701de1e743cd82eb08c61bac38381b709f1020e01380190e520f44041879f05d603bc26b873f04d6141a03dc365000e10d2013c07b0d5e02dc176807b004e027c46e83d7043a05042cc81c7011606bc24880ff076205042d0853d0252159c2cc85ad0172006437686cf12120e8c0af811c813f01ec01380b901160ec407f82ed0e72050413285990b421eec0e3853d0c3a04a404f81af0f4e13cc02f8799074216744a287a2813f03fc1d8807b004e0bb439c81410b4214f409485990b5a099405c80190ef6017c16e8845022a034203dc0b5013e009c35486270fe616bc0a0869f00f606dc358411d84ca017c16d82dd041e154c2b785e9023a0d4430840b585da02dc013801900fe16642d0859f0f7614f43e7861d016a0f4c17688dd04ca071c2d680b90116245c09682570742215c1da8385035e04ba05ac0b90116048405a412f80be155c16d82dd08fa0fd4479405f89fe140402f40b589ca04b42ce835d025e105c28d848b092a125c05a836d007a0dda097c2cf0256004c0048011070613cc1ab835b08c61fe42f9412d89ca197c43181fd0e06105c0bd87e6824313941dd841b0a3602d40058003001a1f341c1407f8502050403f40bd871e1e6205bc027003204b405b869d071e0f5c35640b7866a006401b8027025a256c05b82ed017a0f5401383350502048205bc281016d04b60138019066a04bc096828100320cd40908799071e1c8a090c4e305da1d1421e83ab083e100c247851f02420cc2097c69d0d6a06fc3de86a8825b0a041e880b70972049420b8403026a07c2092c5f5071e218a05bc2ed016e1d140b684170b92146c11f8330817b098c13287128107020c3cf40b785da1d1420b87f10a35009e0138709004e1a6c05b84e50c861db420b80b50a3502de013869b00321bdc17686f904d6190c385876d082e02d428d843d0986136427087070e1e1c342a08568816b123c24b8687084d009e0138400815f135c1bf40a782960cc2013c2f3004e027e1f486b4804f027c27282f30d52187441486270aea14fc01380a1015e1a5c35888ff035a029a057c4e504e60abc14986b1033e029e43e825d11161aca013c7c705e61a9c35186b1004e0bac34b869f121211a42c683d10d5a0e841c288ff035a091c3ee825c804f0e5c27281eb08f2009c1e886ad0b3a0d7412e85c9065e1c0c38e84a700aa02f204fc2f30d3a027c1e886ac813f0bcc354861b0fb600642b482eb04d61a7a04bc05506ed0256381809481071c3c1c7872881031c341c7872680eb11d43fd4049814e23ba013c27312920abc31d4019803200dc01387d2803301d401b802705ee0cd43da80810e22006409381630106047c19b872b0dea0bd43d7895304f206dc1f885af009216842cf86d70ace1f3c0fc887d012d006601380370f6a01d41d084c901021c4405c813f0ede1e2433786b705da1d0437a82fb028209942d0859f09d6159c29e8591067222a40828897070a02d40748018810301d401380370f6a132417b809f02c602cc17587410dea0bec17c872b04e61ea43d78081066e02ac36b8469006a06b427987b30b0e189c27481c90a7e0aac07181f8815709cc26483bb0a461ecc1b6846309e6189c30e853f0f8e0e5c23c810b0b3a01141ca408180ea0e8426480b3027e058c01b80270f1213c41a980810c4e187429f87c7021604cc2ce409f804e00dc17986b6812f1ecc07181b4809302e401b80270ede1e2433781ab013206f42d7891904561684024856703ad01d6013803700ea1ea2040c7af0dea11a44554075804e00dc2fb402780ea0eec01b802712b60bdc1d880ff0102056419c8097013e245c010409f8a3e103c04f809d02aa0b9c07e800f0471025e01b8097004e01d4040822702c6256c17b82810e461a742e482ed0e89020607f83b1012e01d401b802712b60bdc28f840b074205d405c808b025e050c1dd84ed11ce038c07480af013e1cfc17d814104ca16642d0859f016a22bc0e3853d0b2202ac2ce838500322434376401985020cd417a81270032020410f8221042206dc48740818102091c2a1409f8a3e103c13c8269081a0af40ce81e70472114404f40af80ea025c05c83a10116))))) (q (q (q (ReplayFast.packedGroup 6 0x3401f83ed03a6006432782b9063a0a820cdc3df0cc5065e006800300160f7400a419588ce07fa0c5c03d007e13ac05081130306198a0bac64700060694156894881e300f401f85b90fe60cfc3f488ac8103191c037806d00ca22ec040803f00821034338800d0016000c13c82ab062e182401c852505ee03c40e982ed02ea17c2078c03f00821034338800d0016000c13c82ab062e182401c84c5019e0f8407840818c8e00fc020806d00ca01bc45d840d09be020417b8317001a002c001818b03230bb42f8418b8ce2003400580030c1200543368525001a03c41f081d302eb09bc175864281e30034001800b02ce18a2040c64700da019403788bb00b20ba4040806f00da019400680030016182404ac01907ba205a040c4d5007e01042068671001a000c0058635056e05d43044059801a03c2003c00707d61e92028c23f0925001e3d2818b000e1a440c8870d0f561bc40db85ae800f064438685c50f621a4404587bb0c3a13cc23085a10ace16640e387a500321d4c1d880510f5611a436982b504b20e5c393805902b222a40228007080d01663d2839707a2109c02c879c80a3014436981910e1a17143d8808b01021eec30e813d0f55020637881910e1a1a440d5889305161cf405882ed0d65014602883dd0f4901463c981910e1a1a443d585c50f62014400c87530f4a022c33486f1036e16bc2d087bb0ace1874279846104b20e5c49780950696145c11f894e80a31a4400c87530f4a0644386866904b20e5c23c8195100e16842b38051012a0d2c1e882f7010102560ac86c91152011411a405188f209643d281910cd202540c98493063201c40ea827b076601440e241958d2200643a987a503221c3433481bf02821c9c39e831706461b241a540e589ca0392081c30d0205064e1cd806908f2253a0c8c2ef0ea61e941ee879300320fac348405f8aa607b42f6805e81d703ac0ad8104831b189c2dc883c83170f743c9417587c2030a0b3c0190185057e0f683c4803b14940b180b101161f0413784eb0656189c184830704ce1fcc29f828b003a042a097c3c1077e03a4126402d805a0d92049c08b04ca13f42ab402388de0dbc0c54001825e008c43d82dd0a1a11ec0c680930001055e07781b282ab1b043aa8753006a1d420a9c221070e1102052c0230149050e142828b04ca02c439682ed0d4104fe26584690baa229209ec46909e5001e24f8365000e00c4103823d03d104ce2cc81c7122904c613287ea8157139405582a2825f0c3c16d822d0a1904b623784e10f1504a645a80d08243094c11b8202823b11bc45a40fd89c203f2084c7510dbe06b436040fd8916117a06cc273055e2552068c5f3017b118c2f740b7829203f204ac25911ae061404a40b5832a065c15140af84ee148c0f080ab91721c0a04fc26b05f215a204dc41f11b1020e03f80190f2a0f743d3407f80321e0202fc3c3078a0fdc209404982121f2a01bc049039d009e27987e50ad10066013803700be1adc0b180830e221ea405c878900321ebc37a81b70b5e168429c85670a7a16dc1e887a10136167202fc027006e027c041871101161ea405c876f0f12049c17683d10e821bd403f87af0f4209942d087f3036e0e8429e84f9112e017c21b8558810700dc013809f0032020c36b87a905e61adc0b186f5048e0cec2db861f0f5e11a43a484f2810700dc013809f00320cd43d482f30f5e1adc0b1808304e60e5c23c80ab04820cec2db85650c3e07e4071814f0f66226405740ab85d60abc13987af05e6127c055894f09d2148c0f08153066502ae35b80b30f5208fc05585fa8107009c041809e815f118c2794083806e13b4210872b0f520bcc35b82eb0e82020c2fb409f804e00dc3da8037004e1f4a03dc3670729009e03d809f015e02d448b80270166058c00c87090d9e0e8c37640b5856601d2057c09f003202f405b809f017a02d403d802702c60064407892106ce0dc44648241067616cc39180af0f3102f605a803700f6256c235848b087a0f1c25e81ee816f02dc39140b581a202d405e408181021e7205ec09f0e46006405bc0bd0e1102d6068807b004e02dc3ce80b50e4d02de03d880f013e02da068c3d700f502de39187a307b61b3a05ac4d701060d8a04fc3e900f5020e00c826b01de141a03dc02700f6020c04f85b50b6e1eec41485650b0a198c0fc80e3016e139405a884709160cb4193873902821c24139814f0d9e171c23682410dda1e8c37181ad10e102de03d8027013e16dc2b281f9016e1c8c24580ef0f3202ee21e8844813f009c03d808302c6006419d82410cc6027c05a8847065a171a04fc083004e058c03d80b3013e1c8c270848b0996146c2058845087a03643cc40b5817616dc30f87a5098e02d205dc0270166058c00c833b0ef61e9426386ed0f4600d4121846309e6189c30e853f0ae61f1c41481f9021621f43df821b026604f409840b780f6020c04f85b70c3e12943d280b5819a13ca04fc02700f6020c0b18019067612943d287230ef602cc0b186ed0f4600d4121846309e6189c30e853f0f8e20a40fc810b0f7e03ac09940838f4e01ee04184e5004e049c19a807b0916146c20b80b680f7009c093808307a2027c27280b302c600641d8833501fe0ee41b680b500ca019c1ce80b7082e17243f3851b092a02243e4837704e6) (ReplayFast.packedGroup 6 0x181c045835b06ae182400c8629017a049439788ad04ca1eec275861d0a4a13cc2f28461025104960008609003218a407f8191024e037431640bd80020284316400d8c0e0034092861c801b181c04584f30002118407f835b06ae02f40c1800d0bc9049605c85dd000220a43dd835b07020d5c09581b7106e21f4466861308d201bc2f0409788f20e6c04b406f81b60344089806e801b00041aa838106ae185c3e080150c1204ac47180bd08d2178412c839707a224bc1ee83770c0205dc314804500aa1b241778607036e02e400682b50c2603bc3f78836801b00041a582f706320492005c40b0a29000e247831f0a4100060058003001a00541f480010cd901462218050823b110c0c94007823a001a0aac44302a9008e0118006815f02bc003412d825a001a0efc937000d076e221894e836b06d4003414f829e001a0ecc523000d075e22183b883a70dbc00341cf894e001a0d0c1a1000d06fe1b580068313062400341bd8b8e001a0d8c91f000d06764238006833724b400341978e66001a0cac5cf000d063e43880068317077c0034183916a001a0bec453000d05e60ed800682ef12340034175889e001a09bc433000d044e0f0800681fb138400340f189b6001a070c471000d036e239800681a313a4003409588da001a048c44303d1020622c800680df116c003406d8916001a032c4430fb10166221836c80871edc003404188d6001a01fc26b08c900f613180338fd606dc3ac40018006002c006803f0be200cc00084cb008619c4292864f0cc60bbc32180910f961eec30e84f30cce1184020803d001a000c23481c5010218ea021c0030016003402186090cc601641f5863480b3198c037806d00ca0252021c003001a0bbc0e2804301b618ea021c00105de190c13186670c7e1fac2cf87cf036e11a400082630086010443b843b0cd210a407e403f8066000414a806f00da0034001800b0c7e0bb41788609066214942f2884705e6199c06885930c8500ce01982ed00b20004070864304c6000c005800d0be213ac26584f100ca01bc03686270fe60c9401f409180de01b403280bf007f02c40ba88168067000426580e10c8613c431387f3001a000c00580f10c5200cc327803f064a17c2019c00d0006002c39780010996038432184f10c4e1fcc2dc861b0fb6194432a803305f222044568091090e04dc19f403f82ee01640be800d0016000c07886290002132c070864309e2189c3f9803d007e06fc31a8113059218ec463866682ef000426580e10c8613c431387f301421f2a078c00d0006002c39780030016003407885f10002132c278861b0fb601641f083cb03a6197c04f82f10c9d03c600084cb01c2190c27886270fe6016407d817481c30194037806d01c2205c02c80f102eb0f8431a40f18002132c07884f10c361f6c0bb865f00ca01bc036809f02e905de02c806500de01b407083cb102d05d617588ba81c30384078c2ef0c9d038600c86350002132c27886270b72010401e800d000600fc00582eb0c7e1cbc17c842f067e238412081590c760b0c10182910225036e020803d08f2020612c82068003191c037808105aa036c272806d01c20ccc26a800d0016000c30480650cc6000432182b1012a074a000c64701b613943388081001a002c00180e10c12137c336852504ca0002070c2f10006002c00685f101c20bbc32140e181c202040068003001603c431387f302ea18ec44985dc82eb0104070803d102503c632380db09be19b407884c309e503c632380db09be19b42748007008200f42308467102218ea070c64701b6137c33684e9000e130c040800d055a0ad415b86430c7606540e940db8102036c0ba864304ca0384323800d0006002c078866d02f20adc0e9817705e217c20bcc643001a000c00582f10be205dc0c5863482ef02c427540f1833603c207bc3df002903c6323803f01c2036c0ba864301020994006800b000618a4078803d01ee18d40bc866d09d6028405f811302ee17c20bcc00d0006002c1f6801481ef038406d81750c860204132800d0016000c31480b909d619b41f4866281e3003415b82b903a619b405c84ea81b7038404082d50c8e01bc0368041001a000c01f800b0c12036c2818333055609841398643000300e426282ff09fa194401984eb09e2186c31385ad0c5e16e43f9887b067a220410c800081b7003400580030c120384323806f00da0194020803f01ee05e415380db032e205a06dc64704e6190c0458081007e010415082f7003218d407880da82f303dc00680030016182407080810c8e010401f81970c52006431a886b0576190c31d808b09e2189c3f9818f0ccd03de006800300161794336864700de01b40328663033a0f7c40b40e1801a000c0058015001a002c00181970c52191c020803f01c206c430480190c6a21ac321800d0016000c0cb86290c8e03840d88609003218d42f2808105aa01940bc80f70c760e0c444848b0cce162c00341798306002c25f8383082e22242018151092e05e421341b1801a000c00585e5063a060e2e4838281c3065c32383e90cda14943278175036218d415b818305e203820d8c647032e0fa433685250c9e05d42628081008200f40d8863b056a204a0d9c479041506c6006800b000618a432180b904ca199c23481b1034b157c279419d8082)) (q (ReplayFast.packedGroup 6 0xa542348335000e1c2433087610ef6033c0ce819b0662088c17986af09e606b4123861b0c4e18742d685b90aea20a40a980d5067605740b287ff0a02046c16e4001804a000402787230996033c003870905d600543d1819f058601cc06d819d00da066c1988183047621cc10583730101013e0038709002a0004146807d004a03d40a784c7019e139403284c1075a004200ac0070e12000407f82c3004a1d3c062804f052612dc069801501521ea402984e5021a20ea029c001000e1c24161804f0526034c012874f01fe02a43d480c5096e005417587390e46093c265826b0f4611e402b81e10412066c0e484630b4a0a62027c0070e12000416180c505d6009425e84bb04e609d439180150996013c0678121015e024410182090306126449540018f461a34003870900020abc39180530f3203bc26580250e9e19843bd805b0f520bac1798739049e1bb43578719013e1dd400b85a90496090c231855b00da03f402f851b022e102c0a2405b81de132c29283050f82186c3ed837f09ce0a5c1b384810392112406d808080a700943a7868d00320f343c740438a4a0c14021833e808f001c1798708800300943a7868d000e1c2417582f30e721abc0008052808716dc30f87c08003001c384800105e60bac012874f0d1a00643c78043008e139431040478e9e1e8c39c8723002e118c09b80ae8087003c27188450136107c021401789961a343cc85a5013d0006012874f0d1a00643c781eb000e1c243b0877b05d60bcc39c86ed0d5e1c6406580010e46093c265826b015a0a4c25e8277002a1e8c00b805b0f5202bc23184f30c36189c3ed85b9008e092c19d40af81b606740cd818b066102b60038709004a1d3c34680190f1e032c17986af05d61ce40f5819f0f46016c3d4807301b601b40cd8845030622341ba849e80e7132c231892880b7132c29284fd107a16cc2db81030c3e118c4504001800e1c24012874f0d1a00643c780cb05e61abc175873904e60364149801500e6000402d4073800e1c2413980250e9e1a3400c878f05e61abc17587390522065c02d84e500ca130202dc68d00a71ea4292818d0f810096436800780b6009400388450dda1d3c3d380530d9e022c17882e90f461ce40db8265026216642cf87db0b5a18bc3e7887d032206243d4872309fa0c3403982dd10f60454107821301f223642be840b0c0a122428a40538dda07ac0d587a30dc606a2021c1510a3d001e02d80070f4e1e8c37182570351001e02d87a7000e1bb43d181b708c606a2003c02500b61e9c19a808b0cc21d843bd80070d5e010c3d480cf003a1a32021c335050206740cd818305ea073c05e40078dda1e8c0db8845074e0bb439c88810b3e1eec3e7861d00860324446835d0f8210fc3d4842903c6001a021c179026e04b43e087a8804b016c3d380430e9e0094367878f011603cc3d486ed0f46014c0db87390352118c0ce819b017a060c0e740538f1e022c07987a9036e04c42cc859f038e1f3c43e80db01fa01b40ce819b0a36060c2058193047602041b389150329010e021805b0f4e1b3c3c7808b0159010e02d87a700a61e3c05c808b04b202bc39182f1056a1abc174873901f616843dd85670c3a13cc23080cd022603440e98043054e01143af40af8172022c05787a9017613cc42287a30dda118c0db88370b321f6c317808b05d21ce427e830d00e609441c781c901c61e640df83ab0902002c0d040bb8c4e1fcc3e540af84c602e404587cb0f7602bc30e879909e6033403680ba821f230427940af81de16643dd87db038e18743b8829d117a13cc22280fc80a7016c3d3868d004a1b3c1648259015e04ec391805302fe05bc1a584f500ee043c23c81d480a7096407b8053023a077a09dc2c904b20bc435780af0f521e3c19285990fb60ba439c80730392015c0d940af85e21abc3c787a3015e04462318190815f02fc04584f30c4e1fcc088402580b600943d340ad8dc613cc05780ac804b022c0f586e309e607ac37187a3004a1e3a056c2f10d5d009630e88290c4e1fcc09d86610ec21dec02e844108762334422802506be10b405683f10f8502be31387f30a91016e1f1878f00b6006403ac3ef0d19016e1f783d707c6016c3d4868d0f1e1e64113878700e9016e3a7878f07de1a3417488dd07ae1e6402d8723061a0e3a000c001015d02ae00080aa837700040dd408f8002023a080c0010201078600082be837b000410641a780020eca0cbc001075101ae000806a831300040c44193800206f20c8c001032d060e000871c825300041aa412580020d6a07bc001063103760008232818f000438140bd80020ca2052c00106410286000825480ef000403b407f811601fc12581e480ff099404584f10c4e1fcc14281a70b7213ac47b80a505f6090c19e400d80020e0403f82cf001a02f43e0400d818e03fc2f280a105aa0032063c001003218b431440bd80020cd400c8629017a1494313862d000216e400c8381018e17c441e829a814300041c0828301420bac06e40a180020e041768282801b00043978381001a0bbc30480190c5218b405080c70be2058c07b828f069903de27284e30c26180404f80ef10050036000835906b6003430a88df04fe0494304801901ee18a2092c8db092a20d2006c00101fe02f417880dd0c5a003431440bd8002) (ReplayFast.packedGroup 6 0x19600786df01361b6400586db008e019437440af81361b640b4800b0db61bbc46384790d71019619282f10d31003e0b68335019d002e0b7800b068a05b415686d9056e19dc04582b505d21b740a087bb0c3a0704007400b810201f433b80cd033e05a40b686eb09920e8407b861d015e16bc27981770b32168436e853d112e002c04984370ddd002e07b861d001605a437584c902da05bc27984610bb60e8406686f509ca039405a840b00ca0f0448a80e306ce0f24150827d046e17740ae807681ef01f433b80cd033e1eec0b685af015d002e005816e819b05bc066800b85ee0c7418b80f70dea1b741a3834902e613f40b484c502da05bc13282f10d3201d405f82870b321eec317861d09e6118424f848100160002066c16d01361b640bc8699017e03320bcc2f102dd033604d86d9011605dc36e8265050e1eec30e800f82d213cc230800f019a1ae20bbc2e902dd05ce17786d8815f1b6404dc2ef02dd01ae057811301b601aa007c16f066a209415a800f0409000e001809b000105c60cf81a682df033c0b6c0470dd1033e03e80ce82d3013c37940cd88d21bba007c1dd001d02be08e80f6801f003c066834a801f02bc1a54005856a0a841a580b70292001400781c5034d059602f800080d70ad418d80f700d622da0aec39b0051054e02d80008063025c01881bc82a30b6425682de828b1c140b3871082770bbc303412d8aa21a7a054c0bb015201da053c51b0a3e031c05e823f014d046e13184cb118a15a208cc0730001021e17582ef0e590216043808506ed02ae03e8695008e1e5c00c82f10ead027e04f80470f2d027e03e869500320bbc3ab407f80fa1a52019c033013e01fc3cb4033804a1c1439a82650dd200cc3c8405380a601da012c025013e1e5c177807f0e95027e0968016804b1ba4012804f0f2a00d43c8402580e6027c3a5811b0d9611e402787950f22118c263849f090213cc231842b098e186c30e85fd1052113443e819f0049027e08c807d0d121b2c0278795023611e43c884630856131c039849f05d6120439a808109e61e3430d87db0bfa027c226871f039209cc15780aa82370464365804f0f2a1e4423184c70482060c12c874b02360194175873509e6189c2dc833b10820bdc17e871e823705640398065000104663cb81190235047612d811c823301f4344804f0f2a1e4423184c70a4a13bc31385b90231046e177874a82330bcc17586ab107a1cd2086c11902360432036c17700da0cca020c43b10fa10a4020409b813602bc03b407f82761aac179807f0e0904ee01c80c30f82189c2dc8525027620f438282eb0e6904ee01c86590eb6007203fc0390186149432c875b05da1cd403f86e8825b016c031412180aa081a08bc0650a32060c24f40a1815e026c050411588d213e207ec6f500321d5c07e82ef0e2103f607e81ab011613cc06c861d096220a43f687ae81fb11a43d7404184e60344260401781fa005a00ec041003901fe020807e821b01043e1410380820aa207cc0410cb90266020809881eb010432940f3808214ba078c0410b950386020854281b302e40d240d592c61e52069c3fd0981033e33b80190dbd033604d8076819701d40524041819601043a340cb808e1dcc00c807d0d090326231812a808301041778700814301dc05080c582ee127a047c067011d000621380008177060400040af830a0002056c16d000102a60b88000813705cc0004091882a0002041c425000102061e8800080fb0fac000407587320002039c3970001019620e800080bf1064000405b882e000202bc41b0001014e0bd800080870f84000404180821e14000805300861b1c04583d10efe06bc234810e80a7011c3b94043800201043c2838b0712022c02980430e8e14943e0861b038e18bc28584ab077e0f443bb404380a60e2c1f5868500861c6c13183d107ba1ddc3b98217061a0ba439840438086001a029c3dd0ee6014c3a3801907d61a12029c78900860642020c3ef0d0a01043a3801907c61dca020c04105721c6c1f7868500a61b1c1c5838901160f8c3b980b907ae1ddc48a85df0fe622943bf4041808603c427b80430081014e02180f101c213dc166868509da0b2c04187468087010c3c2804f87d20002023c3dd0001010e021842b0efd010e372877f08c6022c02185ff105206dc43e404387120e34225402583920b02003c113056a096445c80f70045000600087a700ea00943a780190f1e00041f187a68003001c38488270dda00043d14015903a13ca000c0530f1e005439180070e12013c3468043008e1abc27280010d9e06b423482470cc21dec1ec87990992015c27985870816189c30e85b90af220a40fb84e508d2147c28d806d05ee031c21581cd067601e40d1822e80af132427985870c3607240e3880d10d5014e00a8723000e1c24027868d0562010c27282730002034c14981c3108a0e9c44681990375013e00a87230086011c27280010d9e091c38c804f06760bdc01a819c809f000436781ad08d216d42db88290b0a09b40368095031d010e00086cf08d2001c38487a90a4a131427786270b721f7a00bc06d0a35005600387090f06001c38480150d1a07ec00a80010d9e11a400b83bb048e09ac0d682f902d20a5402181950f5202540d8401580021b3c123826b035a0be40b482d50996))) (q (q (ReplayFast.packedGroup 6 0x402f8183017e0bcc03382eb0016000c00d804f008e00e407f80010122102c2628013004a0084234803502ce02cc03a84f300b21d0c326874d09fa186c30e83610742071c2de812e801b0034005403f92d20912006c0030036013c0048047002603cc014824100720034037807302ca060a006c01b0a4a059c019814505da0032014c08d01ba000c00d804f0072002403282f300ce01f40178063030e051c0a4814d0806236425f839f09720eac009802502ce02cc043874d005210ac01f8715055e0a9201fc01b09fa015c01f406580fa023406e8009009e020c03280690306061c03b82d3026a08c420182a107560eb405b406f8ea21bec360810901461ef40a1406981ba051c0a48403097e12e430182a480cb020c001801b005e013c004803902b2090403287510df61c5446386c10306051c05688d900ce020422e80490e99019626285250655018e04682f304be016e0388186804f015c135802680b3042429b404380ae09ac10b4029803613140ac80dd03b21c5400bc0ef00ae09ac402400d836e213c033400980120032009c75102ce1e42004c04f059e04ac004801708d2072a008c46308ce1b42004c047002e1184014812b00c6004c00480110252033c1ab800b010201bc039807d10c617d41bb802f008a04ec018c1b704c602e4144859b01ed00a6064801680330d7c1b080f4802f013c167800b0256005c00c85f505de164c3b640198012004c0088357024a04ac005806f039606b4177864b09f21db200bc12b00160e440db82ef0ed9000e027801700160bbc001805b059e04ac3b680290489000e00b800301960062014c1110255005e00b805b001b00343b3401780e6005a00cc4970a41003603e800c802f000401882290a3e148400b848f09ca056402980a900ce00a400c8047004a1c143c680a508ba012200bc48f0972005c02c804f03ae1d543a880010856118c3b384950806051c27980770c3a022441482c48063013c0218069014200040ac80bb00a600c43a58767014e0192018c0670052013c3aa80170ea2118c26383b1016600c419380a509e6189c29f810501de02043a640318762019c014804f0eaa005c3a884630f8a1cb404a86fb00160204034804f00b2055415780308143031c02180a101760002050c017009e002c0068065064e029c01287950e0a1c7c01e80a0814f0b9446c4065808e0392021c04f017a029c07280430002052c0c3813500ca236400640a7814e031e00c80f2814f031c05e82f7002e013c3aa872d0e2a09ac3a884630002029c271874d004e03ce03e802e81cb1e54019874a81b7013c387403980721d5205fc0bf008e1b2a05fc0bf0032205205fc2ef0d8102d62578437076d02ae0db83b101561b040b381a90a4e006a055c0bf024e06dc03e86750b5e06a42cc85a108c614f40c8801b01021b341d0859d086e024c174812c8147022c09e407f85da019a00dc01b00fd019e03380470d55027e27f865680cf019c350801900fa19ca033c2e90d3e1ac402786b505de1a6c35486270fe602d200dc7af009e1ed4023879701fa1b5c04f871100ce02ac35b81630eae0ba43a0809508c6001c2fd801b0e55025e07480a30209019e033809f0e21019e02787b5008e1e5c03380fd0dad019e023879700321d5c02787b501161ebc03387bb0c3a13cc2318081000e025c3d040678f5e019c2d74097823e1caa033c1b7001500c6033809700620d92006c0130019009e2658026814b1c5438f80190cf502860508790801b0044004800d0c2d0286072875080370e84059826b0092055c491816102b60c2c00d80e0812b022c0ff40758a4a021a02bc2f910c900be02780290d2a03ec33f82ef0cf20ba433e826500161a4c34781b7005e045433a404b80e60254050402f80521a5407d867f05de19e4005868f036e1a4c174867d011604c42cc859f0c5e1f3c07d867f04b213f40398479093e120443e80a1000e0004079867a805300a402786928053128c02d8075000619fc0a9801701b613b402b867b09ca146c28f848f018e0cbc023808100a6022434480590f920ddc1398365005200bc080804b052501d6251805b0a0601d424b851b0a42256c27280a50d2619ec02b867e81b703e434980db09ca19ec251849b00ae016c001867e81f3140c4ad80db892a128c02d851a80af128c07d8695066a015c039815902a5015e347800b094619fc07d869500b6212c00b803d0fea19e433a82f305d619cc33e867f04d60be426586330d02015c231842b09e6186c313861d0fb616b42dc882905320cec43e843903a206e410c835f05b6054427f810c80af19fc07d8695033a005c06d8073022d012e34983350cea0b4c09b846701f61a54063807905ee015c31982f30ce6002c123868f035a13cc21586270c3a16e42bc8829067607d40fb81a3039a012c2a380f8826f03ec34a801700b6128a02bc4c50d2a131c264868b00ae005a07dc047018503de077810681e7102c186851481e318bc078837d01e610c428a85ed01260ef420840e580321a3a067c1370249033634580190f1902d6098800a815f03ec4044053815a014a032c04700c9026e01a86ba80cb0bc43a5400f88160002005c00b0db605a402386e9001e1b7c26586ef015e01942cc87bb038e18742798463010201cc37580a1000201f4205862b0ced) (ReplayFast.packedGroup 5 0x245444b805500f500663c680ef0e3d004e05980b10e090046001801b098a01f40178047001a0bbc005804f0042006408c804b0026004441585d50b5d0066001801b00fa00bc0278009001a002c17780470042005403384c507e2102c174801d0e1619943b280190f361b4439d80af06220c3c04c80950b32092400881c703da245200ec01d00760d3c011896b08d202aa011c0b309e6186c313861d038e1fcc3e3882901ce1efc38386bb00260d841d0805d025d0086382803f0f21007600e870712d6043c48a401d836e0074234864b01b1007635f86cd0266050200cc02f098a1c2c3b2881f0f360e8439d84fd04ca050441585990b4213e42d681c70a7a004406f887b0a260e14107821301da03c200ac2f10019004e04d870a801b011c03e80190006006c004804f0072005400e87150e961bec009800d005e0b4405c813f0d8202043a680ef08f2002c0db80310a9a134a00ec5250186059c01980ff0e0a1c7c18280d70236019c0668091024500660278003003600e400a80470032030c0b380330e0a19643ad801d00fd00660058047002a1bec001801b009e00240098039001a01cc1228461002e118c234849f01a21b04089801900be020c03b808f024200b4042802b02ea20cc06940198006006c0278009008e004c01c80150df61d2c03e802f01021d34122846908c60034039801708c202e40db83a10c9a1d0c262811902b2009c029806701ce188c2cc85a10f761fcc02281c70ace14f430e80970b3a02d4278835d06c2024c1bb872d06ce09e448a80190a0a052c2ac807704ce01e401b401981a206d409c401788c2118c0624015810203cc07f800905e6019c001801b009e00e426283f1008e004c01281670166021c3a684fd0042102c08c8159002a008c00b80a4802b0e8432680b3017e042423484f3002a192c30d8627013e14fc04b80188047002407980ff0042102c08c802700060bcc00680730045009e05b809d075a100a010c04f01e603fc02380090006006c01281670072021c3a680430e2a008408c8159074213f432682f300ce02cc009800d098a0fc447380e301d201cc01180bf021211a429b84f306be0d8430d81030c96155a011c27308f2053c0ed811d00b500860018009009e006c01c80f3008e004c0128167010e1d341fe802100be0bac00682af004e1184231802300da01cc24f402780060024027801b007203cc0238013004a059c043874d07fa0084157827300be003426280270bb6144c071814f00e611e408e849f00a213d2013c2af105205c402040218036131405f810908d213cc013861d0e2a20a4020400d81e600240068029093a)) (q (ReplayFast.packedGroup 4 0x144c07483850182027c07a400785d20032002c0810022002c039807d001a0bbc001825908f2001c03581db03ba0012005c00d05de011c001801b00fa00bc00a80670026131400580170ac2158c2b381c70f7618942798019001e1bdc0b58724801f01cc00682ef008e01f4017801500ce004c3e5870b0e0e118c315804b001d006638287cb0e3d005e00682ef008e000c00d807d005e00540338013098a002c00b87050f221e3438f801904c600f40b580eb0092055c275859902c2142418981c702bd005e0108045001a09640f5807300120bbc0238003003601f4017801500ce004c262800b002e007c37b872501ce091423185990096071c000840b00be0074254401f90a2131407780eb020a05640b08001081618ac2ef85db0b561f1c47d859d003e013407085450626080200bc479001a01cc403825900120bbc023807d005e0054033801300161c1c390879b0b260c940db803d002e16842cf804b0a7a1f3c00080b500be10fc03b835d011e0ddc030817d00560482010c479001a01cc403825900120bbc0238003003601f4017801500ce004c262800b0216041c0ac80010816017c00c801d0e0e1c843cd8593007a005c03b808f00aa00b40308377005605f4103401d88f20e8407786f70e4a039c12285990b42005c0e3853d00ee) (q (ReplayFast.packedGroup 1 0x2400682ef01b6001c39f81410b4214f42cc84fd01aa1eb41f880730002012c215809307421da2000c1c704ca022c33580010102102c3cf83a10b3a) (ReplayFast.packedGroup 0 0xc00d807d005e011c02780050f2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862802 : (runProg 6 (evenMask 217) (s1862802,get4 s1862802 0) p1862802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h100 h108 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u30 := (R u94 Z1500 94)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have good : Claims4 f s1862802 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1008,(R u101 Z2320 101),Z3803⟩,⟨(R u7 Z340 7),Z1288,Z2806,Z3946⟩,⟨Z557,Z1558,(R u57 Z3124 57),Z4023⟩,⟨Z802,(R u101 Z1898 101),Z3508,(R Z4121 u114 114)⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1102 u30 30) u54 54),Z2427,Z3861⟩,⟨Z440,Z1388,(R u57 Z2919 57),Z3965⟩,⟨Z629,Z1589,(R (R Z3261 u125 125) u128 128),Z4042⟩,⟨Z865,(R u57 Z2067 57),Z3569,Z4146⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1182,(R (R Z2567 u54 54) u58 58),Z3903⟩,⟨Z460,Z1431,(R (R (R u121 Z2945 121) u122 122) u125 125),Z3984⟩,⟨(R u7 Z723 7),(R Z1631 u28 28),Z3341,Z4064⟩,⟨(R (R Z912 u86 86) u114 114),(R Z2193 u44 44),Z3641,(R (R Z912 u86 86) u114 114)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1235,Z2647,(R Z3925 u48 48)⟩,⟨Z491,(R Z1472 u30 30),(R u121 Z3036 121),(R Z4003 u86 86)⟩,⟨Z769,Z1732,Z3432,(R Z4089 u48 48)⟩,⟨Z952,(R u108 Z2262 108),Z3733,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1020,(R (R Z2353 u48 48) u62 62),Z3823⟩,⟨(R u71 Z365 71),(R (R Z1312 u28 28) u58 58),(R Z2829 u56 56),Z3951⟩,⟨(R (R Z571 u28 28) u44 44),Z1563,Z3221,(R Z4027 u48 48)⟩,⟨Z806,(R u37 (R u7 Z1971 7) 37),Z3515,Z4130⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1139 7),Z2488,Z3866⟩,⟨Z446,Z1392,(R u57 Z2923 57),Z3970⟩,⟨Z656,Z1594,Z3319,Z4047⟩,⟨Z873,(R u121 Z2100 121),Z3578,(R Z4152 u48 48)⟩⟩,⟨⟨Z158,Z1194,Z2613,Z3907⟩,⟨Z473,Z1437,(R u57 Z3002 57),Z3989⟩,⟨(R u71 Z736 71),(R u94 Z1635 94),Z3372,Z4069⟩,⟨Z917,Z2222,Z3663,Z917⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),Z2662,Z3930⟩,⟨Z497,(R u126 (R u94 Z1530 94) 126),(R u121 Z3040 121),(R Z4008 u86 86)⟩,⟨(R Z780 u48 48),(R Z1788 u36 36),Z3439,Z4094⟩,⟨Z969,(R u108 (R u100 Z2266 100) 108),Z3746,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1028,(R Z2404 u48 48),Z3833⟩,⟨(R u1 Z389 1),(R u94 Z1331 94),Z2850,Z3955⟩,⟨(R u108 Z581 108),Z1569,Z3235,Z4033⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1997 71) 101),Z3531,(R Z4134 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1161 71),Z2511,Z3881⟩,⟨Z452,Z1423,(R u57 Z2927 57),(R Z3974 u114 114)⟩,⟨(R Z673 u30 30),Z1600,Z3325,Z4054⟩,⟨Z879,Z2117,Z3613,Z4159⟩⟩,⟨⟨(R u100 Z183 100),Z1213,Z2633,Z3913⟩,⟨Z480,Z1443,(R u57 Z3012 57),(R Z3993 u114 114)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),Z3385,(R Z4073 u114 114)⟩,⟨Z932,(R u108 (R u100 Z2254 100) 108),Z3708,Z932⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1253 57),Z2682,Z3938⟩,⟨Z514,(R u126 (R u94 Z1542 94) 126),(R (R (R Z3075 u28 28) u44 44) u58 58),(R Z4012 u86 86)⟩,⟨Z791,(R u108 (R u100 Z1849 100) 108),Z3452,Z4102⟩,⟨Z986,Z2276,Z3763,Z986⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1077,Z2412,Z3854⟩,⟨Z410,(R Z1363 u28 28),(R u120 Z2892 120),(R Z3961 u86 86)⟩,⟨Z605,Z1584,Z3257,Z4037⟩,⟨(R u65 Z847 65),(R u100 Z2055 100),Z3563,(R Z4140 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1171 71),(R (R Z2562 u54 54) u58 58),Z3898⟩,⟨Z456,Z1427,(R u121 Z2937 121),(R Z3980 u86 86)⟩,⟨(R u7 Z713 7),Z1616,Z3333,(R Z4058 u48 48)⟩,⟨Z883,(R (R Z2168 u110 110) u122 122),Z3619,Z883⟩⟩,⟨⟨Z261,(R u120 Z1226 120),Z2643,Z3921⟩,⟨Z485,(R Z1468 u30 30),(R u121 Z3026 121),(R Z3999 u86 86)⟩,⟨Z758,(R u101 (R u65 Z1703 65) 101),Z3403,Z4084⟩,⟨Z945,(R u108 (R u100 Z2258 100) 108),Z3716,Z945⟩⟩,⟨⟨Z334,(R u121 Z1274 121),(R u120 (R u100 Z2692 100) 120),Z3942⟩,⟨Z529,Z1554,(R u57 Z3116 57),Z4018⟩,⟨Z797,(R u37 Z1874 37),Z3477,Z4117⟩,⟨Z997,(R u37 Z2291 37),Z3780,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1017,(R (R Z2325 u110 110) u125 125),Z3820⟩,⟨(R u7 Z342 7),(R (R Z1309 u28 28) u30 30),Z2817,Z3947⟩,⟨(R Z568 u44 44),Z1559,Z3211,Z4024⟩,⟨Z803,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3509,Z4123⟩⟩,⟨⟨(R u1 Z43 1),Z1129,Z2430,Z3862⟩,⟨Z441,Z1389,(R u57 Z2920 57),Z3966⟩,⟨Z635,Z1590,(R Z3263 u125 125),(R Z4043 u48 48)⟩,⟨Z866,(R u57 Z2070 57),Z3570,(R (R Z4147 u48 48) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1184,Z2594,Z3904⟩,⟨Z467,Z1434,Z2999,Z3985⟩,⟨(R u7 Z725 7),(R (R Z1632 u28 28) u30 30),Z3351,Z4065⟩,⟨(R (R Z913 u86 86) u114 114),(R Z2194 u44 44),Z3645,(R (R Z913 u86 86) u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1239 57),Z2649,(R Z3926 u48 48)⟩,⟨Z493,Z1473,(R u121 Z3037 121),(R Z4004 u86 86)⟩,⟨Z770,(R Z1735 u36 36),Z3433,(R Z4090 u48 48)⟩,⟨Z958,(R u108 (R u100 Z2263 100) 108),Z3742,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1021,Z2382,Z3824⟩,⟨(R u71 Z367 71),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u120 Z2837 120),Z3952⟩,⟨(R (R Z572 u28 28) u44 44),Z1564,Z3232,(R Z4028 u114 114)⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),Z3524,Z4131⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1143 7),(R u57 Z2490 57),Z3868⟩,⟨Z447,Z1393,(R u57 Z2924 57),Z3971⟩,⟨Z661,Z1595,Z3321,Z4049⟩,⟨Z875,(R u121 Z2102 121),Z3579,(R Z4153 u114 114)⟩⟩,⟨⟨(R Z163 u36 36),Z1196,Z2615,Z3908⟩,⟨Z476,Z1438,(R u57 Z3003 57),Z3990⟩,⟨(R u71 Z739 71),(R Z1657 u128 128),Z3373,Z4070⟩,⟨Z922,(R u108 Z2250 108),Z3665,Z922⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1248 57),(R u120 Z2678 120),Z3933⟩,⟨Z499,(R u126 (R u94 Z1533 94) 126),(R u121 Z3041 121),(R Z4009 u86 86)⟩,⟨Z785,(R u100 Z1799 100),Z3443,Z4097⟩,⟨Z970,(R u108 (R u100 Z2267 100) 108),Z3749,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1032,(R Z2406 u48 48),Z3835⟩,⟨(R u1 Z392 1),(R Z1338 u122 122),(R Z2858 u117 117),Z3957⟩,⟨Z593,Z1571,Z3236,Z4034⟩,⟨Z833,(R u101 (R u71 Z1999 71) 101),Z3534,Z4135⟩⟩,⟨⟨Z88,(R u71 Z1163 71),(R u121 Z2529 121),Z3895⟩,⟨Z453,Z1424,(R u57 Z2928 57),Z3975⟩,⟨(R Z678 u30 30),Z1603,Z3327,Z4055⟩,⟨Z880,(R (R Z2138 u44 44) u58 58),Z3614,Z4161⟩⟩,⟨⟨Z184,(R u120 Z1215 120),Z2639,Z3914⟩,⟨Z482,Z1446,(R u57 Z3013 57),Z3994⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1678 1) 37),Z3386,Z4074⟩,⟨Z935,(R u108 Z2255 108),Z3712,Z935⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1265 121),(R u100 Z2683 100),Z3939⟩,⟨Z519,(R u126 (R u94 Z1545 94) 126),(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z4014 u86 86)⟩,⟨Z794,(R u100 Z1851 100),Z3458,Z4114⟩,⟨Z989,(R u37 Z2278 37),Z3769,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1088,Z2414,Z3858⟩,⟨(R u65 Z415 65),(R Z1364 u28 28),(R u120 (R u118 Z2897 118) 120),Z3962⟩,⟨Z609,Z1585,(R (R Z3258 u125 125) u128 128),Z4039⟩,⟨(R u65 Z849 65),(R u120 (R u100 Z2056 100) 120),Z3564,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1172 71),(R (R Z2563 u54 54) u58 58),Z3900⟩,⟨Z457,Z1428,(R u121 Z2938 121),Z3981⟩,⟨(R u7 Z714 7),(R (R Z1627 u28 28) u30 30),Z3335,(R Z4059 u114 114)⟩,⟨Z884,Z2170,Z3620,Z884⟩⟩,⟨⟨Z264,(R u120 Z1227 120),Z2644,Z3922⟩,⟨Z486,(R Z1469 u30 30),(R u121 Z3027 121),(R Z4000 u86 86)⟩,⟨Z759,(R u101 (R u65 Z1704 65) 101),Z3408,Z4085⟩,⟨Z947,(R u108 Z2259 108),Z3718,Z947⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1276 121),(R u37 Z2716 37),Z3943⟩,⟨Z535,Z1555,(R u57 Z3117 57),Z4019⟩,⟨Z799,(R u37 Z1882 37),Z3500,(R Z4118 u48 48)⟩,⟨Z1001,Z2299,Z3783,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1018,Z2336,Z3821⟩,⟨(R u71 Z361 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2821,Z3949⟩,⟨(R (R Z569 u28 28) u44 44),Z1560,Z3214,Z4025⟩,⟨Z804,(R u37 Z1910 37),Z3510,Z4126⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1135 7),(R u108 Z2468 108),Z3863⟩,⟨Z443,Z1390,(R u57 Z2921 57),Z3967⟩,⟨(R Z646 u69 69),Z1591,Z3271,(R Z4044 u114 114)⟩,⟨Z868,(R u57 Z2074 57),Z3572,(R Z4148 u48 48)⟩⟩,⟨⟨Z141,Z1187,Z2604,Z3905⟩,⟨Z469,Z1435,(R u57 Z3000 57),Z3986⟩,⟨Z728,(R u94 Z1633 94),Z3352,Z4066⟩,⟨(R (R Z915 u86 86) u114 114),(R Z2195 u44 44),Z3651,(R (R Z915 u86 86) u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1242 57),Z2651,(R Z3927 u114 114)⟩,⟨Z494,(R u94 Z1476 94),(R u121 Z3038 121),(R Z4006 u86 86)⟩,⟨Z772,(R (R Z1763 u102 102) u114 114),Z3434,(R Z4091 u114 114)⟩,⟨Z964,(R u108 (R u100 Z2264 100) 108),Z3743,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1022,Z2394,Z3825⟩,⟨(R u71 Z368 71),(R u94 Z1319 94),(R u120 Z2839 120),(R Z3953 u48 48)⟩,⟨(R u108 Z576 108),Z1566,Z3233,Z4029⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1974 7) 37),Z3528,Z4132⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1145 7),(R u57 Z2493 57),Z3875⟩,⟨Z450,Z1421,(R u57 Z2925 57),Z3972⟩,⟨Z663,Z1597,Z3322,Z4050⟩,⟨Z877,(R u121 Z2109 121),Z3589,(R Z4155 u114 114)⟩⟩,⟨⟨(R Z164 u36 36),Z1199,Z2616,Z3909⟩,⟨Z477,Z1440,(R u57 Z3010 57),Z3991⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z3382,Z4071⟩,⟨Z924,(R u108 (R u100 Z2251 100) 108),Z3666,Z924⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1250 57),(R u120 (R u100 Z2679 100) 120),Z3934⟩,⟨Z500,(R u126 (R u94 Z1536 94) 126),Z3052,(R (R Z4010 u48 48) u86 86)⟩,⟨Z788,Z1817,Z3445,Z4098⟩,⟨Z976,(R u108 Z2268 108),Z3754,Z976⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),Z2409,Z3840⟩,⟨(R u1 Z398 1),Z1341,(R u120 (R u118 Z2886 118) 120),Z3959⟩,⟨Z599,Z1579,Z3237,Z4035⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z2000 71) 101),Z3545,Z4137⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1165 71),(R (R Z2537 u114 114) u117 117),Z3896⟩,⟨Z454,Z1425,(R (R u57 Z2929 57) u58 58),Z3977⟩,⟨(R u94 Z681 94),Z1606,Z3328,Z4056⟩,⟨Z881,(R (R Z2140 u44 44) u58 58),Z3615,Z4166⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1217 120),Z2641,Z3919⟩,⟨Z483,Z1447,(R u57 Z3014 57),Z3996⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1692 65) 101),Z3388,Z4076⟩,⟨Z938,(R u108 Z2256 108),Z3713,Z938⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1270 121),(R u120 (R u100 Z2690 100) 120),Z3940⟩,⟨Z522,(R u94 (R Z1547 u86 86) 94),(R (R (R Z3078 u28 28) u44 44) u58 58),(R Z4016 u86 86)⟩,⟨Z795,(R u108 (R u100 Z1855 100) 108),Z3465,Z4115⟩,⟨(R Z992 u28 28),(R u37 Z2285 37),Z3775,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1098 u30 30) u54 54),Z2418,Z3859⟩,⟨(R u65 Z424 65),(R Z1365 u28 28),(R u120 (R u118 Z2901 118) 120),Z3963⟩,⟨(R Z621 u5 5),Z1586,(R (R Z3259 u125 125) u128 128),Z4040⟩,⟨(R u65 Z853 65),(R u120 Z2057 120),Z3566,Z4142⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),(R Z2565 u58 58),(R Z3901 u86 86)⟩,⟨Z458,Z1429,(R u121 Z2943 121),Z3982⟩,⟨(R u7 Z716 7),(R (R Z1628 u28 28) u30 30),Z3337,Z4060⟩,⟨Z892,Z2183,Z3632,Z892⟩⟩,⟨⟨Z267,(R u120 Z1228 120),Z2645,Z3923⟩,⟨Z487,(R Z1470 u30 30),(R u121 Z3028 121),(R Z4001 u86 86)⟩,⟨Z761,Z1712,Z3425,Z4086⟩,⟨Z948,(R u108 (R u100 Z2260 100) 108),Z3722,Z948⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1277 121),(R u37 Z2719 37),Z3944⟩,⟨Z541,Z1556,(R u57 Z3118 57),Z4020⟩,⟨Z800,(R u37 (R Z1888 u5 5) 37),Z3501,(R Z4119 u48 48)⟩,⟨Z1002,(R u101 Z2313 101),Z3784,Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1019,Z2347,Z3822⟩,⟨(R u71 Z364 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2824,Z3950⟩,⟨(R (R Z570 u28 28) u44 44),Z1562,Z3215,Z4026⟩,⟨Z805,(R u37 Z1912 37),Z3512,Z4127⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1137 7),(R (R Z2485 u110 110) u128 128),Z3864⟩,⟨Z444,Z1391,(R u57 Z2922 57),Z3969⟩,⟨Z652,Z1592,Z3318,Z4045⟩,⟨Z869,(R u121 Z2096 121),Z3574,(R Z4150 u48 48)⟩⟩,⟨⟨Z155,Z1193,Z2607,Z3906⟩,⟨Z472,Z1436,(R u57 Z3001 57),Z3988⟩,⟨(R u71 Z733 71),(R u94 Z1634 94),Z3353,Z4068⟩,⟨(R (R Z916 u86 86) u114 114),(R u108 Z2201 108),Z3661,(R (R Z916 u86 86) u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1244 57),Z2656,(R Z3928 u114 114)⟩,⟨Z496,(R Z1499 u125 125),(R u121 Z3039 121),(R Z4007 u86 86)⟩,⟨Z775,Z1765,Z3437,(R Z4092 u114 114)⟩,⟨Z966,(R u108 Z2265 108),Z3745,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1025,Z2401,Z3830⟩,⟨Z386,(R u94 Z1320 94),(R u120 Z2841 120),(R Z3954 u114 114)⟩,⟨Z577,Z1568,Z3234,Z4031⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),Z3530,(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),(R u57 Z2497 57),Z3880⟩,⟨Z451,Z1422,(R u57 Z2926 57),(R Z3973 u48 48)⟩,⟨Z667,Z1598,Z3324,Z4052⟩,⟨Z878,Z2112,Z3610,(R Z4157 u114 114)⟩⟩,⟨⟨Z181,(R Z1205 u56 56),Z2632,Z3910⟩,⟨Z478,Z1441,(R u57 Z3011 57),(R Z3992 u48 48)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z3384,(R Z4072 u48 48)⟩,⟨Z926,(R u108 Z2253 108),Z3670,Z926⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1251 57),(R u120 Z2680 120),Z3937⟩,⟨Z503,(R u126 (R u94 Z1539 94) 126),(R (R Z3074 u28 28) u58 58),(R (R Z4011 u86 86) u114 114)⟩,⟨Z790,(R u108 (R u100 Z1846 100) 108),Z3446,Z4101⟩,⟨Z982,(R u108 (R u100 Z2269 100) 108),Z3756,Z982⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2411,Z3841⟩,⟨(R u1 Z401 1),(R Z1362 u28 28),(R u120 (R u118 Z2888 118) 120),Z3960⟩,⟨Z602,Z1580,Z3255,Z4036⟩,⟨(R u65 Z845 65),(R u120 (R u100 Z2054 100) 120),Z3547,Z4139⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1167 71),Z2544,Z3897⟩,⟨Z455,Z1426,(R u121 Z2936 121),Z3979⟩,⟨(R u7 Z710 7),Z1615,Z3331,Z4057⟩,⟨Z882,(R (R Z2141 u44 44) u58 58),Z3616,Z882⟩⟩,⟨⟨(R u100 Z187 100),Z1225,Z2642,Z3920⟩,⟨Z484,Z1462,(R u57 Z3015 57),Z3998⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),Z3390,Z4078⟩,⟨Z940,(R u108 (R u100 Z2257 100) 108),Z3715,Z940⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1271 121),(R u120 Z2691 120),(R Z3941 u86 86)⟩,⟨Z525,Z1553,(R (R Z3100 u122 122) u128 128),Z4017⟩,⟨Z796,(R u100 Z1867 100),Z3469,Z4116⟩,⟨(R Z996 u28 28),(R u37 Z2287 37),Z3776,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1100 u30 30) u54 54),Z2420,Z3860⟩,⟨(R u65 Z431 65),(R Z1366 u28 28),(R (R u120 Z2910 120) u128 128),Z3964⟩,⟨(R Z625 u5 5),Z1588,(R (R Z3260 u125 125) u128 128),Z4041⟩,⟨Z864,Z2064,Z3568,Z4144⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),(R (R Z2566 u54 54) u58 58),(R Z3902 u86 86)⟩,⟨Z459,Z1430,(R u121 Z2944 121),Z3983⟩,⟨(R u7 Z722 7),(R (R Z1629 u28 28) u30 30),Z3339,Z4062⟩,⟨Z904,(R Z2191 u44 44),Z3635,Z904⟩⟩,⟨⟨(R Z269 u5 5),(R Z1229 u86 86),Z2646,Z3924⟩,⟨Z488,(R Z1471 u30 30),(R u121 Z3029 121),(R Z4002 u86 86)⟩,⟨Z764,Z1729,Z3427,Z4088⟩,⟨Z950,(R u108 Z2261 108),Z3724,Z950⟩⟩,⟨⟨(R u7 Z339 7),Z1282,(R Z2722 u54 54),Z3945⟩,⟨Z546,Z1557,(R u57 Z3123 57),Z4021⟩,⟨Z801,(R u101 Z1895 101),Z3506,(R Z4120 u114 114)⟩,⟨Z1005,(R u101 Z2317 101),Z3786,Z1005⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862802 ok1862802)
