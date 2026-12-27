import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2468319 : Store4 := (node (node (node (node (node (lf 155653) (lf 59926403964965) (lf 1794259) (lf 3195179)) (node (lf 5436219409) (lf 12148170915) (lf 7315693605) (lf 11543085063)) (node (lf 121506840682651) (lf 33539064504349) (lf 139104127393965) (lf 13423149096)) (node (lf 125905692565667) (lf 680003) (lf 16846250171) (lf 125357211287616))) (node (node (lf 11074084997) (lf 11879702695) (lf 1108007568553853078) (lf 3522875)) (node (lf 945853788618670227) (lf 12349513892) (lf 9076870067985174806694) (lf 15301640199)) (node (lf 12819112095) (lf 35738356244527) (lf 131407411994799) (lf 13892943916)) (node (lf 56628540153895) (lf 127008023060679) (lf 1720444884831944766) (lf 16912449603))) (node (node (lf 92918464454789) (lf 62126769446957) (lf 68725718605853) (lf 3514795)) (node (lf 7895918115861830975622) (lf 106115288719541) (lf 16846266603) (lf 1597592)) (node (lf 88521223381137) (lf 140200686117047) (lf 811059) (lf 126455917625396)) (node (lf 26940786663461) (lf 1925325) (lf 141304291786944) (lf 15436734566))) (node (node (lf 918828891648401540) (lf 132503030833297) (lf 140202699612319) (lf 3375485)) (node (lf 10404369013426501148690) (lf 94905178115550791936065562) (lf 110016382146554406048989228) (lf 13087506460)) (node (lf 8338730055520019054755) (lf 35738221944865) (lf 16577781975) (lf 139650191573046)) (node (lf 1400875) (lf 15906480269) (lf 3244303) (lf 138554572243056)))) (node (node (node (lf 1335429) (lf 130303739076749) (lf 14698569875) (lf 3375413)) (node (lf 14026940553) (lf 12282388627) (lf 129757741858980) (lf 12214255623)) (node (lf 990879889489084556) (lf 68723570860061) (lf 9298240007368015970476) (lf 125355600674856)) (node (lf 125905692598437) (lf 1728707) (lf 1711436586065690684) (lf 139650862661696))) (node (node (lf 13221798021) (lf 12819226795) (lf 14967087323) (lf 3440961)) (node (lf 1237015) (lf 1396149973036711958) (lf 925799) (lf 16107233392)) (node (lf 14966579355) (lf 35738356211743) (lf 1974385) (lf 131952938975276)) (node (lf 100616656707747) (lf 114912455614661) (lf 9445881521099734106334) (lf 1695944))) (node (node (lf 110511187435657) (lf 91882494582086001678942224) (lf 16980353243) (lf 3309933)) (node (lf 101715631349911) (lf 106115288719513) (lf 15772442795) (lf 1753240)) (node (lf 725166411895472272) (lf 105015911309471) (lf 2023635) (lf 102266795671606)) (node (lf 10920688686960707141640) (lf 1053962173398220994) (lf 3227907) (lf 15302574180))) (node (node (lf 647199) (lf 132504104607889) (lf 778333) (lf 3506557)) (node (lf 102814874558611) (lf 102816351084699) (lf 139104127639781) (lf 125354795368476)) (node (lf 55528894275619) (lf 106115691389089) (lf 8523849851) (lf 13893058618)) (node (lf 102816082665643) (lf 1712335) (lf 3211543) (lf 102816082665643)))) (node (node (node (lf 1335443) (lf 1062946280693907596) (lf 1720516) (lf 3506485)) (node (lf 7674638256168252833928) (lf 1482805) (lf 1892455) (lf 12886007872)) (node (lf 2214846491) (lf 35738221912093) (lf 69826572574827) (lf 139649252048936)) (node (lf 99517413499013) (lf 125907840344261) (lf 1153060609606910172) (lf 1753155))) (node (node (lf 319495) (lf 16040583343) (lf 14967070931) (lf 3244363)) (node (lf 118207768879251) (lf 100617327796375) (lf 7584129065) (lf 10470227996)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 1153054011731837136) (lf 102266661453876)) (node (lf 127005875314855) (lf 114362699792520) (lf 9445881518900173848766) (lf 16107765872))) (node (node (lf 7379454313395251101828) (lf 106114751783081) (lf 14832738461) (lf 3482023)) (node (lf 101165808427158) (lf 101716973658265) (lf 68726792478821) (lf 16912679036)) (node (lf 2885984291) (lf 140200551833775) (lf 2056371) (lf 13423263798)) (node (lf 101716705222821) (lf 14027432133) (lf 3350935) (lf 17047404670))) (node (node (lf 1433745) (lf 3959857203) (lf 1585318752055590944) (lf 3408255)) (node (lf 981871590655615122) (lf 1126004372998078618) (lf 132507057823949) (lf 139648446742556)) (node (lf 29140078338053) (lf 141300197630113) (lf 8523833403) (lf 131953878499386)) (node (lf 129205167022243) (lf 1712209) (lf 3490077) (lf 129205167022243)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 1108007568553951430) (lf 3424567)) (node (lf 1812127763) (lf 101167217918116) (lf 1108016365720846502) (lf 1105999)) (node (lf 6375596055) (lf 68723570810925) (lf 140203907735783) (lf 105564659515436)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 140754468831452) (lf 15435874371))) (node (node (lf 1630343) (lf 35737416622121) (lf 16846119067) (lf 3211615)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 7315742763) (lf 12215058486)) (node (lf 4362346513) (lf 106115691405471) (lf 1153054011731607728) (lf 13423247412)) (node (lf 6715398561535624495238) (lf 876623) (lf 141304358904001) (lf 1753295))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 1826911) (lf 3252619)) (node (lf 1269787) (lf 864792845495894168) (lf 68727060930605) (lf 98966515908636)) (node (lf 15235063971) (lf 9371810785588483047582) (lf 1126035161941164210) (lf 125356540198966)) (node (lf 792726454291169416) (lf 15906480325) (lf 3547567) (lf 139653278580836))) (node (node (lf 927837191354318982) (lf 3691405331) (lf 15772475619) (lf 1245319)) (node (lf 15944730714125) (lf 35738222026805) (lf 132507057627309) (lf 102265856147496)) (node (lf 95119098552483) (lf 1153027620231053472) (lf 16980598971) (lf 13087801408)) (node (lf 1053944579064422562) (lf 1080978823360118984) (lf 3227943) (lf 1053944579064422562))))) (node (node (node (node (lf 286739) (lf 97318390292645) (lf 1728659) (lf 3244331)) (node (lf 9731940489) (lf 12148170899) (lf 13134568224772871192612) (lf 11543830572)) (node (lf 121506572230797) (lf 68723570860085) (lf 9298240007368016167116) (lf 11274936360)) (node (lf 125906229436579) (lf 811075) (lf 16846119099) (lf 126456722931776))) (node (node (lf 13221568645) (lf 12819243183) (lf 9076798001593970114710) (lf 3350935)) (node (lf 29139004465171) (lf 1499191) (lf 7584145509) (lf 15301927012)) (node (lf 14966595743) (lf 35738356244511) (lf 8855513644349823500462) (lf 14362705964)) (node (lf 56628540137507) (lf 7896134315035445444742) (lf 1720444884026638398) (lf 16913031292))) (node (node (lf 92919001325701) (lf 35737416572945) (lf 8389369933) (lf 3539297)) (node (lf 7896026205551489900678) (lf 101717107974313) (lf 15906726059) (lf 1638552)) (node (lf 106113677893785) (lf 140200686117039) (lf 1666398938913718322) (lf 131953475846196)) (node (lf 2751782949) (lf 1794243) (lf 141304157569216) (lf 16107823216))) (node (node (lf 918828892453732493) (lf 106114751733905) (lf 140202699579551) (lf 3391869)) (node (lf 87421711769747) (lf 105015911276699) (lf 132507057873125) (lf 13423050780)) (node (lf 1351717) (lf 1441187619047702576) (lf 16577781943) (lf 105565599039546)) (node (lf 32438613270563) (lf 8707854109071898083468) (lf 3326223) (lf 139654083887216)))) (node (node (node (lf 1597573) (lf 792728653582860428) (lf 14832787653) (lf 3391797)) (node (lf 11879587985) (lf 12550824099) (lf 125909249589412) (lf 12214919222)) (node (lf 120956816408716) (lf 35738221977645) (lf 9298226494919463764140) (lf 126455112319016)) (node (lf 99517145063557) (lf 1859779) (lf 1711436586065559612) (lf 1638467))) (node (node (lf 882795696314450053) (lf 16040452267) (lf 14832853203) (lf 3522881)) (node (lf 1252017190627065862) (lf 1396146124410372118) (lf 7584145449) (lf 16912449543)) (node (lf 12819095703) (lf 69823350956087) (lf 141303419363565) (lf 138550008840236)) (node (lf 127004935774371) (lf 110514274869385) (lf 9445881521099734106302) (lf 1753288))) (node (node (lf 110512261177481) (lf 97318524526761) (lf 14832853149) (lf 3211631)) (node (lf 101715094462601) (lf 101717107875993) (lf 9224444023324234498218) (lf 15302066276)) (node (lf 864779649745649808) (lf 140200551866551) (lf 2023603) (lf 105565330604086)) (node (lf 97318121824421) (lf 1679437) (lf 3252619) (lf 15436791910))) (node (node (lf 647215) (lf 8855234388183685070992) (lf 778321) (lf 3539325)) (node (lf 120409073885339) (lf 138001260044443) (lf 130307900350637) (lf 126454307012636)) (node (lf 29140078370853) (lf 141300197744825) (lf 8389615723) (lf 14362820666)) (node (lf 102815948431523) (lf 1695943) (lf 3227927) (lf 102815948431523)))) (node (node (node (lf 1597587) (lf 1062944631225090188) (lf 14765670596) (lf 3522869)) (node (lf 1204243) (lf 1387141674136125476) (lf 7449927719) (lf 1597575)) (node (lf 2214846487) (lf 68723839311917) (lf 110620845065368920025317422) (lf 98967589650476)) (node (lf 125906229502117) (lf 15369576645) (lf 140754468946156) (lf 1753283))) (node (node (lf 1122439) (lf 8781505959783715651750) (lf 16846151899) (lf 3293515)) (node (lf 100615985504407) (lf 105015642742935) (lf 827433) (lf 11275534376)) (node (lf 1318945) (lf 69823216705583) (lf 1153054011731837104) (lf 105565196386356)) (node (lf 127005338427555) (lf 114362699776136) (lf 9408965512754617893054) (lf 16913072252))) (node (node (lf 86321394720901) (lf 132503030849705) (lf 16980353181) (lf 3359091)) (node (lf 101165338640520) (lf 106115288604825) (lf 68726792478765) (lf 17046896766)) (node (lf 2886000675) (lf 140200551833759) (lf 1859795) (lf 12214460470)) (node (lf 101716705222793) (lf 14832771277) (lf 3449251) (lf 126459138850916))) (node (node (lf 1302663) (lf 3557187619) (lf 15504023779) (lf 3441023)) (node (lf 981886983952629915) (lf 1126004372998013082) (lf 132507057823917) (lf 94569274638376)) (node (lf 55528894341157) (lf 869299194036617376) (lf 17114833147) (lf 138550948364346)) (node (lf 837765199746654370) (lf 132505178579145) (lf 3522845) (lf 837765199746654370)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 999917328870719638) (lf 3522871)) (node (lf 10403111059) (lf 12349513906) (lf 1071983720075411622) (lf 1695879)) (node (lf 6375858207) (lf 68723570810909) (lf 132507192058031) (lf 11543273516)) (node (lf 8412490009117514285188) (lf 13758931077) (lf 2089087) (lf 15436636262))) (node (node (lf 1122313) (lf 62126769446959) (lf 9224371956933029675162) (lf 3318163)) (node (lf 118209782145171) (lf 9076626847213796245654) (lf 7449960491) (lf 12483493946)) (node (lf 88521357631641) (lf 140200686117051) (lf 1153054011597390000) (lf 13893009460)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 141304224686273) (lf 15301640271))) (node (node (lf 112710479093893) (lf 132503030833321) (lf 8523604059) (lf 3449251)) (node (lf 32437539397651) (lf 1531963) (lf 68726792429645) (lf 100066027552796)) (node (lf 11476983971) (lf 1581121) (lf 17114783975) (lf 126456051843126)) (node (lf 828755251310133384) (lf 13758931085) (lf 3227913) (lf 131956831289446))) (node (node (lf 1187857) (lf 3959840803) (lf 15504007331) (lf 10470088732)) (node (lf 85837127663781805736280076) (lf 35738222026797) (lf 139104127590605) (lf 105564391079976)) (node (lf 99517145063587) (lf 9445602264933327044768) (lf 17114816747) (lf 13423345728)) (node (lf 1417261) (lf 941365585509941392) (lf 3326247) (lf 1417261))))) (node (node (node (node (lf 9518817198302440767492) (lf 130304007577771) (lf 14698602707) (lf 3309867)) (node (lf 10805715085) (lf 12550856883) (lf 130307497435301) (lf 12080021511)) (node (lf 87971467575436) (lf 33539064438813) (lf 9298240007368016167084) (lf 13892911144)) (node (lf 99517413531813) (lf 1614019) (lf 2072701) (lf 131954281152576))) (node (node (lf 11074117765) (lf 16040468655) (lf 1794139) (lf 3375425)) (node (lf 29139004465157) (lf 34638307680295) (lf 843877) (lf 15435874311)) (node (lf 10671579287) (lf 69823350956091) (lf 9372026984762365821102) (lf 125355869110316)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 141304358953151) (lf 17047249022))) (node (node (lf 110511187370117) (lf 62126769446953) (lf 8389369885) (lf 3424613)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 16846282987) (lf 1245263)) (node (lf 106113677893777) (lf 140200686117023) (lf 2056439) (lf 138550545711156)) (node (lf 3288670247) (lf 1925315) (lf 3162371) (lf 16913129596))) (node (node (lf 918828892453707908) (lf 132504104607913) (lf 1004422578034032798) (lf 3416479)) (node (lf 102815008792731) (lf 105015911211163) (lf 139104396091627) (lf 13892812828)) (node (lf 29139809902627) (lf 1441187619047702560) (lf 16577650871) (lf 13087752250)) (node (lf 58827831877675) (lf 778319) (lf 3178773) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 1062946280693907620) (lf 14765670596) (lf 3424565)) (node (lf 14027071633) (lf 12550824083) (lf 1062975421309026468) (lf 12482723847)) (node (lf 120957017759884) (lf 35738221977629) (lf 9298240007367613317292) (lf 131952670539816)) (node (lf 125906229469349) (lf 1613893) (lf 1711436585126035516) (lf 1638595))) (node (node (lf 73735) (lf 12819226791) (lf 16846135515) (lf 3547567)) (node (lf 87421443301523) (lf 1396149973036613654) (lf 843817) (lf 16912539772)) (node (lf 14966579351) (lf 69823350956079) (lf 132507192107185) (lf 139649520484396)) (node (lf 100617059377319) (lf 114362699792580) (lf 9445881521099733975230) (lf 15302459492))) (node (node (lf 110512261243017) (lf 106114751783085) (lf 139103053766813) (lf 3285391)) (node (lf 828750302635278472) (lf 106115288703145) (lf 1941613) (lf 15436284006)) (node (lf 1335331) (lf 140200551866543) (lf 2056419) (lf 12214362166)) (node (lf 92919941079177) (lf 7315628109) (lf 3260675) (lf 16107880560))) (node (node (lf 9961593105864873607174) (lf 1466419) (lf 778273) (lf 3359103)) (node (lf 102815008776339) (lf 855786745484361882) (lf 139104127639725) (lf 131951865233436)) (node (lf 29139809902597) (lf 141300197744817) (lf 8389615707) (lf 125356808634426)) (node (lf 129205167038635) (lf 1827023) (lf 3277079) (lf 129205167038635)))) (node (node (node (lf 1597603) (lf 1062946280693858444) (lf 1802436) (lf 3359031)) (node (lf 1543675923) (lf 1387141674136125460) (lf 131407143297191) (lf 1638407)) (node (lf 2080595991) (lf 68723839311901) (lf 132507192090855) (lf 100067101294636)) (node (lf 125905692565637) (lf 13490495621) (lf 140754468946140) (lf 15301640259))) (node (node (lf 1237127) (lf 1450033) (lf 14967070875) (lf 3342667)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 925737) (lf 11543969836)) (node (lf 4362346527) (lf 106115691405495) (lf 1085498367919390896) (lf 12080144436)) (node (lf 127005875298467) (lf 647245) (lf 141304359002353) (lf 17047289982))) (node (node (lf 95117487743109) (lf 132504104607919) (lf 139103053652125) (lf 3424627)) (node (lf 828750302635278472) (lf 864792845495992488) (lf 68727060930661) (lf 92369446043676)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 1859763) (lf 13893025846)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 3482023) (lf 131956697071716))) (node (node (lf 1433735) (lf 3557187603) (lf 15772459235) (lf 3539327)) (node (lf 981886983952621714) (lf 1126002723126591642) (lf 139104396091597) (lf 98967321215016)) (node (lf 55528894275589) (lf 1153027620231119024) (lf 16980599019) (lf 139650460008506)) (node (lf 1053937981860438178) (lf 132505178579089) (lf 3178789) (lf 1053937981860438178)))) (node (node (node (lf 4630814725) (lf 7449468971) (lf 1108007568553951382) (lf 3359035)) (node (lf 12013723795) (lf 101167217918116) (lf 1108012517094375590) (lf 1753095)) (node (lf 10805829787) (lf 1564735) (lf 140203907735727) (lf 13087637548)) (node (lf 8412526037914533249156) (lf 15369543813) (lf 1720444884832075870) (lf 16107044931))) (node (node (lf 1188959098322862084) (lf 35737416605737) (lf 1810525) (lf 3408225)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 16040960235) (lf 12886147136)) (node (lf 106113677910173) (lf 106115691372719) (lf 1007715) (lf 14362771508)) (node (lf 8486322024707295297670) (lf 1679555) (lf 141304291885296) (lf 15302516836))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 12913288357382577569822) (lf 3187075)) (node (lf 50031738724379) (lf 94905178124558541550665770) (lf 68726792429613) (lf 102265050841116)) (node (lf 12013854883) (lf 35738356260913) (lf 17114783959) (lf 131953610063926)) (node (lf 828759099802173576) (lf 15906611405) (lf 3162383) (lf 138553901154406))) (node (node (lf 3288473613) (lf 12282405043) (lf 15772442787) (lf 11274616839)) (node (lf 85837127663781805736230924) (lf 35738222026781) (lf 139104127590573) (lf 11274838056)) (node (lf 125905424130211) (lf 1153027619828400288) (lf 17114816731) (lf 13893107776)) (node (lf 26941055131685) (lf 1080978823360118928) (lf 3457321) (lf 26941055131685))))) (node (node (node (node (lf 1204357) (lf 130303739125925) (lf 14430134419) (lf 3178801)) (node (lf 10805715081) (lf 12282388643) (lf 129757741859012) (lf 12080701492)) (node (lf 120957017759898) (lf 68723570860077) (lf 8855504637150434525356) (lf 14362673192)) (node (lf 95119098552453) (lf 1630403) (lf 1711436586065690716) (lf 138551351017536))) (node (node (lf 13221601413) (lf 11745452199) (lf 6241869851) (lf 3408193)) (node (lf 1243008891726479364) (lf 1396149973036711974) (lf 6913040425) (lf 15436144742)) (node (lf 12819095707) (lf 35738356211759) (lf 9372022478413690945710) (lf 126455380754476)) (node (lf 96218610196643) (lf 8486466157489704943750) (lf 141304358756543) (lf 1638479))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 68725718491165) (lf 3457381)) (node (lf 88520954929289) (lf 106115288719529) (lf 16040943787) (lf 1695896)) (node (lf 106113677861009) (lf 105015911309487) (lf 2023651) (lf 139650057355316)) (node (lf 3288670245) (lf 1925339) (lf 3195139) (lf 17047347326))) (node (node (lf 647185) (lf 132503030800529) (lf 1144036915530023070) (lf 3441021)) (node (lf 120407194837147) (lf 138001528610971) (lf 132507057873069) (lf 14362574876)) (node (lf 29140078338083) (lf 1441187618913386528) (lf 2056315) (lf 13423296570)) (node (lf 10994736874783114616866) (lf 909391) (lf 3227925) (lf 10994736874783114616866)))) (node (node (node (lf 1335431) (lf 8707655931444491223180) (lf 1802450) (lf 3473717)) (node (lf 14027202705) (lf 6863008549520194945170) (lf 129757741613220) (lf 12483354682)) (node (lf 1302559) (lf 68723839311925) (lf 1957999) (lf 138549740404776)) (node (lf 125905424130181) (lf 13758963909) (lf 141304224653533) (lf 1597519))) (node (node (lf 188423) (lf 16040452263) (lf 14832853147) (lf 3195211)) (node (lf 100615582834835) (lf 101717107859607) (lf 925797) (lf 17046757502)) (node (lf 14966841503) (lf 69823350956063) (lf 141303419363537) (lf 100067638165556)) (node (lf 127005338443943) (lf 110514207752328) (lf 9445881521099197104318) (lf 15436677222))) (node (node (lf 6198790635083801870468) (lf 132503030849709) (lf 16980353229) (lf 3342703)) (node (lf 87971199107208) (lf 106115288703129) (lf 68727060930667) (lf 16107372656)) (node (lf 2617548835) (lf 140200551866527) (lf 2056403) (lf 13087719478)) (node (lf 101716168335497) (lf 100344827939109294114897932) (lf 3293443) (lf 16913186940))) (node (node (lf 1302673) (lf 3691421747) (lf 761889) (lf 3383707)) (node (lf 120409073868947) (lf 1126004372998078634) (lf 139104396091621) (lf 138548935098396)) (node (lf 55528894308389) (lf 141300197744801) (lf 8389615675) (lf 126456320278586)) (node (lf 129205167055019) (lf 1958095) (lf 3326235) (lf 129205167055019)))) (node (node (node (lf 873787397950718084) (lf 3288719403) (lf 122609976533143) (lf 3408183)) (node (lf 1812111379) (lf 1387141674136010772) (lf 1108016365720846534) (lf 1638535)) (node (lf 4228112407) (lf 33538661785629) (lf 140203907735787) (lf 102266124582956)) (node (lf 125906229436549) (lf 125907571875973) (lf 139105000063196) (lf 15302418532))) (node (node (lf 1368199) (lf 35737416622125) (lf 14698569883) (lf 3539277)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 1925227) (lf 12080840756)) (node (lf 4362346525) (lf 106115691405487) (lf 9445818464107209818288) (lf 13087703092)) (node (lf 127005875364007) (lf 745551) (lf 141304359002305) (lf 1753167))) (node (node (lf 95118293082253) (lf 106114751766697) (lf 1135028616763637916) (lf 3539315)) (node (lf 101165808427144) (lf 864792845495992472) (lf 68727060930637) (lf 94568469331996)) (node (lf 11476967587) (lf 9371810785588751483038) (lf 1728691) (lf 14362787894)) (node (lf 828759099802173604) (lf 14832738501) (lf 3514795) (lf 138553766936676))) (node (node (lf 1433759) (lf 3959873587) (lf 15369789603) (lf 1245191)) (node (lf 1286173) (lf 9224227823600260169882) (lf 139104396091565) (lf 100066832859176)) (node (lf 88255274378863047984037892) (lf 1153027620231119008) (lf 16980599003) (lf 12885450816)) (node (lf 1053944579064430763) (lf 132505178546321) (lf 3227941) (lf 1053944579064430763)))) (node (node (node (lf 9463472261) (lf 7449468967) (lf 1108003719927611542) (lf 3391803)) (node (lf 12013756563) (lf 12148162724) (lf 1108016365720617126) (lf 1753223)) (node (lf 10805829783) (lf 35738356244535) (lf 140203773485287) (lf 13423181868)) (node (lf 1368103) (lf 8412634141899923931268) (lf 1720444884832075838) (lf 16107724912))) (node (node (lf 84122371432581) (lf 35737416605713) (lf 8389369947) (lf 3490145)) (node (lf 6715326495144419672198) (lf 9076653868811560468630) (lf 15906726115) (lf 1245251)) (node (lf 106113677910169) (lf 106115691372703) (lf 1007667) (lf 125356405981236)) (node (lf 1384489) (lf 1794253) (lf 141304291885248) (lf 15435874383))) (node (node (lf 918820095555379332) (lf 132504104607917) (lf 140202699612375) (lf 3219847)) (node (lf 10404368998033204142098) (lf 94905178124558541550665754) (lf 68726792233005) (lf 105563585773596)) (node (lf 12013887651) (lf 35738356162593) (lf 17114783927) (lf 138550679928886)) (node (lf 828759099802157192) (lf 14832738445) (lf 3211535) (lf 139653412798566))) (node (node (lf 3288604689) (lf 12550840499) (lf 1876069) (lf 11275395112)) (node (lf 88521223397517) (lf 68723839311931) (lf 130307497500845) (lf 13087604776)) (node (lf 99517413499043) (lf 565315) (lf 17114816699) (lf 14362869824)) (node (lf 59926672416811) (lf 1761491) (lf 3522857) (lf 59926672416811))))))
set_option maxRecDepth 524288 in
private def p2468319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12624c7c459083126362b280bd0571262e2a885ac919f1da44674989850a261e2c081ed05dd26162c084bd098626142d5415d82ba15624c2c54b05dd260e0cf81dc930316e428c853288431584419441b88361524210497f8ad2162a179c5610742108201dc03b019d0bb6179855105d92426137890892fb10b421782f090370fdc40d497b80ae04124bcc5190a7125de169837c92eb02c420e4973816e0342306c5690c1910ae2158429083125c61eb83d3075920c6287883092df0cfc19e807892db09bc40e496b8e0225a625687ae90cf098c433496786a20d4c03c4965816e035242ec04d10b916c602380908b5f16c42a285ae919f1a3c03c460d8c1a233c2c549638152116420e4961898e07d24afc17903d6082a4aec1eb02c1256e133804b03b925662b485a092af015c0a0810c92ab01340ee45db8cb2176a4a9c55b0a32125a4a8c4f50b2121de1638876929f107c210840508cd0f7e1ef805e929b15bc4a5c4450b15252616682a0928f0c3c3c446358c6a0eea4a2c3ff0821250e3288364928309fc14f493f833e0afa49ec27105f20a5249dc26f055524e6229840e90e30aec15c822d10e122161818884926f10442ab829e926b0bfc3fb4933853a24c62ab8410925f01341d7492d84de23fa405c3031015108e0548459084524ae12e824d00f11fd63fa806c8bbf177c03647fd8ae61ff43da45fd825203d22eac5d50bf924a605880a0924f06c415b492581760aea318c6310775248e2a78545124302dc20f49158136245248fc0b7057122ce06381d48ffb15cc3d287c7116615d42a787fc923b02dc445491b83520ada48cc2fb06c5245e02e821491b7153c46d4915824a03d2489c397091524460f68212921f11cc474490d816e0aea485c4730ac22162484c1a1054d241e12084d90ade0c7c2c48905900e0d8a481c02f00620aaa29ec53d0b1122c6458859307ae22ca475c44911d52406142833505e123fe18c829291fb051c13182d306f523ee09188f9811601e22f2c005014e171432e85e491ef11cc44048f5831e0e7424548f38a2a11e424b48f1816601e2477c32b06c523b640688d291d7100420648e982fa1222336c66d0cde1822473c6150cc12396129807891c7138c46fc475090d1ac637186b10dce0ffc46f86eb094a1ba4470c3930821237e1ff86e10cf60e842b0888b0162237400b847b093a06ac0aa86d510d212cc37448dd808a0e541d747fd8ffa236a446c5731119236e1c7840c84ab09a412a807891b30fdc03c42258116089403c48d784e20be414948d58cbe171a469c5690b1123464068588919f196c33348b18b32165427284f5116123361d0888b0aa61272465c129086a119a464c57105b9231e29f85a0918b0cc415445f18a7e162a1a4c5f100f203941a482f08be307a42f848c38726121a460c477091122fe31783ba8be30d1c17745d78bae17c245ec55f057122ee1a6834f00f122e60f582f4916f114c450c3ff081d21e619b887882430bc417a8121114122d62a9840e916715d4458c577079122be18582f90e2d22b61a1834500f122ae0ee815503bd22a619a82b8914f0c3c36848a584a60772451c30b061e1caa450c22900f1227e0be81da913b11cc243489b82fe0a7a44cc4fd0911225e0bf8298912b061412d81de91270f641eb8590912306c40ed488f8ae61642446c5190b55222e1d08561083d22262b484dd0b11221e2018410910b15bc2c548838a8a0bc2440c393091521fe0d48287057521f61a0855f0b5521ee00b8385070e0eba1f0c20b041a0f8402f4879867201e243bc1ad10df21bc19e88758a960af2439c22310e3048403c486f867a0ad2436c251035a07722f9c3e907d60ec22ecc5d90be521ae0d7807890d30e4c42f848a90cf094403c486582f60a62431c28105312186200840e90bf154c208485d87420ec242dc55d083921661d0849c90af215c12b825b0f09215e38c82650e51215627e859290a7182c31346018cbe1802428c5530915213e16882d30e65213620180a08c8b196c32247658eca1a3c00b484b859e0b4437d4849825203c2423c54b0535211619885a0908701b41dd85df0cbe18ba420c3c708ad20fe32882a8907b1214208466388a61652320c80706cd18fe320863e8c7b198c332863c90770ffc20f482f85060a6a413c8270cd918ae315882f0b4120e61ce84128c37176430d48378cde19b241ac5790ab120ce2398498906311642ce482f8bb219d2416c3ff083920ae2298596905319cc30cc65b0c31209e33786248c271764309482587fe1062411c403081d20860b181de8ca7194c2a1481f84ca04fc1bd45e385a20a822e8c06d0ba2178a40ec16b0525206e02b809090330c640b98292902f011c361481582b606f20ffc2dd0b1207fc1b1481389e6064c244481189e61222407c16f052520362e98666901709c414a480986ca201e31388058cca198a401c4090ab1194631286158cde18522e5c0070022066a2e4c0050b961722323c6510c8d200613782948fff176431547fd8892113c1e447fb80de01c41aa47f9800a0eec2e486590c61174e2e9860c8fef15bc2c4460b8cca182a3fac5dd0cba181a172c2e504211fce0d881dc878b0f1400b47f18f561fbe1c9840c8fdb1fb43e984a90fa91fb625784a50fb51fae3ac87e9895e1d723f3c24106c5) (ReplayFast.packedGroup 6 0x113c4d04a15858a1b22509c39d070917762ee866694230ca42f6c13506c9173615582a70b9a045c2f680aa941f0c3c17f873094030bfc500499585162652506c28d01d20bc2472c26711c9282e137832b055122a614288a893e305b44f84a09813a031247dc6a907ae23ea503c32b055214fc2cf48f1859225bc15b82b9036e23c2502c565016e20ea501c28705120e12320c6410b19280618783130e621c5c150819102fe20bc3b249ff8b12203414949fd901a22124fdc22f0371037e16e82df0972037c2f7863488131024141855893f311cc40949f788b22562088c32302220d92325c6010c960f92088c11105bd27d63d887cd12161f6a4f9c56308f606d424c49f18bbe05942e3464985fe0c0c39944e18662167a1ddc4e10776192245ec341117927be141865c93db240c34449eb88ee12323e2c7c5002a002c0098664934b15dc2ba86c7001626924f4c4ef0b21279e2ba85770ef926d64f089b493cb1df427a878493c713dc28087c293c313bc27d87c38f8600540058013002d26d63ea87bd09ea005400589b493af13dc4eb49df8aea15dc39d46798cf21c6249fc31d127d269636385750aee26924eec27105f20b7a4edc2fd13b304dc1b24919864a2462160c27d05820a6a4ebc4fd0fa927561c4838b0ab126f62b089bc93a708e4190836293a313f42cb49cf87020e0c32949c78e0a271a4e6c50f0931272e0c882a0927b0be449e49c9864a16824e3c00b002a004c3194827904e0d924e2c31d06e50e461c88486938715d427485969383214c14949ab86fa0ddc19f892a8efb1df44d5493d927a0c944e0499f8016267a4e0c85306c926fe4df841e936313ec274873b8e7626c23aac755002a002c009865c937f02f42338418937b0e84239890b092e08bc29281b9097a055424449bb82b215624d0c00b134126e627b8598936f1c8439484f51353002c4d449b5802618ea4d9c73b0b32165427284f50aee26c600a8013001619624d5c0150026002c32d46798b2a15dc2cc850109da1df44d580150cf126be414859e93471da44d149ad8c4e182c40e49a39356268a302c4bb000b001430281e6935716542cc85750aee140400549a98026005431749a78aa6106248cc23d1231269600a80130cbd268e2ca85990aea15dc28089a1802a004c3b2499f802a004c32643e783ca0f9a4cec99d0dae0bec36e499d85fa0c4438b49118ab6147c24b4125824a026c062490780ae082a47dc54f081d22fe11d84cf108509360cf82ab0152073e06781cf01a106ee19a82c911060dcc126892b016606ea441c25705a60dca40ac39d0052140c10a41bb850a0ad415c85450ac60bbc0f581ba8f4b07ac4c980148f470a344c380128f3f100c206479b883610742b083a48f2f11d42ac4793851a0a2c1e1478f80920fdc048478d84e609d42e4477987ba1d3e1ec84128e6f160c34582f08e3b15fc17746c1849a097436046ff8a96220a370c28d109902b61468403015a03b405046c190f201e407282ec8d2f10bc2c186970d5f0a2c17a46a98a9e1042351c55708251a6e13782a88d3309bc15346978b060f0c345828d05e9126e24d8547093d1a2e07783c28d070e14209467f804e017a33dc2110416139c27980150016067233cc0130cb5005e35480168ccb1ab4332465f8cf2197a32ec68b0cb9196e348865a8cb31a1c32c46578d3e195a32ac6a70ca9193633d864c8c771a8c31d46378d5e18da319c67f0c6518be341862e8c5b1a5c31643c98d360f22311c6990c450e1e01c83868d2700dc40a43a787d60e9a1d1c3eb07450e961f583a487931a4c1e44015802a0f22005c00b0791004e00983c8802f1e7c00b46658f46005a32fc6c1002d19763a780168cb71de400b46598e6e005a32bc793002d19563cd80168c9b1b8400b463b8f2e005a31bc7a5002d18ce37f80168c5f1c7400b462d8f1a005a311c78f002d0f0e1e18016870f0e1c00b43898712005a1dec3bd002d0e161c2801687170e2c00b45fb8c4617ea2f7c6230bdd0eee31d83ba800b18ec00245cd8c9a17322fcc6590bf117de32c85f68bd719642f545e78cb2179a30fc65f117d171e32f85c680db197403645ff8c5a17fa2eec65b0bb91786332861e8a87195c2a145dd8caa150a1e7c637079d0eee31983ba80db177403645cf8bc201b2002c5cf000917362e6800486930a141a443e787ce18ba458c385116123361898906918b1584466481f85a6207a44bc4ed122121b6140889a8a2709dc462445d858e21b20d2c03103490f961f38512807b0f9422e402d805a00f2055c02f015508961f7822487db0fb447d43fb8502225a028c03300a1013e019804e87d30fa41fd43fd87d20ff21fcc3e907f1030601a80c0818b00d406240bf806a02fa061c035018520561138814837700dc0dd452387de148a0dcc037037106f601b81bc88cf0fb4233439f870a0e7a292c3ef0a4911961f68464874f0e1c1d343a3870e0e8a293c3ef0a4d0e961c383a492c308ac4b048cb87da232a4cdc5610742125a497c3a1125d23560558873800a23542f445c78b8e0012337c4b3096a1f52310c62d0c411876337861c8beb022c43945c5800a05dc2e2865d0be9266612c80788ca719bc329499784c2093c03c499583d60bba4c9c58105dd206e024881a8c5f0eec289862f0cbe192a4c8c41d0aa6)) (q (ReplayFast.packedGroup 6 0x112c3aa4ab983d2082a55bc58301d60bc24c9c4c31325014e0a2805302192ad6140829a92eb101c4ba4ab388861632558c16d02ca1722557c4f109c61f124aec28b08f605e44ae4a87881e2a1c54249cd833e2732556c4f909ce1f12555c0eb02152aa60f684e70a2a132a553c58109860bda552c85f090d2a8e4618a838726217a40ac4490b2114361698047019914161cd881481df0034077435d8a0a0f04286406d86ba01b2418c56110612056013881490b30b1c42c4a6b801a29aa435c5b510d526fe2b289be8f4b0a2c3d24871950621c24a6c309129903be2c180ee924315944904aa188e6122254fc4730721292e27883909253101c49449b793c226da492c5651249278e277889c93c313b44f149a989d22782488c47912211c8639089a891fb160447e47c784fe292a33fc3db0cfd0e9e01c83a6874b00e41d2432186c60d9c19081390b9d080e3e3800b04052a760f482ee9537062c14e4a7394d20312538c08700a1290e0f682f49287250c34c43e3901a1632101c7c7002a004c31b405580aa001c01480210406081c178809107c604040784737825e10c423340ef81de0a340088007078e1cdc53982f4931b098c52148598ac606c41d08859093a098c128898c90b306c442c85550a8e06c453848df8726237a54cc4e90b2526362aa898c874700e41d1498d92de263403c4a97850a06b41a382b6952b11ec1c5404184c601040ef4a9388f606ac24c4a9181d2042a547c2bb02560ada546c4031516155c14e4a8b82f6062c1c44a8981d21b82543c4510896002a542c411081e0f5c1cf4a83806a00dc15d4a8185060a7253fc1d70042077253ec18703bd246e143891a94f713644694a7194e20adc0ee804b12dd20c61d0899b1062106253cc18f03bd2196140886494ef0c4c4444a758ba2134426d863494e708a40fa4a71806600dc0ee4a6b851225bc535807894db12f42934a6b81720ae2521c04b03bd285e14381b50575267e1438386833b001c008819c9333088c4cc498186360c343c3494b8ad2252a492c289124921d6239818f02fa0e1c24e46e58dca267a15ac875056923e608e88f8893f15841d0849e91fb15e42c187c491e308a4116816090c7060c43148d98506207e167829a8ecb0c1416f4423802a004c00583c9051e27520a4c6bb0ece108c3b1814911b20b4c18b871704ae01340ef818702f21d9406980b10ed51da62a78412857b0b4c131825112de01e405982bc8d1f02bc069414991e21dcc46c84230ec603dc3b4868f094a12bc3b3876f0ee216ec13281490e921aec169804d13020774304819f035e185434c831d11fa207c03c414984ca0b1c0d885630fe6256c026896f06f60af408f814891e3111418d88d908461d8c25284af0ece1dbc3b8826511e219ac30986bb13030994169804d03be1fcc0b188bf0e9123c62c6858b099a15a44c087748883110452148d989661be2446c56311e121ae2b98a3f0ab6223412a834311b1217650b871688471d9c3b4868f0846058c0b781730df21c5c252876f0d760134257885d0ed61dc41fb83a10ac2096c412883b03b204b4435489185962242532c04d0596233e05b80d2884729943b380f70d7612bc3b884a50ede12cc37c8a6d14d6182441b86150ed621741d083f7140a233c3a481af084529ae02686090c2a29bc3a4826f14d529be16580b301a929b6252876f14da12cc37c84af0ee212943b7835b02960fdc42e4a6d82461dac1d08561104929ae3478769009a299c3a480cf049a02a4154831d06561dd428c855b0932127c2a688b5074216cc214812d08c929a606b811f01a5299e16581b103ba035c069811f11c929963b3830d0ed21a3c149826d04de1d2435d84b3094a12bc37c876f0ee20b2c0d8804d0ac60aec0ee80b311c9298e2fc85ce94c316d42ad888c90bb1dac42e86ba94bf05a40ba878d0b8e2976051829494b7115427a859683f3085410584e703f129560a28a54940f145423c899a8847158424d849d0a1e14642a987750656281c21185a294b3145423c849893431da422689a094af242c3b54a55827a01e2529c473121627ec4cd48d992f228fc46c4977828625da4d0c4551341262e1a0855f06ee0dd44c5822494a30e845024a3f8a32156c2d4812f0b5522fe13782928c0f096c299406d864e0ca42e8806d0c0e22fc21f8443147e18d41248a4f8ad6134c2c448bf80da181c2c5858d0ad615b445f884309be09224c1c9830555293612388bf89ae22fa525c28105061d920e0c26f0ffe184c30d81c106c526be24e8497033e143c4d786989493050c0684a478a921042522c43f148715b42c541c1854e07041494a4186c60d9c50883270272210a121c24302720d9a51ec43d081d262e08f81231315133e2678a3c947f08ec45f8843147b15ac2c44a3b91a60cac404498b93160ae251cc31306c528de1438563036a0afa4a7c41b083e253c2ab812f131928d60c2829894671cc40b7876c94630ffc2064a2f88f21562516c4110046034a515c449081d28a61ca8410944f04dc238480f84de203a512c577144711242ca49a393461c5a50bca23134613b450b4a238b2616642ba8a178ed2112450b48b189de164c458854d090d28861eb848e943f062c0bd8764943b06040ca83c494270a7449982830502284a50dc473093928662ab840e942f) (q (ReplayFast.packedGroup 6 0x2814516838696fb0ffc48e870096f7113c5afc00b002a2d7a5bcc57b0afa00525bbc03f0282033a5bac4eb091921be1648b65036e21ba5b9c3ff123a1ed25a3c2cb03622d1c50d899f05752dc61ce841092f30fdc4bc4b6f83620af25b6c1b1057a07725b5c57d08be16ca5b4c57f14192d9e1ce819509192d960a3813f00f12d8e2088023150922a605b88a896c315f422f85a8811f023c1f44899831222625afc0130cbd2d7606880d7016a011c03c4b5b828201e25acc00b0026005431d4b5788962cba5aac8e50fe5206e229841484c309840a0881a96a714c4047853296a306d424e489f8352227a5a7c797165d2d3601f80d6969301245a44b4b809201e25a4c14101ad2d1e02182cb03620ad415d8a7f0bea03325a2c04301a524fe1b1893f039119261488b450c920c3c3b14b45968a1e1a5a1cb430dbb0c3417c86dc90fb16dc2b9887c968b0be43b94b438ec60c0436f4a7f8aaa06c424e8a7f133d2cfe23988f5167e15625a0c7b1095e1eb259fc1b1133e286a59ec6e515fd2cee2398393118623ac27484fb16692ce6597848a95bb0ffc56e4b37880e15624cfc289133d2cd60058013002a195a599c4b30f592cc60058198965f0e741cc83c9165b004c00a83849657004c00a800b0ca92ca61c9847313c6230c3e689a907fe11243f74b2788ee1562247c39909fe123a592c4511301254e4a9866e96470e5420a4b21802a18b24ffc8c302c613344ff49e58f0a13944f24b1f896a1ec258ec10f08cd262e01a8039083d21f64c5887c963700d401b82b496330e345884b1788e606242454b1582aa06e2589c51909312c4621e8414931f0e844c74811831211cc408489b87fe1fba1f5c3eb11352a1e1f58a8690b30fac42c486787d6219a571c3eb15c519ee1f5867a801f0fac00748f987d623e215ec3eb0579108e1f5842294d70fac535494f87d6253a533c3eb14cd29561f58a5490d70fac43548b187d622c2446c3eb111923961f588e493570fac4d5400b87d6002a009c3eb00251e8e1f587a292570fac49546c187d61b0200ac3eb002906ee1f581ba92df0fac4b745f587d617d24b3c3eb12cd22ee1f588ba915b0fac456499787d6265a438c3eb10e109561f5825482430fac090487987d621e203cc3eb00f12c3e23984f311852c363ee830f0f051e963d2875e9617232c20e4b0991461e1c18c871893030e6c20a46ef93021bbc18786de928f251c3f24b0788a61b940f686d6960b21d40eb4b0380460e7a554c089011e0772219c4330ab118363068292937f11e42c08aa8855f26fc1d0883b055e12724e0c9c106cd2c061c9841495ff1bbc228844b0f891b962298449089e1b9257dc32515f52bf614282ba937f154c1d08825137e10a445a4afb85f20d9217dc2fb15f30c7c1b14af7830a25023f3c30b0fcd091e09c824706cd2bd618b880089af062c15042e183ce0b82223c4d7088e16323c6c78d052d2bce1c9894495e301640864aef887a25fa576c183032e2bae201838882b7056c0dc4ae984fa0b1414e4ae7815e0aea572c27d1591247e2b2891e93b70c7c4ed49d9861a276256cc1931281269e4d384a095930b1414d45d1827217423dec187159117ce0c2894887df09dc56c43eb8be60fac1f747b98b3616fa1f7c4b30f790fae2f983eb07de12b43dc4ae1847a0c4c3634999861e234a4b1c09505551f0611f88428f731f0423984970ac21ee23d4c2c304fa0a6a382c61311ad1b1e477880711a517ce38287a90be6013436348b9859a219244dca8f152e01e2357c66f0e1912c639f84b30de90d263e9816f0e810b9e04a85e48413258c2d0400f801e002445c81eb04120d2417389070d5e0a2c44d84b10cf619ba258c1eb05ce2b8448382090d5e003c00488b9069212c24afc4b30fad2576228810c896317d42588127132e19ba3d2c30f0e95082600780091172017410487a4920f06ac4ae46af801e002445c81eb06921abc48380e505da17d425846af8516226c0078009117207ac1a487090cf61aba483c709132e1abe257870c85cf2b84104800f120e12c409382e71332257a173c28b1136082448384b105ce1abc0078009117207ac1a484aa920f003c00488b903d608241a4828b113617d4483867b095523c62bc8662869306041a482128d5f0a2c0f582ef05ea049c104800f001222e44cb89070cf512c60f5800f001222e408486af08a200521a4c4eb096108260f5800f001222e4145805d00ae005443c88bb08fa1abc2c0812706920d6447882310412132a483c1eb001e002445c828b02f2257c483805d002a11f435788f1024e01e2571c50109da005233dc21109f219ea258c4ff002912ae57184b10fa612ac3ea44b1894e12c43ed4ae38e121c34251870a95c3003c00488b9132a23ec3d24adf8f6212c43d64add871e11442064adb8b260f742ca4061820e042c042806095b30cc41534ad784fe0a6a420c3c110811d56224844f0ea91e36052878c917303ac2c1879311711c7619d871c95ab0cdc1764ad3873a1a8a1eac53907aa14ca561cac3081e0ffc3ab4ad183e21aba567c5d30cce2222566c0eb02112b2e27285989593016410a49ef850227ba563c33703de0bba562c02908212b0e55d87570ea2281c3ad84a50eb2138c46f4ac183de0bb2357c5810d5d2afe2718488957b281c3ad4abb88a2) (ReplayFast.packedGroup 6 0x3dc4f887dd0ac2103c208884107ae1f14214841907421eca4f8c137088a27c25b9c6b107fe103c20883d7095a112c5b98b33096619bc5ac8a070fa514fe44583a10a7d2dce1ff840f089610441eb84ad165e0e4c3d78b1f09c61454585c531011f023c2994a95855e2a5437a83ff081e112422789c708222c2c3858561170a0a0c1408633072a1c02585cb0b07fe257a5a4c283050218ec1ca87ac95d701c41ac4a95806e0ffc15784ad152a2ccc25987d30ac2222c1d0840f016a20942248466958b12cc3924a9789661f4a54ac4ad07fe2dc425a8a95081e10442248393165e26a43d784790ac22a845c2887f03060a0c1c34a958e822a5c39c49af88922cba463c3ff16910abe01b88c7055e1c1c3ab8ac50f9d0abe4638707118e12b415748c7806e0ffc57588c70dee1c3c195856912be1c24252870b0ac21c044c583a1111623744d780b11529257e20883930e01231e1ff8b49118e257c562c32b061e2b140e0866b08d225fa463c32b081e104421e8393118e1eca5a4cb1b167712cc3ac4b1b88220e4c3a84aeb87fe00dc45b8aeb0dee1b541958137061a0d9431286270e0218543058a0b117e02a40b1888b10d21c2c585c4a50e112bae01b8aeb06562bf409b830d12860d94313860b038622fa57ec8b70d612bae256875b0ea212cc54b87589323185c338869b0d32167c054819f0a1e2642414c12701e116862b883ef10521682401c28d10052b1619581c10cea25624d3c4e50e75253e14680e91486004a179c8370c2a0e84179853f815214fa463c1c1061e253a29fc561055a0aa40cf853f118e167c22c850f134d2a5e1d0856108e626f443f8b9693e30c544f845d1826a17424f8c80912fd26b65978412924b15e45c748cf804e0e7a0e0c30f03810d5e14680b106ad227e18589ad1725224611e8a3890ff127424b815513f51b9e0cb81830c651a3e19583250e910d5e2038b8084eb2b14542403786ae00dc5b987d084e709cc13a85e486af00dc5c687d0811b274c4f8403b84fa0b2c315808c806f00dc13e803b05960d5c315c04d008600cc14e817b031a2bac5424357806e09f401d82cb011b1a3c03ac0d3053a2a6c01a817b15160e142084037807618ac01d82cb00ea158c01b808d06ae158c16586e701661eac39e804d1692224406b807902c604cc54b88d70ed51b9e16580d301a22e7c02188710aae280c208462b8c5602343bf462b80761dfc16585650c5629941d243eb8362158c43a889086af06c42b182cb0dce1cf409b87ab009a22440ee816311ae1dac14283eb0116035a046c1b10ac60b2c05b862b124a21fc5a2838680eb023403a856506ad0e5e0268396811b01d42b283a70076023402687c9072f0e4c1d7408d8aca1eaa03ac08d00ea0d5e25287ca80eb00ec1658075009a233a046c03b059600dc03a8a65074e1f2402682cb113e0ec41d7839710f6280c05780d5011a21c203ac03b05960e9431587aa806f00d401b807300ea2c6c57e8356929f19ac4bf492386ca189431388370c16231c149473787ee0ec2315c0b7129d00ee01d8ba70f061dfc528877a807700ec383803b174e2df4385403b807609f41628087053a0d1e3d584b30f920e4c0cb81830822100c32b42af868e1f2a01dc2af174e00ec3b587370e7a1eac25984b512321f243e68b0f0e450d1e3d584b3167500ee1578ba70e6e0d1c5c483ff14a21ce4599803b16e22e8a1a3c0b70aca22dc1ff8a510d6210743b38137172a11642b883250c560d92157c28515922e9c1a386ad01ee0a141868737096612d4491803b17521eac3e487cd0cd62c3c3ff8b9a8077158c05b8b0b010e00ec41d83ff055e2c7c59984f316e22a840c08386924712cc5ce8563050a021c1ff82af106a11cc59946ad8e821cf42b180b710760e8439c4347850a2e9c39b8563068e1cf404382af0e710d1e5d387370d6212cc25a8bad068e1eac3e487cd08e62a8c1c98a4b09c610542258b34868f158c14280b716160d1c01d800f0d5a2ccc31683ff16e11ab61d089230d5900ee04380b70ac60ffc15787b30e3e00ec3358aef95de103a5d6c8b7173b1eac59dcb3b0f911cde5c687ca80770c2c01d46ad816e0a1448e82f311961cdc17845ff887a228201dc5ff0ffe00ea1a3c285068e228c187800f0d5a199402c8b7700f22ac60728b9c94bb2ac413a8a5c972b0bf45ca4bab8b0615625d4c7cf12961b9a043c565016e034c068808710e12e3605b8b8c974f2e9c05b84ad0e0d2e9e24884ad0e0e2e362b2883b07fe0e9420e840f082210a41d584670246033a49fc3110b2a165c5c68712807708f40b58afb127e04cc01d4ba588da0d925d1c557133e248247ec8fd02412bee1858b9091af235c57d4ba18e7a0c34373468387121a0a5cfc047028203325adc13b16b527262b889c8973b04ec0824b9b8e7a1b9c3918137061a2e425a5c033169525ee00680e912f601e25ccc4f50e752e5e2778488972b2d0c3984b93861608f41b14b91847a0d9a558cab10f1b1e341494b8f8b2a165c5c6c4f70b81285e2b18a169147228c3a283130e252e2e37a830f0e1d2e2650786490e892e1e2bc859291af214c46b491982d6235c4298918868f158c0db8347057d2c2e144840701762c2c0504b858aea28ba5a8c47b16a12e0e16580b7140a0e9402680d2970303a40504b7f816e)))) (q (q (ReplayFast.packedGroup 6 0x20dc1f789cd0b3d1d560c188c08ea7101c05d841c8db3115436c474b850618ba3a3c5950af2268a378c27d058628d21bfc38306fe120c3ca46e58b0603ac3c982f08db313ec2cb46ab8af21652343ca4f0f8118de2268acc84931fd4124442d88ea12220acc4e516bd01d622a80378a02165a019c033006e1d1c1ef87d90fa201d42598710806f00cc3c480370ec205643f28947085a0f7c3ec83590e2209bc3e887b5009a193439686370d0e189c3058805117e12042c6463784de193439683ff14521c4418f8775094a1f7c483888b016218da343c3ff145227641b286f10266033c05480b10d3618dc30b800f100a22143ba464d903213741f1462b8a9e160c2c089ac8a7f284452787c114810d661ef8358885b10f445087d087bf1f441ff88e10f69080e1c9820311ed0d6625987d8865f0e4c49b820395da10420acc0330fa21ed41ff832d08220e3c1c982030fb212bc25287e3140e1f7a087c4dd1475017e338880515dd00ce0ac803300be022e03a877e80bf00dc019874b0e66017c137877f01160c741988763021e1dea179cacf1031043e1ff86910822103c5148393071e10f43c0810f152a115c217842d0f2624a417b81eb0709043e3c38719161205cc306408b8f0e1dfc1ff877b0822103c5148393071e10f43c0810f05e62a543b1888501161982179c7870efe1dec36f86ef08ae252c214866105e62df2087c719161205cc087405f8066017c3bf432d880228aa091c47711d1017e01983ff0822103c224844f0efa017c1c98781094a1e0c2578a070f09043e13782930c12022e30a88371701017e3bd803382b200dc019805f00ea0b4404587570f9e0cac16887ab174a0134069897f006a10f4546840e8117022c150882f10ca062c332408b95ae280203ac2d107fe1044150829b105e21940c5854b13160e1202fc033006e017c39e87570656022c3d587cf174a01d446987c9099a2a8a045c30f0f9d017e01b803302b2017c3a2872f0ad20cac4138745065627c436c8a0f11460d5c00786590086061c02c802b072a1ce202fc0370066056402f808b06560ffc091804d065a27c43d086ab021d0cb6195832d0ad2209a196c3ff081e104457f83930fae12bc25287e1140e1f72091c32b0f662e94577408b861e1bbc5848649001e0d5c3328043030e016401583950f65017e1ff875f0f4a1d4402f86db088a04dc4a589f10cd619a4197832d0ffe184c31f836701162c6c3ac408b826e1d4c3a686890f1a1294040875b08e215844c7405f8ea215a41ff8b1b0eb2017c45a8415072a01d434783570cba003c38a8a770cc2129441b88310eb501d65d288d312fe120423784691245017e3ac8abb094a2af43f5403387be05641688ad7006600dc1ac805f0a7e0cac03a804d01a6035c054813306ca189430a85130ed501d61ef81590f5600ce16883ff116e104420784490066048c32680750a960a0420e898b070a031c0c5808b03bd01d6168862b00e919360068b928247048c233403385a2035c0688033008618ac05888c68a7f1d5c16883ff0ea201340698a29016227bc03a43df806e05641ac805f0e5e0cac1ef86d9026e0d9439e862507fe185441b87390a7e1d04252873f07261fbc42f8487089226c21efc359116e1cf202fc05f05a20a8414d81850aae09fc49c899c80bf1a1c1ef86d9172a0c442bc8713127e1124227873b09da07b45c385c104b608441068179030e0f1402f80ad15d61e8a1efc93908a60f7c2a784010b82165c52d89a687bf114c33185990aa2153c2bb85750ef22e5c39d435986b21d540ac87ab0d3a1e44026810f0d6224e440d85490802100c1c98395071e195c3e48b35095e12943e687cb035629621acc8b707fe0d643aa832b0d6204dc4ec89430c4a189c0188615106e182c45f880102c6053c05180a5081e11241ef878b0a7e21a43cc84a50f290f7e19589d90c4a185450580a907fe056408785c7006601342f4879b163a02aa1acc29102b200dc186830b05f20d6445b892486b31b5c5a18579171e11242278b070dca13b45c385c104b608341088179030e0f7c326807100de0d643d1492597421c8c3b5845312491d5601b8757006e1d523c6c5df0b9e297c3c647558ea20ffc208840f07261d543f58759140e12943ad4827974a162c234846f104e2562045c0d714d2022c0a54ba58cc219ac41b87ff174a25625cfc2d1173b0614150410f865603dc09b830d13b2250c3128627033e18543058a0b117e2004054809502c600640a780cf0b8e07642f4808b0156043c0a54b9b82c622fa5cbc2d105352e4e16884070162034c026879a9573092c55c4b8d82f6062c32e4b89826e0c441b24b8586162072104c615106e082434d4b818a7e2df6252878296e712cc3c04159806e05643bf86fb095a1e0c259877b0f02294c47b815512152a561ab800f0cb5273e45b877e92bf1e842b489ce90530bbc41482f4918f0a041c2434788f60abe145883482b30abc0ac83470e0d210609b831506c90d1e39e84ad0f960d1c25987c8868f0d1c47b87aa82b30abc01b83ff152a210437b870f0dea0cac4f886d5081e1044228844b087a271c4af870902b21be417f897f0cc2129430a88370e0214fc385415987fe0d5c13f8581053e00a431981590ab21584252870a90832a542df803707fe231c19584ad16e6) (q (ReplayFast.packedGroup 6 0x1d6c03c8b4b06520c9c03d826107661bac1c98445026e0c543e98a97049229d43204b818aba139c27c8b2b08be24e429585ac96ff1efc3cc86a50c4315bc17f831f01c619ac2c58a630c2a18943104a638ade0bfc071866b0b12162c1e6831f04ee0aa44ff86250c3a0b7c08a8099084e201c06f49ff863e15bc17f858b0c4311bc1b240e3863e09dc3ff861b0c422be41b282a705ba044410c807f038a298c071464b8c96079a48bc0330d990bae4ff870b0b0a1a9c18c831b06062c3439386eb0ede003c5bf805d05d6061c32a80e908a2042a175c05d04ae245c55c820b07ba2954175810893ff159c2a681bf152e12d44b587db14962dfc3b78271060627fc4404b7f8b061604595481b8726206a5bec9c3073a23ac0054b7b89c613c40054b7995461eba5b7c70b12d612cc3e984f315452a562c58a950b112db6140817b053d2dae228838f08291a463488b610d7a1dfc3bd878107fe103c208844b165a2df41d0891100652d863bf8af30ef52d5e02681da880b101420c845f006517f621a85fc96a3262c3b14b47880e02c420f490986fa0dd40a3887891cf2424473888495ab051c1be460581d6042c47e80590f25045e15582a7022e02aa0a8cad50d99001610e801911920b7c2cf84bb02a2025c0024513843a0064198851307de23242cf8095029e18123a4c74905252cb61ca838f16592d0e434839711ea05f41c34b3f8e4a129439343c98792005400580130d052c862a48ad8963b153c2bb857508261de4005839e89c315c42704b1b86320bca42bc16302e6215c0ef4b1387e60eca3dec1fb10ae1ef240cc80d103129ee2c08a7a960f0fdc29c4abb8c12198455d829295ab1b0c2cd86c90ac20ffc1d0888b104a04b42338429081d29ce2248b7a942b21e44c949bb83da1b0410847a994aa07a456a4541826e0c441b3433389ba222433586670c2619142a08292843b0ccc16e821d0b3d1e5e2ad8b1289ff13fc27580128a17160441444c9877e0f1c28544ab94e6034a050c1970141003613e800d053502ee1ec84148143060c1c4400d801a228450a400d88a2112c2af827d053e1ea458d83ff13762c1c003800d0142004c05d857b145e1e5c42685590336040c25f84c90422265c2554b0784fa157c228829f16360ffc4dd8ae5160e197a58dcae50d912c1e13e829f005225124ddcb7913752bfe47b8183032e0e1a060c11f018128be2bd8a2e95df046434d4aed96ca00ca11bc327046e28e24f0cb870b2a11244f04aab88962aaa282c059005614140f6820a95d710445ab840e885b13ac216494d807a11c2403c31f129a201c4204a7f965e29fa405c885101a202a4dbc3dd0a1126d60b988be83ff15bc18986170c2a1784402862503fd19461b286510d3502160858085020d223e4f089b709ca1ca222ac40508be107221dc3f70a75039e2ae86ab111e11542728423126e101422f843b0a3a16b407383548e9309bc1388748935326a44da84e50fa92b8e40485889127224c27d889c956f16d44dc405585e2039417781e900f22adc492899707ea015448b4835853e20d414d4523863e1d7a22ac4f508aa223a263c4c70456148a56cc3c900262752567c5730afe1dca566c129086a119234ec7b70d39212621a88489087055c4b0469d8f221a744214abf89be163213dc6331281078e13d81e311912ab62c08aac9487160452148fd8216041c02e805711f92a46548805d01712af6007865495771204469489585a22252557c74107421cf2515ca2b0b31225602688948a8315042414835830a0b621d6c727001e02e432a417f802e05fc394404f87260ebc1d68089009e00844344347868e20d2556c4c305e920d641a8a9b851a0e1a54ac43f09a7137c2698634950b16043cb4a7f89e2121a53dc583165d19c6338895894bf100c54249f787b610524f8c32b13e126462b486090c1620dc4fb8990821f0c4c0874a5b88ea2afa52bc39d0829249e2398aa1090e249c51ac029070928ae27a89a4941f2b8c2cb4a0188a2112c05c47a5809a010c542464f832e0a722fdc4a50f590f960c587a4843f09dc30a861d106e0fbc464859f043e12ec0d283e50bf6193a4eac00b002a27524f7c76f0eda295c3b3494785fa0c444a386bb0df22e7c38b41a584ee15c40d283ee939b036407d4687846e1a1a02ac3bf00a91f0616887c0935b158c4d649b18ac62d1a4a3c35b128d22a62b288a8932315844c8468786261a1a29fc3130a7d015603780548f83151c3e049ad858e2db22d0c3310b41193618c864c934f158c59f49a387fe2dfa3c6c2d10f19263e2b18b6e9317152c53f40a1851202824a7c04b0e6d251e07b8b94927f15e417848a9859222a2286c1470a191d4e2b28752927315745b549378aba2d82493c56316a1249627b8aac919f13bc55743db87b6233a0adc22702b5241613e89ee913311cc44c4789896a1aca120c313048224143c4490d8aca2432491c4f7170d23a627d8720918f004c0058b208a8709bc0e0854291832b643914827899a234a3fac1911281069616e80e382a6069205cc94f0b02004a050c0b901c602823f5c82f0c651f9602380d68f83153423d8a9b13a91e960bd86648f1b2e743924789862629ea3bac183032e005a373c18d0dcd1d8e2b189268c6718cc0c2817b031618ba319c6f3032205fc31947618c2a) (ReplayFast.packedGroup 6 0x15fc37f82f10b560a2c1158961040a0de45b286ce935b0f744be87c2934f06ac24d46db8db62b0c3ae43c5806a0f1459e86829337197c1ad859b0065124618d8800884b124421244c78922131a073cb5101cd264657f80e6931f28bc073498b89222cfa3cbc79701cd224e44980e6868f0d1c07344218842039a3b0c76101cd23ce47980e692f326440734927924e039a4bbca9301cd1f063e080e68ec71d8c07348999132039a101c20301cd0fae1f580e690ff21fc073496b94a2039a4b4ca1701cd254e4c780e6906720cc073493f9652039a497c98b01cd24764bc80e690232044073491796aa039a437c86f01cd24464d380e6921f2c5c073490b925e039a483c9ad01cd23de4d880e691ab254c07348c5960a039a456cb0f01cd216642c80e6913b26fc073488d920e039a418c83101cd222e48e80e6893f127c07348759436039a435c87501cd215e4fc80e6907b266c07347f3913a039a3f6ca3701cd1f7e52980e68fbb299c07347db940e039a3e9ca5901cd1f2e55080e68f7f298407347bd93c6039a3d7ca3f01cd1ea643580e68f3322340734783953e039a3b7c9f301cd1d6e48880e68e8326f40734727892225aa385c90f01cd1bae47b80e68dcb231407346cd9216039a353c88b01cd06ce0d980e6836f06dc07341af835e039a24ac49501cd06ae0d580e6836b06d407343a18742039a28dc51b01cd147e28f80e68a2b145407345218a42039a23dc47b01cd06c60d880e68ab7156c07345618ac2039a2b1c56301cd06f624881bc89431284073449b8936039a24cc49901cd127624e80e6892f125c07346a589221fb228cc51901cd11e623c80e688e711cc07343a789220e9a293c4910a4d0e9624883a48d3f1fcc073453b89c614c220dc2650a7501ce08082ec8073064c23a8b74806b01cc01c80350d3e20ec20d855d08ce10a4450469385a624241bb826310f10cce0b98332841f15c428940058ae20012073c7af01ce1f6c257820f0fa50cd619a828505dd195616985d7809a035a1a4c2450a5d0cde02682d303bd0bce1be837704ba21e2175c27106060a4a10fc377043e0df2130c0e5127d087e134887881cf098407384b30e15039e07387830d4e0994175821f0ede0acc366421f81ce1e0c175821f04ca25a43a083010dd625dc36642b385a6242210fc2b30eb60bac073878304ca14a436682d312d21d0413781bf0d4e24241ba837d0ede051c5b288ad045a1f7c2b8821f0c120a4c0b181d685d725a43a082b30eb609bc0df826101ce1e0c29485bb0b721f743ef856905d60bcc3938abb043e1dbc1a483370dd50d2617582b30eb625a43a080e70f0616e43ef85bb0fba09bc1308529088a1ebc366860d009a0b4c42b421f8662087a19bc78304ca1a9c19b83490f5213e427380eb16550cde00783370caa10ee0748a01020d0cde29487bd15e213e4273844b16550bae07387830b761f744b487410a521a9c181831b06321dbc3758727001e0bac32a87bd030e016427c84e715722cac52a844b15e10bae4b4874106321c9c18d86eb06061dbc17587830d4e03a450687a9066e0ce44bd42b385661b32212c3f700e214e4536843a8567039c3c182c70d4e10941a0896f067a2bb402387af12b60acc06a44258f5e1a9c0738783058e0994026845d16ca0dca1d6c04314f10d2652a87a903d203fc108426184c21bac3e98b790f96138c1ff8aea84c31f4c3d7826109de2a8a130c7af072603dc5518411082a13c42008456841f2bcc3e540e7841e039a046c2430119083e1ad89690e822c3418682f906161bac3b787270af213dc41540e781ce1d6c3e586cd0f5e0ffc5c1870b096623843e940e792d21d043cc86a504de083c07386250c4e18543058801117e00640b1883d0d9a1ebc3e98349136a05a4385872704b601340ec819f054e0aac194809511a9083e1ad891681cf0a8c4b4835b0fbe083c2b985b504c21bac22980e70f95098610785b50ae625a43a08529026e276418e831f0ede27843938afb0e161a9c36687cb0f5e157455e804d0b5a145c22f8b2b165a2c4a107c9690e82284413787bf0f321a943ee83ad0dd614bc222813713b21ebc1078afb047e193403687d30cd621a43098b9a841f1a943df89690e821f745bf86eb026e1f2c193831d0d9a11143b7857f04de0a8c2948727170209845bc820f152e058c38582490526061c0bc807d0c2219542eb828d139a24a2107c7270f5e1b3411a85290f7e1a945bc8a970e160924026807b03b21a4c107867f076610541f98456875b1b345bf876f12d21d043df87990d4a0eb4372883d0fa626d44068424907b21a43d746e592d21d0413787bf0f321a940b182930ba6199c3e583ff084a1f4c41e8b78884b08dc13784dd0c9a2e3c221853e875b1c9c1d68ab516de061c21287ca875b1c9c353805900ae01741d688bb0dc92ad63538aab1562265c10a84f909ce2caa030c3bf155603ac012806092d31b3455a86a705a21c2c2598969065e1f4a5cac0b101a52e4e141884c971f15b421f8586908b15c44224abd8aba16aa55acab5105e1a9c150829b146a24c253ac37d06ee0cfc43349178b36245a297c137061a0d9a212c357157909862bf855d063a1f6c22f89390b5a14bc2da87dd0fb60c7449c851d08be10940fd855d0f7e1e6435386a508aa209405b80b5074a))) (q (ReplayFast.packedGroup 6 0xcb4233495587620ebc1e8800a92a30e841ff875b13c210420d2c33103490cce18c8332843b15c410e4061889601824a5c3bf14fd1e5e1698796840f0b24103475d85a61d72029c14700a500d61638034923b0c2c4da490780e227ca019c5bb006524061ee8a20806716d401947bb89661eea3c1c4fb0f0523fe2b083a10939234647f831911a1237e46f84a50f75237e25687030d8a00b43d3476186621d82019c0330da622ce0a888b3094a1b2a459c6c915e61b0a414c3a908211f8e17f8af88f3f0b3c4e546c18d82082a125c259049601e23cbc9b7035a22cc43b451384e20c0c2b788851016183433086150c3a20dc2894085810a0484083477585122b9a3b1c1ed09d6084a3aec1470fc91d3e1108b148e1b051c3cc46ff84da1e62376c04d120d1b860d882c704ca256c4b380e68d2f0f5c1e983b2805b0e4c1cb8945074d00060168001022d1a2e23b838a8c9f0b4c4aa45b188e61e5a2c3c4730ab1143618187f68a1727342084207840e141609f82548a070e845a344c789de1f2a1ecc2c504fa193a15ec57508f2145426541a989d2237a041c2d30352246c15e833d12ce22ac4db8083011216c21b6c5bb12a10da623d8563050e15621aeca65074a28121aac57910550ce628b811e866b239448e42e3894a0a662ad811f8b5616a42998b53025e21e411188bb06a902fe05f812b023e0de2135c83905e1081e1028375067a26da102c2c906ee0df4134896683a70b4c1b6886701660ad20bfc2cb0ec504a616581b116ad04760598078817706bc03c40638636252a029c2630b6100ae0948771023a1e14015817f00a6018c05d8779081e1f0c28481eb0d2d014e3f0806300a61f8c26680170806074c3cf87c30a12160c48082f505e21d740f48207063a0ce41b489410e86081418d897b0dd9081646986610c2a1a6c05486e083a300440f5800f105105fe3c2802b0fc2018c02987e3099a05fc3a181d1002e081413587c30a0614242c18477030207ac4ca833502c20c743ae819f0d32185c40288d284d70f641ee86fe840b0c6c18c86ed001e1ca20e8c05300c6004420181d303a226b417885830e9e1f0a0e8c4030ef20ce4284892b0b7a2424367417f853220bc3ba817f024f07ec1ae411d8ee21e14094802b00c60474093855300a6074400b81d30f9a24a436741d38d16131a0e8c4a508f5049e3ea89d7135211dc0778016823b04a43b887850056018c4c0811d135210043ea87f10faa226c3d8411d8af2014c08e406380a60f1c26084bf00c626a408ec4a50f9a03c61ff85610ab1018e3f080530fc61b3c40f805313260c7455689e30986130419a875d078e13343a1826f00c6005c414800f0e520c6446986610cd61854309869b103a02a4286870c80c7004404d850d0e1a19bc58f84eb033221a2029c28b051a005a015c505040a130401582f50aae27e2015c7850a0a08141e383c1000e161c2768a0100a603c403b806f023a018c28581270d460b8c2c7837904d607440e9802a85c70b8c351858f06ed014e229805294030e543d845878b0e0e740148027072a0d74105825715be1c322c3c4cd09820cd43ae87e10fc615a40038a0100a610f42c386610c2a24c450187431326278c18e869b0d9e02a45bb40538d46014c4f14a01878e24c428542058a0a1e1450082049407001c13f829f0eea06441ae4a0193021aac500836b10720dbc5a686ce940315e44c08a1905dd141628284c3130215e4004800714020efc28081f500ee08a459280f114320bc2500c4c3130221843e14981889e11243e145058986081610287c30a0610045b8420587ba2602094c7850ee215fc19d82050b6e04a428282f10aae0a2c146801713f328a43d84035806a29d2349c0350d250bce01a82f2843f00d410f42b3806a0aca4f9c03515d926ee01a89ba814300d405049e3806a2852302c0350c09278601a8b2c93ab00d45ad49cd806a28d2484c0351211015601a805491fb00d447e49bf806a2752493c035124d1f0601a87c0840700d4101432f806a0cba4dec03515191a0e01a868290fb00d443e4953806a254a4dbc03516c926c601a8b5c922f00d448b486f806a21ba483c035120d23de01a88f690b300d442c4867806a219a47cc03511f10af601a82bc935700d454547dd806a1f723d4c0350f51265e01a8a02930b00d450e4799806a1e62472c03511c925f601a8a1292df00d44d5468b806a1a2a3c9c0350f2524ae01a892a870b00d41c2438b806a0e2a1e1c035078521ee01a887a871300d41c44697806a1a5a360c0350d810ef601a83bc8f3700d43cd41bb806a06ea4b3c03512dd17d601a85f4917700d44b34879806a22ea424c035132d089601a822484ab00d412a43ed806a0fb2090c035024120e601a887880f300d403c4505898620e42828035002e1a2c009879f87ba0f643cf4839898607ac4db850907b21bfe51887cc8a0b0ba4261833b0a0a02ee20080ba8a0b1de43e1850312fa20e2094c5b7067615fc38e854b0aae0a2c1468017025216cc25e8b710ef2140a094c71d051a0a2c00b855706760bb40948849082200d41ce802900460d744958504840b1e1419d857f130a081438e82ed0a96155c2d68435098f1de43e142058f0a0cec2bf82050b5e16b4263855a840b1e1419d8205130a10d405dc7c307ba02ea102c0350676) (q (ReplayFast.packedGroup 6 0x1c4a00fc2d905a61bcc00f843d0195007e16c82d30de6007c065c4150e3e0e4c562401f85b20b4c379814308961144390801f019e1c8c05a871f095a0e84379875b0e3e119c4128a470ac20e4c2538724803f1c8c16c80cb08a2112c39084530e560b3c38982d30de6050c1ab81f108fa1c5c5688105003e18ba23ec3ff01861c5438d86810a261cb442d846308f90d5e229872b01861c5438d868106ae1c5c289872d0aba12b4281871e83e30ffc16c80cb08a2112c39084530e560b3c38985fd0a42012401f879b0c5e232c14581f08bfb030c38a871b0d021c5c2fe851310b61cb2290c58101ca01e4563828b0822008c31742d985b21c8c0a180d1016202d406b844b08a21c8423ec71f009a01145a586f30c5e12b423e852110791d2e23b828b0ab11c76140874a83e307c438e46ed8066236a13cc27912c518ce10385948c47081c2c34565903e1ad2267c6d7116e1c8a223c8db0726113c22488e30e41110625787248563111c158436b896a1bca158c31b0882297426786228187030c39482b10e4a1c7c1c988e31546104427884010e410b664508722818712d406142b18966030a0abc03311e1030e379835d0d69003600689408097012c20a40618ac2103c22580c2801b1c7c006832f13161584391400d801a0cbc4c5400d80c2003439180c587fe030e1d086a70aca2092006c06104fe15fc15880c3040600342d5884305dd00360068ad7069e21e406286b4818709fc03082b10406030c5b4815685630ffc56e898f0e41055e2bf827f01860bc417780e502ae27344b08415056216ca061c00d15ae0dac1a78879018a0b6406181bf151218ca062c2d1009205042e580c5019d159609684668a9313a447442b9816e28142b283ff074a28b420e899f123e24343fb822d025e2d2a060c5570a92100c1ff80c105710e9e5148274872f1eac10187c886bb0e5c16583a706ba24321d3c397016e0b2c5a28ba286bb0d740d84397874e1f241cb87aa874f0e9c22ec4af0d5d0e9e4a984a50fb90ad6023807883a704cc068411d8ae20c944ee40d5861a0c2c18786e30e3e1ecc22980331371020e0218a7c806b0474026803501aa05f4041854904e9035601a811d01aa02dc05780210cad0476376835d0f561bb41ae83a7023a11744db82cb11ba29bc43d88671155047605782cb10ee26dc06640d5806a0b2c0e6804712ce0ad201ac0d5006a25ec3cb40d581aa06b44db82cb0eba047406840d581aa0b2c0e9890d03aa254e02687aa856310a423240d58596254c4c981d50f2e0ac406a499392a6219c09f8a6e92a70a241438043009a18b2376c2cb0dda06c44a9899303aa010c023879905120a1c316499392a60b2c4c98047125e1e624c9c2cb1326051c06b49938f32155c14482870a151abe00b87cd15e61ec21f5c1bf0d5e2bcc3e64397809a29941cb83a707d51f0e2018388802f005c3e6404b88060e541c4401787fe1a943578b41131a0e842b086a7083204b43e188ff107a08bc03c804b075e0e5400b80b10d9d1f0e23c87c31169263623d81ab11fd10860cf850f092610824b8c0a912751f0e46f83a112e21f0a435c40310d51a4634886de92f709444db496588e623d44d383c2928b212c35e82cd0d65063e0c789129247139453949078066248a47cc421074523de279860684d70a0c59b40ed851a09ac07680788ec726dc06b467f83da13ac23a8763041a123412e867e914b125429a487188e6122a3fbc965016e241c438469d835e2292121c27d03622a3c48b401d83621f4a004c18d05a2002402183ad07b2076c12981bc8037007400d829680d70b4403542399422090c2e78239064e0d8a2f6c3b107a20eba1f5c8f7015e0faa298c2071531134e24383d10a6112e62698ab2884b20e4177430784ce109206ec3070fed036e06d80dd0d390c8e19185ec86130c7c13b856f0c4a189c30e880505ba0c242c584a909720f3425283ba86130c2422048df8ac20e8421548db840e27a2460c0330b81191e0b9892c8a7b01c41f44483917e183c2e986470cce14f424148178636111430645f58bea2a7447c40858b0603ac04244e388e6145452d88e309c61604265889d0022055c4e647f986260c3c17f873d11821daa3ddca5b16711ede13e85630ab114ee28a853a8f4f081c4e186d900251df622c86218ac20ffc4bd4299895a0a62255c8a1104612aa2e4c5c90b9d019e03386208e07019c54a40e380ce038a362c06714c50236033808c89a7019c269469d80ce1fe2343c0670d0d092603382488a7f019c29f45d180ce1742190c067064118d60338a4080db019c03640df80ce037a1ddc0670775187e033861e8c63019c31a45df80ce177a311c0670c61173e03385ce8a8f019c5264011800e00440cc44378efa004c00a800b133510ce4d28a7311b510c600a8b30840f15d42bb8b2f0d5108161038204877310c421943b7886e10e42ac43b584c6263440b81de80d7063454040678f4e1edc4a280670a8e237c23c83a1136a22d2034c9d71169019e4a283b9076e0ed4035806900ce1e9c34e86c5072a1eec38188df0ac223fc28181ab0c451eee4c987ba93af15841d087db136b10ac4f049ad872a152420184010712278428a89769327264c4a2c3b9076e0ed4035806900ce251434e499387261e9a4c0c473118525ee1d0841892b7) (ReplayFast.packedGroup 6 0x1f242fc856111fe126c5a386e508f6146c31d80b5008a1cdc03c40dd833e068425984b50972133c0e2847313ea03740e087ab0ff21b1c26688c281bb068425a819f13ea12cc25c84cf01ba037c1cb873c81bf1eac06f81c3915a003206fc26f0f560c6406f40dd834212d40cf89f508e612cc0e185610d9a127424c877b0d86146c4db82a50c12198406e873904de0bac496829313de003418d84f30dc610ec30140dd88e6204c006821f13de0374266856c854b06840cf86cd0d8612d44fa84730ac2126428d89b7093a108425984b9099e15a40e188370ec2167c2ce89ef063a0a9422c89750a56087c39c452b8bfa14ac29683788bfb11cc317800d0bfa17b4371462f863211a43064603925a0a4c006831b0dc617f60078b67070d087e28d89b7059e15b4295821e8bf312cc59983a10f9117b613788168adb1d5446c87f3139a1f2a2b2c4d911a106060c0800c8aa723845808557080610041ee89be8a9300540058013070d0f8e26c831907c624b2290c9fd05d507060d084730ad20cac0e2819f0d9a10842cf86750ffe070451c85118e72141e409800c897312e43d687c90cde0e8428c849a899f1f443ec86cd0f6912e62d889f483930c4c52781c8871711ec1c541c98e0615b425c8634800300040e444bb840e21520c4c1890019129e29c83d501130fa45548071011211f645581bc831f1ce435b818f094a12b439f802d0de9063e39e86b708fa063c3a18503155e129c258898d11ba1962253c7db08e6292c39d842b1135063e35b84af095212d439f86f50e7211cc0c7898d0a06196223ec561094a12b439f86f5005a1ce222ac237088f14fc2218abe888309dc19888c8884f15fc43c85b287fb25bc006425f84be00321e6c4e517310db6227836c8793111451343bf827e04b40684391909219ea1abc44506ad0dae1a682ee86af04dc320422785a60d5c4db834304a20dd20f9c96103e6089c24c435786ee0df41a28866860b137406e42e3826a04e42ef41e38e1e1c1c45b86d4823f1ebc2ad85190a66095408f40db860a15c43b281e301b5034e0688a7101a506962a9840301421222065c45305c61dec065820713861b640d2832d165d032e3d680cb0b7612bc3d842e388a62dac17186630aea15dc1e442e385c600cc40d8785095e1e02171c5bb10361abc22988a105c50c262a785750aee2784209430191361b22171c4af0f910b66450877e83ab06bc0ea41a588a62df44e188eb08261e9c00a83888197114c3198599163a198a061c579040e1db2020c5710ec1003638f800d0e45007e4bd8692801b007c1ff80c30dae00342aa854b01961c4c18d83010e561c5c157828d145218ba006c6d70186003438c80410e2e0c0416c4041808215e40d240418dae003438c804105b3159438940418082030c18d872b0d56164c22485490882223a00fc00d003e1c62020c00d0e32010439485bb034b0694389872b001a1c64061831b0dae007e00f86b480830dac25485290d6a26341d08561001a1c644858503009a0b4c31789cd0bda0ec402083fc83cf06bc32740c38e3e030c38981a5801a1c6435a82cf0536032e2ab80ca82a70b3c0248762819728a438e40c38e3e030c39580cb072606943f988eb0a91032e061872b0e3e032c396800d0e321c9425284af0f521ca2061c71f01961cb40a9871f01861c54137839305b2058c14985d30cce079c21e858d099a2a9216cc8690e3d032e065872b0e3e166c0d2872304130cb406241e791361c8a0d2c00d0e3212a425287290e4a16ec22340c58ac20312065c0cb0e4a030c38a826f0e3e037c25686f3005a1ad206fc4730dd6230c0b184cd11da0a4a065c5690b36030c38a826f157620dc39183ff094a158438f80c500c3237c45a8830801b030c38a80cb0e56037c3928061034a1cb41958569001a09bc55d84a50e460ffc2b08208834b1c7c06f81538e4a1ad439184af02a61ca2030c0cb06b62c24006c1a500c2003438b41a58e46030c38a80df0e4a032c39586d7095e1ca438f86b513e21cb40a9c55d094a12cc1d085030a321bcc46e89770c5d045625487ca8197032c08a80330e51045622080df8e3e2bcc39140cb80c21c5c2bc85930e3e032c06f85490881037e0658529077e0f1c22484010fde141a065c0610e2e15e40658a23111d032e0308b870e2d018616d80cb00c22672065c0c30e2a032c18f82770c4a185415388370c3a037c08a82d90e5a138410e88c90a22054c0f386030bf212d40d242d981be030c38a80cb022a12bc39284730d021c6c04c872b063e09dc3128615054e067c15480a90ab60b8c16c84990e3e0e4428f872085c7156c2a482d988aa1c8a08ac0df0d021c6c061871501960264395831f04ee189430a82a7033e20dc30e835b0e520b6439685b50a32045444789370e450b6613b84e1043a232425d81530c9504562b985b50b621464171872481bf030c38a831f04ee032c31286150d021c6c04c872b054e20dc25484a509261ca4392871f09c21cb42da844681330c7c13b86250c2a0aa431388050c3a15bc17f86c505be16242c5811501320c2421383cd01bd07c616885d68197030c38a80cb0e561c6c3408067094a12b435a87250e3e00b437940cb81861c544ed84ce80c322bc38f8713065e1c94252872307fe0e842b0806112a210ac207400d801a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c441e381410276152c1d783590e4721e421380730daf22842324663830e1b5a1d7c3c70276166c23389d503de15442aa87110996050c099827f050a155c2a58a29074a20941d788f109ca17021d7c4cd078e1c8c2738b7b0efe198c1d78a3b0f9d1c8e25487cc8e2327540f7823100e62862386c83905d9029e13e80a70f311bbe37b86b30e0e09f4373c2c5010d1b4e207843d0b1611b4404450d863a2e2218bc6e7053904ae02687db0ac20e8418b840512a9049609282f505da04ac504404380860e1a212c701101e1d421efc0630d610d661ac86d281970c2c065435987be0d6438844078726221c5a143178ac2101a065c31701961ac21efc3df094a1f4421087b487bf0f7c3ec42eb84e215bc2b242b18636182c15841c98e4608dc11e81c884bb0d6c169884b0de907860f08440841b0bac240850c82ef27ac0f5828b14f6109412e820c82a70a0459340a780e2054a001c1770006029a36ec6ef0e321b722fec21f0f95161e1ff86a6880f01344c6850310f50f862038586828f0b4c12b85fd028e26dc0f481d500860f820ddc1bb050a1c321d9c4f70b2615d42bb87fd0aa20acc1d9844f086e2d6440f82fe8a7b14f429a4119823200f2391c31317211c5e194832704de092440c806c8ba309bc36d41c98ba207222e5c5cb121209a441c45cb86ee1414484447d870a122a1c8c47d03b90e263e3829a853f0e240c942298ada20bc38b863a832315b40c8829e8097012c207419183221f0a111c2290446082a01cc5cb1501003601c800c8047008c00641fb87220032041c083001907ce0fd81f28beb17d4006472195ee003238fc8f7001900de01b800c8cff19fc006471d96ce003238dca9100191c66483800c8e2f272c00647158f3e0032389c7f5001907460e8800c8d831b04006424b8496003221dc43b001910c60fd8430802307ec0084703921e0032379c98700191bc6446800c8dd3227400646e590ae0032303c60700191b8e578800c85e70bcc00646e193760032264c1fb0991172e0fd85ca8c0b181400644ff89fe003236fca0f00191b6641a800c80ab015400646d795720032216c42d00191b5655b800c8d9b23f400646b594860032349c89500191a0644c800c80eb01d4006467b8de20032331c1fb114502e605c800c8cbb07ec584448f891e0032325c8110019003e007800c8c8324940064633932a0032077c1fb01dd07e60fc800c8c5f261400646038f4600322fec883001917ce495800c837706ec00645cf909200322e6c989001916764ab800c8ae7225c006456d90da00321f0c3e10019015e02b800c849f093c006406583f601920f6c1ed001914260fd850889db13b400644eb89d6003202cc059001907ae0f5800c84af095c006419b83f6066a0ccc1fb033107d60fd81f483ef07ec0fb421384260032108c2110019017602e800c8a031404006420d841a003210ac21500190b96172800c89cf139c00644f989f2003227bc4f7001913f627e800c830f061c006417982f200320c8c191001906560ca800c84b30964006425b84b600320c2c1850019097612e800c897717cc00644a38aaa1f0202dc05b12b90ec605480b50d36219c4e242b38976003209fc2d300ee04fc4d841e983d2003200fc01f0565046e08d8aee83671d5c3a881b307fe10441c983af894a1d620d9c75707fe1d4435c85610d4e140c05a8a290cba0e2c1d78b4b036623fa1d7c6b90eae1d442b0850307161ae43ab875107fe1a9c05a856107420ebc1d88497093a0e4c117875900f20fdc3f4420b84160032210c5610a060e84026898d11ba21ea15cc35d0e0e1c041ff80b712d628b415c8ba31179064e1c284108073064c1c98a830d5200e4523855309190c0616788d910c610841ce838482db273c36f405184de01440b2829280a309bc149880102da0c02011c0510046217c5b34421859e24cc050841086731f3c44d87b2860f1f243eb88b70dd10ac640282b0860309e42e642ff866a12bc367820f8b760bfc4918592823f185430e8837041d030608f86bd0d860304365839306020c1c367433588421b0a060c0c1064712cc35943218f860a242ac43018f12030606086c3035229cc18043078b76236c4718a728183047c35e82c70d961b0c183896712360c8419181ad14d6197c1ca84a30d9e09942dd837b01821042191c967058e246c15b855705120c8a190c8590d910c1e08f86bd066a1b0c18383210d9d0c1e2dd83070dc10cd608f86bd058e21f2191ca290cbd0c8625786ca8477091c19183210476173a08fc11f11661b4c2b983350d9e12a425781b10d861b2c375886b12210cd645986d30ae616d419c86cb094a1b0c3df87af066a22ea19cc8b30da616d42b9835b09de0ce446d411f8d66047c296c7890d9d047e45986d3095a047c364452b92ce0dd217fca2b0b29085e13b831f05fe15bc04c836515f201fc27982dd0222085c12444f38c3a19844ff4339867229ca269c4f109a5047e36185190b6a24dc2b987db023e13d45af44cf8326003225cc197122510ce27284f5086d10862ba843287f70fec00643b393720032152c9d10019087e279800c80930fdc02483b2838b0d7439741a18aea12f42c940dd896a06840cf804513ea03740e087ab127e1f3a0e0c5610d9a1f4c3d9803301bf1ef44d788da808b12cc3378b330d96) (ReplayFast.packedGroup 6 0x9fc022857f0f9215741ff8559095a2ccc034885e832318a433381c882ef05dc2ab8411169205de40f86ca82af22dc3e440cb819600cc0ab82f910b9056e2ab819082ab103c50c8190821b043435841478a3608b424d40ed958e03b208fc4770306220206fc4490dd9034e1fd882f053d00e61678038818f0ee43a940618e9e14f458a404f82b6132a022c04f095a12cc25a804516c201840638b1f0f6616ec047c7bd09de037c1cc8515011e14ea063c4730726230c06380d30f7a1f3c46f833881a724fc3f040c79352233c3f040a782ee03c2030c0a7009e01145b080c700c21ce2063c0a7009e01145b080c70d860b3c4be40c7814e12b402281bf009e2d842598197030618b43618397059e031605880d2814f06fc2568045022a080c1c988e308e6292c0e186eb08621004470406186b2031c3614045837e01142588359009e12cc3c084b50faa1eb425686cb059e01843eb85bb0b9608143b6875901ba16843be87c880c3013c2598781037e011425886cb059e1eb4256835900c219d430d80a70eb203741f78ad70ed901861ac856909661eb425680610f91011625987c906b212cc08f87d70ad21eb4256856107421b2c022806112d6067c41d86750eb202a430d893a80c30d641ff80610189048e46f88b4823f12b425987c90ac217e43d686cb008a0ffc062850311ba15dc1c5815d0c75035622686b080bf0a145d5404f86b212cc256804f0246037419580bd00be1eb41ff86a70c4202a422c82ad0c3219cc4ac82090fad017e1ac804f024602f425a84ad037e017c3a087b080bf0d642568473009e048c05e8561037e017c1d0811e80bf0ffc239856106b206fc02f87b303821ef427784c7073221fc3a78b15092a14f202fc473065615a406a805f0da6256205ec4b5096612b43d587c908e61f3449f88c303861f3c2668ae0809f12d425984ad009e1eac3e687c908e602f43e787f90726230c0e184cd047a051c47184f1166a0d5c3f8815188961ac20a3c393149610044718b34817b12b4259804f0f9212d449f87aa809f12b42b184b3009e161405e8207028e2c7c0e087bd098e055401489cd132e0f820a3c4ad096a24fa05ec7ad07fe1a9c31080bd12b5013e25684b3009e1eb41ff888b0d95013e25681bf07fe051c1d0888b009d051e1ac84ad163e1ecc0a383a70e7209f4373815082ef2a140bb43a788e606fc14889190ece0a1427180f102ef252c2c188c6828f11cc06a83590a0e087c2fe87390fe61c740b1899701e229ec3b382710bfe183206ac0d506261442091c4b3095a06fc3a887570eb215841d08473023f21fc4404115896a0faa079c2c910de0342063c29101062ccc25687510f560b24239856307fe22a405b8b710f3625a45248ba307720efc4d180f31251020e39c8083023e1c04361826f0632048c33586130526059c0b188010032198430a8b1b0f5a051c48080c70f6205dc08a40c792020b4c1328a5b03be075c463824d080210a4063879b0f5505de2c2878b0d2a1ec428484a9078e11d425e88f502ee18b404985e5041b03dc22b4177835623e44d34147916a105452b88230d0622844308489165e0e8c3dd84bd134e12a43d841238d860b4c58d87ad063225fc469843d099a13643d88265075a208c091862c823f1ce41378b1b0f5a0c6425680dd12da05ac304860d0c2a10f41f7876708e6295c411862b0c5a0a2c07887aa81071ce436183a70106174c333897f11a610f42668147023e2ccc2568a5710461f2c0c0862c828f050c1ef411f8d861c0416980830ba6199c304861500c61ac43d583b11491020e137829302c620043c5869501061d9c289843d116a051c08f8660828f234c10684cd09121eb2041c26f0526058c40080190f161a54041814d001e1ac4051814708fe05dc2e2821f163d051e15187ad0bf61bc421240838d860a8c137829302c6020c3168147028610ea0a3c6c3054609bc1498163010618b414687c3075e13ac3d685fb084a051c16983b5107113ae247840f118e10bc49487aa8107020c5b8839d10a1020e3d68b41084a09941698082875f19fc2fd86e916810e9e39c831b06061ac43b38143001e10ec3168b2500b22ac4555800b03da1b8409381fb09d62d02125c31912d9084e2b083a280e712942568708804f0a341458027070a24c2013c0730426114c35180270219084e13f8213031e092c2ab8a290f65092e2ab826d145228645b8843d0c9a1eb2110ca290ef5084e10981950aae0e9a109c05900e60434082842f05d22ac409382850aae152c2aa80f70426082c36084cd07ba002c2b984eb097a154411085bf04961a441d78499095a1c3a2dfc27f0961154602c8073020a0ba43608ab1024e09fc1428079007e109e16a80d6875f0c3c21e8a290b1a19ac309842484970164039810505d2084c086842f07ba002c275855714521eb2093c24b030e082a039c073024e2b4c228844b001507be0f481fa824f01cc2ab8a29150d01ce0a089d50276050c0f78711075e1c8c0938551045a088403983c70a96198c2df86d7084d198e1e085570a7228a41f445518a96155424c41278e460ebc4ea81ef0aa2155438884cb0a961ca40d78833024e016433147298aae2dc422e87258cde1c22391c9d503de15442aa871109960f1c0a0813b0a961c8c27281430b8223c21d7c9d503de)) (q (ReplayFast.packedGroup 6 0x28941e0844f002a164c2728b35017f161c0968620802b16ec1df83c1089e2894458854d0a8a15d45ac85490026002c00a849d092e08bc1e281b904ca195c2c38421017d0f162dd820505fd0f065128acb0b2a27843b443bf8b7628941df84f509ca231a1dfc5bb0b2616642ba83b1889e231a1d7c9b3089e11244ef83cd0b250eb6132837d85a6050c1be40e7858e099407343a7853e126a084c05702110e6e02b810c85b30b64259878108e6230c3bd42d985b20f7425a839b0d2208343bf88df0ef50e6e3c280330736236c5b9439b8f0a00cc227844913ce27942c942f582a221820f5c1eb010a03ac17a4371959a0cea1b5c6df0f850d8e196834486b3107c096c12d06890d5e07486b486ab03ac083435382f2061c32d435191ca14e20a5c2a700f103de07b814a80cb03dc0324105820a1ac2084c1090d61042e08586b0820f041c358413b82761ac209ec13d0d61015e02b86b080b301643584145828a1ac20a0c1410d61050e0a186b0869f114c358405d80ba1ac21a6c4510d6103ae07586b082030404358410382061ac2072c0e50d6103fe07f86b081d303a4358434b8b3617021a4c59b0b790d162cd84668687166c29343418b36149219dc5b306b10ce62d48358862316b41ac430f8b560d62186c5af06b10c2e28f835885f711841ac42f9869a0d6217bc34f06b10b9e1a2835885cb0d0c1ac42e386a20d62161c35306b10af622f83588573118c1ac42b186760d62156c5a506b10aae1a083588553169c1ac42a78a3a0d62152c51706b10a7e28c8358852b0d2c1ac42738b720d62133c5b506b109862db835884b3156c1ac42438afa0d6211dc57b06b108e62ae83588447157c1ac41fb8afe0d62063c289018d07be16482b883a70c541ab41d1801e120a0e3c277053d05be23984d282d715a42cf41218586090a022c8d50089044e00786508197003c4a140b98b06200a056c267160d024625685f8810b0a2c0e8407588e612e202dc00f117d00762b1801c80ab1584281405189ca0af201fca83080d0066137800f02ce1f9c31286270c2a182c15482e71001000e138800f0ffe184c11d82950526179c2fb8019000500de0f682ec804f113c01b400f801e0d6c01f830d0d62114c18582f900e9003e01f830b061a1ac400782f9061e2b3c41584ed0a022d7c22686b10c0a1aea007c03f061a1ac417c830b001e0154013830d0d62003c0a0830b00ae00fc17c80550c6e15e41ad8051007e0c2c17c830d0d62003c02a8579061e2cf4130405580aa26842ce400f807e0c3435882f906160d6c00780551342016c03ac8c10e8d016e01f82f9061a1ac4007830b00aa26841878acf0daa0a943b884af0ed901562ba84ed1055003e01f830d0d620c2c007802789da0d52007c30d0d62009c01f857906160d6c00780eb01ca01e4139805186b201d421b400f861a1ac4013803f0af20c2c007830f05ea04840f48079015a2cf437183c4807f0c34358830f06160d6c32488a7004e00fc028805500b62cf4366405b801e03a4072866500f201640f4812680ab015c023859d02820964082809101d60f4c3e2405185222e2c1878051096a1f82028c03f114e0d6c324830d0d620c3c1858291167a009c042859d0d9a1f14072805d03de01e201fc35b0c920c3435888a7004e0c3c185800f05220f041e381ed0d6a02e4072866500b2049c5c5803f0ebe044c022403f86b60c2c18686b10c92003c18783c1078e02e4332805903da229c01386b501ca049c0288141007e0a8c148835b084d0146148830d0d620c2c1ad8649001e0c3c1e083c7017219940f688a7004e1ad40728059024e07ec3f086f300f2088c0ca84af0fad0006022835b000205ac02882f9061e0c3436e8acf01961924374800f167a181438d86410f8a199402e839b00b6042c35185f505ca0152028c0010ab608e40b786a10f2a146406e81c716661b2c02886150c4a0d8c18e87c912722542028c26f054606fc1ad829105aa014430485d30c2a18a415583670152074a11cc26f0526182425980dd0c2a0aac05487c90bf220ea0b5c4b30185000613782a3037e11cc2d88031033e0a9c11e816b170a0c2c4e086090c1e174c09c86150baa18a44f682390bb617ac00042a78b62146410f81c300c217f20fac465159a01dc0fa82f680630f044a5402f805e00c449d868884c3009c130408d811a28ca055c0ab14150986139859d04c10a7e18f82a684c301e443c82608433240c153821905c507f62b7831f04ee13cc17d89ff05ba19ac0fe87048533185c30a88050c4a291422a429786920ac4313427383d20daa0a7c29704e60a4a089c34b0b9902562b4832b00fe19ac33a858b08d2256203fc32b0ffe184c30d88ef06ca200445f869b0d3201fc04a8019022608640a785c8845b17742c442278ad2194c55d418b8f5a089c358818b009a00d43ac873f05a619544db85ed04a22082113c2d3044d062e0c58358844f050c0c8c5d70f59062e3d682270b721f5416985d706e226dc32784a9035d055e026818b172a18ea061c0c303220c440ab86b0841326a42c940c3832208f41ad81c90eda030c02284ad096a19bc2ad85190b6a16a414c86ab085226a20e4c277095a2be418f86250c2a0aa405481c18f5a161c3e441918d421e543eb83130322174c30c896d095a1cfc33786c50eda) (q (ReplayFast.packedGroup 6 0x1e0401b80c30fae1e0401480850eda03ac21e81c10692097c003873f021a041c02b80d903921d644b3837305921b2a0e4c30304e215a419882df08d2178433840eb81861f5c003873f0f2a1a8428987590d961f24164838e810b1e0401b81c10052030c1a4878100ba02140a88354810b097c5ac858103da139c042821101d6015c38641c18f0200dc104876d0d9600a43c0800701861f5c39f818b0e121e5435081c1040a1d6428984ad087a22d40e442098d961e0417982d300ba1c2410482630641082601487c90f020bc42568151017e1eb207fc1fb0c6607a408d82ed051a040407f86a3139a082a014c781005209cc36581c181861f5c003818b0e4900a63c08029006f050c36540298d96030c3eb800700521e040c58709006e0de412f866e806f030c3eb8781000e1cfc3b6818b0e120c7415582e504121d6402b843d02a2239c0828915038100a63c081fb056218cc01b8145027a17cc03c81e902360bb4146810101fe18ec3518029041500de3c08379006e0162190c78102860c841bc803782a20d342f98b5901ca00da1c7c0c30fae001c39f87950d42144c4b98758864318cc0a1805885e30e6c41c4059820e0434074805884130e6c17240c387760bc43c08585000a1ff40618a250411030e06187590d9612d41ae870881870c84178878101860e3a190c321077700cc17e87d487670d743ac438f8e120e3c36542fd8d961f2425a82fd0e110e3e17e87c885e30bc4365838f0e121f242dd82fd0fa90e3e17885bb0cdd0e3625a8708861b12fc25e883c83d70a2c0f542f185e20c3436587c905fa0cb44d4436185620c3a186c30d0e110c8617884ed0a0228945ac430d8cde01cc0dc42f186420bc217ec4a908421eb2178c2f116b2113c2c8854f081a0e3c3d642f18aee205215bc25515a905de2ab82810a15001e00381770f010ab6256829e84c7160c2c08b58848b07ec186830f04722b3202ec34d00ba043202cc0590c750726048804482af0ff409e81450be614aa013c26305c9001e36581c9004e06fc168829d02f61f240ab8006804f0d6c384802706860b140e483de846b0b8c15b41c9804e0d6c13e81c906861c220e4c6cb05020a0c31d82d109ad009e013878d0d95009e0138709039208a43b6871306b609fc36c856d0c762ccc03980550f9108a63ac87950d4212b403341c98d9609f41f0415b83f60bdc1c6411b83f60be408d40278d961f5c2b68361000a08d43ea87fd15ca08a43ac82d10e1209140ad802705e22d6427685930f5a28a431d81c90eda180c15482ad12ea1f220e4c2fd03910d863eb80050ffa0d841a7859686c31f5c28084ed16b20bc619687d6846b099c1d9413588de0d845228135046a1e54350858b0b1a159c2b7856b0a8e1db417884df0d0d0bc63ea84cd026e04cc3ca83cf077618cc1e580eb020a0bc402c828d0c7503ae07580e916b218ec0f6805904210f3e09b86cb02660f3c17b82f900f2015c3c787ac879f11bc4bf438d81ca0bc209cc081027207ec22c8471087a2c443d687c90c660e3c0268b23057a180c43d432580ae01e2190c5750b250c1e205839d132e2d3a174c47503021c74190862e85bb096414f82e5077e068a10ac03f094a1f5a0c3c5230ee5042e02c8557030e096c10a820b0ef2139c174800b02a2042a100c28d051619620f3c29f061d079612c830b0476013c25041a3853e09cc187411d80b2043208dc1e905dd044e3d984b50e1e12bc3eb803f0da103e60f389b681b727dc0864005800a1f5c368835b09661294257870f0f661abc055c12b0f9d001600287ad095e1abc1ad803301560cb421940ab8b2616645128575089e10da028c32d0dbd001645983d3000a0144055873d094a032e1ff8a29017e188402a85610f260e2c1dc40ab819602ac1ff84a5111502ae1ad80ab026e032c0d9832b02261294054858681970d6c05580cb0eae0cac4ec84af0c4e1abc305891d0e31032e1ae83ee80a301443e440ab8af20d3c17a83dd0b2d01461e9873f000a0d6c18383f5026e1e5435084ad0e120d743ac832b0196276435284930346189431387190c2a20dc3058af50b46028c052811b10e602aa002c3d300a21a843ca873f0eda003c13883250ae20c1c3e4813713b20ffc49e88d70c4a1ffc052861d106e2284208811d05ba00144e4843d071a03e40f2820108d60f3c06d405186b6014425284b30e0e0fd605f83a10ac210121f7c4a5096607864b5870680a30d74028840f082a12bc25289ad0d5d014634781bf06b6113c224834f086e251c09b83650c4a1294257861d08421abc028876b03c21d5a1eec3ef0b290f4e1e98b3311660f743804007800e09d41ff89ab0e0d0fbe219834a87a70f4c45983dd85a2219441784d713350f4e1ee83d287d7228446f80be87bb0f7445943e1858a0f7e04387c887bb0f745728b3b0ded0f7619683dd00e602fa1eec0bd0e0d0f4e3eb84a509661c3c1e6c7b30f9e10843684007800e297a109c49b04261f4a1e3c0830ea10b6616c86fa86871d640618780846308c41a18391008e0b9617382e500f10f160d881d6878311cc3db43bf84b21534121823b0a92125a0dcc5bb002a09643fe829f061e0ce417382e504aa01e40dc85950b2610a4272800b0a92004c1c58496837313d41fa853682bb0ea4475412d88f6057200ac3bf0b76) (ReplayFast.packedGroup 6 0x1abc252829f054609bc02184cd09a2136c240853500b60fc430486110ba6185431f86290cce00bc5088a4501260402021c807029207ec15186af053e09640df81d3020619843358669012618543ff863f005e210418e8717067602040754003894a1abc0df807b00861a140e28735042e000c398834d02a21ba439d4043894a045c240811b04b60a7c08b84cd0a6a0fc426d84d1001e0a8c137804300b6291430486110ba6185431f8629005e2844049806701d2040630f86350c7204044a64117822e046e1ae81b2822f003c12d8043126a1634074c43d01d222d43b580850ecd044658c81d080870a8c00786610cd61854309802f1002016c0b1817502d2010c2f280938f1610843c8404384b20a7c4bb809304f2067c1d3804303b1042e0e281850d262ba43a84103888a0c542c640038e62000c085820082030d7c10c40ff895e0002075c459079103a650c800281c70154071800081cb0a04110865a81c712bc35786bd0ef6129406ec12b0efd036612c81e68193088c0604085853e20f2001c0850005030e57286f7000219f437e8155069a054425789c7042e1be413f835704f5015605280010d66129400b829f0e021c1c1d0883d00aa23741c540b587de1c02054c6fb014b12cc00040858282021200bc001095e005a051c25904760c2c18740998592055a048c3130ea21a543b383050ade19ac25280e2811b0a7c29c408582b6046c03c407b830a178a039c22300e501de0cf827880e706b411a4059853e181a022c84b0541001e121823b16bd000e0ad811b064a0432000c0070006000404280990eb1000e0018007800e030c3eb800103161b2a001c0010d960d74003873f0f021b2c350879501861f5c00187ad000201340df831b0eb20bf43ea804505321f2411c83ff00e6174c248805b0146029402c808c80e718a43338541108208fc036405984de058c0b385c70bd2045c0cf81db03b2032412983ed083901163ac8781000e000c39f80c30fae0164248804500b50166003873f01861e043eb82fd0faa1f2411c8003100e1db40fd86a10f2a1b2c00081bf0c22174c31f86290cce2104297806d063a01ec09c882d067602d40a54045800e1cfc00180a501461e0436580010d421e5406187d70f5a1d6417e87d50f92108411c825b100e1db40fd804d037e058c2e2804503b20534038807705f20a9c07b833b039e105c05888dd0c7501160df81630b8a07640a681bc80031c2400084ad0f5a02443e480bf02460112000c0010e1212d436587d504e60164102875880b31eb40008709096a1f54156805904be12b4014c273160e0f5416e40018e121f24365800101222812000c0070f021a843ca873f01861f5c3848003052e1f543ac80730001000e014800301330d7436540298e12000c36584ad0f5a25ac3e440038d96000c3ac8029013202140a182d30321026602c8708810b001c39f80c30fae1e5435080370f0100a636580070e7e1d6413780c30fae000c18c87950d4200a43c0834305321c243e480850faa1eb4026808d0276239404c80a90192260a04cc00300521e043ca80c30fae1a843e480850faa001c39f804d011a04ec0a08079054e239409983ff04720c6414c841d1076116415e80990552037406c84cd105214d206ec41514322c8c1d489e10a6a130c119819f034e071c31d876d01d2213206cc0070e7e030c3eb8003063210f41a681010b1a152433587ff03fa2b043b6409991ca14cc1a884cd07e20ea4588858d0c7a11c2046c319053209bc12680cf015202d434d88e5064e07640b1892d0ba618a43338a45088d021629484a908422d02014c003028600a43ea827300b21c24169826506f61f941724059800e1cfc06187d7049618243d68615095a03743e489710b0d00a600380c30fae12d40c587088007001c39f80290d96030c3eb87950d42000c01b87590f920d741ff892101221c2201bc00f0129000e01486cb006e1db4001808d010a039401486cb01b2050409d8079006e1db4001808d05c6088c04280c90596286438482bf095a06da001c6cb00b2000c04c80e58f92286404340d9806e1db401486cb01b203ac072808c81d70364365800301cb25cc3e440d9806e1db401486cb01321f540468223010a1f241ff80b71242107415c80d9082a033c2e784f907a20eac1d2829f0a6903661ff80b71242105406783ab160502161a6808481331b2c00182cb0719000e01b876d0052001c39f800f01861f5c3ca86a10eb208a418f80990fc6000c1b2866b0269023606187d70f2a1a843ac8229042d02163ea80c30fae00dc3b680290d961e54350815116b21f243d687db095a01cc10b83b280b300dc0a8808c806f00a4365835b018600dc0a0813b00f20be40f480ff05da093c11285c3048900de0fd81eb0d9601643e480d1006e035a02cc029000e07ec0f5805902a201745ac808503da0d6c16a80d904b6039427382f705f20c9410840d98052001c0fd81eb00b2054402e8b5903da0d6c16a80d901cb2d640f6860305da18ec0728103024d03660fd86cb05ee0be403c8b410d4a011c2108125019d023606187d70eda15bc003873f04e200a400787950d4210f41a68885101614845ac86610cd612dc30e87ff00060444123808d13a605942ef80970c020b82042c2950b9900de1ff80b108222d8c1ca863a8053)))) (q (q (ReplayFast.packedGroup 6 0x26c2056c0ad0a520d22066c34d02a22d7a01cc6f500721ce2055c257066d02a616780cc811b10ac042c359083101a6210873c80831ecc1f587ce8073213c0344015800212bc00a402584560d0200bc83d061a23fc1178340802b005c00a80250072010400084a50109022e05b80f2810b000c00084b30e020fac38340418082010c16689bd0006021405586c2810b02341f586c88083000400188b30082021425986ee810b000c00089f109661bea020c001094a010201cc015010a022c05482cf007102a63688335041d022e0428003000a02a2042c015000600140df8945010a000c0028015011622ca02cc84504ee1104270845b043a0f9a012c01500b2000406e8025064503761668085929205ec4de882f0a15016602c8015000622cc021800300022b94020869114ee12cc33086f7106e043c195846d12b1010657280030002022c1688a7715ae20bc42382a10cc2128c50f80411719018e1688b6d137a20bc28582a080b3037402c86d10b760cd42ca8adb010a164a02cc01501ba016403181bf0049018e16782a102861c3c3e783e50162034202cc5bb075a009200dc3a110fd00560c7801b002a00040b9800300c619ac309892d096606cc459835d0169005600188b3002e01640018001094a12cc00a87b30e1e0b4c0344059800600143c28001094a12cc070401b831e00042598059000622cc00180010632222433384dd02e619141bf866b0c2624b4199801b0366053c1ae867c80b3029402c40d9817e0364310405980b2038e459800280b3010c357800301c2050c00a870f04ca0b4c3e785d707fe0162070c003000a025c37d40dd800600140b6878681b3054421a810681a708e412182bd0621033638a80d2808b0d6c4a2804509761aca022c7eb0089032612c847906161262056c25706f90096167814305362b5c15082810336008401280cd021a04142178914807300e414d8177054102ae3d5809184ea1e9409f80d710ce07544db408d859a01a62eb89b704a203e2001c0010966000a014c1fb06c1000e03480430006005c14f8273005215341df809107aa09943804029853e09640d182e704aa00a43614069800212bc00180430d5e02342a6806901230a7c014883d04ca1c1a046c0030d5e010c14f825903460b9c12a802900d301a438040738372005a02ac27300a901a6021800304e60a7c132808d07aa00a43ae83e8808b0d6c022406787ae083202ac05506ea14141bb40598f4a09d40ef405585ce0adc172404d84e60812021c4a5000100ee16981430bad009e0a182d304c20ddc013837c8007000c071400b85020e12001c001095e1abc001800b0d85000e000805900aa1294001825905a209f4090817f00e60b0c15a4003800201540018059001600ec04887b280770b443fe8267094a096414f80d906722b5c09788e5011a0f541f4804700861fea005c0ff00021abc034800100aa000c005805900ce1abc02682d103e200ec53484ab0d2e239407b820d03ba01c41fb894f09920e4445240678d5e129413387fd04b20a7c06c8339015a04bc03c806706a2051c0ae846480b3000c02a8001095e1abc06480ab00b21b42064c0010016000c35780e10d6e037406486b881c3015435782670002002c00183af023603760b982670ffa016c2e984a50c52143406c40d590a6016a042c0d502b1010e06c82c3122d002e000845d00860d3c3fe82670b2213d42728081010a0e7c430800a810b0bd44f04043800203fc35780430d8601a6252829f0d92019e1ff883d00d2104202cc0590d72129414f80670d8501660c7864704de1afc33b85d30c9a18a43338443087e08dc29f404381c6015407f86af0006000405580590f660b44026821503e21a74021405980aa000400180ff0d5e038c05582d1137a0164042805901ba015202cc0550002000c07f86af01c602ac16889bd0626137407081f1145204cc02c838881c30a8c02a8001000603fc35780e3015602461688ad7012103761ae87508157063c06e84a501561eca06ec11b09ba05cc13781110c99025e06e877a810b28a4482829a80b30c7c2b78ae280070154000800301fe1abc27b8267094a0162040c8eb0d462c84209407d851a0d5a03bc32d084501b63bf84210ef5010e0a0813b00f100f616581b10eea0d4c094400380aa000400184a50799000e0718055000203fc35784a5053e096c0df80030d7e19dc36180770d6e010c03684a5053e03a426684d109b6120429a805b07e2174c333803c80ef19dc35f81bf0cf61c8435c82170d75010e00186c30d5e129414f804300db1ae4033c1b1093e1b22021c2910cee1afc357829f04b606fc151821705ae1aec37480670086133429a83f30d922d7c15e862080cf003c330866b0c2a184c400805b02c605d40b481d700ee1792021c00f0b1a10f436488b50109000e25286af04b6000c021810b062a04dc357829f04b606fc403808101d2133426884db0a6a0fc4049803d0cd619a43ff863f108228440338366807b111418a8a450be218c430f85ef0c7201b432183c9007a04645088329107d01b618a8a45100e04dc22287ff0bb22104508836700da01f407e80fb012e0382074c31503a6040c33586690ffe18fc4208a1100cf0c7410d80670491020634287210d19019e12c80810792116419d88fb077d010e08d8315088a) (q (ReplayFast.packedGroup 6 0x10e41e180af1725055e2b180f5093a125c0db84c5068100061838000811f023c00041558d1600020a9c3c10001053e1748000806300c400040df81be00020a6cad30001047e08f8000829717f40004149862e000201fc03f0001051e0a980008047008c0004145832a00020a0c189000104f627e80008277133c00041398d02000209bc2b3000104d638e8000826705bc000412f83020002095c553000104a64708000824f1c0c000407580ea0002092c64b0001000e001839682471bb400041218e96000208ec871000104663118000822f260400041118a620002087c1a50001043657980008217081c000400980120002084c71f0001041e4b28000820b1eec000406b80d60002081c4e3000104060d48000805b00b400040ff91c6000207ec3d9000103ee461800081f31e0c00040f79066000207ac473000103ce385800081d7224c00040e98dca0002073c87500010396375800081c71f7c00040e18386000206ec7cb0001036e49380008143028400040d989fe0002068c42d00010336197800081972a8c00040c396e20002060cb2f000102fe3de8000817b270c00040b591ea0002056c4e9000102ae2458000815305f400040a7832e0002052c1830001026e27d800081330e640004097890a0002049c39d000102462438000811b11d4000407f843e000203dc4ef000101ce0c6800080db0e4c0004061800e1ab435b405f80020e4c4c088e30aa5016625a86ae802700042b184730062070c10f848707461c74493899711e602bc42683b700250056200805e800f001c3a2801d0f6500360008473091a07945974007831e012c003800d003a005401d8068803b080c000401580020964239829f0072125c2ab828305022dc41c3400d831e012c003800d000200541018750802b00ec0308015003a12d43c2401d865609043e6801d163d0056000832f0ef614a41958313047a2244363862509be187441b80bd00b20052030c707003a1c0201dc00108e623d4168818d00d600ec245400d8002012c0c78007001a0184036407193e21dea036c0010dca01a658f870080c30004267847311ea0b44381806b0077002c14e4007800211cc45986bd0d72096401d80070d6612d4367829f00721264136827f033e1aec18f81ff038d001e000847311ea0634003848b0506002a01dc00111661b9401d852c8097063c025805786020002028c00108e623d40c6806b117211f2025c6c900960074361404b8002063437586c2808b000412c8473043e0a7c2fe803100c21262021c0010ac20b4c0a1813f01a226c443380b1035e231200bc00108e626040e180168073000412c8473053e00c41df849701e215641d184031321001e0008473031a00e424586eb07460e6400380f0807b296c000401d803a000201dc001099e096423988f50e06123c2168b5f048610042048153070900e6000825908e606343e5848b092e0e6414f830b0a11007608f87de802b00042b083ff08e61d9c13f80a6800b0004239803104b20a7c13982dd077e126424b833900e209a45838b1507460af43dd400388fe0006001801500760002001c003000222cc002835d096602d2002c003003a001400080390eae0ffc3a88585114210441eb820d094a237a01cc003000a27c400e40158002129402180e30072158c00a82d9007a1dea021c0e30072000425981ee8073038c00080390efe12cc257877b0df61e14252812a8073029400084a501c600e403981b3000212940018291003a0054022870f0cfa1c1c2228513078e010c37c404580060a4400e8015008a1f3c2f683c702c602aa022c4210522000c04187b28073038c00080390efe0ffc2598733002a1bec42581851502039414e403981c600042598015015200e2021c0cb000500e600084a5007100760018001003a010c1c083830eee001407180450e6a003c25982270dfa09bc08d404581c6010c00a807b014a1bf2021c043000622cc00084b30546000408d80b48087007400a8003008616141a780050cf200cc1a540438002129400084b3003a010c001804b1166011402b805100d9015e37d86f70cfa003c4cc807f0cd50146001800f133219843358615005e01fc08d404b803a000c45980450086000426a86af099a000c240804b0df61bdc195805b12f21c1a025c04300061ee400a86070a1e025c025875102561d5a025c32b00b619b40b54045803a010c022801d002a1bec06186f4808b005403d80690e71010e00180050f0d0076000801d0077029437e84a50043024c35f401d808600ec2b1801d008a030200ec03b0ac60054001804b014a1acc12b82c70362055c1a4869f078a0074073802102f20334497896706de197c15d809b0211012e00a80030132050c164803503760b041a4825f06e60cf44b3833f00ae04340828151122a03d44b4819d03f100ee000803b05fe01161a780150286043408e804507b623ac209854f06d501161a7830900a2012a01dc0a5008a19f433b803b0d29011605280450d661b24361800301b202fc09e814502a222d405d88fe808b000c00a80a5008a1b6c05686f6808b005402280db011a078c3e7803b05a6024206dc6f504ba1cf401d809187fe0242046c08d0e0e00ec3d5408d802a050c02e800307fe158406c80db087a054404685130a9203fc35786e90a2a1be410982d3035e) (ReplayFast.packedGroup 6 0x4c0dc80208027001400381b9001e006407a803f016a007c1d18013013602b42c783f9002a01940298839166a03d405a800f000a042c0778793020e009417740158216050c04083550181004e07a80b5021600640798597012211241c280c10eba0a34076400781ea15841ff80390186001a007c005027a045c0078041027204f4010400f801e001409e811700220d2c09b40118066023a007c005027a06e408b813900d1001e07a8561068e0212002c00f000a004c0038291002a016c00886af009212d437c806905d6058c072401584b203d414f8031092e0efc053805f07450046003829100260044002800f04b2006407a8285002a0a540fd801701e2170c051831108ca07d405987ec8027003c002801300b600d4034401384b203d414f803100fe052c3b78497077e04d40a7804f070d004600780050556004400c808b00b601ba008c259010d0016008800f00320014003829100261d7c3c3826f0086061c44f81130e1e1f8401f802280870a4400b805c8027001c148865d0026010c01186af03661dec46687668047096400c80f5053e00c424b8499077e0e8c1ff80f1025a07cc147897508220af40828423012e132a009c0070522005c35784b500261c1c0868068802707ec12c80f5016a004c011830b01521f0c2ac8793051a03041de85090121005e0fd825901ea0a7c009803900e1004e07a8497003200fc05a8977008e0e8a002c00f0026001402e40138022003c12c801300960c64002801700d2010e036811701ca2c4426681630b1a20343a44017803200fc16986af002e11143a883e302c61eac01183b5027e02ec07b401780320b4c01f80f50286010c1d180e7092e008c0e680d6800b006400282d300a9004e008800f04b207ec15881a30026005c03481fb04b203d408b80e510fe0e84094812b0aae025200bc01901ea00fc3578017088a1d441f181630f5602ac01c80671141005e00c82d3007e03d40a1804306e60e8c07384970396008a009c01900ae005a008c011001e004c3d94039880202e403a80c3078500460078011007200d4022806901ea050404981b30ef61d9c3d5880702a22282022c03904b201a407a80b50282049c378809301720e1201cc12501c20112008c0110072004c0344047953603c2017c0f5093a27ec24b401381ca00bc20081288023096400c80f505a602d40a082570126077c0eb84010486011c0d781ab0ab20b9403c89b70786027c04e82fb0261003e07a800f0ac6004400980070522016c16c80830e1e24643b9801500ba01c607a803100e1020e003805b0032020c35784b503c201a2041c29101061eac053c0f50062016c2b18019140a02dc1ff841d01862e8c1dc81050a9206640da87d2810703d4018805b0522158c00c806d12d6039458880ff0106058c29080150ed5016e1ae8018800f001c02d801680bb044c3574049896a1c3a009c0110032003c3dc8013006a0d74034403581ca04bc0a287c30251004e00c801300fe038402e40178e6a001a008c00f0022006404587ce8023003c00b80a706320064045803500221334469866b0e0e1eac309806d022a207402486fe80230a4400c808b006a045c1d180dd0022036a053c00f0032022c009803500df01a408a87068043045c03440178032022c3c88006801f005c1c083830e9a1e842b480210eee0cac00786fd00b6150c39a405b803a1e2a007c7a10ad20e0c1c0801900761cd4137800f12be08b430484cd00b6058c06e40218f421d3401086fd096a1e743c5806f003a1cd2052c09b015a2b6204ac1fb06160dc4553408784e60a7c0d18133077d020e218811c80fb042c0878152809f158c07a81170122013c1d14071820610c4082405d8ac603d4018814b161602440978515139a013e06380c08083099c047403984e60a7c0848004805f0514097814104b203d443f838701b20244060823b0616013c06440198d9204343614017808206cc003801704de00e432e801902c624b43068609087a1854450802f012a1dfa00cc26f0ad203d407280ab00e20bd4060803d0d5e15940b8877b0d2a0cac00c4039800e09bc01c8163025e05142f686910f86003c043403981ca01c407a82f50125005e00b8040804703d406e80ab097a026428440178366001c1378083007202940b180170632029c30685ff0f99005e0b185ed028609bc097814500ba1f0c17a80870606005c59a876b00fa195a00bc145025e1f0c0a08561002e02142088387012e008a052c00701ca0182049c0ab01a20302041c007036601be148806f0632024c0b1892d0ba6199c052808281270a44072808280df038403040238ac202c44ba82f5019e0d140378022810f28f430640398da200e4003808702c6024a053c5690ac9029641381168127024c2f686b881270c6404986b90ad209bc2b286ce812714a42e882930ba6199c46984cd022e1b0a043c0e50d8501d62c18120807300e4361406185220f1a01cc0170d91001e003806104fa2b2413e8087007201d4361408784fa024c03a88b301fa0b140438ae9074602943e1815702a501d608b80e5023e01d409d87c302a61de42608508812709f42b180f50062024c05387c31166054c00e82c5010e02bc1d188f3118d029e074827d0ac603d405281b50ede058401e81050a3600540fb40938126029c05540af81fa))) (q (ReplayFast.packedGroup 5 0x1614016835d074a1e2c34a87ab03660ffc4508037082208e40038099080a0832007c0050032000437d802d0ef5001e000801900060e9411c83ff01862d1c17a841102aa001c1c24005800a015c00c400781520412002c001095200140038019001e01343d8400f8d5e001400c800f000209cc00382d304ca004425382a7136d00460008273000e0b4c132837b094e0a941184005800a00640008007074a281400387aa801f001c3938000800b00040078019000a001c393400585a600140084013800e2bf43d540118002042c00386af0b7601ec132836d0112106a007c18f000e01843d9400d821a1c1a003c0030d5e00162548000800701b406580ff0d52291c09540018006000400280070ac609f4006807c8003003c001805b000a042c00385630022000405f80688023000c0088557050e0a240a683850819004600280030ac6001c008400d82160292003c56302161004224836902320a2400b4003800609640028019000e004c00e803b0746005400d83b1003200ec00a82590036030408584130102100c050809b0019006e08580f5080211242048119028e005e0a683c2802b03d405681e48027003c00387aa8023042c2cb80bd01362b62007c019007e008a003c00304b2001408580f507fe030c003826b028e064a003c019000a03d40018259003600441ff80c3021603c4003800f002600542278423015a0c2c265801703ca057c16a80c5070d005e07a80f303e5005651880bd0181004e145828d0c59004600c803f0029000e00980030026001400b87070046004402c40178026006401f87aa802700141f58007021600441a580eb144a044421b4007800e096400c8013003e005c00e881f05020e8c0174017800a001c12c8013003e0084130810b01ea008c1d18017013602b42118401093a04b40174023801e001403680e501f2040447584308043098408580290342289456d8b34803f001413082590372003c085801901ea014401f80b5003e009c1d180eb093a019424b83f9045e014c18582e500f2108c17d831080270014003826104b2042c00c80570026005c04d80ad0846006e22488a0802f00140858592802b03d400d80e48027001c009800501ea042c1ff826104b200e4157802903422b6c07188c6802700641ff80c3000a015c13082590372003c085803f003e009c07583f900ca014c17280d30146108a003c0050372001c03783eb000e00140dc8068800f001c0028019007e004c04d80ad0f560064028810b0ac201da009c019007e03d406e80f3012227343d580190ac225d409f8362800f00140dc835b05b6001c0098707002a12d40154015800a) (q (ReplayFast.packedGroup 2 0x400c802d1616231c152803d02c6046c19580d513b1001e00c80010dea00b439c40058026000e000801900061c3c01687b2800700042548001095a0014357800700061c02003c00100321abc035800900e60b440aa8149001602aa002c0010952000425686af001e063c002800d0e0100160008019000a) (ReplayFast.packedGroup 1 0x4256801900060334031870080070004256800109520014357800f000601ec00381230066037c2278009138e023407d87008013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468319 : (runProg 6 (evenMask 217) (s2468319,get4 s2468319 0) p2468319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h44 h48 h52 h58 h60 h64 h74 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468319 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1083,(R u121 (R u106 Z2096 106) 121),Z3519⟩,⟨(R u7 Z344 7),(R u121 Z1270 121),(R u52 Z2554 52),Z3901⟩,⟨Z682,Z1506,Z2799,(R Z3987 u36 36)⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),(R u121 Z3149 121),Z4073⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1161 71),(R Z2221 u108 108),Z3596⟩,⟨(R Z436 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2646,Z3927⟩,⟨(R u71 Z739 71),Z1555,Z2845,Z4007⟩,⟨Z926,Z1799,(R (R Z3234 u59 59) u64 64),Z4099⟩⟩,⟨⟨Z179,Z1197,Z2339,Z3763⟩,⟨Z541,Z1421,(R u101 Z2734 101),(R Z3947 u12 12)⟩,⟨Z795,Z1586,(R u57 Z2927 57),Z4029⟩,⟨Z971,(R u101 Z1892 101),(R (R Z3315 u112 112) u124 124),Z4123⟩⟩,⟨⟨(R Z296 u69 69),Z1224,Z2424,Z3873⟩,⟨(R Z625 u5 5),Z1472,Z2776,Z3967⟩,⟨Z859,Z1620,(R u121 Z3039 121),Z4049⟩,⟨Z1023,(R u101 Z1941 101),Z3385,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1121,(R u121 Z2109 121),Z3563⟩,⟨(R u71 Z367 71),(R u121 Z1277 121),(R (R Z2589 u116 116) u122 122),Z3905⟩,⟨(R Z702 u94 94),Z1510,Z2803,Z3993⟩,⟨Z903,(R u101 (R u65 Z1703 65) 101),(R (R Z3180 u58 58) u64 64),Z4078⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1169 71),(R u101 Z2304 101),Z3616⟩,⟨Z493,(R (R Z1364 u28 28) u59 59),(R u60 (R u52 Z2652 52) 60),Z3932⟩,⟨(R u71 Z746 71),Z1559,Z2859,Z4013⟩,⟨Z945,Z1845,Z3258,(R Z4104 u36 36)⟩⟩,⟨⟨Z185,Z1205,(R u106 Z2361 106),Z3816⟩,⟨Z578,Z1426,(R u101 Z2745 101),(R (R Z3952 u12 12) u43 43)⟩,⟨(R Z806 u112 112),Z1591,(R u121 Z2937 121),Z4034⟩,⟨(R Z991 u28 28),(R u101 (R Z1904 u69 69) 101),Z3321,(R Z4141 u43 43)⟩⟩,⟨⟨(R u7 Z315 7),Z1228,(R u48 (R u44 Z2436 44) 48),Z3878⟩,⟨Z631,Z1490,Z2784,Z3974⟩,⟨Z873,Z1638,(R u57 Z3106 57),Z4055⟩,⟨Z1051,(R u101 (R u71 Z1988 71) 101),Z3424,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1126 u94 94),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3569⟩,⟨Z386,Z1288,Z2594,Z3910⟩,⟨(R u7 Z707 7),Z1514,Z2808,Z3998⟩,⟨Z907,Z1750,(R Z3205 u122 122),(R Z4087 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),(R u101 Z2313 101),Z3665⟩,⟨Z523,Z1381,(R u52 Z2660 52),(R Z3939 u12 12)⟩,⟨Z754,Z1566,(R Z2906 u116 116),Z4018⟩,⟨Z952,(R (R Z1869 u108 108) u116 116),Z3262,(R Z4110 u36 36)⟩⟩,⟨⟨Z190,Z1213,(R u106 Z2373 106),Z3830⟩,⟨(R (R Z595 u74 74) u108 108),Z1434,Z2758,(R Z3958 u12 12)⟩,⟨(R u1 Z817 1),Z1597,(R u121 Z2941 121),(R Z4038 u36 36)⟩,⟨Z1007,(R u101 Z1932 101),Z3328,(R Z4146 u43 43)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1242 57),(R (R u48 Z2459 48) u64 64),Z3882⟩,⟨(R Z647 u69 69),(R Z1496 u94 94),Z2791,Z3979⟩,⟨Z881,Z1652,(R u57 Z3118 57),Z4061⟩,⟨Z1067,Z2011,Z3456,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1135 7),(R Z2217 u108 108),Z3575⟩,⟨(R u1 Z398 1),(R (R Z1336 u94 94) u122 122),(R Z2642 u116 116),Z3919⟩,⟨(R u7 Z723 7),Z1518,Z2837,Z4002⟩,⟨Z911,(R u106 Z1755 106),(R (R Z3210 u94 94) u122 122),Z4093⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1187,(R u101 Z2322 101),Z3752⟩,⟨Z531,Z1390,(R u37 Z2710 37),(R Z3943 u12 12)⟩,⟨(R u48 Z778 48),Z1582,(R Z2910 u116 116),(R Z4022 u36 36)⟩,⟨Z964,(R u37 Z1880 37),Z3299,(R Z4117 u43 43)⟩⟩,⟨⟨Z290,Z1220,Z2382,Z3854⟩,⟨Z599,(R Z1445 u124 124),Z2768,Z3962⟩,⟨(R u65 Z847 65),Z1604,(R (R u121 Z2945 121) u122 122),Z4044⟩,⟨(R Z1019 u116 116),(R u101 Z1937 101),Z3339,Z4157⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1251 57),(R u121 Z2525 121),(R Z3896 u12 12)⟩,⟨Z657,Z1501,Z2795,Z3983⟩,⟨Z891,(R Z1656 u94 94),(R u121 Z3138 121),Z4066⟩,⟨(R Z1075 u69 69),(R Z2058 u112 112),Z3501,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1103,(R u121 (R u106 Z2100 106) 121),Z3521⟩,⟨(R u71 Z361 71),(R u121 Z1271 121),(R Z2566 u58 58),Z3902⟩,⟨Z687,Z1507,Z2800,Z3988⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R u121 Z3150 121),Z4074⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1163 71),Z2222,Z3613⟩,⟨Z446,Z1341,(R u52 Z2648 52),Z3928⟩,⟨(R u71 Z740 71),Z1556,Z2855,(R Z4009 u43 43)⟩,⟨Z932,Z1813,(R (R Z3236 u59 59) u64 64),Z4100⟩⟩,⟨⟨Z181,Z1199,(R u48 Z2343 48),Z3764⟩,⟨Z544,Z1422,(R u101 Z2736 101),(R (R Z3948 u12 12) u36 36)⟩,⟨Z796,Z1588,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4030⟩,⟨(R u52 Z974 52),(R u101 Z1898 101),(R (R Z3316 u112 112) u124 124),Z4125⟩⟩,⟨⟨(R Z297 u69 69),Z1225,Z2427,Z3874⟩,⟨Z626,Z1485,Z2780,(R Z3968 u36 36)⟩,⟨Z864,(R (R Z1628 u28 28) u64 64),(R u121 Z3040 121),Z4050⟩,⟨Z1028,Z1957,Z3390,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1123 u94 94),(R u106 Z2148 106),Z3564⟩,⟨(R u71 Z368 71),(R u121 Z1279 121),(R (R Z2591 u116 116) u122 122),Z3906⟩,⟨(R (R Z703 u74 74) u94 94),Z1511,Z2804,Z3994⟩,⟨Z904,(R u101 (R u65 Z1704 65) 101),(R (R Z3181 u58 58) u64 64),(R Z4079 u36 36)⟩⟩,⟨⟨(R Z87 u74 74),(R u71 Z1171 71),(R u101 Z2307 101),Z3619⟩,⟨(R (R Z515 u12 12) u43 43),(R (R Z1365 u28 28) u59 59),(R u52 Z2654 52),Z3935⟩,⟨(R u71 Z748 71),Z1560,Z2887,Z4015⟩,⟨Z947,Z1848,Z3259,(R (R Z4106 u36 36) u43 43)⟩⟩,⟨⟨Z186,Z1209,(R u106 Z2362 106),Z3820⟩,⟨Z580,Z1428,Z2748,(R Z3954 u12 12)⟩,⟨(R Z808 u112 112),Z1592,(R u121 Z2938 121),Z4035⟩,⟨Z997,Z1905,Z3322,(R Z4142 u43 43)⟩⟩,⟨⟨(R u7 Z316 7),Z1231,(R u48 (R u44 Z2440 44) 48),Z3879⟩,⟨Z635,Z1493,Z2786,Z3975⟩,⟨Z875,Z1639,(R u57 Z3110 57),(R Z4057 u43 43)⟩,⟨Z1054,(R u101 (R u71 Z1997 71) 101),Z3425,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1127 u94 94),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3570⟩,⟨Z387,(R (R Z1310 u28 28) u58 58),(R u52 Z2601 52),Z3914⟩,⟨(R u7 Z710 7),Z1515,Z2829,Z3999⟩,⟨Z908,(R u106 Z1752 106),(R (R Z3206 u94 94) u122 122),(R Z4088 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1177,(R u101 Z2316 101),Z3668⟩,⟨Z525,Z1384,(R u60 (R u52 Z2662 52) 60),(R Z3940 u12 12)⟩,⟨Z758,Z1568,(R Z2907 u116 116),Z4019⟩,⟨Z956,(R (R Z1870 u108 108) u116 116),Z3263,(R Z4112 u36 36)⟩⟩,⟨⟨Z284,Z1215,(R u106 Z2374 106),Z3833⟩,⟨(R (R Z596 u74 74) u108 108),Z1437,Z2762,(R Z3959 u12 12)⟩,⟨(R u1 Z823 1),Z1598,(R u121 Z2942 121),Z4039⟩,⟨Z1013,(R u101 Z1933 101),Z3333,Z4153⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1244 57),(R u121 Z2516 121),Z3883⟩,⟨(R Z649 u69 69),(R Z1497 u94 94),Z2792,Z3980⟩,⟨Z882,(R Z1653 u94 94),(R u121 Z3132 121),Z4063⟩,⟨(R Z1070 u69 69),Z2049,Z3458,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1137 7),(R Z2218 u108 108),Z3579⟩,⟨(R u65 Z424 65),(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z2643 u116 116),Z3920⟩,⟨(R u7 Z725 7),Z1519,Z2839,Z4003⟩,⟨Z913,(R u106 Z1756 106),Z3211,Z4094⟩⟩,⟨⟨Z141,Z1191,Z2325,Z3756⟩,⟨Z535,Z1391,(R u37 Z2716 37),(R Z3944 u12 12)⟩,⟨Z785,Z1583,(R Z2911 u116 116),Z4024⟩,⟨Z966,(R u37 (R Z1888 u5 5) 37),Z3305,Z4120⟩⟩,⟨⟨Z291,Z1221,(R u48 Z2385 48),Z3861⟩,⟨Z605,Z1447,Z2770,Z3963⟩,⟨(R u65 Z849 65),Z1606,(R u121 Z3036 121),Z4045⟩,⟨(R Z1020 u116 116),(R u101 Z1938 101),Z3353,Z4158⟩⟩,⟨⟨Z334,(R u57 Z1253 57),(R u121 Z2529 121),Z3898⟩,⟨Z676,Z1502,Z2796,Z3984⟩,⟨Z892,Z1657,(R u121 Z3142 121),(R Z4067 u36 36)⟩,⟨Z1076,(R Z2059 u112 112),Z3506,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1106,(R u121 Z2102 121),Z3524⟩,⟨(R u71 Z362 71),(R u121 Z1274 121),Z2586,Z3903⟩,⟨(R (R Z699 u74 74) u94 94),Z1508,Z2801,Z3989⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),Z3158,Z4075⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1165 71),Z2276,Z3614⟩,⟨Z457,Z1352,(R u60 (R u52 Z2649 52) 60),Z3929⟩,⟨(R u71 Z742 71),Z1557,Z2856,Z4011⟩,⟨Z940,Z1814,Z3244,Z4102⟩⟩,⟨⟨Z182,Z1200,(R u48 Z2345 48),Z3778⟩,⟨Z545,Z1423,(R u101 Z2740 101),(R Z3949 u12 12)⟩,⟨Z798,Z1589,(R u121 Z2935 121),Z4032⟩,⟨(R u52 Z977 52),(R u101 Z1899 101),Z3317,Z4129⟩⟩,⟨⟨(R Z298 u69 69),Z1226,(R Z2430 u112 112),Z3875⟩,⟨Z628,Z1487,Z2781,Z3970⟩,⟨Z866,(R (R Z1629 u28 28) u64 64),(R u121 Z3041 121),Z4052⟩,⟨Z1032,(R u37 (R u7 Z1973 7) 37),Z3412,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1124 u94 94),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3566⟩,⟨(R u71 Z369 71),(R u121 Z1280 121),(R Z2592 u122 122),Z3907⟩,⟨(R (R Z704 u74 74) u94 94),Z1512,Z2805,Z3995⟩,⟨Z905,Z1712,(R (R Z3184 u58 58) u64 64),(R Z4080 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),(R u101 Z2310 101),Z3620⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),(R u60 (R u52 Z2656 52) 60),Z3936⟩,⟨(R u71 Z749 71),Z1562,Z2889,Z4016⟩,⟨Z948,(R (R Z1865 u108 108) u116 116),Z3260,(R Z4108 u36 36)⟩⟩,⟨⟨Z187,Z1210,Z2365,Z3823⟩,⟨(R Z593 u74 74),Z1431,Z2753,(R Z3955 u12 12)⟩,⟨Z811,Z1594,(R u121 Z2939 121),Z4036⟩,⟨Z999,(R u37 Z1913 37),Z3323,(R Z4143 u43 43)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1235,(R u48 (R u44 Z2442 44) 48),Z3880⟩,⟨Z637,(R Z1494 u94 94),Z2788,Z3976⟩,⟨Z878,Z1641,(R u57 Z3111 57),Z4059⟩,⟨Z1058,(R u101 (R u71 Z1999 71) 101),Z3427,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1128 u94 94),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3572⟩,⟨(R u1 Z389 1),(R (R Z1311 u28 28) u58 58),Z2639,(R Z3915 u36 36)⟩,⟨(R u7 Z716 7),Z1516,Z2833,Z4000⟩,⟨Z909,(R u106 Z1753 106),(R (R Z3207 u94 94) u122 122),Z4091⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1182,(R u101 Z2317 101),Z3670⟩,⟨Z526,Z1388,(R u60 (R u52 Z2665 52) 60),(R Z3941 u12 12)⟩,⟨(R u48 Z768 48),Z1580,(R Z2908 u116 116),Z4020⟩,⟨Z958,(R u37 Z1873 37),Z3292,(R Z4113 u36 36)⟩⟩,⟨⟨Z285,Z1217,Z2375,Z3837⟩,⟨(R Z597 u108 108),(R Z1442 u124 124),Z2764,Z3960⟩,⟨(R u65 Z840 65),Z1600,(R u121 Z2943 121),Z4040⟩,⟨Z1017,(R u101 Z1934 101),Z3335,Z4154⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1245 57),(R u121 Z2519 121),Z3886⟩,⟨(R Z651 u69 69),(R Z1498 u94 94),Z2793,Z3981⟩,⟨Z884,(R Z1654 u94 94),(R u121 Z3136 121),Z4064⟩,⟨(R Z1072 u69 69),Z2053,Z3488,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1145 7),(R Z2219 u108 108),Z3589⟩,⟨(R u65 Z427 65),(R (R Z1338 u74 74) u122 122),(R Z2644 u116 116),(R Z3923 u43 43)⟩,⟨(R u71 Z733 71),Z1553,Z2841,Z4004⟩,⟨Z914,(R u106 Z1758 106),(R (R Z3232 u59 59) u64 64),Z4095⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1193,Z2329,Z3759⟩,⟨Z538,Z1392,(R u101 Z2729 101),(R Z3945 u12 12)⟩,⟨Z787,Z1584,(R u57 Z2923 57),(R Z4026 u43 43)⟩,⟨Z969,(R u101 Z1890 101),(R (R Z3311 u112 112) u124 124),Z4121⟩⟩,⟨⟨Z293,Z1222,(R Z2408 u43 43),Z3866⟩,⟨Z609,Z1469,Z2771,Z3964⟩,⟨(R u65 Z851 65),Z1608,(R u121 Z3037 121),Z4046⟩,⟨(R Z1021 u116 116),(R u101 Z1939 101),Z3382,Z4160⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1265 121),(R u121 Z2532 121),Z3899⟩,⟨Z678,Z1503,Z2797,Z3985⟩,⟨Z894,(R Z1658 u94 94),(R u121 Z3143 121),Z4069⟩,⟨Z1077,(R Z2061 u112 112),Z3512,Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1109,(R u121 Z2106 121),Z3545⟩,⟨(R u71 Z365 71),(R u121 Z1276 121),(R (R Z2588 u116 116) u122 122),Z3904⟩,⟨(R (R Z701 u74 74) u94 94),Z1509,Z2802,(R Z3991 u43 43)⟩,⟨Z902,(R u101 (R u65 Z1698 65) 101),(R (R Z3179 u58 58) u64 64),Z4077⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u37 Z2285 37),Z3615⟩,⟨(R (R Z462 u12 12) u42 42),(R (R Z1363 u28 28) u59 59),(R u52 Z2651 52),Z3930⟩,⟨(R u71 Z745 71),Z1558,Z2858,Z4012⟩,⟨Z944,Z1817,Z3247,(R Z4103 u36 36)⟩⟩,⟨⟨Z184,Z1202,Z2349,Z3780⟩,⟨Z577,Z1425,(R u101 Z2742 101),(R Z3950 u12 12)⟩,⟨Z801,Z1590,(R u121 Z2936 121),Z4033⟩,⟨(R u52 Z983 52),(R u101 Z1901 101),Z3319,Z4131⟩⟩,⟨⟨(R u7 Z306 7),Z1227,(R Z2432 u112 112),Z3876⟩,⟨Z629,Z1489,Z2783,(R Z3972 u43 43)⟩,⟨Z869,(R (R Z1632 u28 28) u64 64),Z3105,(R Z4053 u36 36)⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z3415,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1125,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3568⟩,⟨(R u71 Z370 71),Z1282,(R (R Z2593 u116 116) u122 122),Z3908⟩,⟨Z705,Z1513,Z2806,Z3997⟩,⟨Z906,(R u106 Z1749 106),Z3198,Z4083⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),(R u101 Z2311 101),Z3663⟩,⟨Z522,Z1375,(R u60 (R u52 Z2658 52) 60),Z3938⟩,⟨(R u71 Z751 71),Z1563,Z2893,Z4017⟩,⟨Z950,(R (R Z1868 u108 108) u116 116),Z3261,(R Z4109 u36 36)⟩⟩,⟨⟨Z188,Z1212,(R u106 Z2372 106),Z3825⟩,⟨(R (R Z594 u74 74) u108 108),Z1432,Z2755,(R Z3956 u12 12)⟩,⟨(R u1 Z814 1),Z1595,(R u121 Z2940 121),Z4037⟩,⟨Z1004,Z1931,Z3325,(R Z4145 u43 43)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1239 57),(R u48 (R u44 Z2448 44) 48),Z3881⟩,⟨Z644,(R Z1495 u94 94),Z2790,Z3978⟩,⟨Z879,Z1642,(R u57 Z3112 57),Z4060⟩,⟨Z1064,(R u101 (R u71 Z2000 71) 101),Z3449,Z1064⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1132 7),Z2214,Z3574⟩,⟨(R u1 Z392 1),(R (R Z1314 u28 28) u58 58),(R Z2641 u116 116),(R Z3916 u36 36)⟩,⟨(R u7 Z722 7),Z1517,Z2834,Z4001⟩,⟨Z910,Z1754,(R (R Z3209 u94 94) u122 122),Z4092⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1184,(R u101 Z2320 101),Z3679⟩,⟨Z529,Z1389,Z2700,(R Z3942 u12 12)⟩,⟨(R u48 Z774 48),Z1581,Z2909,Z4021⟩,⟨Z961,(R u37 Z1879 37),Z3294,(R Z4116 u43 43)⟩⟩,⟨⟨Z287,Z1219,(R Z2379 u112 112),Z3841⟩,⟨(R (R Z598 u74 74) u108 108),(R Z1443 u124 124),Z2767,Z3961⟩,⟨(R u65 Z843 65),Z1603,(R u121 Z2944 121),(R Z4042 u43 43)⟩,⟨(R Z1018 u116 116),(R u101 Z1936 101),Z3337,Z4156⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),(R u121 Z2523 121),(R Z3895 u12 12)⟩,⟨Z652,Z1499,Z2794,Z3982⟩,⟨Z887,(R Z1655 u94 94),(R u121 Z3137 121),Z4065⟩,⟨(R Z1073 u69 69),Z2056,Z3491,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1148 7),(R Z2220 u108 108),Z3591⟩,⟨(R u65 Z430 65),(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2645 u116 116),(R Z3924 u43 43)⟩,⟨(R u71 Z736 71),Z1554,Z2843,(R Z4005 u36 36)⟩,⟨Z917,Z1761,(R (R Z3233 u59 59) u64 64),Z4096⟩⟩,⟨⟨Z178,Z1196,(R u48 Z2332 48),Z3762⟩,⟨Z540,Z1393,(R u101 Z2732 101),(R Z3946 u12 12)⟩,⟨Z790,Z1585,(R u57 Z2925 57),Z4028⟩,⟨Z970,(R u101 Z1891 101),(R (R Z3313 u112 112) u124 124),Z4122⟩⟩,⟨⟨(R Z295 u69 69),Z1223,Z2420,Z3868⟩,⟨(R Z621 u5 5),Z1470,Z2773,Z3965⟩,⟨(R u65 Z854 65),Z1614,(R u121 Z3038 121),Z4048⟩,⟨(R Z1022 u116 116),(R u101 Z1940 101),Z3384,Z4161⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1268 121),Z2541,Z3900⟩,⟨Z680,Z1504,Z2798,Z3986⟩,⟨Z895,(R u37 (R u1 Z1666 1) 37),(R u121 Z3144 121),(R Z4071 u43 43)⟩,⟨Z1080,(R u121 (R u106 Z2093 106) 121),Z3515,Z1080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468319 ok2468319)
