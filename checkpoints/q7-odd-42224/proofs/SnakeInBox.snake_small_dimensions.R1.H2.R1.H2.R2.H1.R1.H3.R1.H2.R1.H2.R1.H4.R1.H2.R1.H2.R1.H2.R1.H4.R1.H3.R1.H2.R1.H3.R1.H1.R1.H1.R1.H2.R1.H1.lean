import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17046683715) (lf 286739) (lf 286739)) (lf 90673421184014633310388236) (lf 6107603027) (lf 3547567)) (node (lf 10805715085) (lf 1548453) (lf 53332690001951) (lf 3408193)) (node (lf 120409073885339) (lf 69823350956091) (lf 1941613) (lf 3162479)) (node (lf 123708011454609) (lf 117661570236615) (lf 974899) (lf 10469670940))) (node (node (node (lf 40134926082057) (lf 16107044943) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 12617996332616565440534) (lf 3277079)) (node (lf 10537345173) (lf 1405189058262794264) (lf 1585320401457348640) (lf 3162443)) (node (lf 1302559) (lf 12819325103) (lf 132507057627309) (lf 3252619)) (node (lf 56627600613411) (lf 8560262138234951729288) (lf 8121139256) (lf 117659019165736))) (node (node (node (lf 1207006483456327693) (lf 131955757547606) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 35737416605737) (lf 123159866687640) (lf 3522851)) (node (lf 31337759301653) (lf 94905178115550791936065562) (lf 59930162520133) (lf 3359063)) (node (lf 14966579351) (lf 11806208975238779568176) (lf 110621361578709332299202606) (lf 3539327)) (node (lf 31339370061833) (lf 6241755205) (lf 69826975096895) (lf 126455380754476))) (node (node (node (lf 647215) (lf 139653412798566) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 53332555767885) (lf 3391789)) (node (lf 119309428072601) (lf 68723839311901) (lf 127558852591782) (lf 3490145)) (node (lf 87046200935750735069642768) (lf 680003) (lf 13577312605488510795824) (lf 13892780056)) (node (lf 32438747504683) (lf 1958095) (lf 141304358904033) (lf 109964048269376)))) (node (node (node (node (lf 1613961) (lf 126457259802696) (lf 1613961) (lf 1613961)) (lf 130303739125901) (lf 51132995624981) (lf 3178765)) (node (lf 14026940553) (lf 12819161239) (lf 105784551419033653416149022) (lf 3522881)) (node (lf 1286173) (lf 69823216705567) (lf 59930565189677) (lf 3309935)) (node (lf 87650737709102135901454371) (lf 44535120453701) (lf 811091) (lf 131951865233436))) (node (node (node (lf 11342585993) (lf 17046683727) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 122609976533143) (lf 3473689)) (node (lf 17044108140563) (lf 12953526441) (lf 123710025212113) (lf 3293515)) (node (lf 4228112411) (lf 17114325151) (lf 131957301805228) (lf 3375485)) (node (lf 10847144907794593103878) (lf 745551) (lf 8389615723) (lf 131952670539816))) (node (node (node (lf 95118293082253) (lf 15033204832) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 6376087579) (lf 3309863)) (node (lf 31338296188949) (lf 104466222637210) (lf 1603336999258325028) (lf 3539287)) (node (lf 35736342749213) (lf 11806208974138999439392) (lf 140203907735783) (lf 688135)) (node (lf 10920724715757726105608) (lf 15906513101) (lf 14093884496544902398014) (lf 105565599039546))) (node (node (node (lf 1433759) (lf 1015928) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 68725987057693) (lf 3178801)) (node (lf 7969822190145161576584) (lf 106115557187757) (lf 132506789404841) (lf 3391845)) (node (lf 106113677910169) (lf 55530505183301) (lf 141303419363561) (lf 10201366552)) (node (lf 10994520702001000833058) (lf 62128917192777) (lf 141304291786976) (lf 117660629778496)))) (node (node (node (node (lf 882795696851353736) (lf 139651399532616) (lf 882795696851353736) (lf 882795696851353736)) (lf 8707709976289488486540) (lf 1531274456545771540) (lf 3162383)) (node (lf 1543675923) (lf 12349390998) (lf 140202833862815) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 106115691405487) (lf 62129722662957) (lf 3441009)) (node (lf 55528357404707) (lf 1477220814650114056) (lf 8523817079) (lf 94569274638376))) (node (node (node (lf 13490266249) (lf 15435874388) (lf 13490266249) (lf 13490266249)) (lf 16040452267) (lf 118761685827734) (lf 3244315)) (node (lf 10256777031044682629126) (lf 12953526425) (lf 9445746397716005126304) (lf 3293521)) (node (lf 6375858207) (lf 35738356260913) (lf 69826572574823) (lf 3473789)) (node (lf 126455515512999) (lf 1794253) (lf 8523833435) (lf 102266124582956))) (node (node (node (lf 13758734477) (lf 139653010145376) (lf 13758734477) (lf 13758734477)) (lf 62125695639569) (lf 14832853147) (lf 3424553)) (node (lf 10330428900450345598996) (lf 35738222026797) (lf 13208400242012121219142) (lf 3211615)) (node (lf 53328528777241) (lf 141300197744801) (lf 140203773452463) (lf 17046683655)) (node (lf 128104447402149) (lf 15906480269) (lf 141304358887615) (lf 123157785346106))) (node (node (lf 1140957193) (lf 132503030800529) (lf 123709890863261) (lf 3359035)) (node (lf 32437539397651) (lf 103916399599773) (lf 7449976939) (lf 3539301)) (node (lf 106113677893785) (lf 13758963909) (lf 9445818464107210014896) (lf 10201563160)) (node (lf 129205167038635) (lf 101553901283135817486237712) (lf 3195139) (lf 131954281152576)))) (node (node (node (node (lf 581639) (lf 14362992726) (lf 581639) (lf 581639)) (lf 4228259887) (lf 1761367) (lf 3293455)) (node (lf 46730922074131) (lf 35737953443865) (lf 9371950412022486253726) (lf 3408201)) (node (lf 8117414157133615939732) (lf 12953575583) (lf 68726792429613) (lf 3539313)) (node (lf 11611218085) (lf 128107668906181) (lf 8523800663) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 17046683732) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 123709622509721) (lf 3490077)) (node (lf 117658348617879) (lf 34638576115739) (lf 7181475939) (lf 3424597)) (node (lf 10671579287) (lf 35738356162593) (lf 69826438324271) (lf 3383707)) (node (lf 22542605918217) (lf 5436448837) (lf 1711436586065559612) (lf 11543412780))) (node (node (node (lf 647185) (lf 17046683748) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 68725987057755) (lf 3195179)) (node (lf 119307280507029) (lf 68723570860077) (lf 131407277777063) (lf 3342687)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 62129856946257) (lf 102264782405656)) (node (lf 8560118005452542083208) (lf 909391) (lf 140754603065534) (lf 12483231802))) (node (node (lf 3288473609) (lf 3959840803) (lf 53332690034775) (lf 3277119)) (node (lf 10404224882845128286226) (lf 864795044787617948) (lf 109412288176133265261609002) (lf 3457383)) (node (lf 123708011454621) (lf 98530627489893313900199942) (lf 9445818463007429755056) (lf 102265050841116)) (node (lf 26941055131661) (lf 132505178546321) (lf 3293443) (lf 688195))))) (node (node (node (node (node (lf 1161964990027153414) (lf 13422420040) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 90673421238059478307651596) (lf 5704933395) (lf 3178761)) (node (lf 11879456909) (lf 1548437) (lf 69825498701855) (lf 3440961)) (node (lf 120409073901723) (lf 69823350956079) (lf 62129722712165) (lf 3211631)) (node (lf 8264866511433774596240) (lf 126457663258823) (lf 1007715) (lf 117658213859356))) (node (node (node (lf 9740205143287027277830) (lf 983119) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 7449468967) (lf 12618104422856248672278) (lf 3375385)) (node (lf 1253525) (lf 1581241) (lf 1585320401457250336) (lf 3195211)) (node (lf 4228128799) (lf 12819325087) (lf 131957302051020) (lf 3449251)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 8121139256) (lf 123156577386536))) (node (node (node (lf 1207006484530069517) (lf 14362280022) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 26941055115281) (lf 119311374549144) (lf 3309861)) (node (lf 18143619768329) (lf 94905178124557991190806554) (lf 59930162274341) (lf 3408215)) (node (lf 8191210140627843104918) (lf 11806208975238779568160) (lf 110621361574202983892762670) (lf 11274616839)) (node (lf 89462576903014139050622984) (lf 7315497029) (lf 69826438225983) (lf 11543707692))) (node (node (node (lf 9961593105864873607174) (lf 16107110512) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 68725987057749) (lf 3440941)) (node (lf 6789122479188201341064) (lf 68723570745373) (lf 1071984270166769830) (lf 3514795)) (node (lf 88521357631641) (lf 811075) (lf 1657386792661942320) (lf 10201235480)) (node (lf 32438613270563) (lf 1712209) (lf 141304358904001) (lf 12885549120)))) (node (node (node (node (lf 1220749) (lf 131954818023496) (lf 1220749) (lf 1220749)) (lf 6936768500368374268044) (lf 46734814781461) (lf 3195149)) (node (lf 11879587985) (lf 104465954029718) (lf 105785658223678075989245982) (lf 3547567)) (node (lf 18143888187405) (lf 11732696719620923834398) (lf 68726792478765) (lf 3342703)) (node (lf 1351717) (lf 40136939708425) (lf 811059) (lf 10469965852))) (node (node (node (lf 13490069641) (lf 14362001492) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 122060287959238) (lf 3490073)) (node (lf 47830433718291) (lf 12953526425) (lf 141302345474265) (lf 3342667)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 1957999) (lf 3391869)) (node (lf 11745435815) (lf 876623) (lf 8389615707) (lf 11275272232))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672337) (lf 6107586587) (lf 3326247)) (node (lf 31337759285257) (lf 103366643761306) (lf 13134568224772871192612) (lf 3359067)) (node (lf 35736342749209) (lf 106115691421873) (lf 132507192058031) (lf 14362001415)) (node (lf 10920724719606218145800) (lf 14832738501) (lf 14093884496544365527102) (lf 109963645616186))) (node (node (node (lf 1695903) (lf 17046683768) (lf 1695903) (lf 1695903)) (lf 132503030833297) (lf 68725718556749) (lf 3309873)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 128108608430249) (lf 3424613)) (node (lf 123705863954585) (lf 55531042054213) (lf 141303419363537) (lf 126454038577176)) (node (lf 10994736874783114616866) (lf 62127843385361) (lf 141304291655872) (lf 123158187999296)))) (node (node (node (node (lf 73735) (lf 688207) (lf 73735) (lf 73735)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 3211535)) (node (lf 1812127763) (lf 104465954029718) (lf 140202699612375) (lf 3227975)) (node (lf 121508719730843) (lf 106115691405471) (lf 68727060930637) (lf 3457393)) (node (lf 55528357437477) (lf 1477224663142137864) (lf 8121147495) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 16107044948) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 999917878962077846) (lf 3326235)) (node (lf 10671562903) (lf 12416524441) (lf 9445746397715736690848) (lf 3342673)) (node (lf 10805829787) (lf 35738356260897) (lf 62129856897071) (lf 3506557)) (node (lf 1384489) (lf 1925325) (lf 8523833403) (lf 105564659515436))) (node (node (node (lf 112711552966797) (lf 15435874404) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 14967070875) (lf 3457321)) (node (lf 10330428896601853558792) (lf 35738222026781) (lf 13208400242012121219110) (lf 3244383)) (node (lf 35736342732817) (lf 7121298999747529801888) (lf 8855513644349823500462) (lf 85772107743256)) (node (lf 97318121824393) (lf 663631) (lf 141304358756543) (lf 12483067962))) (node (node (lf 2214731789) (lf 132504104607889) (lf 123160135155916) (lf 3391803)) (node (lf 50031738724379) (lf 12953559213) (lf 7315742763) (lf 3359079)) (node (lf 123705863938201) (lf 13691846853) (lf 8892402629997261095088) (lf 139648178307096)) (node (lf 128654538801323) (lf 132506252353741) (lf 3227907) (lf 12885884992)))) (node (node (node (node (lf 1122313) (lf 15033172047) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 52232641470487) (lf 3326223)) (node (lf 46731190509587) (lf 66524816023593) (lf 1843297) (lf 3424585)) (node (lf 8117414157133615939724) (lf 17114341567) (lf 59930162339885) (lf 3359091)) (node (lf 1384613) (lf 8560262142083443769540) (lf 7986798679) (lf 11274936360))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 35737416622125) (lf 119311441666201) (lf 3522845)) (node (lf 1253401) (lf 94905178124558541550665770) (lf 6778806307) (lf 3473749)) (node (lf 12819095707) (lf 35738222010417) (lf 69826438291503) (lf 3408255)) (node (lf 26940786663433) (lf 6241787981) (lf 14020088513050138345532) (lf 117659287601196))) (node (node (node (lf 253959) (lf 131956831289446) (lf 253959) (lf 253959)) (lf 106114751783081) (lf 53332555816989) (lf 3244331)) (node (lf 88520954929289) (lf 68723570860061) (lf 130857454854342) (lf 3375457)) (node (lf 53328528744465) (lf 9445602263833815416992) (lf 62129856716849) (lf 105563317338136)) (node (lf 8560118009301034123400) (lf 1712335) (lf 140754602934462) (lf 12483264570))) (node (node (lf 5435957257) (lf 3959840787) (lf 69825498701915) (lf 3326271)) (node (lf 10404368998033204142098) (lf 1564735) (lf 16040960235) (lf 3506535)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 1007735) (lf 105563585773596)) (node (lf 59926672416811) (lf 132506252353681) (lf 3326211) (lf 14362001475))))) (node (node (node (node (node (lf 1220745) (lf 13422461000) (lf 1220745) (lf 1220745)) (lf 90673421238059478307602444) (lf 6107619411) (lf 3227913)) (node (lf 10805715081) (lf 103366442385556) (lf 69825364451415) (lf 3473729)) (node (lf 119857371906203) (lf 69823350956063) (lf 68727060930667) (lf 3244399)) (node (lf 2617548835) (lf 126458200178887) (lf 1007699) (lf 10469802012))) (node (node (node (lf 9740205152083120300038) (lf 1695864) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7449600047) (lf 12618104419007622332438) (lf 3408153)) (node (lf 1286293) (lf 1515689) (lf 1585320401323032608) (lf 3244363)) (node (lf 6375612447) (lf 17114325179) (lf 131957302050988) (lf 3187075)) (node (lf 10846892702916925472774) (lf 8560262142083443753096) (lf 991288) (lf 11275108392))) (node (node (node (lf 10537279629) (lf 14362312790) (lf 10537279629) (lf 10537279629)) (lf 62125695672361) (lf 123159866572952) (lf 3211559)) (node (lf 31338296188951) (lf 105015911211163) (lf 1603340847750594628) (lf 3424599)) (node (lf 1318945) (lf 11806208975238779502624) (lf 132507192090855) (lf 11543085063)) (node (lf 10920724719606218145828) (lf 5167947789) (lf 14093884496544902529118) (lf 11543740460))) (node (node (node (lf 1302673) (lf 16107143280) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 53332555767837) (lf 3457325)) (node (lf 7969822190145161576596) (lf 11658900734477227884572) (lf 130857387475110) (lf 3539297)) (node (lf 106113677910173) (lf 1613893) (lf 1657386792527724592) (lf 117657945423896)) (node (lf 58827831877675) (lf 62127843418185) (lf 141304358772929) (lf 13893107776)))) (node (node (node (node (lf 1613973) (lf 13422755912) (lf 1613973) (lf 1613973)) (lf 8707709976289488486564) (lf 51132995510293) (lf 3244301)) (node (lf 14027202705) (lf 12752191654) (lf 140202833862875) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 11732696719070832476190) (lf 68727060930661) (lf 3375473)) (node (lf 24741763391523) (lf 44535120453641) (lf 679987) (lf 10469998620))) (node (node (node (lf 11342651529) (lf 15033172052) (lf 11342651529) (lf 11342651529)) (lf 11745452199) (lf 999917878962077846) (lf 3522841)) (node (lf 47830836387863) (lf 12416524441) (lf 8302034753247350751392) (lf 3178833)) (node (lf 4228112407) (lf 1581121) (lf 62129856929895) (lf 3416479)) (node (lf 15503532199) (lf 876635) (lf 8389615675) (lf 11275305000))) (node (node (node (lf 112711552868493) (lf 15033368672) (lf 112711552868493) (lf 112711552868493)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3375401)) (node (lf 84626873552489231146975240) (lf 104466155389082) (lf 1603340847750348836) (lf 3490139)) (node (lf 53330676293663) (lf 141300197744825) (lf 140203907735727) (lf 819207)) (node (lf 10920724719606218129416) (lf 15906480325) (lf 14093884494345342271550) (lf 12482936890))) (node (node (node (lf 113261375897744) (lf 17046683772) (lf 113261375897744) (lf 113261375897744)) (lf 106114751733905) (lf 68725718556701) (lf 3277113)) (node (lf 1269787) (lf 12685107373) (lf 132506789159081) (lf 3457381)) (node (lf 123708011454623) (lf 55531042086981) (lf 141303419363505) (lf 131951596797976)) (node (lf 10994736881380318601250) (lf 62128917192721) (lf 141303352131776) (lf 12885721152)))) (node (node (node (node (lf 188423) (lf 1695828) (lf 188423) (lf 188423)) (lf 3288719403) (lf 12544200348022960848916) (lf 3244303)) (node (lf 3422740499) (lf 12752044182) (lf 140202699579551) (lf 3342663)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 68727060930605) (lf 3482023)) (node (lf 1315075283132653602) (lf 128107668906183) (lf 8121147479) (lf 105564391079976))) (node (node (node (lf 110511187435657) (lf 983124) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 122060220711062) (lf 3391773)) (node (lf 14429659287) (lf 106115288604825) (lf 9445746396616225063072) (lf 3375445)) (node (lf 10805829783) (lf 35738356228145) (lf 69826572574767) (lf 3539325)) (node (lf 26940786663461) (lf 1925339) (lf 1711436586065690716) (lf 11543273516))) (node (node (node (lf 253969) (lf 16107044964) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 1810525) (lf 3506473)) (node (lf 10330428900450345598984) (lf 68723839311931) (lf 13208400238163494748198) (lf 3277151)) (node (lf 53328528777233) (lf 9445602264933595545776) (lf 9372022478413690945710) (lf 92369177608216)) (node (lf 6789194545579406164104) (lf 647239) (lf 140203773386943) (lf 126456320278586))) (node (node (lf 5435957261) (lf 8855234388183685070992) (lf 121510666272924) (lf 3440955)) (node (lf 50029859659795) (lf 12953559197) (lf 7449960547) (lf 3408231)) (node (lf 106113677893777) (lf 1630279) (lf 9445818464107209818288) (lf 92369446043676)) (node (lf 128655344124075) (lf 132506252353737) (lf 3252619) (lf 12885917760)))) (node (node (node (node (lf 22541666230281) (lf 819279) (lf 22541666230281) (lf 22541666230281)) (lf 4228243499) (lf 52232641372183) (lf 3211543)) (node (lf 46731190542357) (lf 66524816023577) (lf 53332690051153) (lf 3490121)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 68726792233005) (lf 3391859)) (node (lf 1417381) (lf 7969930299079227113608) (lf 991350) (lf 13892911144))) (node (node (node (lf 24740957921293) (lf 14362116182) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622121) (lf 123709622395033) (lf 3178785)) (node (lf 18143619768341) (lf 94905178124558541550665754) (lf 7181492323) (lf 3490133)) (node (lf 14966579355) (lf 35738222010401) (lf 110620845065368920025317422) (lf 3441023)) (node (lf 31339370061861) (lf 7315529805) (lf 1711436585126035516) (lf 123156845821996))) (node (node (node (lf 385031) (lf 15436021862) (lf 385031) (lf 385031)) (lf 132503030849705) (lf 68725718605909) (lf 3309867)) (node (lf 119307817394327) (lf 35738221912093) (lf 130857454854310) (lf 3408225)) (node (lf 53330676293657) (lf 565315) (lf 1657386792662171728) (lf 109961363914776)) (node (lf 8560118009301034107016) (lf 1695943) (lf 1153061708313116862) (lf 139650460008506))) (node (node (lf 5436088337) (lf 1548473) (lf 53332690034719) (lf 3350935)) (node (lf 10404369013426501148690) (lf 35738356244527) (lf 15906726059) (lf 3359083)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 974947) (lf 109961632350236)) (node (lf 59926672416805) (lf 8265082710607389065360) (lf 3350935) (lf 819267))))) (node (node (node (node (node (lf 1351817) (lf 117661166649416) (lf 1351817) (lf 1351817)) (lf 130303739125925) (lf 5839151123) (lf 3326217)) (node (lf 11879456905) (lf 12819308711) (lf 69825364418591) (lf 3506497)) (node (lf 119859250970779) (lf 69823216705583) (lf 68726792478821) (lf 3285391)) (node (lf 2885984291) (lf 1646665) (lf 1007667) (lf 126454307012636))) (node (node (node (lf 10268844169) (lf 1015887) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 122610110881943) (lf 3424537)) (node (lf 1237015) (lf 1515673) (lf 123710025212121) (lf 3260747)) (node (lf 2080595991) (lf 17114325167) (lf 130307833036972) (lf 3219847)) (node (lf 10847144907794660253702) (lf 647245) (lf 8523849851) (lf 126455112319016))) (node (node (node (lf 11611021453) (lf 139652339056726) (lf 11611021453) (lf 11611021453)) (lf 35737416605713) (lf 6376104027) (lf 3227943)) (node (lf 18143619751945) (lf 104466222637226) (lf 1603340847750594596) (lf 3490135)) (node (lf 18144022470681) (lf 11806208975238511067168) (lf 140203907735787) (lf 12885426183)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 14093884496544902529086) (lf 139649520484396))) (node (node (node (lf 1433745) (lf 139654083887216) (lf 1433745) (lf 1433745)) (lf 106114751766673) (lf 53332555702301) (lf 3522861)) (node (lf 7969822186296669536392) (lf 12953559227) (lf 132506789404873) (lf 3375461)) (node (lf 123705863954589) (lf 46734412161093) (lf 141303419363565) (lf 123155503644696)) (node (lf 58827831894059) (lf 62128917192781) (lf 141303419248833) (lf 12885590080)))) (node (node (node (node (lf 1613989) (lf 13422788680) (lf 1613989) (lf 1613989)) (lf 8707655931444491223180) (lf 1531274456545771588) (lf 3326221)) (node (lf 7674638256168252833928) (lf 12752191638) (lf 140202833862871) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 12953575611) (lf 62129722662989) (lf 3408241)) (node (lf 55528088969251) (lf 1477224663142154308) (lf 13651140118577370775602) (lf 139648446742556))) (node (node (node (lf 13490135177) (lf 819284) (lf 13490135177) (lf 13490135177)) (lf 12819226795) (lf 122060287959190) (lf 3195163)) (node (lf 10256524826167014998022) (lf 12953526441) (lf 9445746397716005191840) (lf 3211601)) (node (lf 6375596055) (lf 35738356260921) (lf 69826572574827) (lf 3441021)) (node (lf 15503581351) (lf 12175328519692063703106) (lf 8523833451) (lf 139649252048936))) (node (node (node (lf 11611119757) (lf 15033401440) (lf 11611119757) (lf 11611119757)) (lf 62126769446953) (lf 14967087323) (lf 3408169)) (node (lf 10330320810210796666888) (lf 1548349) (lf 1892455) (lf 3162463)) (node (lf 35736342732825) (lf 141300197744817) (lf 140203773485287) (lf 983047)) (node (lf 92919941079177) (lf 15906611405) (lf 141304358887647) (lf 117660227125306))) (node (node (lf 1187857) (lf 132504104607913) (lf 123709890977949) (lf 3309881)) (node (lf 32437673631771) (lf 12685107357) (lf 1925227) (lf 3506533)) (node (lf 88521223381137) (lf 11953940561512800755778) (lf 9445818464107210014928) (lf 10201530392)) (node (lf 102816082665643) (lf 101553310987325458780586000) (lf 3187075) (lf 126456722931776)))) (node (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 3288719399) (lf 1531274456545656852) (lf 3260687)) (node (lf 1220629) (lf 1515577) (lf 8265145767599913156766) (lf 3375433)) (node (lf 8117288054694580748428) (lf 12953575599) (lf 68726792429645) (lf 3506545)) (node (lf 11611218085) (lf 128106595147913) (lf 8523800679) (lf 11274838056))) (node (node (node (lf 110512261177481) (lf 1015892) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 123709622509769) (lf 3440925)) (node (lf 14429708439) (lf 1531963) (lf 6913040483) (lf 3391829)) (node (lf 12819112095) (lf 35738356228129) (lf 69826438324327) (lf 3359103)) (node (lf 31338833174565) (lf 128657491869900) (lf 1711436586065690684) (lf 11543371820))) (node (node (node (lf 385041) (lf 983140) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 53332555817045) (lf 3522857)) (node (lf 10330428900450345582600) (lf 33539064438813) (lf 13208400242012120989734) (lf 3318163)) (node (lf 53330676293661) (lf 9445602264933595545760) (lf 1974385) (lf 94568200896536)) (node (lf 8560118009301034123428) (lf 778319) (lf 140754603065566) (lf 131953878499386))) (node (node (lf 2214731785) (lf 8855301943827497320592) (lf 1826911) (lf 3277117)) (node (lf 50031738707987) (lf 12684992669) (lf 7449960491) (lf 3424615)) (node (lf 123705863938193) (lf 56630687899719) (lf 9445818464106941382832) (lf 94568469331996)) (node (lf 1417261) (lf 123709085524113) (lf 3285391) (lf 139650862661696)))) (node (node (node (node (lf 40134926016521) (lf 15436734566) (lf 40134926016521) (lf 40134926016521)) (lf 7449468971) (lf 12618104422856248672326) (lf 3227927)) (node (lf 10537345173) (lf 66524279021593) (lf 1585320401457348688) (lf 3539273)) (node (lf 8117414157133615890572) (lf 140200686117023) (lf 132507057873069) (lf 3424627)) (node (lf 1368103) (lf 8560226109437932765320) (lf 8121139256) (lf 11274977320))) (node (node (node (lf 42334217805837) (lf 126458199326806) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446959) (lf 123159866687688) (lf 3359011)) (node (lf 13745439023113) (lf 94905178124558541550600218) (lf 6913024035) (lf 3539285)) (node (lf 12819095703) (lf 96716463925156082222497824) (lf 110621361578709332567638062) (lf 3506559)) (node (lf 26940786647049) (lf 5436448781) (lf 2089087) (lf 11543543852))) (node (node (node (lf 647199) (lf 15436054630) (lf 647199) (lf 647199)) (lf 132504104607919) (lf 68725718605853) (lf 3375405)) (node (lf 119307280507017) (lf 68723839311917) (lf 1071984270166769830) (lf 3440993)) (node (lf 53330676293649) (lf 581699) (lf 1657386792662171696) (lf 10201194520)) (node (lf 1400875) (lf 1827023) (lf 140203706269886) (lf 12885450816))) (node (node (lf 5436219409) (lf 1515685) (lf 69825498701911) (lf 3375425)) (node (lf 102815008792731) (lf 35738356244511) (lf 16040943787) (lf 3457387)) (node (lf 123708011454617) (lf 127008023060679) (lf 974931) (lf 10469629980)) (node (lf 90673421238059478307651620) (lf 5839167571) (lf 3514795) (lf 983107))))))
set_option maxRecDepth 524288 in
private def p2296181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba0d3c017034d14fe1ec853e87e30f4c1f8436f86ba0dba29ec3d90a79150e1ec854289170f5c245448987ae1222012c0130049008e009802286fb00641be437b80320dea1bcc01906f10fbe1e983ee8163005405843fd864a177a115c3e104550f6e1ed83fc8aa70f842a9449987be126224bc3df092d15561f08554936308c44d849e78636178c1ac49e58a62278e25b84d293c3262c2dc46178c2e018a4efc00b011d23161d788c50da117c62f88002914700a40ea46718e7219c2114c08b045118c639c88a284b309ac12c806c8be703ec00185f30c610b16162820a93bb02dc14749db891e177a4ecc9850b7110b605a842c93af0bc44eac1f1058d274e08282c893a3121c24288c6939f171c2da852b0a0215d24e6c5e30a9215c231ec63d00c50e2624f8389083d18f630887250c791c1e2d385b888670dfc21946178e0e185a23ac10908e9272e2a3851f0ae9272615a835a938f0dfc215440b8b12102c26449c587fe1042480c28f051a02cc48049c383560a324a9c59112a5270618c831700d9237613688dc90ff0c9c43f49bf816a03a24dec4c711c715f42ce46bd8d7a238c2de49bb8b72161420749b986ea26de1ff8424936b164c2ce49b3800e038a4d8c4ff03e526be13889ad806e076a4d5c40508f2107a4d4c72f0b69269e2d385c8934b01240b7811e8d1f1c8434749a38b2a16724d0c0a7084918163908604933f0c942ec499d8a92136a472c2a911c9266e2d6899988d216e24cbc2af05091aae35583ae932b067c14a48e185220a3c11988e09327263448a85b893230bd4142498f8b0e162c2dd86ed098d26362318410931716142084989833e0a424b2c36b12c9261e2dd8985922a10424c1c1a109a926062db897f916e15924bec37709a925ee133825700d919a6334806292f31bb426248ed82a21292376c8ed0dd918ae471862a8c5b14342db46278e46189a300c6010c59184e309806292ef0a742d2497585f6255a4b9c19f051925c61f8896f80c61ab4392861092db1a241a248bd835a0a32328c7230ca122a645e84a48ca70fa425242d385a6194a352c6a5075d194e0a783428c53194c38a86288d6f22a435b496b899a25a6374864e92cf0ffc2074965896e13124b1c36b099925860ae80d092bf12dc4aec511098d256e1b588d692b30dac20b4957816a0a3a4aac02101ad254e2c9886092a302d4156828e80a7014c08f40db81b60752353c2d1068117de1d785f70d4d253e0cf84d4929b014c10941f5845a07d24a5c139020d221e4438626929316ec2c184c6914b05ac4524947816a0a424a2c9090b6d250e44a83409283131c2c185b6927f057446085b68d831ce4360493d861e0b2249dc17b04da0ad41ac493980c60c3430b87070cf124de1cd800980120e8a49ac5930b4124ce059806c92630974036492f86fe136a496c549035a137212fc27304be01b2350c5910b3d08ae045822b00d917be2f786a1075d10c605a8430925712dc263492984a6249e1f68564924b0e14275838092470b2422985de9243169c2db491f89e213d4262491d87fe108a2e6c19f035a217425b859709a5172e2e6857b0b95246e2d982ba923316042c385c8922f012448849158e5e1ae639186b89227161c2dc49118c7201b407f8323059118e60f78638921f0dfc21a46a38d460eba47fc2ed059118e619082c68bff17fc31c4313891e176a188c31106250b2e23f85c8826704cc16482cb026e23fa486c325051d242e2ca85a092131724483c7370e51241623184a492070c3c1474901835601b247fc22f00d918d6396863491fb065c13281dc91f70ca414748f9835a0762218c37f086123de2d385190b6d23d644484d491e716b42dc48f18b0a16e2477c2050cca16da476c7150e6123ae25b84c891d30c6c2ec4313862601b2473c6ed0e2a1aea472c1ab11bd238e3718732845308a4470c13700d9237e18b828a8c77180431d46658e621c5433248dd84b601b246dc70f0dd31cb437448d9862a0b22468c519040a234426648d787fe104a46ac37f09c1187630e862f8e4e18ba330c72d0cc122e645c86b691a709840cb82af03a91966393865891a3198c375c7230dd5233e21d8842919b02e414748cb8e6e1b6a464c13d0209231e03183af0c26231639386a291870a34148813f0171230644a8348917f128445ec6870dc31b8c37048bb89421cae39588b98e5a1b7245bc8930e1d22d639b870c8def1c8c37b47378e721cda459c299068d22c637b87230e7922be23f84a0915b053c1a448ab88461cf4362c7230d8922a639686248e37163c2dc871b0e721ca2453c46d0b7122960be806c91471c6c2c7460380c6009430887250c05228602482128c371a542fec0630bfa186a44fc46909412276138803303b5226e2ff86bc842307d4108489782ba225a44cc8950685225e1a185b9112b1a04449c72d0e5522461fd84b0911f0abc1aa488d8066222e0cd81dc91131b9c379c7390de5221e3918682910b000c03185f10e4e184a441c111021a010c078860d0beb000c2f9c5f50be5220638a86ec8d131804344487f865201b243ec72d0d6d21ee00183af0be61c8435248798b5a16da43bc3fb04e215da334c6110e4a19a243ac17702ce01b2439c4e9035a076a438c7cb0fa61f34437c36b081d119e1f384670949116e22d84790941) (ReplayFast.packedGroup 6 0x104435b80d090e30ffc4384ad98d8e1bea314c62901a9244614c824f122125b639a814512d92b5e04e846d130a2a3256ac2490a2a0d1444a85b695a708cc11a85d88d2315fc1ff840309aa17c4348837892b30dac4ac88e709992b4611681f2926309c44984acf93f61312566c10d022204a4021860b0c25186e26984d10346186c1bc493385562704146828f035e24ca549c50915252b2e1538290880b1014203887a910b02b40558884959323042de4aa187d200842868aa106d6160c2628a0307252b1e4908ac5916e157a561cab70a322b0644087310b6d2afe2cc847f0b892af62db88b70ab928262cc86c10e6e107c50485c48817118c2dc872f0dd61ae4394836b12b22acc556840f0a2e141c2c6857f08061aac20585fa957702742368a9915192ae613482f306b52ade28c8a00956b104c35b80d295670dac558c4c50b12103a279c2bd01260aec15e84f301f618cc3554aaf853202740a78954955b100422e8a970b712aae28a824513012aa60528786954f118c54c85b4915b093c456415b87da056c482414781de051c0864aa587d205444824aa18a1a00841b58aa09547118c1ff859908fe263421180bd09412a8623183e90b6a0e4c54fc69b0e5d2a7635c86eb099a13140c58589050a025c209489788c6225a54dc8930b712a6639786b9082d2a5e39786b9081d24fe120893e94b7178452d4a958f6214643e94a9389722802320c27909761902548c27b08061902547c22304360712546c5ad05b6229a545c5470bad2a2635284bb0be92a1e28687ec950b0904541c15d06912a0611e8303068129fe32c861294fb00841b74a7b8b22167253cc75b14ef0a6c2d24a758a1a1da2539c401081d29c629c85c694df09340ac834894db1a8441c4a6b86a627744bd4a6985ea0bcc3bb4a67824e0af2532c46b0a2616d251fc3d307ae127a3dbc36106ba103a3dac4bb147d1d163db87450f6a231a3a6c81d0ffa1d344634a6386361772525c27914952866151835b14320d5a530c31b05460d5a52fc1590bf1282e50580d494bb002c1094a5b891e224443f85dc94b30f043554a5782661dc252ac1cd030a072a529c4f703d5294600e81a90395282e50581ca943f0104101450f8a06287c28786a2949f0a8c18d828c949b0c6c1474a4b84f617d2524c55f0aca088c523c96f07dd29160ae8342902b20541db4a4387e612c2100c041040129061fa84b0947f063c263499585f6265251ec01d02b2035a0aac15509491a9e18086a6839300840e4445788ae128236bc015002603522b1c3d307b2158a346c3bb0772105a2f7c6ab0bde17ec34682790dae0dba51dc3d307ae128a51cc0ab04f217d21e0c4110782104a51bc3b9094928d61b0835d082528ce0a582ff068528c60a5812f01a128be2008447082128b6200845708f61132515c6110c261a342f884030822104c1e0836e9453048c09285c8944f0f641eb85c4944b09e4205c18f0976102c3184a238b660c1c29a85c6944309ec2f84a1f8a0613341b686a2943b044420b803b06ca004250dc19d0509286618c825e942f0bec2e34a158c8e06a2281c5030972131a509c40108ae1042508c52f0a06157a507c599108522d645a855e85a70c0416942c181e20b02506c20503fe01040f285ef0c11282e0cf80a705291f963f283b694130dd429584da940f0c0c18285f8940b0fc42f786ac94071ba434c4a018326131a4ffc4fb0aa51c9e14c824f02ba1c9c1a349fd90fa105a4fdc8db0abd27e604e8465082127de41e81930f7527d6147823303611c9e34386e10d061a6c31382990e4d27ce1b584c893e314ac2af49ef899e06c2165c599059527b62cb85310b8d27ae2fc869306f527a634d871092bf12dc26a492588f6120c463491180420732121c243007a0812450c40308211ce628889628e5b0f9c463411b820e046a393c15d00420fa44aa8393081a1292353c2410d4d1c9639b85c68e4707844424721848a159238fc3d50c360d7a38ec19312bd1c5603282748e2711a40ab810c8e030fec2f084b48a0b08fc28288c68dff0fec2f085788dfb0bc445046f98bfa1b62371c30f05d20aac1a9897b01660a3a104c3250599081e104820700211b5e25d86308d9f1e9428687a88cfb0bc4488438587ba24921c1c3dd07090e061ee838086fb0f741c1435f87aa0d7a1bdc3d506f50de61ea837886bf0d7c1be437b86be0dea1bcc35f06f117ee33e85fa8cf719f433d464b8cfa192a319c67d0c65183e33e860e8c0f19f430343af8dae0eba031c6d700c5000e36b80028d631b5c35846478e42191a30fc7210c3d1a4e39086928d471c9c35145f18e4e17c2305c7270c15184639286108d9b1c94380468b8e4a1b3a0c4c68b0311195e34586568ccf1a2c333458f8e46163a34dc7230d35190639686408ce71cb433946198dc61862363c6e30d8d1a76371869c8c7f1c5431f46cb8e2a1c4a354c7150df113e639c84f8889b1ce422646158e7218522c7c71f0b1d190638e858e89f31bf427c463f8dfe13e2226c6cb08991866366844c875f1aa41d741898c82062230ac63f0311018e30c80628c23184403145f98c2a018a001c5f9000517ee2fd800292030ab4480491785e2245a099c29f0b4901ae03581328c07004c30149af89da26ba2a0c3d90a8106a600b81a8834b005c0d240af802a)) (q (ReplayFast.packedGroup 6 0x2642001c0030c8606521f0c0a507bf0a9414243dd904a207c1ef879d07ba0f840d684e4883f0ddc20f45138a2616f208ec0a5009e04721efcbe9104a0a7c3b083df134620625fbc24f06812fd61dd88c697e714542db4bf18212041259dcb3b03512fbe1b5850d081e2fb648a85b497d70b7c5614be98b4a20925f3cb1f0c252f961598be383360a125f0c29b0b3d2f7e0cc8a5c97bb065c4cb43df87ba0f7c05a843497b707dc2934bd985361a82531c5e314c52f5e44a8af491eb12dc1bb88f512c92f561268344903f26d440f4bd3848e231a5e8c29d0b3d2f3e14e8340979b2e2c5cc806c97970b7c2318ac897930b7c57a889511ed2f1e3d786a10f5527ee4fd892a978b02841424655913619525e1c6570395285650a8a069783062c2634bbf90ae218c2868868977b169c1654bbb8a1a13325dcc57b0b6d2ede435884d0bc2218a450c09911412ed637584c70afa167a5d9c315058d27ee29889fa879315dc1e485709763078415f4baf8a32064c47745c58b9208942e24bad8a322eae1b58ab0969321f44498b4887b713b41ed4ba982020b225b3c0910161188630b862101612b6e2d38b47124216e428b8459118d2b56236896987fe276231ec2ab051d058631e816092c725a44b14abf856a00cc071472d87a61cb22b1c0170ac529261548b668d230d843484529813a2b6a1c4c2df15a90dee23185a70b721ca439b8abf0d820ffc2cc847f083e1cbc35c840f0e661b841c482cb044a247409683d9002a128424f807d0bf21a4c1bd83b90c221ab429883f08a4b14941d985288bdf0d742f7450584a61412515ca351455158e2b18a489157166445546918b121a425d2c59b17492e361ae8b8c961b0f645864b1987ae2c62442c015110927461eb89d0924b0f5c4924ae78b362b9a395c2e10e5510161b08404858709e41614431887610c24cdc2db13352ab61948b1494df16ac5564a3d853229ba516c29914791c4e17087129147098c45145b18b6228b238fc0190e3d01ae032806a974f20941db42c38b5a078c1614adb88da2b6a209c4b707fe0ddc1b584d50d52104a5d2c37707fe12dc1b584c90dce1bbc360869d113610941c88413014e006c04b80e697471bb42dd4ba1910e0342456c2991159109e214842707392b9e36086f315ce10925cfc36b08252e76187828c914706644514395886a0e5421748d5835a13ac46a4b9b938227740364b9983560c841464b97927a2e565ab828e972709b45c8c02903b92e3e16788ba92fb12dc4be43c7968e0f1a5c6c36910f52e2e148813f05192e260528784970f0ffc236809d130d2e1636386ee956316ec39786b90dd62ac257cc46315f22592395c46902ae1caa4ddc87d112626ea395c72b094909de0eb8b4d04ed2e0e0d5832705192d962868ac116c92e0628a89208ba306b426e828d052204fc2e84b7f8b2e14c42868b770abe0bec386828d0de6067c4f14b7d8a1a118c2af88b70b692dee2cb83030a76171a5bcc3cd0af12dde2d3850d1635199633281fe8183166423f80c096eb143456346bd813a11b435e841096d70274062c46d13b103061ff80c1019203145b5898c96e70cdc45d4b7182ba03025b7c2df11ed030623184a10db61b74360887d123a03044e24b6d8fce09243dc4b278a1a2c9c5b242eb85d62cd41a94b6b95ba24725b4c30f06a92d9e18d828d06b206ac59a4b658a1a24aa5b1c50d0b4e16d45afc59716bd2d8617b828496bf14c43948b5d8de6278a5adc03903b92d6601b81dc92ab057414c895496af04e405c4b55891a176a5a9c0e5000a03a2392c5a70b2e14c44908ac70e520cd43924b5188c616e25a7c46d13892d360eb808703b12d2e2d38998917322e424f44e389d60dfc2714b49931616d25a3c5a90a0e16da5a2c4130b1213125a1c19f03a92a2625c8a8896830ad4136825b138201b4149c0b3052523e615688f8967f0ab405980e8967b16943ec4b3b8c8e17e259cc21b042e134a59ac17516692cde13782af03ad15162a284dc966b05940364b33814a0a12115c31b06ae0d5458a822a9663123c2f085d691f702cc47d4b2f8b0a16ea596c9070b8d2cae2d4850b0b6d2ca62fb86d509152c9e376892091e3224c43e846311e22632592c15d1647118c25048cb8b92232c25048b5916a171a567c50d159d2c860698b1f813217c258ec45d118d27a62b289e907252c6e4f685311169280e2628a03071d0f1e2dc85b7078e1164352415f849a057c1a44aff8a622bfa58cc48108f2231a354c6a90d752c5e122897e962b04d4147497f92fe16f2589c5830b692c462ed8427051d2c3e1818305118d141611f8505118e16a42db4b0d8a6a14bc463499387fe118c4c94b0b8b4e22ee45d85b89613141c4634b078686221c06a4b0582a2227a2e8c5d1160708dc195472b8e5616f2580c89312412bfe4f68afd9162135a057c091015d2bee2da872b093d2be637685bc95ef0e741b284c495eb0b7c1a04af393da160c268472d8ab61cb42d785c695e3066c0eb48ab851a0a4417d80a71156172a577c1ad05212bb63088609008122e645c840e95d316bc5744aeb87fe107a0f4c7b503d1236e46d84c495d316c44634ae78b121342396c3ed0e592b962c484ca95c71bcc2684ae18a22157a459c15d11652b7e051828495bb21f436148e7898a239c2074adb829e) (q (ReplayFast.packedGroup 6 0x2b3604e82990c4a189c31a887d0d06044420b834906862a0451e83c504822b32515c5c718ee1722334cb2b17a50eee236889886df19f413586fc800328ac00080b108fe235c1dd836e84ab19a412a446188c20f9c2524c7789062c32632cc650b8d2466241891898eb06745b0c0a116c131ce023801086e30dc40084af38a621bcc39b8af298e312dc3184c6f95ca1cba636c1910be12b9637586b915ca103a5e2c2b3178a1e2a635c197050931a643487c310860b7c1bd4bc5832e2f12633c239049207742768862988f120c6234c65868e318e252821b0cd5318615988188b970f641eb85ca98bf19ac2524b7382ae0b841a14a9b82ae11a444c46a798ae1a9c3ed472d8146286a19ec5a7067a0cbc5b9433d8b4e269c465873b067a2a6a335c07f00c61cb433582548743003c1d0407180e22bb262ec24105ba0d0244cc2e111321c1a62dc68918ad31662d38a651619315e1208af491d701f40b041db8d76160c0ed4473809e047c08a801108a211ca3cbc36b11d506c60d88796934b2f843d741b18e8606c462189a5109a31564d1883a934b16744d24c53936a20d2627c9b510ad222e276888a989b0ab46204b3f8b3a218a445c88b055a24c413880b311c22cfa622c59d10ad2ef62768bbc80e7169c1208b6f0a3223bc5e48735060a0c0c344834900e605825dec3f907452696621884308fe0a9c41a89a50f16055c5de4c43854e31060518ae8934b0a9c05089a515d2210a3e2c2ed0f8930ee5408c4b068631341a44bd990ae2c2e25b8ab695d302d4073c0e701ca02144704a6785ba313a22bc47b08ad19d62c78674836306c43cb4407880e024421247978b3a21aa0d8c1b10b3a21320d8c74303620ab43cb80b501b21674421819b050a0b3c62288688f2f06c4621859d0f2e20d457488ce934b31041bd88688f2f0df421f82ad0f2e20d43c580a302ae11940cd8285059e10d4434847716151e5e0508796813f00b404f88ab01c6058c03648ab806605bc071479b8a6e24923cbc0b5055a299c01680e2836306c43d7886b14ee1fda0d8c1b10e8716743f941b183621e8c53b884c836322ac3cf88ab0e861e5c3cd8c430f4e0a9c3d689a50f4230ec16782d505c20b7c3c9877503621e42455c8ab17b220d24d2cc43134922ae4558bd915d321a41bd89f585c231043c548ab98862f8415388ab1085269615388ab816a27d4565473d84b2084a165c2c7045a0a320d8c3ff08fe18e433e81b100de0a3414888ab05f6029c06c853b123a269436186c10d8a115443e86db0e7a127c250840f05960ee40a68ae882770d041a1824d02c101de03b8160820f041c09d811498a30a54163822d845a06c2621c59d188530fe0ab8c3e989f0a6c120834883d729fc0f540e181ba0382626c24d140d312e0a481530bf127ae1ea89ea989317e4503823d068d311e0a684a09887310c0d68acb016a037c0cd88f909d610fa621c2a7109a1fcc4358c430f16055c62388cf106a11fc5dec46509421b6c3608737123a029c14782fb177a21a2623cc430f1620d4406884d0fe621ac3d5874f0ffe208c43488570b4e0b842054c4390d61fcc42688691882310c4678c4586f620d2621cc431069310643480a1054e3102621c86b10d2169c15380a10fe621343d5874f0ffe208c40688570816310616782df18720a1261fc46905c222ea4d9c137136530f637684cc98771e841bd879e94cf037453340e181c2299e0b788e089e7299c2794c39833a1f0a61bc15d0af6118c44b85c11175001e003800f073d283e507886a986b0b1c16481ef01fe01b259dc0171675237e1558c2f035e237a619c35904be12542ee4b41835a2d02618c45d141911ce1e58472985f05ec0b4806c985b1f0c290851f174d30ae24985d696a315ec5a84c2982de027c0714c27926221ca612c06d10fe2772345c87f120118263458608982f305c5fc4c2390fe0a3414781af184302cc0364c1f806a01b260ec4970bbd306e56285b6983315fc4374c1786d625e24cac341132a070a4f9c57d13e52f3654b8706907f2f342cb8599107d1e760d6831b0f390e16272838509b93056274854909bd304e19283129823254c4354c0f826224e2251c1270945303660685930b2a20fa606c8430b362172605c52b133d302628084c491d3153c4744c07812e034a602c5491661271e21b89c6980708a42ee49cb93962e9a600c4e713390236231808c97ff21fc2ed85d9092a2ff62a6806c97f70df42154bf98af618b2115c22b11d12f365e6886097d3029c0cf82fb05152f362cd88469737092454149998af626621eec3dd179923761ee88dc85d70f741754b4187ba2d0259ac3dd173529261ee8a4896670f7459a493387ba24ca498c3dd126129ae1ee8a6a94b70f7452d4a1987ba28621dbc3dd076d25ee1ee897a8dc70f7437149c187ba2702114c3dd045121fe1ee887e92030f74480425987ba0962470c3dd11c1097e1ee825e922f0f7448b48a587ba229233ec3dd0cf90c461ee831080db0f74036487587ba21d2412c57f0af6118c5f74107822a047c228810683b72204262408d97da2632044c089011a076a30ec57d0a222802251c09301f6187405843bb89420eec25146cd8d9a1ab21b3c367081d207e3238a0682ab0fb40aa481983362b7a3cec2a905191d860cb8b328c87025c1424195814a) (ReplayFast.packedGroup 6 0x17aa308c901006605f407545eb8e9e1eac15089010cda01bc30b45cd852e0bec2d3832f066a0c1418183010536208c3c5846d0b721cd439786670cae1bac1468857033e2ebc28c803d03262a4c3da81c703fe07b40098a7e8897112c20180fc8b5f0c042e687710b5e1f143ed45cd860217342f585a7065e0c0417d829709e218443ec87b105360bdc3c9877908da16e439786b901460a3c48080b5006605f43e780eb087a21c2308c2ed0b3a1f0a2f5c75905da1d5a2e6c3db0b5f0a5c56f8c39053615c60cd819d0f2113c600085bf065a21340d88767067b0a74350433182b2184a172c19d06dd08f628384c68153026405488a8843727f431240018b7e000419681b109e204063b8829d10d1030614c829b0edd000600080c1052e086c080823d054a31da11ec4630b4e0574465848307ae0a5c44b82d505ca2a6c5e98c650d421f642d3818b0ffe1f0c3c5885710c619f40c7836f00de14042da87350e5e1a2435c833d1891040600080c1043608f416782df05c20cc41808297167a0bec0c582c90d420bec3e1878b10ae27540808709174e0ee6431852106dd08f61828303052e1a8441182a50f560574231837b0e0e1cd439786890c021ae451e8a83114206fc00a80d48437030414b85bf065a06c41dc40c18b4e00040c5821b018208f454d8897059e0a142d0847b814a1e2a22bc4c310ad08f60c5846305f608f416782e1050a025c1478b89014e2584312887d1692130c20b433d914217d211ec2fb02ba169c35087071176215c39487350b860a3414786f30d1218040538a8301aa06fc2e687aa8437118c00080c1053a0a643ff874f10460cf43d5848308f6215c11e821b05be0b542d787d88437057423185a70e0e1ca439a872f0e661cdc34486b90dc2171c1a288a1094a086c03f866b18da184a11ec2fb065e170c1468707033e06b43948b5d10b9030619685bf0ae100062df832d0001005600a8620800306c40008297047a0bec1808337065e0f6c14e829910461ffc3a788690fb21eac2d38463018222ec38388430b861ca439789dd051a2e6437986b900da067c0d688a100de217450385f5097e134a11ec23d0ae2057414e88230ffe1d3c43485a708c60b7c46583890e0e120c39a87330d121b841a2823b048e115a11ec2970ae2057414e829910461ffc3a788690b4e118c465847b090616bc11e87d88b5f21a4231815d0b4e232c241847b0f861eac0cb874f0ffe208c1768285012e16bc340873b0b8e02943c582e1068a086c36e8c5e8b5f21a423188f116920b842808bbf06de1e2a2b8c1b107b716743b7423d85aa1c1c39487350e661cdc34486e10b8e318c1a24001836217ac000823d05f60c04182830307b607dc5d0815d17a613c423182df0b3e1c1c41187ff18d21f6439a8733054a277434486e1173201b45cd806f08af115c42b455585de0a121edc30105f60ee433b85a10f861f640cb82ed054a0a1404b828f11fe029c05280ed12c21e2c38986350c490ee6350876e847b08f42d78ba0847b2e840ae8bd317a2169c231889711320b3c16a86a10f861f643c5819710ae08f436d86e50dba1cdc34488930b8e0d1c2da852b047214045df894d0aea15c437e83da847b1f0c3ff84630b4e232c23d83d7036612941f183b9047a218c132861115ca1cec44985b50a0215d4106857903e207bc27485548c23169c33f86810e6e224c4e7423d8b4e232c23d86110a1a28ac48385b4800306c411e8ba1000231dc0ae824109e2118c16f88c10e0d03e60ef82c6800331dc0ae8bd306060c1407c809d0cee0b845a586a111e21cbc41187ff0d02189436e86b91876057c4568aaf12c21a3c30f8457000103e60ae8bd306060c1433b84630b42208c3ff87c310ae03e438387350e661a243708a8302be093c22b40f986021f643c588570ffe208c0ae8303060a0cc438485cb08c6169c309862f08ae1b6c36e887d112622842da80f90a2e141c2d888c688af17f435984630b4e115c25283b9118e0fc4283873f86d631bc2da43b98a2e0ee44d4470988c6169c28685b516fa1ccc2e186e1164919de2d088688b9701bc33e423d836217ac5d0823d0b5f0b94278c6a110d10b962d382df112d08f60ae8c77047a119444c8bd0847b31e40ae8bd3047a19fc34086830d0e1cdc43e88930ca21b842e586a108ae1ffc43488630b4e118c2e385b51142129429584f10a020f8c1de8575075e1aac11c8709151e071429e81a10bf508f663c8a45047a2f4416a85a10fb108f6459823d049a05745e982e50e761cfc44986e11476115c3508c7b0ffe21a423185b5188e12941de8b0910ad0b9615b88b3047a09345228bd30b9631ec2e484830c2e19dc17285af0b421ffa4acc5a110c516be0ae8bd3116608f412685cb0b92120c30985c70b4231f442b8c7f08c61724241847b0b962a9c5a4895906da1b742d784a498fb118c11e824d163e215c63e8c7f89e2145c4924c7d8b6a1cbc37587b498f7169c5e8cbd110d131e66328c778b421eaa632c15d17a629dc12787ff10d222cc2d384630cfe1a0446586110e6e224c23d8a6514552e862d0876e95cb311c6324a718186070a454cba1068d1ff601e81108d5b2e2c49881d48c23094c1f688a9068d132e1b1835d09961ff21dcc3b9077a2b922d7c3f10d5e1ab435186110b5e29c25e9c5a10e9d)))) (q (q (ReplayFast.packedGroup 6 0x1cbc39886570d721bac36581cb0f6a159400e89610c2611ac1b68b1f0be2100c20a49898a1a093c2d385b70e6a1a241a48a3d0e5e1bac35c8657060a0c0c3da898102c2072c00b8a1482c3004c063868d12c104962d387290e6a1cdc34485c7134e0d041a18535024a094c0b0496d814603aa0f4c303060a184c32c8301049e2c3c5868a1109721c3438784f90dd207a2011c50d0b6a1cd439786570d721bac0e58ab30045258600e8021148d06e626285b50372103406b413b95020d0c092813a8c5718ac068494d829e0eea40fc4b717d51c960d18be68cdb0b84456833b912a1f2a0dbc3b708e2047a0d2c81f034900c60db829d0676218c14c87ab052e00c427481ad0ae72e2c49884bb8cd6075a018c1b7053a215c19d886305321eac14b84bb101a13b433681b7053a217439284f10676218c40683f505321eac27684b7017604042d382970f862dbc39487350e5e1cdc344863b0d722dec2b985c908ee19ac4618031108610dc05b842e8063048414282df07fe163c5b5878b05de1f6413c827b0061230e27689310ffa06ac0eb47fd89da24c45ac806c8063208c3a787ff006217d463385f902b20d122b9c29d0f860b7c14c87ab052e0bec1808337051a1f642b9878b05de1ec633582848ae70274236810d138a03b442182cd13ba2b444d8893109fa15ca392c1b7053a0cec43182990f56203427682970cda06dc05d8101053a1f0c16f81b7053a1f0c0db80bb0202169c5b787290e6e2dec39786eb0d721cd431d8601012e0a7439285c70b9214dc5178519096e169c411874f0ffe131c262819106da1aac2fd840316d611ea392c097053a0a64411829705f60c1419b828f014e0294067878b08da1ff430144bb836e0a7442e88570676218c05d810105321eac14b836b12021f0c0cb82650e4a0a1417684ba8e4b06dc14e872505c211ea392c1b7053a215c14c87ab12021f0c2d382830f7e14045ef44bb85ee1f6455d878a867706dc14e833b101a155c05d810105321eac14b8857177e12ec42e81ad11aa230a25dc7b1065e1c9219dc1b7053a258442e829705321eac0d6828d05f6155c05d81010b4e208c3a787ff10ae2efc4a6833b0a6a12ec3c5847b050a0b3c17b894f0f8603241c449618aae06dc05d81010b4e0a7442b8bbf0f620cbc3df495f91261f2a4a7c50d06d616dc39786b90dd62d1225dc50d06d61f2c23682e10e5e222c35c86eb098a162425d84150136000c2fa8c4b071125360c5819711160b7c3e1433b8b4e171c45a873b06762c02480cb6f0a321cbc37589648f0b00cc07543db84922b821cbc6f31312257a0dbc3db052e06dc480839709e21674367c2a110ba06b41468b8b070a08dc036880d033613ac5a643978f0a16742d380f907b606dc480829709e221743d580a3101a10f448381af051a0c8411b87d909ba139416a84e7072e218c36780eb049e25b42db4907887a229407280eb0166307a480c2970b3a1f6e27889010542217442b81ad06d60a345c588690336210c1ff85bf065a169c45487db0f160a141778b030709240643485a709e21eac42b836b1182232c42184391885232e1ff88a9113123065b78519032630f23edc09701421f6c3c548a988da2a5c3e5488b86d614345608bba8fb70b8456a47858f0a21a20dbc59d036d1e1614d87ac836f06dc43442a1887231020dbc3db01f20a5c2788785036e0a842ce866f901a218c21e803911150a862ce81b70366169c1ed80f909e2215c150866f0fb61f2c5b788a78f161f0c438c2f717891f6e41187ff099e0e1c1be85a70e521cbc39b86eb134e171c4b284770a6e145c3e283af090a210a0dbc0f9036e0f6a1b3c2e108da22cc1b341b790e2169c14b87db036e1f2c5b7889905361e443ba857116c106de25b85a7052e13c439487350e5e1bcc39b86890dd6269c2e38b7b08ee14dc454829b161620343e1843d114e210c0db8c750f1506de14d874f0ffe0b840db88b30a2e2742459c15317a906de14d874f0ffe11dc25b84c5098e0db40db81bd09aa0d141ba8153085a274442148a98b3a1eaa453c0b5085a2b2c1ba894e8fb721c42d3829709e21f6c3e58b6f0b3a22663c58c750f8521c63d2829b10ad1f6e267838706fa1ca439786f30e6e1bac4d3859d08ee1eac42b84b706d613240db897d10861f1621c842c8f7f16dc39786eb12ca31123c2c5a7052e27b439d88930f961f4c3e287850f6314343d847858f0a1efc0cb8b608fa70b7c5c047cb85c2229a3e2c5570d9e1ec62d3872506762c6a367cbbf05361b3a20fc3ff083d1df60c586428cdb00c447e466588ba16e21b3c3ff06ce2742310c53116e918461da89d281f303e42ce88688b9b0ddc4db8ad909ad16be0c9851113f503e61ed85af065e0cd418082fb0b9a03e43108665058e1842332c18b03be066c3d288f70a321992335c19b0f55188614b83db0b9a2b7a07cc29705f60cbc19a830105361f6456f818b10ae23dc28c87350cce03e40ff461183361e4a2f5c4b71401173614b82fb07b616bc0fb830109e20cb42e687d905f20a6c0508793051e0a3430887d3016a067c0d6843d0a321f3c3ea88f50f95173614b82fb07b616bc27882ef0b9a17ac3ba89510f06028c14686110f0a067c0d6843d0a321e1c47a877c8bd70bec1ed85a7065e0c14181846d0b721ca439b8a270b3a) (q (ReplayFast.packedGroup 6 0x1cd439787ab0e6e1a2435c85c70b922dec42b853706ce250c4068097120d03162d382a709e202d421c80e915d200d4050837d0f161f143e58477121102be2d384f10062005c06280af068e1eac1208bc910ad02be153895710860314057878b05de318416540af8f9612fc39a8c5b0f5501ce03982fb0b7e1dbc153812680e703e418087d909e2126c3b7874f104621a406280af05be1e2c17787d310ae062c039866a815f0bec18087d90ede03141538957108621a42d382e10f961cd434480af068e1eac42b8241175e0d240858ad4815f1dbc43485a70f961cd434487290d820b8417d82a712ae210c411874f002e13c4182885d097e1eac61d83dd0c3e02ba25fc3ff054e19bc454836b10ad0f762d387cb0e6a1a2417088230e9e0f7461d40c58f860bb461c87d2815f0ffc06280af08450f762d385c30f961ca437982e107fe1ffc3a780c5013617d425f81a109a503e607c829705f616fc093c76f12ae283a00ac127012600521a3c2a511790cce1528aee83d30a9414741a5814a1ec208ec43706f900762868bef08d6069200bc557002e16442cb857f0afa15ec2df832d10d2283c42e801d0f5606b4152828d1716066c08e87d906560b5411b84e310ae2efc60b880c823b0a940d683dd169a13ac42b880d17de11b43c5847b0aa900762ab80170b2221a42bd85810b32093c14c866d0f1600743ec830105aa0ccc1a087c30cfe1a043388893057a16e40768455023900762ab80170b2216642bd88690cda1e2c14c824f0ffe1d3c2bf857d05de007419987c308f6215c5df819d009e18e433e806f03d22034015801106ca131437886eb0d121cbc38883470b6a157c0a5845d18b107a6336878b0e4e2fbc426845503d100762cc8299049e155c00b859110d2165c42b8bbf0e1200722ccc959122216442cc85bf1049256648885910edd20964348a0f188610e4467884d101a209442b4619880218624a1ca2f0bfa1b64463848906da0ffc20a49118aae005a334c23b0cd116be12285ae91eb14345da4071802601c2477c59b11e919a616f866880a70bc402948eb8b2e2bfa45ac5e3186517362cd85cc90e3165c579436386c62a2209fc13f13651f4e1538ade8827166c209441f8b36107a00cc01913d51d8601b8bbc8d9f166c4be467785c2266208ec2f7023918160bd8abe87bf0bcc5ee41b9816e01b200bc0170ced04960a7809d01a1005e0dc80310b42005a011c19707bd005e0188125002e253419980230f8618143c5440d881a0342029cba9058e07bc0f8887500a62e9a00bc125004600c42d080168c0b0a941aec2f70ec1005e18082fb0b4e06cc01887d9054a0d7445e885d0b960b7c00b88568b971e2c17787c308f631aa1aec14f013a0b8423687cb0e6a1a2431d8349021a09240c3c0ed11fe1f0a092c023030e0492199c2df0492250c3e94125806213c424d83330b3e1d3c411876f06ba1f6416a81250b961f4c3e145cb90e21e2a1aec78b05de2f1442b87c304922f22199c5a700621f2c394873713da167c3b782b309e21f6c3674187804602a41818301006213c43ff874f10461dbc3ec82a50542210c1ff8c61059e0bb417787c30f1609243e9851508da1cd45648667189611b42d389d90136042c2fa88ef030e080a029c47100a5008e33b8023037302a4431402380461eac054c0310b41008e01181b90062167c05441e990ea047a054c24f0b4e00c4278849b0ffe1d3c4118857177e0074054835c803b169c336878b10461d3c3ff824f05f60c04181830513121f6416f83330f86007453285b508ba172c0f440238062008c63b4077802601da011c0310b3e00c4278849b10ae2efc3b789f50ede208c3a7824f0b4e2dd449089810a6a1cd4153868906820d2417d830500fa0a344758a07033e11b430280228e3328f458e8706837322d40dc8677806219da0dcc0310372256234dc46b0a2e16d20dcc0310d3606e42cf8856837300c42df8bc70a1a12dc29885a70062093c5bb855f13f60ccc38687190e1e1bcc30086e9112606e44f248b5806219dc01888b500622e84153891116fe313a488c24f136a1eaa45ac93510c51c7e15389748d3700c434d86a110ad1a6e2988b75049e005a1cbc3ff12b6094c35a43318a0215ba129c3770d8226841cb41a586d62d142628099151106160a58330802f14c428685a712422c9c3108abd0e52094c11f83d30de61cdc4f285c7002e06140d246498316222a169caaf110e0b4a322c5f50be6196c15f821f14a5107634f8741072210744d3462b8d12180432b8a3d14aa184c4428b208be3008433f86970e5228f45198a8107261c1c5a38bf48a5f053c04e862b0f95100e0a58a5e87cb053c2368acd155d0d7645a83470a6a052c0ac835d18b211742da40a9849e1a1436585650d021ba43da86830ca2169c45a853506ba16d422e8a650a5e00c4278849b01521aac351864b0d5e29441f7435d849e00c4278849b0e6a1cbc39886890cae1ae437586cb068e1ed42b2814b02b2058459d81ca831f0d741b184c48153169c12788b50a6a14bc018802106d6100c4f4818f07ca0fac2f885b508ba1a9446385f5029602a22f8c7290e6a1cbc39b86890d36269c1a3839113a2052c38f440392c6244200ec7350e5e100c30086eb033e1ed414a81a9014e19143248b1f00c6007406644038e6a) (ReplayFast.packedGroup 6 0x5c431800100e608dc4a6813b04d61f6416a85bf141e00c4039894d10860ffc2d388230e9e1ffc062867f0d021cdc4498641134e1a6c4908b47090a1a9419084c1152217d2062c5bf141e00c442183ff00e6169c411874f0ffe28f45408343146603140c284b704ba117423582c5118d09ae3e1878b07ea245c33e817704d600ac047430587fe0afc16181e5163e2962062c5bf141e00c442180170b4e208c3a787ff00020e1c0398a3d150228cc2fe85f900321b6438580c50d362d1c38c40c58e521b0439b89b714720312162cb470a6e2cb212ec9d90e3609e458f424d8b4e208c3a787ff00e61a6c38c42378b7e283c018884307fe01cc2d38001070e0bec180830506061f641b48b6b00a6090440f88f703261ca439a86c10d12195c51e8349003226dc05380c31329085e2d3862c82bf0bbc1768776825f169c44b83430682052c0ac823b0c2e17f436a80950912251204ac51d0a161aaa048c45d08022762000c001012a213443480910fb20c0416a88350163169c03982d3112d02461d68001901a01cc3d5802105320254426815d10d2215c2d388230ffe00043ec830105aa04bc54d8a45160e106433f86810d0619c439b88930c4e0f1c490870712aa187c28b8459012213cc48c80b0800301cc4348857012a21342d387ab05421f0c4068299042e057c54d878b106a005c000846306d60674431857d18321aec1b788811811057e20c80730b4e1eac15087c310461d3c3ff82fb02be0b843c582f1106a067400b83b882bf0c0c18282fb00420a640ae815f0d021a0c44986270ca22b6c1268a0a82bf0c0c1828021053205740af8c4915b6187c39a860112aa2d9c06a4217812a16fc50784f11069025642b849b058a1f6404a8835002e218c0d982a5042e08dc2cb825c846f085c20c82a505a621a4406807306d62aec3c582d514de005c43181b30602208c3a7832314660d0c1a08159047208dc00b85a7096e240412a8b7b11622ce2191c5a710461ffc039867f0d021a0c39b88930c4e269c47b869b168e1f0c2fb819705ee1b541428489012e28c210bc2a505a621a4406807306d62aec16a8a6f002e218c0d9830110461d3c3ff85bf1086283c1908a3306860d040ac8239042e08de42e81ad09d22bc210bc0170b4e24041bb82550a76085c11b432187fe169c33f86810ce21cdc43e88930c82269c2e388d711ee121c04c864485a7005c43181b30b7e0a5c0188597141e097642e81ad09d20f9412e84ba812b1eac04a8834825f208c3a780730b7e210c507802105320b5418085a706862c1c33f86810e6e224c4d38b470e0e111c20d86410641025616287d90602215c4348073053204ec3e1880d00420b5424d85a710461d3c3ff82d306d61e2c53782f70be219c439b812f07ba106404a81450296056419185810afe0af45e680ed0946115408c809715690c8e2d389a70b8e122436986d50d26185c1af8539064617da04ac29905aa0d0c58386810946224c15e869b168e025413c887a87bb01cc14c880d10d20b54411836b0e9e1ffc53785f10e6e008418085a7017616fc4218a0f08860ffc4d385c7179a11dc243845508d60f740a284ad07c60e4c34f86990d121ba44498a81123e1c621eec2d506020d0c5838689083904be1b58a6f00420a642d385970f7e2dec4d385170a0e1a8c368818506862c1c344841d025e1222162c2c5075b0eb442b42f185e2275c5d48ba6875b21a440683ad07ba20d41528b9900e6005c43183e510ba165c4808031129a172a1f2c2a503660ccc0d684e9037219ac5a643dd8b7e283c41a82a5036621a40398031129a0eee3c581a585de06921d6c2a510d2203417d834710ba07a405388350b2e169c0398031120214bc2e542c58f56215c43483bb101a20d4039829902761f0c1768017129a0eb4431878b08f60b121ddc2fb101a1eac42b8869106a0eb61b488230e9e01cc1b583e51182014a1b4c2df05c2014e3e1878b08f6014a191c3690a2e0e4454f85b68643008414c8343160e1a240558b8d08390b16191832104b201b443a8049033a0b1408a4367897a1342165c18b110227ca150c29905be146449f423795fa171a0f5c241049a07aa09dc241179101ce0398834824f2dfc42b410b8336230a07cc2ef17c502a62c880a880e716fc039857b0b2e1dbc507885d016a310c21c843b0666213440687ab10ae21a441187ff0e9e27d420540c58b8e172429e83ad09ee13d4244891b07fe19d2057c46f174d01ce3b780af00e60a9c00b886309e216fc19684cf0fb6203427380c5051a2e2c195823709b9031615381af01f101ce3b782a709e201cc150884280e7217443480af0fb216cc3b782a7002e13c403980c5021619bc453890110ad042e3ec85b310d2031416a876f054e13c401887ab021617243a086890d4e2262085c7ab0ede217415388230e9e126c09d868111321ba45ec40c590ba1ffc3a7803107761f2c0a987290e5e1cdc37585c70b922dec29b89d110ae12dc1b68517098902be434876f054e13c403980af0642031426787db101a03e60518906818b1dbc2788073015e0c84452832300da169c153885d018a210c07c878b0142241c406885712020dac46540f98ede02bc190832300da13c445280c51086217403785a7054e208c3ff874f093600c400b83bb08da1f2c25f81490e52))) (q (ReplayFast.packedGroup 6 0x180433386b9040607fc0c9818d007a015623583c5081d00f6020860d0d1e17d404c80ab11ae29f4069402583ee004c19c815d02b2052c0a782b705f604ec19085150e9e24e4012826b16560a843ff821d044a1aac3078a1f0cc21c3c2af4025844a14545624013856e0bec09d805d00aa0a5c14c829d00b60274236803d11e20b1431286dd0262129414780a7019e004c03d8939044a08743ff846d013a23c436e84a50c4a033c03d86c3058a015c1ff899308f21af42bd8095136e181c1c6802480af027409d80570a3a142c06a826b1651035639a872f0c761ae4389898d142628d422586330129015e236809d0b7a1af439787310b0a0d842c484010d7218fc245868d118900f609d805d00aa0a6414e805b066a0a5c236809d03ee0bec01e83ff138a1af435f85150c76043407682cd060a21aa01ec46d013a04240fb82b705f61d3c06a85150b7a1cd431d810d022204a401e893908da16f439886cb00ad0356435890d051a07ec03c82cd027204142298bb70bb501e627f8ad080b70a5c1dd4057844a157a02ac05508da02741698055056e04ec10c80d7025a01e202ac05d0b4a016c1a48681112609ac595805701aa145409d83490d02198417d8237058e077c10182b70ffe1aac307867b00aa01020fdc84d13b6210a02bc46b0a3a2b2202ac05700aa0c320ddcbb7034f0c4c42140d580ba016c1a486870dc216940fb82fb027608dc06a8b2308ee0b1c4d885df10d5035617d813b0641016e02e82410432091c12485a503ee0adc09d8323067a0d741358b2b16a216e42de81bb0b0614740fe805b025a04c459282c50db61b9436e80990de6180443e89bb01aa1edc04a86a30c0e192c38180250a7e0e2c26881fb034e0bc21aec7350e66180437086d7181e2c8a19ec2fb06410c8e0fb82fb08c60c864358237058e0c164d88300837709ac0dd83038a3a16f2180cbb70bb106ee3ff874f0cd1017615b82fb00ba027423681bb0f860c0439a863b021a03b447f430188da02743e588ff01da043431b86b91315061e2368635030e0432169c3490d0221f444981bf93161f2a0ddc29d037608641a4859f0d0215ec4af41bb853a035c096846d02760c3403c867906920b4c34040d78a5e1614294407988da0274186867905a6189436b80d700f2185a02ec2fb00ba0a6414e815f837e1eaa02ec2fb02be01741108219043a0d2433f86810d0e1b842d2889310fa0b9423184a50b7226ec45085bd0f6e0ef42c185a908ae0bc20afc2fb02be16940dd813105ca0b1647886dd164509fe2d5845d0c3106ee09d82fb0b4a06fc3d5815f056e06ec13f420781220f0446341bf88f6081a0ddca2d110e28f20afc15f05f6025c04c85a5040e1eac162805b025a04c41728b230dca1a241a48b230dba224c23185bd10fa1b9430086db1176160c2d489bb058e03543db81df037e06ec1e182f184d6244c30a887a85cb014c42642c58276169415b82e504ff1d3c49c420782be0b142e587c30f16098c13f8ba9058e1bf40f88029040e0f345d342e585f6169403782c485a7224c135887d0b7216f44dd87b70b520f0c2fb42c582be1f0c61a878a8587143426242a188d6144a135c5ab0cc9093651385a7104d07ae13c81e31235023e01b808e834b0a94461413b867a0002097c04f033a1cf2062c2b309da0312085c45d14e503e62768576819b0d1c41840c5807223f2058c6a1000102a6153895680e702a4000403194f6000200ac19b0ff9000641a886900e6215c00a884d09e200c400087d905aa30dc05882990f55000600087ab02160b4c54d878a8003000400b88630b2e217427385bf141e0dfc03985a705320a8454d87c302be11ec3c5819d050a13841b782870a420bc2018c4f1002e218c039884d08c605742d383010b821f645918c3f11761b743c582df11261f0c2da850105c9005641a885710d2031400a8001086e106441a801710c60fd442b807301f221742cb84b7006225343c580cd0f560a9408587d9025e0d743e1412f85aa00c42d388230e9e1ffc03988f7179208ec39487350ce21cdc34489a7068604bc0c2845d0802112438d82c31441042e3d582a50349033603985970062253425b849b002e218c2d388230e9e1ffc0008387027609ac3ec82d5019a19fc34086f311262a4434d8707168e117435286930bea0de44c140cd85aa165c01884b700e628f45408341146603343948b470499033600083870e9e208c2fe869506f21b6416a85970b4e19c437987370c3613544d38537034212240f58449057d00560008437083220d400b886307ea215c17d830106061f6407c885d002a1eac15289dd0215005625b859706d2169c411874f00020e1c0398299103e014c0a787cb013a11b439487350de61a24300863b147a0d2461d810d0d2600541bc80cd0376135207cc37f09ce24da062c8690b7e283c018801710c600041fa8073018a1eac15282c5129a1e2c05280f9060a1f0c17b8c6a860b1f6416a85bf141e00c4039894d0002005c43184ed10860ffc2d388230e9e1ffc19688f7179208ec39487350e5e08e412386710e6e1a2435c89a70b8e0d0c51984850a5606142fe83050aee18bc2e880fb10ba09ec63840f9854a03e2162c5bf141e00c403985a701760bec180828f0fb2029c5ab852f059208de177878a818b16fc50780310936) (q (ReplayFast.packedGroup 6 0x2fe4150856309a9035e06b878b0ffe208c3a7801306822fdc124823f05421eac30187c30e6a0a9417b8601180e0a12101c01306861a0434188930c4e10342de41a180261bc437586890e5e0cd2092c5a5024a061e009874f10461ffc42b884d06d2057423188970f16061c1a185870b0616a42d585ad08ee19fc34087d910fa224c4dd832507fa0bbc45085bd06da130c163854901fe21ec0ef885d03421852092c48f180a049408e83370bc22cc42a6848f180a06e42d1859306461e1a092c8570bc2123c5458b310a9a2ffc057878b08da301442e84b70a56080c21b842b085e0dd405381250a52188c2bf8ae2840702741be880d086a0dac053836f082d02be43a81fd015e22420fcc50d1591061e45f834280ff02745a7405d909a11940c382990f56208c3a7809d029e004c19680bb020217b417882c50aae1a0436186250dba11dc1a284a507c601fc0fc87d9064a0ff41a3856900b907e604e8a8d0b5a2b5c39487350b1a19c431d82bb0222051c10a81f904a9017611c884d013a053c162846505321eac14b8b830ffe208c3a780bb051e080c0b080a70d72210c067872f0902006c02e88fd0f85061e04e8013029e0d0c340839510c6224c434846d151a16f43ec8515064a061a1cac5e105e10e2e2a484e9126202242bb437191461f0a1b7c6b702490da6426809d002621a4178868116e50cde0a780130b4615ec19b436184f2220a08ec11d08690cee21a839506f9047608e842e866f0cec1a1408f866e1234248806d12620fec3808443067213b404785470dfe0f445d3435f806e0e7a1aeca8b076d06a652d84430e02063643f818c807b0c9414640198a32064c12e814b07fe09043978893007a1bac0f181e11616100c00c86470352057a12ec2410b5a004c19f8681112616ec235825c830b052c28c82410b5a06142fe88c70c161c2c25c81e5143e197c33184f90dd62c2c2a0425d848216b4009833f0d0219844498c310b75057e361864f14e2108207dc5ad002616dc39487350e5e19c434486b906860d04519815904760614317815f05760afc2c0858b01f6117412e41078106041a103c239040e09042ba8ba70a3e1f0a19ec34118ae08e410389cb0f850c8e43a889108de0c8a19cc4ed10ed0cde5208443095d0cd61a1834102960a82197c0130cfe1ca41a08a3305410c8e2eb8547076e11c452142a1854209ac28243218f8609245db405d80ba09ac33442f190d223c442640138176004c08082f0846313fc1188552861b1004208430583260712181c047041d0436232810c85e3004c169c5a510d10b2609e8453092d08de4ad8add083d01ee40b807a8433242c3d0421184b215d2103c239048215d429087c283fb21d42388890802725dc00941bb87aa2bac40b418d8bc2176c2ec849117f9004e009813b10d5013e05d80b88027004c3ec82ff05fa0bec027411b813a264a027c7d90b5a0b5409d874f1046013c3c5814f013a2a3423687350e5e1ccc344863b0d721b84088810d138a00ec079811b109a0b14252848b00ea1be208dc843093606ec0c681fb0aae22b43d58197068e0a945c18c250aa6098c27d84ff041d013e3ec85ad05aa0cb405d811b109a057423188bb0b7211dc39487350e5e176c2ef86c10d121ae42f6856b0ad2159c2b685490a9a151c10187ab03fa1f0c17b804f0421080e42e82a502c20a3c42184410706303405383ff084a103c1bb8365073620320fec299150905861528c2503362e4208dc8230e9e1ffc3ec85ad05aa04ec24d81b705ee046c4218025037e07f414c824f0b6e1cd434483490e5e1ae44c081610c5507f62ab8bbe837f0bdc07f402589362edc43185db0bb22d54248802482370bdc24d813b08320c4c07f81bb0bc2093c5df85b7116e046a0dbc10910461d3c3ff85ad05aa04ec05d87c3031a210c1ff81b70a2a09242db80550e521cd439886c10d121b2c1a4829705320a3c3d580a7068e303448e847713e2177a0dbc49b176e218c2ed85d916aa15242a685470922217443a8ba700da0fcc238804b096a110c04787ab103e215a047c931011d06363e1849b083207ec0dd852b0a2a092460d40558b5a0b542db872f0d721cd43338159030a182c0af820300aa287a0afc5ad03ca078c58f8206825b1eac33582a508f60a1208dc41913e207ea07fc7ab0cd60f82012c54d0a8e21d40368ba708e2012c08d40138026208c00983ab07520e9c030805f00b20bec14e80251036057451d86dd112616845a88677059e0b7c3bf812d0e89009609d8829053a242c40b83ab07520e9c030805f00b20f641e9848f0626177c2f0882102be1d1401288ff0efe03b40a782e1013a11b408686370bfe1ae439981be804b0bbc5d482c9058e03fc11884ff00da21d4012415f85be092428a85610e1e224c5dc85a08263176c2ec80d313620b32069c4531191004e00982e1065e034c06ac5a50f15034e069801305be0b8419782cf05f60354096c5a502530b1c0f882c901fe2ea40af80a510ae06745d3804f0cfa04a44318aa1101a00ac1b841298a4204ba06ac01305be0cbc2d287c281a70bec00982df05c20cbc2d282e481331694426409587fa248c4644025809202940db4013804a004c19b85a480f71fec3a588c680bb11ac1814025802605740a782fb004a0b9202bc51910ad00f61ff87350e5e) (ReplayFast.packedGroup 6 0xb92009c02903320042001c13b0006004c00ac29d10d5004e2d2813b10d6000e009832d00060a5c14c829d10d2215c3d58015177e218c00c884d0bda057423185bd0e521cd439986f30d121b841a28b25120a194c11c824908ee156c40687c30bb6065c43f803703aa07740cf81ad0512217419d8c0d13c50066001829d002a218c4348bbf0ffe208c3a788570532004c00c83ff0d7a1e2c0df87c304920074192887f0fb201bc2d6862d07121ca439a872f0296032433886670d7201541e081e1143e0aec525860c803b000c14e801510c60a6400c8869177e0ffc35e878b037e1f0c12487ab00260d1c02d885d0fb216b460d83890a66052c0db40198936000c14e801510c621a45df87ff052e0a643d58b8310461d3c42b80130276210c612848f00de006402583250fb216b4316801d0e5e1cc440686eb0d9610dc46a842f10ba0a2425b88a3098a1f0c190836d07120f6c2b283ef029614cc4b7404b80ca218c5c181fb068e14ac2a989ff03360ed427f80250fb216b460d823906060c82012c209058e0bbc0824019891e000c14b8299053a1eac5c18c25002a218c4348bbf0ffe208c3a788570626175c19287d90b5a18b439886cb003221744e3880d003b0dac316872f0dd61ae44a78a6f1562102400e40198a56218c3d58297099e04741ed828906e10056001829d10461d3c42b88690532004c2ab8019109a0574231801510860ffc012805d0f1606fc3e185190b7a1cd439787330d121ae43708345081e2c94252823b048e0db41b5848112e100960018299053a0054421886900322134231815d052e1eac5c1885700960c9443f87d90b5a22ec23b85d70a92009442e404b85320a743d585db068e11dc6068b70802b000c14e88690032213414c82970f562e0c42b8c2507ca09c442e801500ba1e2c3d5816101fe13b417b880d0f86146457c401580060a7414b82990f562e0c1f28c2510d20064426846302ba02ec02583250fb216b445d8477002a013e2228bfa8097000c14b8299053a1eac5c18c2510d20064426846310ae07a42ed8b11085211dc3b08b25101a1b741b589ba80330a5c14c829d0f562e0c42b85e1031a019400c802510ba06b41c5402587fe0a5c2cd8015101a0ddc1b5839704a6032c34b8390802b019400a40198f56063413885e11706215c43480191086123c602811d151602bc05382890f1619ac4d7814f013a11b40ea880d00360dac10d80ce803317840d340038b4a21a400c81590936006406b80130e9e208c3ff88631086215c5df81a107fe1af43c58003004a0c943ec85ad0c5a1cd4344834117ee09240df87c2804b215c1a387ab17ee1a0444985b7128216b40c982e50fb1000e00c8bbf01ae210c1ff86bd0f161ffc3a7882310c6068442b8c0d10ba12dc49580030fb20c941778053161604b2001c6bd002616b4197862d0c621cd413d82790d1203ec5fb80028033061c2f080d70176210c42b83ff031a0fec01285490bae176424683250fb216b4025809d0f1605dc00c84e7009e0e0440681a9040e13941b5802108aa067c0e58655081d0066025809d0bc200942a485d9064a1f642d685d708ee06341fd806500de035c42183ff10ae1ffc411874f133a13742b7857710ee0dd41c0819f0a0208e412c87ab070e1f0c00c81930b76097422e846b02be1984506404b8bc200942a485d7091a06341fd885701ae210c02584e909ce1eac1c0880d040e13944ad8021033e2f0c35f404b8bc200942a485d9064a1f642d685d708ee06341fd806500de035c42183ff10ae1ffc411874f0aae004c09d899d09ba15bc2bb887706ea067c28082390116096404187ab130e1f0c22a845d08da11ac0c9878b08f6097408b815f030a03b43398bb0804b063403385e1004a02743c58323004a02743c5885d01ae30340c683fb00de210c1ff88570ffe208c3a785e1002602ec23b848d0096175419287d90b5a013c1038057067e052c06380bd123a1b2436186570c821c940e540578cfe1a0c3608651084602fc0d1404f82ee019c2f081bf0f561f0c047833900ae11545d5880c8097063404e878b02ee025c032849b0aae04ec1808547174e013c0258471051e09f408f402590ae217425b80d7181a0634033806f10860ffc3ff874f0bc2009454585db015e0c943c587d9029e11b403f85ad130e1ad435f85190a2e18c431d8360804b215c42e84b701ae30340c680651086155c09d80ab0a561754027828f052a09f4152819f18a200943c584d30d5201fa055c0d71086215c42e8477046e20342468c0d031a0fec03787ff10461d3c2f080130bb20c943ec83390f56081c055891d0d921a2419e40ab8026049419f814f018602ac35f8657034502ae05680ab0b5a0ffc4e288d7078211740d1864d0c9e19c42f786410be622140f382be834729540e581a31109049605680ab0b5a12dc1ff867f0d0219c4379887d0dd2190403f89c51616221422e81a30c8a134a06bc2d3024a035c2d2815980262efc426815d08c60d0c44a85bc81af169424781250e9e208c3ff8857177e218c0d080d710ba271c406836b14de13142c185890c5a245400e40d7824a1d3c41187ff10c606845df8857091e126c4b2880d086e10ac2178375014e12dc3a788230ffe0684262836d1256062c4b282030296056406b867f0d021a1437988930d96))))) (q (q (q (ReplayFast.packedGroup 6 0xda64e0835886cf0aac1ab835b04e627021b0c2b5069e0a4c46e4013855a06b4009435f86ee166c4db8b8512c90d1e1ab8227026a022c036434183ee1492077c2d701dd0cfe2418a2909410cf627683f906bd0cee12c81ad046d08c64c585ba83fb161c2c6898681f7118c1b5850d03fa16142c480fa803b133c00e4159899e08c2066c4cf0199004e0ac8012815702ac009405780ae004a199c33300250ce61a38012866f2d0400943359846004a197c4cf18190c8e45e80128643309c0094313899e3042188c4cf107d0c2646f8012860f1e74009430591d2004a181cc0100250c061c28012845b133c11642f18866004a172c8d500250b4e4878012859710c400942c5925e004a15fc99d00250aee2a28012854323e400942959412004a141c93300250a064e68012835f06bc009427d86fe004a138c54b002509ae26c801284cf1544009425d8a9e004a0d6c1ad00250966274801284ab13ac009425189ce004a123c4e5002508fe26f801284771374009423789c2004a110c4db0025086e2a48012842b133c1c14207899e0df2101c873002507f61b5846317de076e0ed840e83f70b9c46c41eb88ba0c320f4c5e30bb5079e376862c81a7034c104418d8b5a06320eec039016a06fc4728c2e83b30fb412885648397118c47940dd985e037447241bf887626fa0dbc35b06ae099c18840918b5602420d3c5ab08b216d20d0c5150e41063616c8bf2820b1194476410186b60d5c18c88dc818b1ae4080401390ba031442e81a10ed6004c0cd8104802706843b5885d0026041609987a6809f0b9c163401380260a8c0c6805510be06840d581b705062aa4052800b034e007614781b913ba23741a98181127a0b1c308810501a607cc1d8804f003a084a0dbc0130546217c4c889970f0e0b9c0d3c1a70fa9063642e8013063606320d4c1eb01dd069e418885d03421dac56b81a38afe16720d0c85d0026053c0c6c9530b39012e05a8b5280271fbc009884b031a20c4001876b034202d402541a1818a21720c6c8610fde01cc41840138fde217424d80130b2213c4418401390c21fbc009876b000620c2009c7ef00261e1c0d080a1054e217434588ab016a0316606859c80271fbc0d187a703361fbc42f82a705c211a40d187a70d160424429818d01460a1441881a705da011c3ea80c5002616b442d83650a1a2ac20d3c2f9064a04c20d1ca7710b90636418885f03461fbc001876b0d1601941538b83031a0b3c42e849b08c617b442980c50f8214642de872f0d720a043fe880918321672062c85308c6217417682f7018a1f543c38809151a1cbc2ce86b91831068e3f781a1834221720c6c18d0fdd068653b87a6831b000c3b582a710ba29dc40c87a6830f1bac16141858cae1a241a081c5039a048c110807680cf224c374819300cd058e170819314ce1a04374889300cd057e3748893129104be3f6815f014204bc3fa87e708c6058c3e485ad0b6a16942ce872f052e165435c86eb0fd22acc574843b0fc1058e3fa87e708c604bc471815f01420bbc0b085b50b4a1cbc14b86eb17820a120b0c57b0b3904be3fa812f0f6614643f6412f8fea1f9c0d9812f0fda0574231859d0b4a306414b86bb05962d82097c7f5150e1fc43f085010936057c05082f7005e0674097816308e5057e0d9815d80b616920acc03909d607620a7c31b0151052e23480ec825b04b458540ef8b660af448d80ef01e21c8a09dcab7025b14645d1412985e6286a092c6cf111224aa08ec51b040a0f1426641178282109c05c41018dbe22ba07fc77b05b6006207ec6ed161503ee4bc85b481db145417185bc812716a428385b480330544236809d0fc61f7c06b86c30c4a1b74252889f01da1afc35c863b0e5e04340888a8d169609ac2de85b9025601d41df857b0b0a16a435586a30c1e18cc35786d101fa122c0498043019e109428a801881db27e42bf874281af21f444989e0819b0b1c11885d881970fe42bb40c986120af409585c8818f146439f40c38a5a0d9a05fc3070576087c2e340bd8dd618742cf40af87620ed429340ad848a0c12055c4e91259023e34088930cee1682033c519128101762dc85bd0b5a2a5202dc05b0f2a0a7c3ad405b853a0a6c3aa405585460a32012c0030f7220dc02a8025105a0054001883705be02b402e8325068e24d44184025800600542f080670006005424787b9106614541968b6d05be0a945c18c2500ca016c2db85ad0f9a0c941fe83470aa626c41da802480b71cd434480ab15e9015600a800300ce005400188370f720b7c1528b83184a019404787cd0b5a016c41680ad00a9016e0018837054a2e0c6128065011e1f342d687b905be0cb4247805b1066176c5b6851505f62f5c2db40ad80061cd43448a450157168417d85930199023e19285db0bb20a3424980790049016e001832d00b6019e485882a80bb1f342d6805580aa16da02dc2a51706123c6128a8b04e2304c02d82f903360a140028c0506260754144804a80b705dc0fe889108de205202bc1ad1829015641b8519105d00661c683f0802b20d4001c13b0006005400c405386da2c6200cc5a5027621ac001c0030176006414c829d00a60b84080405380b61f6416a81008033169400c404b891e047200ec7fd0a45006600182cf10d20b8416f82d50f161f0c3ec83250252) (q (ReplayFast.packedGroup 6 0x268c0a7882a83531d8c219878112ee1f9c2ce85910b2620e4530831b03522cca219c763021225dc3f3859d0b2220e41518a6106362ab41aa808b03050cae0c6883684e30a7c2cf422f84e2086c19541d7832e0a940d6825904ca075a09bc213041a020409b822e80bf20d4219843100be1f9a219ca7b107110c641a842d936a169453b89a3052e0a743cf882b0ec610ae0d6894687630ec41da8522885326d412c41b7861e0bb415181b706aa10344bd442782da06040364425806220e2210c1330ec510761df83a2845f08bc036441b89da1082025c5950096211c0be82a7016a2382025c595108e0f44025441782fa23821cdc5ad02590c262ce81330ee6164c2ca8847054e02d453b87f705060c240518027804e038a025c2a7009500261df8251078e09f4004839a835306bc02a405980b206a20c2c059030903be02c80ee88170164502440580b221ea03bc05900ed01c602c807086c701641b143d980b22bb21ebc05908090f5602c840a87a7016446343af80b2143a1d5c05914190ea602c83ae874f0164351438f80b21aaa1bcc0590bf90d9e02c861280c70164031435d80b217e2198c05912710c0e1cf83e0857f06044e0424d80d21c520b4c16906cd08ae1e0839c841f0d5c1ad831912f506ee3ab80030f65030e24580590da61b4434986a306f2030a02cc82300b2164c214407b966a27040d5805480c30f040c0809880bf0a8c179822a80b3208c4098827103a016441083d90e1a1c5c36086e10b3a06ec107857d083a10941b5807b1005016640e882310260f541e9805f10060dac1c786970e6e01644148591049901661e9881d00be200c409836b07aa0e3c34b86c10376016403082bf073e086c18141bb9046204c1eb88170b2a06ea181c303075a30ac1ae405988520e9c40e83031046204c1ea83d30afa164402c88291006086c1b5833114050e9e030881d0606208c40983d507a60944401836b071e0afc34c887d085215f42bf8591083a280c20788290a02115410d83f3180615d215fc82710260f5c1e98463041e22e436e857f10fa26ec20d8417059e0a5c321407b84fa0f1c2154061903a062c03d8061104101ee411882707b2143438786e91379018640e818b084e200c02fc42900b3094441183ab07520e9c030805f00b216442ca882900f609f415f439b84fa0f1c1cd44279046204c1ea83d306d60e3c34c86e911c6132220dc5a110450c0e21484271006208c413881307ae0f4c2bd85911052106c2318afb0606178c410850d10390c0e20d88230b260eac02c806100be0e9c1d4859500f609f42c8882906060fea20dc8230b260eac02c806100be0e9c1d4859500f609f42c8882910260f1c20e836f085a106a213c82310260eac1d483a700c2017c02c8427085216442ca882900f60dbc3f180030ebe10be1e88c42885316744114427904616744098827041e1b7443e846307560ea41d3806100be016460c874c884b209c28688db07b3209c1ec83d30a1a157220ec3ab07520e9c030805f00b216442ca841d105110861df8578883b0eb403d441b8fc6000c3af4415943205b40c0825f13820d5215ac3c502fe0f820d4c2d70351094e2cd8252817f16cc05f40c98b66032204ac3250129036e15a80da84070ad41014169855605a2206c13716290b2615a82c883bb0aac0ee410185520402189c5970625102624d85e88807126c21f43fd893611020c1c49b03050fee24d85ec87ef126c24b4099896602621fac4ad01310fce258809887cb12bc04c43e1896a02620bec17d013106060c0809882cf059c04c416b82d602620b6c16d01310f76237809882ff05fc04c43d1887202621e3c43701310f1621e809887870fec04c43c187ee02621dfc3f501310ef625480988777124404c43b9891a02621d6c48f01310e7e1f98098872f11c404c43958bc202620b9c173013105de0bb80988723129c04c438d8bce02621c4c4ab01310dbe2f2809882f305e404c420f88c628fa0d8cb6d106504a617982b10e59026642685a5052e02643d1884d053e0a6c3b387eb014604a40d840998132213206dcc2f0356036c472420386de080a04cc099041e16721c2c6bb0b0622041614099909a1d9c04c81b1053a1fac1ef8005036202643b3829d0fd6234c4da81ac84630984179888e819b0c94066420f8b26165441d80b5066507f62768b5a83c707d41074189896e146416c85ad08da08c45d689870b7607f437a87350d22078c0c881888463224c43e82e308da08c2190c259035a066c59b41b1909a06c43b38099053e0a743d187eb136a21341908338859305ec3c241b1909a0a9c0d8838d052106c60d88389035906c63d187bd109e06c428c884883630e143f5884d053606c442787bd05be16dc2cf87350b2a1a2441d871f18ad06c61c282a7109e15ec2d681b10fa20c94486803d015202cc1c882090592176c2ef85ed0ad215b42a6821b00da0e5444687a2872b06cc4f7439195a201e41da8c1c870b21341c2838d816a31521c5c2a70c0a27041474389936a21321c2c2a7109a0a3c190c31b14f6214202bc2ad00ae0c8401c838087070dac26686ef0dd6226c3978b2f082901fe2368bed00fd0dfe2368bac86e3064c39c416986e205a412f437d8436175a1bac0bd0d0508fe12c823e86e30d9c1aa8317185d0dbe19180331381) (ReplayFast.packedGroup 6 0x4c15680530fe60004435868b0e5a056443482cf05da0d9406e87d8809b066402987f3000221ac156868b1146098c396815905da01320f3c2a707a22ba2074c289046601b460f80e881cf0a9c073404b854e23ec025800110d5012e01882a711f620e415380b3051e0a9c47d88010ea21ebc0258be10af6164c2ca884701460b2c09f8811050a0b3c42c83d510d9012e15388fb009626920f1cba50826062c5a1403980720f1420e41d388ca0ffc0ab81cb0202264c61f8733013611e43708a370809040654b81ca81930ab406481e308760404103842a8203032405a84350202032405a89b50665040601681d308ee03240ee8101055a02d4000886b121a21fc3ec8c290f1621a42d68c3e83c7313406440e982fa03a20eec0c907a202d4156841716a5074e4a880c882030404064404d809a0dca080c0b500a60ccc06fc9b50fe501361d983cd009a078a06ec4b70a1a16b40f384c48193040406488410852210a064c843136a014c06f87bb0fd220f406e82ad035a00f43e78511060214ac1ed870f1126032442240df81be06b406e82ad11461a2a0acc0330332011c05180108203037c06e868b0066066c15040df936a210a06ec0530fd200c442340db82b2177a06cc377136e2e143cb40538336014a069c8cf1019014e02982ad01b2036c069405381ba036402982ad0066074c1b440db81ba06ac02980da81bb014c06c8101055a0c1c46e834b0525036e0598289127601b206cc25b01b5014e06c81ab00a6028c61782ad0592308407240d9855a0d84190409f871a218a029c2ad013e00e4029836103a9014e19b809f106a233c1ff832b03ba0cbc3a787ff078a00e406e82ad033e06ac06f80a7016603643fe806d1726218c03788570732004402280470f161f0c434846502961ca439786c10de61ae421189e3081e14b4299805281bf0ab4069c0a301c5027e156809f13820d3c01981d50512028c302409f813e0ab44ab8402813f0cdc19582ad07a20dbc1c6880d0622210c4358863106a21a41bb85a70a62034c35a837501be067c0d585cd014e027c04b838a813f20d41ff841108da027c3c540df855a0d8414580df03a90dd619582ad05f627041a788eb00662d0a19bc9b506550cc622783f681af11b406b432b855a06b419b819b064300b40ea4307855a075406d803306d10c1615685930b2a06b44a3884082d705f40b5806c85a30fcc1f283bf08850ade1df83e0853b0efc2b7412f825e1dea12dc25b185d01f6250807d093d0a061c6817f06b10896154826f044a0e341aa4225871a0ada101c5910b260c1c3c740f1855206b45ce409381261ed42da8583098a0db4202400b81e21dcc00580031071002e3fb81950fee21b410182a5061e0c8c17380f1127a0a340d5890316ae066c00e800b0509080e3c787dd01e21dcc41c8ad7034621aa0d8c5190b7906a61c68ab8832b0abc0cd819482c70f8c2ac8af681df146c28480ee81e321ac078859c820f09640d682ba81e321ac15985930b2a06b44a3884681df064420240d38a621bcc573887117d2135a066c17700d9017e15182e714322da4206825e80b30ee41be402598a620d402c87e7004a03342d24059906a016453680d318a620d4012805f01de09bc210879e81df086c210879f04b20a041e483050a4d034e158805918a620d4012828304e605ec4f38a6c80b320bc02f87b9106e314c41a80250e921fe414b80d30ec603bc3cf828302d201bc139817b059e0bd417389e706b21e043e6883905f616b402c88f681df009441a8c5301a61d8c137820281a70a7c190879e819b0a5c14d829d0f3e1d8c018883900af23ec19980b500ad032616c8878804b009441a40bd8e6e19c416c85a70a22064c1228aab15862ebc30e8a930f6a0474563858b0b1201d451180c9161a0f6407780f108be170c226408b87ae108a012c0250f9a017c06980bd061e0a8c5b48357081a022c46e8275044e0a3205ec0250f9a20cc417805f0f7214443f381b1019a1e7c14d80bd0e5e1c442af852b133e041c41c40cd8fce034c01287cd019a1092083cb6f106d033619280cd0671034e01287cd106620bc02f87b90e920b3c17782e7106e1e043f381b1020e1e7c06983250849034e41983390c4220e44cf85db02b2034a083c51100ce058c14d80310d021c3c0a4815318ae157c1128330804b20bc02f87b9004a041c16788370b5a238c56141078f3e02c42ce842d0b220b443f340b1936a0ce2012c82f03520094083883301621e7c15bc9c103020402083c82f106606a401280b105f60adc02f87b90e921fe4195829f0ec60c6c4e0883900de16cc2d781070f020b5c41b818d00b32b0c394858b0ce20162195c0b10d420b4618d883881e303c407984048163017c3dc80b10f3e064c1688837031a23d439742d1852e0a7c1ab817f0ec502c6157835506ae05b446e4025905e20cc02f87b90fce06c41688375086e1d8c14e8025179e0bec058872f065502c605e859f0f3e164c19c402580be1ee414e80b110721a0c05e80250f3d0dd6417805f0f7225dc3b18c610f3e0a6c05e868317c231742ca82fb015220aa0d4c833105e017c3dc81a908661f9c21b815706ea31843cf437585360dd453344378f0210dc53b879e886f02845f2443394f610ca083c2b102e20d5c1ad80a1020e0a0a219c1a91072))) (q (ReplayFast.packedGroup 6 0x23fa0cbc19d14b906461df82b48313169c28c85ba830f000c3b4416d8eca000c41541598a2a2c5a0a0c2e30d79009e05a80a1004d04f60b5809880fb171403e83668273118c2da4135830e1cba04ac3bb012904c6134801c82570ba400e412787fe0dac207838517dd0496307838e821b11a4086411b90fe0a32086c1571591024e231887d0dd2224c45081a70125031e2d384630326031a077c78b04061672066c167019903a6125892681bb114c09e83f6808b086c2ef401d808a0a8c00e40bf853e072205ec38d06ae02fc1aa401d808a007418d80bc81b70d1c1aa40c3826a01b205fc16d04bd02f63e38a7b0f8500763e180bd0eae255c00e40bd8f8602f419c81330f2102f64da87c2806706b412a803281730e3420d409591ba02da022c0450f7101ee0d9857080cb0f140744045808a1e443d98a770f8501163e181bb007b268c064402987fe11fc14a401d93461eea00ac2d9042e1ca439a872f0cce1bac05e40118f56066c01e87ab008a007404a886b033e0044006876f10d200a442180150fb2046c032822510ae022c431406590d2046c1548029108601ec032886b106a0bcc17a87c30f162a3439786eb10ae022c28c886312ca0694406402990d621a42d3883507fe00a416782f516d61e2a014c86b10d2169c41a8225132e2efc03f847a803b025443587ab008a00f41548011001a00744218869005220d41bd82cf02361f641878b96805321a44218215033e062c0cb81cf03a21f0c42b8519024a20341fe83a0803b21a404a886b002a1f643d5803d00220c4c022819f001a1dbc33582a900f620d408d84630e0e1ccc370872f0d721ca439b86f30ce216cc037874f0ffe00a406e809708f6276458281050b1a162434680bf0f36134a00ac7ab007a0aa403d804503560054008800d061e0b9c17583530cd6020400e40958f5601140d5819f007a0aa400a8011001a1dbc2df831b016e21a407780db017210643358029106a04342f185cf10c6030c3ec82e705d602540fd40c38236030c0e5411b859e0b6c23d8996821b0c6c434883505521d3c118835514921f0c173878b0fb202740c48856817303bc03280b881df00f43d5831b10d200541548045035602dc526800d0ede01b461281350272210c1a981fb059e0bd43ec88350f1616b408d40db807a0c6c0f48065007a00443d5831b10d200541548045035602dc2df800d0ede036c05c8419005219ac07782cf132e2ecc23d82db0fb103be434883508c6218c15480c3177e16f2061c4630ffe1ca439a872f0e661bcc31d86b90dc2037404b847b131a0c340a88b05154a15fc08684670256030a06ec72f0d721cd431d89910f1602740a88a1c817300f43d582a9149a003405c40b786de109c1ac408b96be085a022c66b0089013628c8b86808b00f4527886b0f560aa400a81d510d2169c41a800507be0a144c887c3059e215c3c5805506fe270401b880c802b00343b780150f560044022886b11ba0aa443482610f8609bc11c8857149a218c28a83190e9e1ffc05380b7028204e4421832f01b6176c104836f0fb216b416c818d183626045b287290a6614b41f683e703221b0458c808a808b21a41378863055208e4093403d801a00e600a876e802300343b78011002b00543f940118f5600e4008880c807306b412a805500670aa418c89c111ba26b2008c857001a1dbc41a87ab002200cc3e180f10fb20aa419c831b10d616cc01e8039012e02743c589910c9221a201ec2d910d100e601e86eb007100f61b58511168a1ae401cc72f042e21a2019c1ad0066270402a4033855206b4451402d855206b457840118f56218c12c81ad054a15ca006c7ab001a218c00881ad04b200e2008c7ab001a218c008880d00a61fcc000886b055a23ec33581a480231eac026800d0022218c064841910ae0cbc3e180530fe6000443582ad0e9e1ffc1c38377005a067c0d586cf0dea1bec37486c7135623ec498806d006620d420181e311de1e5c20380ee805b1eac15680530fe60004435800d10c61a2c019866b0d59004643180c90832085442b832f00a61fcc000886b055a00b440680110d160a4401980a70d5a062c06c88348073014c3f9800110d60ab444e868a805b13b401c4011833e215c0648419065e1f0c3a787ff06ee1b3c37a86fb10fa1ba4363883507fe23bc1b5895b0f2e107c28d8509081e101c0c884470809003633587ab00a61fcc000886b0d161eac02687c300a61fcc124800d10ae14440d680530fe6000443580c908320ab40518285007a21a416783010fb216b42958c1a801b1eac0648419009a003400884030026037442b4013805a0ab44b6401182fa1eac026800d101a00b42ab82ad0146038c05388350192215c5df835e801b00b402987f3000221ac0648419055a004c10a8011078a1a2c0be822b001a03aa008c0530fe60004435868b00a61fcc064841900260cbc01687c304920ab442b8511096e20d406e815901460374016855700a61fcc000886b055a038c008804501060754144828505f20fec098415987fe0d9400684c501c61b9c37786eb014e1b0444d87110846103c24e856481bb12dc02987f3005a1f0c1248557000221ac156816f0102028c008828510d20be41fd836518162b3a026c7ab055a0664026815901ba218a0acc26503f9037642b8199009a) (q (ReplayFast.packedGroup 6 0x3aa087c00d08320cbc153874f0ffe06f41c387d90b5a1bac36286b907fe118c2c7840f033a09e413d836d01ce092c14285f5014e005c16781e3123a1fcc240847902ae08340e987350a0e1a2431d810f0e5506f61c387d90b5a106437586b9106a0f143ff874f07fe118c4c6840f012e0034153821110ae0db40ce824b050a005c16781e301360dec3f9800b02ae083461f87290e6a1ccc23b848108f21a2431d86e1094a0114197858f144a17d4087c1bd116601d415c810e837b06f417e835c808b1fcc0ab82a7001a1ffc1c3833500de06f417d85db008a0fea0dec343068a093c0de823d0815084642b86eb0a322804006420d85aa072a014c0290596210a104c2a3071a10520fac2d90fb107ce104820303ea06ea0eec2b105ce0d5a0eac557071a03fc5db40c3851a0a3c0d780c28363025c0f3417b82fe27220b9c4b90a12131a097c7f3025e1e5207fc0010fe502de05b8794811f023c3aa80b780061e7a013c0270f3d023e1518794804f023c05b87ab0f42000c3aa82a7004e310205bc7ab0832023c0788218811f1eac167879503c60bd417387ad002e1e4c23685ad011e02744b4809d0b5a05cc07f87a10b5a0eb41b782a30636293c2ee82350a562cd405b823904e607e428a8c1a811f1d543ca87ab011e03fe53d800a81c3097c140408f8f56268c0a787a0804f00c4078800b011e005c07089b50432009c19a408f811e0b843d6408f81e203fc3d083d112ae055c17d8343011e1eb207fc90b01e303c43d2832d00b61eb407f829707a210ec05a879f0062118c3cc836b001624342ce87930afe0b540804179831625742b8417388ca068c4ec40ff865a016c14b80a315d203c64d187a080b3016400540ef896e0cea06ac173002d02561128b9480e705e400b400b90d6002c18487ae80af0b7c0d8402d8786084200bc7810f16099401680d5052e01cc3bc80570ef6005c14d878f03aa1dd202bc0570ea601cc3bc80d5052e0994173830f173a240c14181af01660b1c0bd861103e6083202bc0730ef20354132878b00060a7c02b877a80e703543c6878b00e602543a980ff053e03bc3ba409581aa1e2c04a877b053600f43ba40958f16099c2c885950f1e053c3c1407380e61e3c06a878b01e21d4c001829f0ef602543ba40f180e61e3c06a878b01e21dec14d877513460772078c78b029e268c3c1407394f61e2a02bc0f10ee900b6016877b00061d4c132878904ea1dd4159807300ae1e3a016c2750eea1e24137826504b200b213ac78904ca1e2c06a829705360a7c3bd8753050609cc0bd89e714f61e3a135c8930dd22adc28c8b1284d3106415380c9009602a4032894684cf16743c54265936a1e2a131c2df00cd09860c9851905c6057a026c2e30099096e1738168849b1d74001880483f300cc3d440c5818a271207fc00301fd022e045882e836b06741424187849e07e2045c1870fd9011e0da808a803b011c00e4211842200720dbc1b70039075e0eb801c826f04dc00e41f783ee093212bc72d0039083e107801c846308c400e40af83ee02ba02ec1f700b9008e011801c80f307dc03c424b96c20072124c3df003908ce47f801c845707dc13b422594d60072109c1f713ed0836371801c8417275400e420991a60072024c0490039081e12b801c83e307c400e420384c200720fec1f704e907ce0fb81f283f7147c00e41ef85da00720cec19d003907a617b801c83c70bcc00e41d18392218a0e7c30f173a240c17380da839307240e787f103a21db2094c129003907464d1859d108216440a78866839f00cc53b87a8839300cc09987a8806700cc0e881e30392073a0f1c0f10fe10756192832283a326d44314195953216ea019c8630066164c59f409586de0252019c7d710660744029876d10aa0aa4191803310160dac0ca87891576219204ac2a906362e0c04a85da839f073c3b641d190661fc400181c90ed906560e4876d032a1fc40e7c0031065072643183050b3906ee105801c837303243ca41a982fe0ac40d4801c8333091457041978a221c8209ac3a5078e0852055c1ad04aa2d32015c7710b2616443b9802b0eda086c2ca87650af61d8c055875b06360a8c02a85e314c60a3c45a813508ee036c0a28463171d02ae2c9802b0eda16443b980ab14ee1d5209ac395075a1772044c251058900ae2ca87650b221dcc015875d01120eb43b8876301f61da2044c77101121d8c2c88773064a1d6418d875b05aa00ac3ae857d0af61da4316836b026902262c887730bbe164c19c875500561d742ca87650b221dcc2bd852b04ce02241f48a770eb60a8c59a8771032e1c3c4498199003a14542da84630ec50666151859306721d54179819d050a00140cc419794ea1572044c5910ee6164c19c87550bb60dbc53c402b8b26065c0d785910ee616543b280890eaa072401582d3037606e2015c1af04fa0f1c17882890372177c01583c104d60e8a0e4c593032e06bc2c887730b2a1d940448755075a125403681bb805606662bf857b0ee21d8c3b484630a1a16d439786b90dd62634207861d137a025c1b2801d031631ca0cbc5930b221dcc2ca876501121d545278a78811309f415281ad04aa046c0448007169904f6171806682070fe401a83a480a30efc09e404785d20674109820d032e07bc1428051008e0d345d3806d0206) (ReplayFast.packedGroup 6 0x4d2106c23d0552270c2134207849609ea087c52b041902c610782bf040d01a603483e0811702c43b4808b021e1fb2058c25701161fb411e8857056a0a7c05887a4856b169442b4299847a036a12bca7b10ad081e1aa8357040e109a045c32d0116215c01e8256851709941464257815e215a03cc17b02c6060c1638079051908660f48256841b08f413d413581ca04d20fdc065068105a611e80a9108a268c43441358436084413d40b7847a09d41ac409981321672057c0f10b4902662c88595047a02a4422406980ca02642ba844f05160862032c06500d202bc350406982d2055c0af80b7041a0efc0ab83cf053221141db81fb04ce1fa416f806901f204d43d0406982ae01a413b805102d90a6603280af1215084e132827a841b05a4106806502ae02bc0af890b1079083603280af041a055c0b4815f1216201a05bc44f016d08360ab8065015e140422a85a30afa15fc012836b11cd057e0a78286826b0f3c5ed84fb00ca055c2808455050e09ec0a782fb042620f40af868104ce08343f44065879e075414c8ba709f60ad40e58869053230b413387f305be0ad442b83cf174e13ec0ea84550fb216b409a8011025a0944143827b047609dc0328143004904d6280845510d20a6442b8c2d04ce1fcc16f85ad0b761cd432b82b5079e2e9c0ea80af00220b7c0968193048207140cf813485330a6415ac26701fd0a662278169016d0a26096801084cf0f3c14483b504cd0a261e78bdb0351099e23a82c082d305a41e784fb17b505a60d48169001a00e20d4c1e3041105a605786a1126a086a0a1c76f00061fca083cbdb00f50396137826700d902de0ab8286815f02bc1e780b703ae041c5ed40b7836626d400840af816e016414b838d079e06a405780bc80b3039407883cf028607ec3f2859d0b22164c0ab80588287039407880b7027e0f3c057c0af08e904fe05081e70227268c3f440e5816e0a5c1e7845510d207543d581130fe603fc025800d05be02bc5d3813f09f6215c06a80a104f60a1c0b1826507221f6403680e50b5a00d4144812d026904fe1e784748227044c05b40bd82fe0a4c05e835b027e097a089c1d510d20a5c280845502d20b3c089823d062e169c0a18051101a20d42dd872f0d721bac55988568287044c11e8319089e0e44621828a822707540b4817f079e0384059811307222d4a089c1430226114423a40b7816e0b1415a87ab05320b0c3f942b5856a016a162c0b70ede016c161c209015e078a140c23d050102de1e78475016e1dbc160805a816f0b0c05b82b50f550b0e14c829f0fe60b06149820885730efc12883a4856b0a7c0138208827f028409f8284856721a4421876f0b4e2e1a0fac1f510d1032e12880ca855b1fb428687f301f60dac14e82970b3a268c2be857f0fd20b0c37786eb11361cbc5cf8bb9012e0b3c0f382850336016a14ec5a50fe508fe10d823e84bb094414e41cb82c609ea0c1c163001505de01780a101d504d612e8287048e053c1c0401985c6006208ac11507e60a843f2411582ee0a541f9403789da0efc0368931022a00dc0e58134822b24c427681cb067903e649880f8821304240c14017822a005a08cc119002d07a60f4801682cf059c00b417782ee005a150c397002d0a561ee801682cb059400b40498092005a052c0a5002d05d60ba801682df05bc00b417182e2005a149c2f5002d028605080168227044c00b42918b7e1022145c5bf0931002e2ef800a850f175c00542818bb6002a13dc5d9001509e62ee800a84ef0eec005427586de002a12ec25d001509be18f800a84cf0c740054265864e002a12cc3290015093e24a800a84970c54005423d8636002a11cc5d3001508d62a6800a8453151c005421b8436002a10cc5d50015085e2e7800a8423178c005407d867e01f2086c2e1021900660018018822311940884051878a014206cc59b01b101961438064841b0a6c62b410180f604020e7c2a3039d02e613780b8826f08a409b40f1853603c20f7c4310fcd0336066801683a70ee400540db8546015406d828e83970e7c5bc419190ae20341b5896b038905f60ea8190822302740a8811082f70bbc00b4163864a002a0abc3950015053e1d6800a823709bc1c6817a821f215c2ce85910b2a002c0a7883c8203078c10181ba81a70d741e985f503ca09ec160409b88c616b416c8bad1019011e12082630d022bd2022c27d07390036051800c805b085c39786eb16fe011c495400d821e215c434800d03660a9c41a811b01fe1fcc005804b066a058c16781e903de005c3ec846d0b5a034c0228035101a0dac55885010a1a2efc5db821b005900d61e28034808b20d41ff85ad08da03fc00587f3001a1d3c3ff81cb1326055c61f810107aa1cd43978733013611dc23c836d101a1a2437586e106c601142524163854e06d208fc11f002d046e153811a821f0a9c087811b83c606d2087c83510ae21a4153819d04960a1400b82cf03de11b43ec85ad01a6043c39785b881a70a9c006874f0ffe210c57481e707aa034a087c6b910d220d4153819d0496005c236885707fe043c437880c821f106410a859b0dee1bac4348835054e00340d980ff00160674125801708da0a140f782cf0fe6012c42b84b7037a043c01a806d0236067c569802f09a62edc286824f02c625fa01ac03502fa)))) (q (q (ReplayFast.packedGroup 6 0x18407887ab004a0184078886900c200940788077052e07bc3b7808b0006118c02b87310d96146439786eb0bd601a40c982df04821cd433381ff03be132c39486c100e21f643a7809b0132074412880a3005e038c0df80eb014e210c0de857d1372088204cc19305be1464120846300ae1cd433381ff03c2079439786eb0f6a17ac39886cb0e6624a40cc85430e0a1c0c38585f5075e0de407b847d04fd01c60b18183059a02a406e40698a56086c0cc81d080c301342d28010809b169401281ef0006022c434801f03260904231851905be015c3b7810d17961cd439782a7029a1a2433386570d722bd410281ff05f60874054828d1086067c4b381c306da01c2012c1ef0006022c09787f30f2a1fd43ad80250f92058c0548112804b1fcc3ef87470b5a2a3416d872f0b3a0f5435c857f0b2a1f844c687e9012e02d421d80e68007000c13a80250552083405b88dd04ee0a02023c09d08da0dac0ca4025800609d414080250176000c13b814f047a0a8c4664035804e0a62012c025000600d404c8770806b0094015800304ea05fc01a823d0556009c1ab40358006011c012808b006a013403082ab0c7a02cc07081c880c3146413a8245027a1c3c087855e809b00d4001817f04ea0a8c1498356806b08f40014025804a000c13a808b0f5621a441a846d006a027402381930a320b8c1c1880d054608f40e780550fb216b4026812d108606bc0a783c700c22cd2023c00304ea00de0f18298806b11b400182750116007c3b781930a320b8c0bf82b1006e1f642d685bb025a1cbc37584cd06d6203414180a3006900de12581dc804b000c13a802385260a6200fc00d0edd000e01181ef0006007c045802500d21dc402380ad049a02bc1528036815f008c03481ef008e268c0b640ad85be14641b5859d0afa25e45dc40ab8a56002a034c069007a007a034c041003d012e54b85ba804b009401181ef00960196001802b80561672025c04703dd009600f8023004a10640644025804a05b44d1804183660042012c0c913460032011c08b0fe6008c025875b004a1fd428c81ef03460502012c7f303de007c3fa802502ae00cc15687e100820a7414b803783360144032806d136a02aa012c1ef003e02b43f8829d052e00dc0a7802500ca0334028806d07860452028c25913b900de025829d052e07bc05687f10116008c3fa8519003e1fa402884ed077e01a4057893101f2069420d8229046a086c01b8106815f059c13b82d0815b1fd43f98023003e155c15687e1053a0a5c0cd89b504aa06b419c8265045501a60118295054207ec3f282290add012e025801e80a30ffc20c808b0fc20e04156836b0fe203bc26286e704a60142011c0230fe901960d5828a8047007c011805b8fe2037c0eb40238116007c0f780230fe6268c02c80c90eb50166286846d013a16742bd857f130a16d2028c1ad047d012e3f981b3134606e201dc0a50509008e00f81e9014a008a00fc01f00731eac0578794803f01440f78003003e01943b7401f83de014400f808b00b60a6c006804b05ba02b44318bb7085e21a4236800d108601a440683c5077e00e40e9803b045208d410d8ba702d6307c10a830307960e7201dc3bf10d200340e587d90b5a04b4128825d0aee08ec02c822702d600ea056c051003e016c14d800d03de022c434851105ba09040c9846d04c2056438783db00ae1cd439786670dd6090c0ff811d15260dc438e821f07de1b342a1405b83de014400f80ad02ae022c0e885a5001a016c43440ad8b4a21a40f78051003e1694170808b001a090402d8863015a210c060826910190306236800d0a32064c17081b1070502b6045800d032611b4130864f038a07340cf801b00d220341e280ad025a16b43ec82a7041d02b610d825105720aec12e83cd17b501a61ff806880b71464120819308da0b840c380ed04d6054c0a487350e5e193c38786670dd6071408e83710ac5014614e82970fe6016c02083d1188100e60288235007101a628c836b03b62eb2020c1130fe50096114815e803f009400f879501e21eaa00fc025003e03c409f805a803f21a43f98025018202b43f982df004a090414b808b01aa028402581e7108601040ea80690076007c0f7403b878a0ada00fc3ff0ffe022c28c8193101a0dac26688d10de21bbc01d86670d3a226c08f840f021605ec23587d90756007c03a839280d3075406a829505422e9c114827b050e084c1c883bd00da03ac0438068808302840f388430fe607bc43182630e1e065c1f1864f0ffe035416f82410326036422a845d08d6010440683c501d60f841fa801b047225cc0e3404186d60fac44588d10b52049402040d990c60354093880d078a05da056c025052e01dc10c805a80ef1fcc00680c080cf000c0f7406580562f8201cc26504f100962d280250071011e001876e804b009402380af0fe9011e43480258b4a02ec045800d0fe61eac02381d500ca01dc01240658176011c0ea824103260b7c06a83c5077e0f8414a82a100ca2e9c114825d1616019c3784077811602ec00687f30f56011c12081930a3202844068191033e0a9c0258acb03ce0a3405388430702058c06c822f048d019e34481850691011e120819305be14644318067008e1a04327870f069202b40e6855f0246088c03b420f82c60a32065c2110196) (q (ReplayFast.packedGroup 6 0x1ffc00180010fe600240398869000e155c0458293002206cc2d780150fb2004c00d81cf173a0c3c48181af06a611ec0fe8083010e0a141e0811f002e003c1c4804516ad006e1e2807302ed004e001800105461fca004c0070aae21a400182910e9e1ffc2d3808b00021fcc288883508c604e4394872f0e621ccc39b86eb0d961b8400881930342005430e8ab70f6a07640cc817307ce1f642c48535124a269c17d80090ede023458f807c801305c40ee400783a2000c53d8835000e203400980030032169c045851900360b8c0234007800629ec41a8007002602ec00180190b4e022c28c801b05c611b415982890011006e00382c10035004e005801b0ede20d400382b1071a004c05e80190f56022c0c9825b03ea000c2d3851908da0624096872f0dd613341b2836b101a0f1412881030505004e41a80070046203408d829300320e3412d81f502fe000c2d3808b0a320dac23680130042210a009c3d10025008e0be8267017100861ff804a8037000c00580fe803321a4005ca7b0005001e0018a7b10c6002c3b78869000e004441a808b00060b8c47b872f0dd614640a08589156d001e41a8011000600043f9829310d2169c045851900161dbc09c80c70e521cbc399880d0d821ae437586e116162a8c128884304fa0a8c23d8285046e06bc00383f91669002e431800300021fcc04588690a32169c02987ab106a04e406387290e5e20343758b0b04a200a2001c02b004204cc010802b0032002c0f1801b0006022c011802502a20a8c0da823d05460a3c053850d0e9e1ffc04b88350126189436e870f019e034459181c108ee02ac2af40258032002c0f182a308f606d2011c019001600cc431402180560064005801b01160084012803303f20164011879e804b000c00c801b005602ec01380210016078c045802503f21434017879f014a0922017c463005d009e157808e804b08440128039011d008601580190016078c00d80030f560abc1018249004220d404b821108c6218c5df8b490dba056c23d815108c200d43ec824b009e08cc01381f1003a01ac1d88bf0806b118c5a486dd160a0b6c2d6899b01222e1c39a863b028e04442458609008500ce1088036805f16742bd857f0b6a1cbc35c86eb08221df44de402b8016007c00c81290055009e1a982030f5500965348211026200ca00dc869003621a400c87ad004726d401e402180f6080c15781e304620d6c12580e5026e0204042810109fa07ca005c0030116009c00580350046009c00585a5053e00ac01280030016009c01085a5052e006411e828f05260a642ab81b302e20284054828306a600ec0418217023e005c03c802e806b002c013801b803205a452b400b804e0084122808b0a22064c0128019065a000c434800b05c611a40a5813d131e25fc39487350e5e1c3c1f386710cce1bac0cc81ff031e131c28187b5043e160c2c485430e061c2c32c83a70cf607b407982bd089a11f4185400b80320a4c010800310d2022c01382450326009441a846301f609ac406864f0e1e068403483e3006a08f41518055051e067c23d81c7050a006c0078117001500d60458021000621a40138025003220d4231826b0e1e01a407d880d0526155c0d982b102e2028401a823d00770d4c00581f701ba0cc408c4035887605da017c4511295008601a80210391008e0b082e308d2238c09d4021800600d4010808b0a32009c0c980250032084410d820700460b8c234805d005e1cba010c03510ca009c0128019007e1dc414f80030116064c020880f004200ec1498151047a0a8c02a828f033e029c31480be807700ec00c404184360844065825f04de09c413c8595049e211201fc169003100d6431808b10d2009400c8003106a084410d82070fb2026c06582730269009e00c80030116004401f87ad0a3200d40fc8041011e1e7c013859d11c615ec2bf8139011a1cbc04b86eb02f20a12020c011003200fc4d187a1047a02a201ac211006900fe00c8025007b08f419c403b84220a62012c9b50032000c04580250022064c3ff8869177e218c585803b048a1bc437586670e5e1c440c681a7033203a42b287d90a5a0f9c125804f071e077c3078200807703f40a5403985260abc01c826d11ba03940b28356804b0064001808b042221a4008803b004a017c3ec403b8422008a01cc29300670d541ad817501c9009616b84690735006601980250072000c01e875b0fea00640f74033806600fa012c03f004a00ce01e806503dd00be37589bc804b00940178033007e00e4001808b0fea14640f78463007616f439786b90dd607bc15284630b3a268c4de8c190fd2062c3f08051118500ee16782a5033600ea017c03f007a00bc4bb802a805f00fc01287f503de0ab401787e0807b00fc01e8024807f01040124039807e019c01c403f804a007c01e802a80731fd401281ef00b60ab43f087f3005f268c4da82e50fd100960128067004a02ec0ae87f2804b00e4012804d01e221a40458025009a03c400f8241052e00bc0a281ef0006118c16f80570e6a1cbc34486eb068a2c2c17d80c30ede01bc045800308c6015c39886cb0e5e1bac585806905be051412087350d120d140c985190cce07fc10e81df05f6132c10287330dc21ca433880a900e205bc3ec803f0b5a1ed417f874f1086116c069402f804a) (ReplayFast.packedGroup 4 0x2c3450b400d88f60032007c0050006169c045851706da2a9a006c2a3000229a40da4009800600c40048a7b0fe50016005883500160004006800b00220064002801300161dbc00185a700621fcc0008a6903520a8c5df85b50e5e003c1508295174e13bc04586b90dd61ed43a787ff0002228454e85fb06da0e3c0f580970369004e0028001000600c400587f308aa003e151807314d211ec08f81190092270404a400580320014001803100161fcc187876f08da169c000812b011606dc0d482a3013e2efc5ce807f033e210c5b1800e800b002c3ec801905b6001c00185b3011600c43f98001003e078c0098b87008e210c40681a905460744058802d001e06741a8834f13820a141e0800513bd004e000800b000600c43f981e304122efa007c2250302030a004c0010251001e00580108003000c53d8009101a001c3a787ff000600043f9808b0a2220d443485a701f600442d7819306e2005444586eb0fb20b3c171872f0e2201cc53285b50342066422a845d07d62c3409082a3173a0c3c0d7835308f601b4041811e801321a400185a7000e022c00482e30c5a1cc4365872f0dd61cd433387290e9e1ffc1c38511106a00440c98245002a2aac12187b5033207fc08e81730a6a07b432d865d0bea1ac403183a901ea16c41f740098e9e))) (q (ReplayFast.packedGroup 2 0x243b780050006003404e8463011605440628843000e06cc2d382cf05b61f6415181b7061e2e741a989dd041604240ce801d010214042b381bb154e08b41b5808910190046004876f000a000c006809d08c6022c007874f0ffe001c2d3800110c60a445df808d012615fc20086dd0e76078c19f815501b6) (q (ReplayFast.packedGroup 1 0x1423180030b4e022c00087ff0e9e1dbc006809d001e00442ab801307aa16e406b87350dba18ec082811100ea0fc4359860f0085004e00080110262) (ReplayFast.packedGroup 0 0x2c41a800314f621a400381b3001200040ae81428003000c53d8009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296181 : (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) p2296181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h64 h66 h90 h91 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4101,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1099,(R u57 Z2070 57),Z3339⟩,⟨(R u71 Z362 71),(R u122 (R u90 Z1332 90) 122),Z2389,Z3615⟩,⟨Z635,Z1557,Z2753,Z3818⟩,⟨Z804,(R (R Z1813 u67 67) u97 97),(R u57 Z2922 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,(R u7 Z1146 7),(R Z2192 u44 44),Z3427⟩,⟨(R u90 Z478 90),(R (R Z1418 u26 26) u27 27),(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨Z705,(R u91 Z1590 91),Z2795,Z3854⟩,⟨Z921,Z1868,(R (R (R (R Z3075 u44 44) u58 58) u64 64) u188 188),Z3991⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4143,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1193,(R (R Z2272 u106 106) u124 124),Z3486⟩,⟨Z549,Z1472,Z2547,Z3716⟩,⟨(R u71 Z749 71),(R Z1628 u64 64),Z2831,Z3886⟩,⟨Z987,(R u37 Z1910 37),Z3230,Z4012⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4161,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1219,Z2340,Z3528⟩,⟨Z591,Z1516,(R (R Z2644 u113 113) u123 123),Z3762⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),(R Z2883 u64 64),Z3950⟩,⟨Z1025,(R u101 (R u71 Z2000 71) 101),Z3298,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4109,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1112,Z2124,Z3372⟩,⟨(R u71 Z367 71),(R u91 Z1384 91),Z2404,Z3619⟩,⟨Z652,Z1569,Z2760,Z3824⟩,⟨Z833,Z1819,(R u57 Z2926 57),Z3976⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4130,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u71 Z1163 71),Z2214,Z3436⟩,⟨Z494,(R u91 Z1425 91),Z2463,Z3668⟩,⟨(R u7 Z719 7),(R u91 Z1598 91),(R (R Z2805 u114 114) u126 126),Z3873⟩,⟨(R Z943 u27 27),(R u37 Z1879 37),(R u57 Z3110 57),Z3995⟩⟩,⟨⟨⟨Z287,(R Z4147 u114 114),Z287,Z287⟩,Z1197,(R u37 Z2291 37),Z3505⟩,⟨Z558,(R (R Z1496 u89 89) u125 125),(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨Z761,(R Z1632 u64 64),Z2837,(R Z3921 u106 106)⟩,⟨(R Z994 u52 52),(R u101 Z1934 101),(R Z3234 u64 64),Z4050⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4165 u124 124) u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1223,Z2345,Z3545⟩,⟨Z597,Z1528,Z2680,Z3776⟩,⟨Z790,Z1724,Z2890,(R Z3954 u114 114)⟩,⟨(R Z1044 u5 5),Z2028,(R (R Z3311 u124 124) u126 126),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4113,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1126,(R (R Z2140 u44 44) u58 58),Z3382⟩,⟨(R u1 Z389 1),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2418,Z3644⟩,⟨Z678,Z1581,Z2766,Z3828⟩,⟨Z871,(R (R Z1842 u44 44) u52 52),(R u57 Z3000 57),Z3980⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4135 u106 106),(R u66 Z183 66),(R u66 Z183 66)⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),Z3445⟩,⟨(R Z519 u27 27),(R u90 Z1432 90),Z2485,Z3694⟩,⟨(R u7 Z725 7),Z1608,Z2811,Z3877⟩,⟨(R (R Z966 u67 67) u81 81),(R u101 Z1891 101),(R u57 Z3117 57),Z4001⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4152,(R u66 Z292 66),(R u66 Z292 66)⟩,Z1201,(R u101 Z2311 101),Z3510⟩,⟨(R Z569 u44 44),Z1502,(R Z2615 u52 52),Z3752⟩,⟨Z771,Z1642,Z2850,Z3937⟩,⟨Z1000,(R u101 Z1941 101),Z3246,Z4058⟩⟩,⟨⟨(R u7 Z335 7),Z1227,Z2370,Z3589⟩,⟨Z605,Z1534,(R u37 Z2703 37),Z3783⟩,⟨Z796,(R u66 Z1751 66),Z2907,(R Z3958 u126 126)⟩,⟨Z1058,Z2034,Z3319,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),Z2170,Z3388⟩,⟨Z444,Z1411,Z2434,Z3653⟩,⟨Z701,(R u91 Z1585 91),Z2771,Z3832⟩,⟨(R u66 Z902 66),Z1858,(R u57 Z3011 57),Z3987⟩⟩,⟨⟨⟨Z187,(R Z4139 u106 106),Z187,Z187⟩,Z1182,Z2256,Z3456⟩,⟨(R (R Z541 u67 67) u73 73),Z1459,(R u57 Z2493 57),Z3710⟩,⟨(R u71 Z742 71),Z1614,Z2821,Z3881⟩,⟨Z973,(R u37 Z1906 37),(R (R Z3181 u58 58) u64 64),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4157 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1212,Z2332,Z3519⟩,⟨Z576,Z1509,Z2627,Z3757⟩,⟨Z775,Z1657,Z2862,Z3944⟩,⟨Z1020,(R u37 (R u7 Z1974 7) 37),(R (R Z3259 u123 123) u125 125),(R Z4062 u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1253 57),Z2383,Z3610⟩,⟨(R Z620 u5 5),(R Z1550 u126 126),Z2722,Z3789⟩,⟨Z800,Z1787,Z2911,Z3964⟩,⟨Z1079,Z2056,Z3325,(R Z4085 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4103,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1100,(R u57 Z2074 57),Z3351⟩,⟨(R u71 Z363 71),(R u122 (R u90 Z1333 90) 122),Z2392,Z3616⟩,⟨Z641,Z1562,Z2754,Z3820⟩,⟨Z806,(R (R Z1814 u67 67) u97 97),(R u57 Z2923 57),Z3972⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4126 u124 124),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u7 Z1148 7),(R Z2193 u44 44),Z3432⟩,⟨(R u90 (R u66 Z480 66) 90),(R u91 (R u90 Z1421 90) 91),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R u7 Z713 7),(R u91 Z1591 91),(R (R Z2800 u114 114) u126 126),Z3861⟩,⟨Z924,Z1869,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u188 188),Z3992⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z4144 u124 124),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1194,(R (R Z2273 u106 106) u124 124),Z3495⟩,⟨Z551,Z1473,Z2560,Z3718⟩,⟨Z754,(R Z1629 u64 64),Z2832,Z3899⟩,⟨Z991,(R u37 Z1911 37),Z3231,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4162 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,Z2341,Z3530⟩,⟨Z593,Z1520,(R Z2645 u123 123),Z3763⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R (R Z2884 u52 52) u64 64),(R Z3951 u106 106)⟩,⟨Z1028,Z2011,Z3299,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4110,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1123,Z2126,Z3373⟩,⟨(R u71 Z368 71),(R u91 (R Z1388 u89 89) 91),Z2408,Z3620⟩,⟨Z663,(R Z1578 u27 27),Z2762,Z3825⟩,⟨Z864,Z1822,(R u57 Z2927 57),(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R Z4132 u106 106),(R u66 Z180 66),(R u66 Z180 66)⟩,(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),Z3437⟩,⟨Z497,(R u91 Z1426 91),Z2473,Z3670⟩,⟨(R u7 Z720 7),Z1603,Z2806,Z3874⟩,⟨(R u91 Z948 91),(R u37 Z1880 37),(R u57 Z3111 57),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1198,(R u37 Z2294 37),Z3506⟩,⟨Z560,(R (R Z1498 u89 89) u125 125),(R Z2566 u58 58),Z3733⟩,⟨Z764,Z1634,Z2839,Z3923⟩,⟨(R Z995 u52 52),(R u101 Z1936 101),(R Z3235 u64 64),Z4053⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4166 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1224,Z2346,Z3550⟩,⟨Z598,Z1529,Z2683,Z3778⟩,⟨Z791,Z1726,Z2893,Z3955⟩,⟨(R Z1046 u5 5),Z2030,(R (R Z3313 u124 124) u126 126),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4114 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1128,(R (R Z2141 u44 44) u58 58),Z3384⟩,⟨(R u1 Z398 1),(R (R u91 Z1392 91) u123 123),Z2420,Z3645⟩,⟨Z688,Z1582,Z2767,Z3829⟩,⟨Z877,(R (R Z1844 u44 44) u52 52),(R u57 Z3001 57),Z3983⟩⟩,⟨⟨⟨Z184,(R Z4136 u106 106),Z184,Z184⟩,(R u71 Z1172 71),(R Z2221 u123 123),Z3449⟩,⟨(R u91 Z525 91),(R u90 Z1434 90),Z2486,Z3696⟩,⟨(R u71 Z733 71),Z1609,Z2813,Z3878⟩,⟨Z970,(R u101 Z1892 101),(R u57 Z3118 57),Z4002⟩⟩,⟨⟨⟨Z293,(R Z4153 u114 114),Z293,Z293⟩,Z1202,(R u101 Z2317 101),Z3512⟩,⟨(R Z570 u44 44),Z1503,(R Z2616 u52 52),Z3753⟩,⟨Z772,Z1653,Z2855,Z3939⟩,⟨Z1002,(R u37 (R u7 Z1962 7) 37),Z3247,(R Z4059 u114 114)⟩⟩,⟨⟨(R u7 Z336 7),Z1228,(R (R Z2376 u106 106) u126 126),Z3591⟩,⟨Z609,(R u90 Z1537 90),(R u37 Z2710 37),Z3784⟩,⟨Z797,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2908,Z3959⟩,⟨(R (R Z1072 u69 69) u81 81),Z2051,Z3321,(R Z4076 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u7 Z1139 7),Z2183,Z3390⟩,⟨Z447,Z1412,Z2435,Z3654⟩,⟨Z702,(R u91 Z1586 91),Z2772,Z3833⟩,⟨(R u90 (R u66 Z904 66) 90),Z1865,(R u57 Z3013 57),Z3988⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,Z1184,Z2258,Z3458⟩,⟨Z546,Z1469,(R u57 Z2497 57),Z3712⟩,⟨(R u71 Z745 71),Z1617,Z2824,Z3882⟩,⟨Z976,(R u37 Z1907 37),(R Z3183 u58 58),Z4009⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4158,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1213,Z2333,Z3521⟩,⟨Z577,Z1510,(R (R Z2641 u113 113) u123 123),Z3758⟩,⟨Z776,Z1658,Z2869,Z3945⟩,⟨Z1021,(R u101 (R u71 Z1988 71) 101),(R (R Z3260 u123 123) u125 125),(R Z4063 u126 126)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1254 57),Z2385,Z3612⟩,⟨(R Z621 u5 5),Z1553,(R u101 Z2729 101),Z3791⟩,⟨Z801,Z1788,(R u57 Z2919 57),Z3965⟩,⟨Z1080,Z2057,Z3327,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4105 u106 106),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1102,(R u57 Z2076 57),Z3353⟩,⟨(R u71 Z365 71),(R u90 (R Z1335 u89 89) 90),Z2394,Z3617⟩,⟨(R (R Z647 u69 69) u73 73),Z1563,Z2755,Z3821⟩,⟨(R u1 Z814 1),(R (R Z1817 u67 67) u97 97),(R u57 Z2924 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4127 u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u7 Z1149 7),(R Z2194 u44 44),Z3433⟩,⟨(R u90 (R u66 Z483 66) 90),(R u91 (R u90 Z1422 90) 91),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨(R u7 Z714 7),(R u91 Z1592 91),(R (R Z2801 u114 114) u126 126),Z3866⟩,⟨(R Z938 u27 27),Z1870,(R (R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64) u188 188),(R Z3993 u114 114)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z4145 u126 126),(R u66 Z284 66),(R u66 Z284 66)⟩,Z1195,(R (R Z2275 u106 106) u124 124),Z3500⟩,⟨Z552,Z1487,(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨Z758,(R Z1630 u64 64),Z2833,Z3901⟩,⟨(R Z992 u52 52),(R u37 Z1912 37),(R Z3232 u64 64),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4163 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1221,Z2342,Z3531⟩,⟨Z595,(R Z1525 u26 26),(R (R Z2646 u113 113) u123 123),Z3764⟩,⟨Z787,Z1712,(R (R Z2885 u52 52) u64 64),Z3952⟩,⟨Z1032,Z2023,Z3300,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4111 u124 124),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1124,Z2135,Z3375⟩,⟨(R u71 Z370 71),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2411,Z3632⟩,⟨Z675,(R Z1579 u27 27),Z2764,Z3826⟩,⟨Z865,Z1825,(R u57 Z2928 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4133 u106 106),(R u66 Z181 66),(R u66 Z181 66)⟩,(R u71 Z1167 71),(R Z2218 u105 105),Z3439⟩,⟨Z500,(R u91 Z1428 91),Z2483,Z3689⟩,⟨(R u7 Z722 7),Z1606,Z2807,Z3875⟩,⟨(R u91 Z952 91),(R u37 Z1885 37),(R u57 Z3112 57),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z289,(R Z4150 u124 124),Z289,Z289⟩,Z1199,Z2299,Z3508⟩,⟨Z567,(R (R Z1499 u89 89) u125 125),(R (R Z2567 u52 52) u58 58),Z3739⟩,⟨Z768,Z1639,Z2841,(R Z3927 u114 114)⟩,⟨(R Z996 u52 52),(R u101 Z1937 101),(R Z3236 u64 64),(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4167 u126 126),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1225,Z2348,Z3585⟩,⟨Z599,(R u90 Z1531 90),Z2692,Z3780⟩,⟨Z794,Z1729,Z2894,Z3956⟩,⟨(R Z1049 u5 5),Z2031,(R (R Z3316 u124 124) u126 126),(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4115 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),(R Z2142 u58 58),Z3385⟩,⟨(R u1 Z401 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2427,Z3651⟩,⟨Z699,Z1583,Z2768,Z3830⟩,⟨(R (R Z885 u2 2) u26 26),Z1852,(R u57 Z3002 57),Z3984⟩⟩,⟨⟨⟨Z185,(R (R Z4137 u106 106) u124 124),Z185,Z185⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3452⟩,⟨(R u91 Z529 91),Z1437,Z2487,Z3707⟩,⟨(R u71 Z736 71),Z1611,Z2815,Z3879⟩,⟨Z971,(R u101 Z1901 101),(R (R Z3179 u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4154 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1205,Z2329,Z3514⟩,⟨(R Z571 u44 44),Z1504,(R Z2618 u52 52),Z3754⟩,⟨Z773,Z1654,Z2858,Z3940⟩,⟨Z1017,(R u37 (R u7 Z1971 7) 37),Z3257,Z4060⟩⟩,⟨⟨(R u7 Z338 7),Z1231,(R (R Z2380 u106 106) u126 126),Z3593⟩,⟨Z612,(R u90 Z1538 90),(R u37 Z2712 37),Z3786⟩,⟨Z798,Z1765,Z2909,Z3960⟩,⟨(R (R Z1075 u69 69) u81 81),Z2054,Z3322,(R Z4077 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4120 u114 114),Z158,Z158⟩,(R u7 Z1143 7),Z2188,Z3424⟩,⟨Z453,Z1413,Z2437,Z3658⟩,⟨Z703,Z1588,Z2773,Z3835⟩,⟨(R u90 (R u66 Z907 66) 90),Z1866,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64) u188 188),Z3989⟩⟩,⟨⟨⟨Z261,(R Z4141 u114 114),Z261,Z261⟩,Z1187,Z2267,Z3469⟩,⟨Z547,Z1470,(R u57 Z2499 57),Z3713⟩,⟨(R u71 Z746 71),Z1618,Z2829,Z3883⟩,⟨Z981,(R u37 Z1908 37),(R (R Z3184 u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4159 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1215,Z2335,Z3524⟩,⟨Z579,Z1514,(R (R Z2642 u113 113) u123 123),Z3759⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R (R Z2880 u52 52) u64 64),Z3948⟩,⟨Z1022,(R u101 (R u71 Z1997 71) 101),(R Z3262 u123 123),Z4064⟩⟩,⟨⟨(R u7 Z343 7),(R u122 (R u90 Z1327 90) 122),Z2386,Z3613⟩,⟨(R Z625 u5 5),Z1555,(R u101 Z2736 101),Z3801⟩,⟨Z802,Z1791,(R u57 Z2920 57),Z3968⟩,⟨Z1089,Z2059,Z3328,(R Z4091 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4106,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1109,(R u57 Z2080 57),Z3359⟩,⟨(R u71 Z366 71),(R u91 Z1372 91),Z2401,Z3618⟩,⟨(R (R Z651 u69 69) u73 73),Z1568,Z2758,Z3823⟩,⟨(R u1 Z817 1),Z1818,(R u57 Z2925 57),Z3975⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z4128 u126 126),(R u66 Z178 66),(R u66 Z178 66)⟩,(R u71 Z1161 71),Z2203,Z3434⟩,⟨Z493,(R u91 (R u90 Z1423 90) 91),Z2462,Z3666⟩,⟨(R u7 Z716 7),(R u91 Z1597 91),(R (R Z2804 u114 114) u126 126),Z3868⟩,⟨(R Z942 u27 27),(R u37 Z1873 37),(R u57 Z3106 57),Z3994⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4146,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1196,(R u37 Z2278 37),Z3501⟩,⟨Z557,(R (R Z1495 u89 89) u125 125),(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨Z759,(R Z1631 u64 64),Z2834,Z3909⟩,⟨(R Z993 u52 52),(R u37 Z1913 37),(R Z3233 u64 64),Z4016⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4164,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1222,Z2344,Z3534⟩,⟨Z596,(R u90 Z1527 90),Z2679,Z3775⟩,⟨Z788,Z1723,Z2887,Z3953⟩,⟨Z1038,Z2025,Z3310,(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4112 u126 126),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1125,(R (R Z2138 u44 44) u58 58),Z3380⟩,⟨Z386,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2414,Z3635⟩,⟨Z676,(R u91 Z1580 91),Z2765,Z3827⟩,⟨Z868,(R (R Z1839 u44 44) u52 52),(R (R u57 Z2929 57) u58 58),Z3979⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R Z4134 u106 106) u114 114),(R u66 Z182 66),(R u66 Z182 66)⟩,(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),Z3443⟩,⟨(R Z514 u27 27),(R u90 Z1431 90),Z2484,Z3690⟩,⟨(R u7 Z723 7),Z1607,Z2808,Z3876⟩,⟨(R u91 Z961 91),(R u37 (R Z1888 u5 5) 37),(R u57 Z3116 57),Z3998⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z4151 u126 126),(R u66 Z290 66),(R u66 Z290 66)⟩,Z1200,(R u101 Z2304 101),Z3509⟩,⟨(R Z568 u44 44),Z1500,Z2594,Z3750⟩,⟨Z770,Z1641,Z2843,(R Z3933 u124 124)⟩,⟨Z999,(R u101 Z1939 101),Z3245,Z4057⟩⟩,⟨⟨Z334,Z1226,Z2359,Z3586⟩,⟨Z602,(R u90 Z1532 90),Z2700,Z3782⟩,⟨Z795,(R Z1735 u2 2),Z2906,(R Z3957 u124 124)⟩,⟨Z1051,Z2033,Z3318,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),Z3386⟩,⟨Z440,Z1394,Z2430,Z3652⟩,⟨Z700,(R u91 Z1584 91),Z2770,Z3831⟩,⟨(R u90 Z901 90),Z1854,(R u57 Z3010 57),Z3985⟩⟩,⟨⟨⟨Z186,(R (R Z4138 u106 106) u126 126),Z186,Z186⟩,(R u71 Z1175 71),Z2254,Z3454⟩,⟨(R u91 Z538 91),Z1447,(R u57 Z2490 57),Z3708⟩,⟨(R u71 Z739 71),Z1612,Z2817,Z3880⟩,⟨Z972,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z3180 u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4155 u114 114) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,Z2330,Z3515⟩,⟨(R Z572 u44 44),Z1508,(R Z2619 u52 52),Z3756⟩,⟨Z774,Z1655,Z2859,Z3941⟩,⟨Z1018,(R u37 (R u7 Z1973 7) 37),(R (R Z3258 u123 123) u125 125),Z4061⟩⟩,⟨⟨(R u7 Z339 7),Z1232,Z2382,Z3602⟩,⟨Z618,(R u90 Z1543 90),(R u37 Z2716 37),Z3787⟩,⟨Z799,Z1773,Z2910,Z3961⟩,⟨Z1076,Z2055,Z3324,Z4078⟩⟩⟩,⟨⟨⟨⟨Z160,Z4123,Z160,Z160⟩,(R u7 Z1145 7),(R Z2191 u44 44),Z3425⟩,⟨(R u66 Z477 66),Z1414,(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨Z704,Z1589,Z2783,Z3837⟩,⟨Z917,Z1867,(R (R (R (R Z3074 u52 52) u58 58) u64 64) u188 188),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z267,Z4142,Z267,Z267⟩,Z1191,(R (R Z2270 u106 106) u124 124),Z3477⟩,⟨Z548,Z1471,(R u57 Z2503 57),Z3715⟩,⟨(R u71 Z748 71),Z1627,Z2830,Z3885⟩,⟨Z982,(R u37 Z1909 37),Z3211,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4160 u126 126),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1217,Z2339,Z3527⟩,⟨Z581,Z1515,(R Z2643 u113 113),Z3760⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R (R Z2881 u52 52) u64 64),Z3949⟩,⟨Z1023,(R u101 (R u71 Z1999 71) 101),(R (R Z3263 u123 123) u125 125),Z4065⟩⟩,⟨⟨(R u7 Z344 7),(R u122 (R u90 Z1329 90) 122),Z2388,Z3614⟩,⟨Z628,Z1556,(R u101 Z2742 101),Z3806⟩,⟨Z803,Z1799,(R u57 Z2921 57),Z3969⟩,⟨Z1098,(R u57 Z2067 57),Z3337,(R Z4097 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296181 ok2296181)
