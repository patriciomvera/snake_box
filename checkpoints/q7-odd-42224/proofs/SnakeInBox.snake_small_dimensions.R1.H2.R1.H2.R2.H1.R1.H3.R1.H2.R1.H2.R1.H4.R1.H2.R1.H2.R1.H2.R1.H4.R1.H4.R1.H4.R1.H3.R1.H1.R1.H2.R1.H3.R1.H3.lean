import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 40136939708425) (lf 16712016073)) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (lf 16040583343) (lf 123709085524113) (lf 132507057660081)) (node (node (lf 118208171532435) (lf 126456051843126) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 6376104027) (lf 8523849841)) (node (node (lf 14966579355) (lf 16644735060) (lf 14966579355) (lf 14966579355)) (lf 106115691405487) (lf 6510321697) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 10805715085) (lf 139648178307096) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 12544200349672429731908) (lf 13651140118577370775602)) (node (node (lf 32437673631771) (lf 12885549120) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 68725987057749) (lf 3252619)) (node (node (lf 87046200935750735069642768) (lf 126459138850916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9371810785588483047582) (lf 7181492323) (lf 3522881))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 6241755205) (lf 132507057823917)) (node (node (lf 15944596496403) (lf 117659287601196) (lf 15944596496403) (lf 15944596496403)) (lf 11363464594523139899412) (lf 999917878962077846) (lf 7986798647)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472891) (lf 123709890928845) (lf 3260687)) (node (lf 2617548835) (lf 811075) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 13490135177) (lf 14227767303) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488437388) (lf 778319) (lf 140203907735787)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (lf 12819292311) (lf 123709622509781) (lf 68727732019261)) (node (node (lf 8117414157133615939732) (lf 139651399532616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 15369281699) (lf 117111747289221) (lf 1621357445551784008) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 1908903) (lf 99135754527527676485877828) (lf 109412288176133265261609002)) (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 8265082710607389065360) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 139650191573046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911211163) (lf 6107586587) (lf 8523751489)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 123710025179345) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (lf 129204361732267) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 16174817457) (lf 12544200349672429617172) (lf 2039989)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738221977645) (lf 68725718556749) (lf 3350935)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 4362592317) (lf 59930162520101) (lf 3260741))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 103915460059301) (lf 14027432133) (lf 130307497500845)) (node (node (lf 29139004497941) (lf 139649520484396) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 122060220711062) (lf 8523849851)) (node (node (lf 85835946946058649289785356) (lf 2031811) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100906021037) (lf 139103322218653) (lf 3375385)) (node (lf 87650737709102135901454371) (lf 46734412161093) (lf 131407143297191) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 15033171975) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 1827023) (lf 140203907735727)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 16711688375) (lf 136903762043081) (lf 16980484317)) (node (node (lf 4228128799) (lf 16107823216) (lf 4228128799) (lf 4228128799)) (lf 35738356211759) (lf 140202833862871) (lf 3211559)) (node (lf 15369281669) (lf 8412670170696942895236) (lf 132506789404873) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (lf 1450121) (lf 99135754527527676485861384) (lf 130857723322538)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 6107603027) (lf 974931)) (node (node (lf 48930482233365) (lf 117660227125306) (lf 48930482233365) (lf 48930482233365)) (lf 103366643761306) (lf 122060556427418) (lf 8389402689)) (node (node (lf 18143888220177) (lf 138552827412566) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309487) (lf 1013431976714764496) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 102816082649251) (lf 1925325) (lf 110016824881924623630434348)) (node (node (lf 1204243) (lf 139648446742556) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 103367511432038939215151174) (lf 1876181)) (node (node (lf 102814874558611) (lf 16644571200) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 105180088500219139439820828) (lf 3514795)) (node (node (lf 106113677893777) (lf 16644964464) (lf 106113677893777) (lf 106113677893777)) (lf 4362477601) (lf 13134550210374361710628) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 11543830572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130303739125901) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 48934106603545) (lf 8523833451)) (node (node (lf 103914654638235) (lf 17047249022) (lf 103914654638235) (lf 103914654638235)) (lf 106115557073053) (lf 9298167940976811344076) (lf 3162395)) (node (lf 1351717) (lf 55530236715013) (lf 127558852591782) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 2031623) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 101553901350691461298487312) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (lf 1581237) (lf 123709622493337) (lf 2089087)) (node (node (lf 6375596055) (lf 16913129596) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 122610245099679) (lf 3309867)) (node (lf 56628540203047) (lf 98530627489893313900199942) (lf 15638257865) (lf 3342687)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 128107668906183) (lf 68726792478821)) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (lf 132504104607919) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 10330573015638421454856) (lf 139650460008506) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738222026797) (lf 68725718605909) (lf 3162371)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 1013430876934635680) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 1925339) (lf 130307900350637)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 103367511432038939215052822) (lf 8523800679)) (node (node (lf 120409073901723) (lf 14228676692) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810909) (lf 123709890977949) (lf 3326217)) (node (node (lf 123708011454617) (lf 17047683198) (lf 123708011454617) (lf 123708011454617)) (lf 869299194305052832) (lf 1892455) (lf 3490121))) (node (node (node (lf 10268778629) (lf 12214919222) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488486564) (lf 15906480269) (lf 69826438324327)) (node (node (lf 99516339626131) (lf 13893009460) (lf 99516339626131) (lf 99516339626131)) (lf 11437512784544503578646) (lf 53332287332425) (lf 8255135803)) (node (node (lf 121506840682637) (lf 126457259802696) (lf 121506840682637) (lf 121506840682637)) (lf 7084401006900703232156) (lf 69825498701911) (lf 3326235)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 62129454243941) (lf 3539285))) (node (node (node (lf 112711552966797) (lf 17046683655) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 132506252353741) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 116560447045686) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2040001) (lf 9150593986187843240088) (lf 17114710238)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 69823216672815) (lf 9371954918371161129118) (lf 3211569)) (node (lf 12282355879) (lf 7896134315035445444742) (lf 15638241481) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 1368229) (lf 57729259986953) (lf 1925227)) (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 132505178546321) (lf 1085498367919587536)) (node (node (lf 118209782145171) (lf 131953610063926) (lf 118209782145171) (lf 118209782145171)) (lf 67624193450027) (lf 6241869907) (lf 8523849825)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 106115691405471) (lf 106389051217826615441096736) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (lf 58827831894059) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (lf 132504104607917) (lf 12544200349672429731860) (lf 2072825)) (node (node (lf 32437539397651) (lf 13893107776) (lf 32437539397651) (lf 32437539397651)) (lf 33539064438813) (lf 53332555767837) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 131956697071716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9371806279240076607646) (lf 6913024035) (lf 3178821))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 90673421238057828838834188) (lf 7315497029) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 131952938975276) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125476) (lf 122060287959190) (lf 7986667575)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 123709890928797) (lf 3293455)) (node (lf 2885984291) (lf 1614019) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 14228185172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 909391) (lf 132507192090799)) (node (node (lf 7822230220957885309074) (lf 126455917625396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 104465886920854) (lf 123709622509769) (lf 8389501021)) (node (node (lf 8117414157133615939724) (lf 14228774996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244535) (lf 123710025195735) (lf 3359011)) (node (lf 12148121765) (lf 125908377182341) (lf 132506789404901) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 11879620745) (lf 99135164195684672269221896) (lf 16040960235)) (node (node (lf 1433759) (lf 13087473688) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 8855378520966094717072) (lf 1085497268139327664)) (node (node (lf 7896026205551489900678) (lf 105565599039546) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104466222637226) (lf 14967087323) (lf 8523620417)) (node (node (lf 18144022470681) (lf 126458199326806) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117047) (lf 123710025179297) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3228023) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 1695949) (lf 59930162339885)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 16174686353) (lf 990910679573102740) (lf 2072805)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977629) (lf 51132995575837) (lf 3449251)) (node (node (lf 123708011454623) (lf 16644882534) (lf 123708011454623) (lf 123708011454623)) (lf 4362592305) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 1122313) (lf 3211649) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 14832771277) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 1777753) (lf 8389615723)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 139103053717709) (lf 3408153)) (node (lf 11476967587) (lf 55530505183301) (lf 130857454854342) (lf 3277139))) (node (node (node (lf 24740957888517) (lf 15033491552) (lf 24740957888517) (lf 24740957888517)) (lf 4228243499) (lf 1958095) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 139650057355316) (lf 30238247673875) (lf 30238247673875)) (lf 1499289) (lf 119311441666201) (lf 16980484285)) (node (node (lf 2080595991) (lf 2031695) (lf 2080595991) (lf 2080595991)) (lf 35738356211743) (lf 123710025162911) (lf 3309863)) (node (lf 1368103) (lf 8412670172895966150788) (lf 16175145191) (lf 3244383)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 1908913) (lf 119310502125765) (lf 1941613)) (node (node (lf 2214731789) (lf 117657945423896) (lf 2214731789) (lf 2214731789)) (lf 132503030849709) (lf 5704933395) (lf 974899)) (node (node (lf 10330320810210796666888) (lf 123157785346106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466155389082) (lf 1810525) (lf 7584096321)) (node (node (lf 35736342732825) (lf 139652339056726) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309471) (lf 1013431976714764448) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 129205167055019) (lf 1925327) (lf 132507057873125)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 103366625961301253300994070) (lf 1876149)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311901) (lf 105181121531399715726917660) (lf 3547567)) (node (node (lf 123705863938193) (lf 138554572243056) (lf 123705863938193) (lf 123705863938193)) (lf 11806208975238779502624) (lf 13134568224772871192612) (lf 3375433))) (node (node (node (lf 9740205138888510980100) (lf 12080021511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130304007577741) (lf 13758931085) (lf 1957999)) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (lf 65424633159703) (lf 53332287348809) (lf 8523833435)) (node (node (lf 121506840682651) (lf 116561655005256) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3195163)) (node (lf 29140078338083) (lf 55531042086981) (lf 1071984270166769830) (lf 3424597))) (node (node (node (lf 112710479126669) (lf 2031751) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 123709085556937) (lf 9372026984762365821102)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (lf 1482905) (lf 136904298930377) (lf 8523604031)) (node (node (lf 6375858207) (lf 17046683727) (lf 6375858207) (lf 6375858207)) (lf 34638576148527) (lf 140202699612319) (lf 3440941)) (node (lf 10847144907794593103878) (lf 98531217785703672605851654) (lf 136905372803301) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 8560262142083443769540) (lf 59930565189677)) (node (node (lf 5435957257) (lf 131951596797976) (lf 5435957257) (lf 5435957257)) (lf 12953460909) (lf 1744981) (lf 811091)) (node (node (lf 10330573015638421438472) (lf 12885450816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723839311931) (lf 51133398294557) (lf 3187075)) (node (node (lf 35736342700049) (lf 16644833376) (lf 35736342700049) (lf 35736342700049)) (lf 140200551833775) (lf 6913040483) (lf 3375425))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 10403111059) (lf 13087637548) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 122610110881991) (lf 8523800663)) (node (node (lf 120409073868947) (lf 14362001475) (lf 120409073868947) (lf 120409073868947)) (lf 68723570745373) (lf 139103053766869) (lf 3162383)) (node (node (lf 123708011454609) (lf 139654889193596) (lf 123708011454609) (lf 123708011454609)) (lf 565315) (lf 57731273482279) (lf 3162443))) (node (node (node (lf 13490004101) (lf 12483354682) (lf 13490004101) (lf 13490004101)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 110620845065368920025317422)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 11437512780695877238806) (lf 53332287332377) (lf 114248139091603012690067514)) (node (node (lf 121506572181645) (lf 131954818023496) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401697964) (lf 69825364418591) (lf 3440925)) (node (lf 55528894275589) (lf 117111747322053) (lf 57731273498697) (lf 3359063))) (node (node (node (lf 918820095555379332) (lf 17046757502) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 123709085556881) (lf 7584211053)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 16711688345) (lf 9150562459341049888920) (lf 17114710206)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 96114251527134608856825886) (lf 1843297) (lf 3375413)) (node (lf 15503581351) (lf 8486430125394151096454) (lf 136905372803273) (lf 3375461))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 1450151) (lf 57730333745221) (lf 7315742763)) (node (node (lf 1187975) (lf 102264782405656) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 132506252353681) (lf 1085498367919587504)) (node (node (lf 118209782210711) (lf 16644489270) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 6241869851) (lf 8523849793)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 140200686117051) (lf 123710025212121) (lf 3522869))) (node (node (node (lf 78582687194285503361908741) (lf 3424627) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 68727060930605)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (lf 132503030833297) (lf 12544182333624451366932) (lf 2040037)) (node (node (lf 50031738724379) (lf 116561118134336) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 68725987057741) (lf 3293443)) (node (node (lf 106113677910173) (lf 16644866148) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 1876069) (lf 3195205))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 90673421238059478307602444) (lf 7315628109) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 16644407340) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125460) (lf 118761685827734) (lf 13798732086115580952630)) (node (node (lf 51129237069845) (lf 16107724912) (lf 51129237069845) (lf 51129237069845)) (lf 103916399665309) (lf 139103322218701) (lf 3326223)) (node (lf 2886000675) (lf 1630403) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 1155085) (lf 14362001415) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 1712335) (lf 140203907735783)) (node (node (lf 7822230218758660702340) (lf 131953475846196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1499317) (lf 136904298930391) (lf 8389369917)) (node (node (lf 8117414155484147122316) (lf 14362001487) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244527) (lf 140202833862875) (lf 3309861)) (node (lf 11611185285) (lf 7822338331541218279556) (lf 15638257893) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 1351817) (lf 99135754527523827993837576) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 109961363914776) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795126800) (lf 8855446076609906966672) (lf 1007735)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 14832853147) (lf 8389533793)) (node (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 123710025113761) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 129204227498147) (lf 1679555) (lf 68726792233005)) (node (node (lf 14027202705) (lf 16644276252) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 1761367) (lf 2072789)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311925) (lf 68725718556701) (lf 3457285)) (node (node (lf 88521223381137) (lf 138553901154406) (lf 88521223381137) (lf 88521223381137)) (lf 4362592289) (lf 13134568226422340206660) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 3244417) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125925) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 29138736029701) (lf 102266661453876) (lf 29138736029701) (lf 29138736029701)) (lf 1482917) (lf 53332287348821) (lf 8389615707)) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557138589) (lf 121510330736797) (lf 3490073)) (node (lf 11476983971) (lf 55531042054213) (lf 130857454854310) (lf 3342675))) (node (node (node (lf 42334217805837) (lf 16107044871) (lf 42334217805837) (lf 42334217805837)) (lf 4228243495) (lf 1712209) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 2039991) (lf 136903762043033) (lf 139104127525053)) (node (node (lf 6375596059) (lf 2031823) (lf 6375596059) (lf 6375596059)) (lf 69823350956087) (lf 140202833862815) (lf 3195179)) (node (lf 30239724199971) (lf 1630279) (lf 136904835915977) (lf 3277151)))) (node (node (node (node (lf 873787397950718084) (lf 3441003) (lf 873787397950718084) (lf 873787397950718084)) (lf 1908873) (lf 119311039013063) (lf 62129722712165)) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (lf 12953460911) (lf 6107619411) (lf 1007715)) (node (node (lf 10330573015638421454868) (lf 16644522042) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1548349) (lf 53332555817045) (lf 1729451533659799616)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 1013431976714698912) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3277179) (lf 13221666949) (lf 13221666949)) (lf 129205167022243) (lf 1794243) (lf 139104396091627)) (node (node (lf 5570224147) (lf 100067101294636) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 103367511432038939215151126) (lf 1745077)) (node (node (lf 120409073885339) (lf 139650862661696) (lf 120409073885339) (lf 120409073885339)) (lf 33538661785629) (lf 123709890978005) (lf 3178761)) (node (node (lf 123708011454621) (lf 139654083887216) (lf 123708011454621) (lf 123708011454621)) (lf 12953575613) (lf 13134568226422339960868) (lf 3408201))) (node (node (node (lf 9731907717) (lf 12080701492) (lf 9731907717) (lf 9731907717)) (lf 130303739076749) (lf 15906611405) (lf 62129856929895)) (node (node (lf 46732801122309) (lf 109963242962996) (lf 46732801122309) (lf 46732801122309)) (lf 11437260579116744491030) (lf 53332287348761) (lf 8523833403)) (node (node (lf 121506572230805) (lf 117661166649416) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472861) (lf 9298154428528259072156) (lf 3244315)) (node (lf 55528894275619) (lf 55531042021381) (lf 130857387475110) (lf 3473749))) (node (node (node (lf 112711552868493) (lf 16912449543) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 47832446984211) (lf 12214460470) (lf 47832446984211) (lf 47832446984211)) (lf 2039989) (lf 123709622395033) (lf 115457101795695841518534718)) (node (node (lf 10805829787) (lf 17047347326) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 140202699579551) (lf 3457325)) (node (lf 11745419427) (lf 98531217821735768159698950) (lf 132506789388489) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 58827026571307) (lf 7969930299079227113608) (lf 68726792478765)) (node (node (lf 3288604689) (lf 16644243480) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 51133264076883) (lf 811059)) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504365) (lf 68725718605853) (lf 3195139)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 7181475939) (lf 3408193))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 1417261) (lf 1679437) (lf 139104396091621)) (node (node (lf 84672462880915) (lf 13892943916) (lf 84672462880915) (lf 84672462880915)) (lf 3959840803) (lf 122609976533143) (lf 8523800631)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 121510733455517) (lf 3211535)) (node (lf 7084274890716363292816) (lf 581699) (lf 57731273252903) (lf 3195211))) (node (node (node (lf 10268844169) (lf 12885426183) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488486540) (lf 663631) (lf 110621361578709332567638062)) (node (node (lf 86321931657349) (lf 117659824472116) (lf 86321931657349) (lf 86321931657349)) (lf 11437512784544503480342) (lf 48933972287513) (lf 2072701)) (node (node (lf 6936696433977169445004) (lf 16644636744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401697948) (lf 105784551419033653416149022) (lf 3490077)) (node (lf 10773132750418740527108) (lf 112713432342661) (lf 62129454243913) (lf 3408215))) (node (node (node (lf 918828891648401540) (lf 85772107743256) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 2039961) (lf 9150593986187708924056) (lf 17114579134)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 96114251522628260181950494) (lf 53332690051105) (lf 3391797)) (node (lf 15503646887) (lf 8486466157489704943750) (lf 16712081641) (lf 3391845))))) (node (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 1368201) (lf 57729259970569) (lf 7181459499)) (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 8855446076609906966728) (lf 1085498367919390896)) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 6376087579) (lf 8523751521)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 106115691372719) (lf 123710025212113) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 876635) (lf 68726792429645)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 12544200348022960848916) (lf 2040021)) (node (node (lf 10404368998033204142098) (lf 117660629778496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 68725987057693) (lf 3326211)) (node (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260897) (lf 57731139264581) (lf 3227973))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 7315496973) (lf 132507057627309)) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 999917878962077846) (lf 2040025)) (node (node (lf 51129505521677) (lf 2031683) (lf 51129505521677) (lf 51129505521677)) (lf 103916399599773) (lf 123709890863261) (lf 3211543)) (node (lf 6644129827) (lf 1613893) (lf 108203214782563297027211302) (lf 3342673))) (node (node (node (lf 24740152582149) (lf 14362402902) (lf 24740152582149) (lf 24740152582149)) (lf 7449485359) (lf 1695943) (lf 132507192058031)) (node (node (lf 7822230220957885309060) (lf 16644472884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1581239) (lf 123709622509721) (lf 14020088513050138345532)) (node (node (lf 8117414157133615890572) (lf 15033172047) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956091) (lf 123710025195679) (lf 3162407)) (node (lf 15369347237) (lf 8412634141899923931268) (lf 136905372803303) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 1908901) (lf 99135754527527676485877768) (lf 16040943787)) (node (node (lf 1187857) (lf 10201194520) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 5839167571) (lf 974947)) (node (node (lf 48930482233367) (lf 116560715481146) (lf 48930482233367) (lf 48930482233367)) (lf 855787295844155546) (lf 14967070875) (lf 8389533761)) (node (node (lf 53330676293663) (lf 16644751446) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 123709890961617) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 129205167038635) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 48934106488855) (lf 2072757)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 35738221912093) (lf 68725718491165) (lf 3482023)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (lf 4362575905) (lf 13134568226422340206628) (lf 3260743))) (node (node (node (lf 40133852274697) (lf 10201653272) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884139) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 1499191) (lf 48934106603593) (lf 8389615675)) (node (node (lf 88521223397525) (lf 17046683715) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472885) (lf 139103053652125) (lf 3522841)) (node (lf 93469629776035) (lf 46734143692805) (lf 1071984270166769830) (lf 3375445))) (node (node (node (lf 95117487743109) (lf 16107233392) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 16711606425) (lf 123709622493385) (lf 139104060407996)) (node (node (lf 4228112407) (lf 16912449615) (lf 4228112407) (lf 4228112407)) (lf 69823350956079) (lf 140202699612375) (lf 3244331)) (node (lf 56628540137507) (lf 56630687899719) (lf 16712016103) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 1044931881714614408) (lf 114912455614601) (lf 62129722712109)) (node (node (lf 2214731785) (lf 125354526933016) (lf 2214731785) (lf 2214731785)) (lf 16174686383) (lf 5839151123) (lf 1007699)) (node (node (lf 10330573011789929414664) (lf 138550948364346) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35738222026805) (lf 68725987057755) (lf 1729450434148171840)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866543) (lf 1013431976446263456) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 837765199746654370) (lf 1925315) (lf 132507057873069)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 103367511405016791359471638) (lf 1135043460841767092)) (node (node (lf 120407194820755) (lf 14227767363) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 139103322218715) (lf 3211529)) (node (node (lf 123705863905425) (lf 16913465468) (lf 123705863905425) (lf 123705863905425)) (lf 12953575585) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 110510650499205) (lf 12214255623) (lf 110510650499205) (lf 110510650499205)) (lf 6936768500368374268044) (lf 14832738445) (lf 69826572574823)) (node (node (lf 86321931657363) (lf 12080242740) (lf 86321931657363) (lf 86321931657363)) (lf 11437512784544503578662) (lf 48934106505241) (lf 8255266875)) (node (node (lf 121506572230797) (lf 123158724870216) (lf 121506572230797) (lf 121506572230797)) (lf 139100905906333) (lf 1826911) (lf 3277083)) (node (lf 29140078338053) (lf 97926090784102505085681668) (lf 1908841) (lf 3490133))) (node (node (node (lf 95118293049477) (lf 16912539772) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 114912724066449) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 13893025846) (lf 47832447049751) (lf 47832447049751)) (lf 1581209) (lf 136903761928345) (lf 140203773386943)) (node (node (lf 10805829783) (lf 117661971955796) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 8265145767599913156766) (lf 3178801)) (node (lf 15503515811) (lf 127008023060679) (lf 16175145189) (lf 3490145)))) (node (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 5436088337) (lf 138548666662936) (lf 5436088337) (lf 5436088337)) (lf 16174686381) (lf 48933972369477) (lf 679987)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 53332555767885) (lf 3227907)) (node (node (lf 53330676293649) (lf 139653010145376) (lf 53330676293649) (lf 53330676293649)) (lf 7084410014100092207262) (lf 6778806307) (lf 3440961))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 90671650296583557193433100) (lf 6241787981) (lf 132507057823949)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 122060287959238) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 15033172035) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 139103053766813) (lf 3244303)) (node (lf 8264866511433774596240) (lf 680003) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 13490069641) (lf 12886007872) (lf 13490069641) (lf 13490069641)) (lf 8707709974640019669132) (lf 647239) (lf 132507192090855)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 12819292327) (lf 53332287234073) (lf 8389615709)) (node (node (lf 8117288054694580748428) (lf 138551887888456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298010295745849426076) (lf 105785658228184424664121374) (lf 3522845)) (node (lf 11611185315) (lf 117111478853765) (lf 62129454227529) (lf 3473751))) (node (node (node (lf 918828892453707908) (lf 94568200896536) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 1116998272919437464) (lf 1794139) (lf 140203706269886)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 106115691405495) (lf 6510321753) (lf 3424565)) (node (lf 127005875298467) (lf 1646665) (lf 16175145161) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb125a3c45508ae09725a2c6690d0d2d0e1a38b41845e0c2a59fc6610df52cf633486fa9677112c22a8686967319042db4b378bee1a2a59ac6650d091cee041873b10621d82599c6411635085610a841c966319ac37d479788d211942cb44c787ee131a1bdc37b0f2e020a3a0c81b0e812cbe286830c965b01c40ae4b178c8e1a1a589cb13162d0fae1e183ea96570cf41c283b8965317a43328688964f06241dc4b2580be02ba591c6610c6e1a1a148ca4f011a0a441dc4b2187ee12fa58fc18301792c7607d84c29637079c2db4b19891e128a58bc6890d161154305843a8e9f142c25f4389889e112c20d438787120e1c046472b8e9e1cac1614b158ad212fa589c3c3078a106a14ac2a705290e761cd839d011915562188554960b2c142d94b1188d611943444b0f867e0c32586c3ed1617123c25b4b0983f619bc2e64b078d261a445734b05878e1092581c60f04712c060ef822b04ad2bfe0ef81f70456073a57ec1fb0cce173257dc2b106420b2257cc6650bd2173257bc071035a059a57ac9290e1a24ba38cc8310e3200023d3c82d0f4d2bce17e888695e303cc08b4aef8cca172a576c2af01922b8a575c9930d862422574c4e509852b9e16289fb09452b9619689348f8b1f142144ae3858a1df40894ae189b6034456fc11b15bb1df41624adb85620c5c1624ad9855e0b6a56bc20705c51d3e34c869d0dce1d3c2d74ad5891e133c1e684a515a728bc2d64ad18b42168c4e54acf8a42128a3cdc363056e0ecc3cd883e959b1a5c2514acb855e2a8a564c0ef01d6275a563c2af058d278e19089e293d30f344f44ac5858e2b0e34f84a294df1b9c53784a2907f03cc36182d88fff0a84148808c8e9f20fc3ff47338e661d3a39ec73d01052b063be811a957f166c2df4abd93aa0b220a0c0b9028127f60c081408f7f1efc21447d193fa1f424f4c59b0b5920862cd848f0d7e12944f487cf108a20822bec57d022916d61e685df0b692aee26d819d02291d3605d874c9573034c55bc52315612ad62d8869b09492ac626c8ab095670f345124ab1879a12a2557c3570ddd2ab606884a495570aa434547c18fce1c8e21487230f811dfe03c82608e9b05f40a0472f8ff21d32395c77f0f021cac397883d0ffe1b9c34a85ae84bf0d24117825e93f306a44fc4aa9807a00fc16d4aa781a20b2a3edc8450fb52a961bf830c95470cdc161437d81060df43cbc74110361e5a550c17b0152023254fc5690df12a762e48216953718d43414a998cbe172a54bc563097d2a5614b808c952707f42e84a918cca1be2547c5ff0d152a36156829901192a2e241808c95130e2c37e47bb815209d4046471b8e361eec2144a8785620c5c1614a858b3616ba541c2d905ae03d40f881ef13ad2a061fe85f107f129fe0c0850f0af129f624784b494f7103404d840894f3034426e82c50d3e129253bc6d5060929d60388a6a94e727541614a718cd20a5c3444a6f907a1f4e41787d294db1af41bb82d894d70e440468393825a0e4c1864391844e0e42534c4910a32129a533c3f709911d763de842887230e4418547318e621d7218cc319122d28f618b8a3c94cb0e5c1cc808c94c715a437e4a6184560c4252fc3a1061929762ff8a4294630e045184a45861a0c440bc8a4494b70a3c0464a598d5e26da52bc3970615295638889b694a711cc2cc4a5188fe13d42cc4a4f871a0e3c0464a4d93f61292525c329065a231a524c3610619291e4fd82c8948b09e40464a43853e19143454a418b2216640bd81bc947f199437d47af90361eba51ec363076528ee1fb84c48eb71f4c417875a907f207c41f4a398d4624ca51bc015146b0f0c1e28420946727542d84a3187060232517c7ff103e1f52516c70d136d28ae139817901191d7e399875e8eeb207c3ba4295852a02323fec83b0ff928a6211842108920faa513c3390a4e0532512c48f0949288e2b484c294430ce429686e6943f0fdc2e84a1d88a21a2a3a3c7470ea720cc3a947738efe20bc3b94a1b94360a6c14f892e943722e415488c285830cac50d82c113861e7250dc32b07651db6419876c927324e400a4a1988fe108a50bc2fd05ee24c250ac86312c60232509c2a90d0913de27b84eb131d28461548688941f060409e4a0d822a1e1e3c388450e91282e04184290e7a20cc3de4a0981d202f23fbc7f90fed202641788088f1f1ccc3c74a07823e0c1a421c845108528162f285cc940705f405d8106911b0bf44464a0182fe14423c2c7330f0927fe08b877d8efa27f641d874a93f71f5c3c149f9836e02324fbc8210d4127d604180530e7620c439a474580e20982394c0830e521d124f9c33713e3076416149ef839a08024f6c1ab037602324f5c6130dcd27a624786a089db13b44aa49e785621b9c16289e5938e20f23ebc7310fad278e15882c493c317f434549df809602ba4eec26104ba072c11d4839907620e24edc4850b29201642288048f371e6c4ecc8450f0d275e00080830e3a20cc39e472180021c7e390871e93ab1e044e9c81f0ffd274615782c48f431ccc3d049cf90761f424e6c08701120e7a4e5c0010852272638f882d0f7d155621c8554938f1cac3bf49c5890a0aac344472780021ca439349c390761df24e0c29f0d091dde041828d0e7620c43bb49bf8366069c04649bd8dee1a1a21bc4370029) (q (ReplayFast.packedGroup 6 0x73a5efc2b905761c7258bc2a508fa2c5a5eec395167d2f6e32985be97b30a8c1a883b897af12945eac7d1022d2f4e23f84f30b312f4618380b3179f0c141838605024e1d643e24bcd8f9a1e325e5c103147528962688a2497931edc3ea4bc789a22c625e2c1210316052a5e1c4db159d1d161ba83730e490a86150874488c7124c252426784ce118a5d4c2b701de2ea25e0c6610df12efe3df859f0e412ef618d8321119d18be3178429102d2eee3a981268f8321e44a78a0a8a631f042984bb982d60c1a5dbcaa910ad2ed65bc8b9314152ece027811a9763066c3924baf8ad216525d6c6970dae1b645cb87c4975701e422d4ba986ea0b622d5c6210c2a16ac3e2872709260314252496392e2004c0048011103d20ae4b1882a974f11e42ca40158c8a192c4b480130012004400a4ba588fe16525d1c2b116352e861b086fa973f2e3c2518b9d972e1f9a5cdc03d0076046241dc7c50e361c9c3d182bd10760f62221c44309512e663ae8b978946110425247e78e461f9c2994b958e3a1da25c9c3bf077612925c8c18d02e204525c7c4910a02128a5c6c0d115b52e2e39d81a297130efc1e089f6970f12941ea871c970b02e40724b838c2a16742d74b8189221454251407580ea27725bfc6bb131d20ae004882a8283059c0a0816296fb07ac5acc0e905c5248e4918b5896f713741e687d713a62ad25bcc03d0076045a5b0c7ad11160fc416385bf0f961e0246cc8d916c12dde074811691ef02dc084481391ee004c004801110252dd624784db157612d45b9c7db0e912dc61e685b08afb03cc24784db0ef61e0c3ed872f0fae15f25b7c0e905a915f6412857d09452db62f685cc96d71aac4d24b6982fe061c2884b6786a62d9632286ee961f00245874b63923a0b1a461c21f0b46072245ec4e516b9119e45e88c30c8600242334b618026004400487f896b3004c00880091015036606f80d910292c6e06882c484a701c403c84890d12094c34144678022004c2334b138bce1732415c01310552c4641f882506c2155c37e4b0f8026004440a4afd8d461aa44744ad1879e12a2536c78d0f9a12da535c6bd05ad27be33585ca93af0d1c038825692a324fc4b3886913ad25362428598929312143454945868e1d124a0c7290fe124f61f180370c9a098249cc2af10660b1448ec9c30f1123c62b1851091a70e5418948bb84a2093401c437f826a0dfa445c2b3056a1c82437c82f0619218e1ca830a90a3015405748458b3a27da41dc59f13ed20d6286831090670abc16c4831855e0b5a417c13b086920b64b1822b045e0024415c0110fdd20a6491822f0012248c115822f0022202a413c34714d520963618afc802b21bc00a482390d6208a40fc877103d206e427881a902b21cc40a481390b2204a405c85f10151fe642a87f88fdf218c49c47e190ce1fba3ccc87b0fc1119e42887988877119c53643c580920f121fec04713dd0fee23383fc87f3119c1fc43f588ce0fea1dec45f07790fce22f83f287e3117c1f843bd877a0fd21f9c3bd07e50fc61de83f08027004c21d4009801210ea008c011087500564a280149047250400a481f929a005240dc88b002920564a48014902723c400a480b923a00523fcc8d300291fbe49e80148fc3254400a47999176005221ac43500290f161e28014885b10b400a43c3878600523acc7990eb11ce63cc873888531fbc21440838fde020a000c7ef00011ea640d87a88d8b20b43624499905a12623d6c82d0f591d76419875c8e3b20cc38e47a590661e923b3c8310ecd1d4641887508f8720bc3e1476390761d8a3c9c83b0f251f363fc87e08f731fe43dc4025903e00923e5c81f10151ede40f87b68e8721143a141c9908a072236dc8350db51b1641586c48d43209c35047c990521a823e1c8250d411d8e41186a08c13205430447439026182224cc7c909311cfe3e684988e5b1f2c24c44298f8610a20e4c7630391020e3a180828e4b1cfc04140258e5a0092000c72500012a0e35f8a8295932c44589465b807a2b22231c4630cb529d61e08ad0946b0d1c53a4a29946a28a24fac03b13e92bf62688b5886ff0dfc5874a818bca2c6a12fc63b04bd29b61e28a808cbb0adc53641f3807e07ca24cc3bf09311586231865c87b30eec1ec455f88c215822aec4610ab911c6230855e87af0eec1eb40538076014a028c03b00a10fd602083f487e701041f943f180820fc222ec45d08e103e601e80f8954317ac57e47bb88d61eea1f2c4691541018e1e183e48087010c031448b88ca122a244c46509111236232848c890f11942434109808a0422083c045020d042e022810a93df09dc4f7467188d619c2100c047040115e6234857887cf0f0c1f343e987860fa2339c46b0ce519d623586748aef11a42bb43fd878a0ff21fcc3c507f119de235867687f70f141fd4b0384f62c0a53fc46914fd280e0228a0296bf12040464b5d8ad2164a5adc3f70b952d6624780f30969272600089c916b11d063a0808296b314645ac471d8e3a00025acc52908512d5e116825896ab0c1c5a9c77b0f2321143c84a2b815228aa52dc29d14b52d4641e86e6969f15a423f84e30b2127de42289f6969b0a94149808c903308ac18547bd845a073a38fc12700021c7c3aa465b8852196c3de883310312d2e140808c9693142c37e4ac39586) (ReplayFast.packedGroup 6 0x29fc52f830d030e15e2138c5e70b9a1a14129827107ca2d340c0815c997f0c5457e86a71306325445785e705fa0be41768aa1113e24cc483831706520abc48688c7053e32ec16381d115de297c4b18cbd845e18dc32f861094bf04d42b7857114bd32ee157819d09b20f344b7894b0ef61e0c3c089d90e5e1f5c4e98abb18de046c252804b009e1a4465d81d103aa085c32d81eb06d20b5a65dc4d9079a129434d85b30c261a143858665137532560698ab70fb21e1462082f918c931064e882ed120d304629180d3091e13345734b9f826a14422aac0890aa92e4e5c98b9e927b032c60843e187c224f2208c4d90821244e14f89128277002c09d4047808e01242e7483b877620ea2aac0490aa92e7e2308b9e90df01244374c2989aa310249ec03112790f2e1dd83ca8823177c2084bed8d8630a25afc0d517d91e5e3cb8b5e98571afc6154c5589ae3252623c3bb18a92f260038bc895830cac5604bfb868e2fea5f1c3bf17c519f62ee867c8f8325cc3e04c39899e30e2577c647188d2b3e26d8ace91870af446149e98bb627a2233c5e715dd0a861a882a0802b00542334c4d8bd2313200ac63b00292c3e4b68b0e985f0124617443b809210ea1fdc04907f50fd602483f4995f25d40048cae96c70abc0688b6305b51f2641f878f0f9130462968c10997309e41d04cb7844e0c2a65ac22f062132ce18b83631271302e07984d5181532c61e881db0b612b7626b8adc995f25d400980110f31321638886a31375155633883f50902165c2c881b30aa921be332848507ea165c2c880a9159109262cd85db0b5d091e1ab863b0ddd00a60378005006e00a41248247049a0c34057845b02a604f209dc13b001e001421c886f190a0c42656c5dd07de30ae3ed8805185612da655c0d119530f342524419899210642614a1f83fa17c450f4ca78bca17421fcc04907f132961aa8ca38a9e1bba650c1d90c4631f264fc1f70b99327614287408e8708843a14b718bb6166c5b84c9b868e04c40b243cb87960f444e54c958b36176c1e68c39192a16c264cc6a31365266638889988d4312dc3e686a08c1319541108608992f123c29680cb14dd10461e6846f08222ac22c5c58b0b1202ba64ac7cd10012af631181d9157a31f2649c3610df9324619b81d90591323e29c8510991b0fbc2044c8b853a2512639c1d30e4102ee05d8c72991328741f54c8788a20faa642c2790471320e30984830d15320642d86cf0dcd31fe1c68b3c98fb166c2ec85ae98f7184c3454c798c1619da63bc4d1124d31d635387578d52236a3a0c7410eae282c09386d7060d31ce0be810898e3173420c85d498df0334026811a84471efc111872498db159437e402b80560faa635c52d178d31a638887131365319e06980c91121319619c832b1265318e2898ae698c30ac43678b551545317e4b686430c6a2c3a2e9c5f107ee174a62ec27904fa073a62dc323060d31660088013078a1f842b484c9097e139c0834b578c6e2d5a62bc4a50d3616b25dfc59d177d315638c87a307ad314e337838d0df531460ea8720989f199454f4b4b83622d2a626c65f16b5312e32f85cc9893197c3424c47853e1dfa61ac361164d2d2e0d2808c922b11fc34449138c82079c540826100621ac4229806292232ca4545890f8cca1be40c386fa921b216c48a48cd8bfe1a22442c05f083d216e351891718921a8c48b885b186a311a42dc919188e1a8c48b87111226243c1d2888505da23b4486885b0d5223341578b1b0ef627643ed8b11122213942b486fd0df2130c4e68183169527fe26880f3055e03444ff8b1a98931c14623c2f912153116399811898871fa42384c4181e60abc5678c1b05b52fa64ec880505b6170c07483ed09891f7e36080f309ae0fbc3ef84b70d3e1a6c16d8be90b851f7e36087e30fbe1e3c3e582db0d3a170a61fc1830df930f616d8c3b8d3e12da61cc6c101e60fbc5854c37818a033c38e488585fa2212604c5571811243e353890e958303240c9837195820b2a1b7c36f06e2282a567c48f01a22b3a5e4c1e500ee098412b860d047510465e48410957f176435c8657157d30d63548c06986719942ea4a0d941a20ca618c4c5097e061405b8106985f0fec27483f4985b123c2584c2b8d3616fa614c0f309aa20fc34f84b4984f1a6c2d942758d161a0c13a867695bb2b7408a4c258fa22aea073c9fb1561038e071800501cd308e16d8787022d308624784a30962307e4e787dc983b1f343c14c1b8fae1e3260cc0d11271305e51784a0982b07641654c138d2e2ab2608c19309461f4408a4c0f93ee1dea606c4b516e60452605c195022930265ed86f8980b136c6024c07865a0c6c4664c05855e03445678c0393f60b12600c19d15c12ffe13e827f0df52fde13b8bf6804703345f6811b0e96270c4e782c700462ab25fec1db058d2fb600d801d17d92fee5fc8819103d2fe6098830c979b20fc5e6882497e71af40698bf297ef073411c4a9585562a522d5c1d503b616aa5fac4dd0196064c195811514f21d2a5f9c32b06da24e25f8c2af06da0b625f7c4e5162919f61e6859b09ba1afc1f78ad5144a1f3c3ea88050f6e16fc33e840894f3270c4e78a7897db29341634beb88fe10925f4c7cb0f152f9e2a08be588f216625afc5930b3215b45af4be3892a125c4e54be1846a))) (q (q (ReplayFast.packedGroup 6 0x14001807712d234244914d0d8856095440586a500162fe4098831114ca08bc414829d128a15bc548864c9a172bbc6344d098ade1bf437c839914ca041c14e8055153a13224b4c66b045e25a42e648199032241a683ccff065a340a682c8ef0d8224b2681c8ef0d86249a680c227074133fe48386c3132133e65258933066e22e202bc05707ba11dc2124cf798ca22bc19688a695cb2b944dd4cf189ba33e458d4a938e0626da51ac0d115751ae667886bd120a0b9c4988cfb085633dc67886bd120a0b9c49886b913561aec4c78a1f12ba043415f86910d1e1a4c35686ab1302269406884dd19560f343ec87d50f0a274c58d82c715b60c54194832b03a2243446288ad15fe152451a85d7042616b4309894504c2209c03b800b102928d6215839103fa2a4c0248a35104e26fc14e816302ce085c05c802701c933f6385899a99f71c144db4cf993f632aa67bc6bd19e2266c48282e719eb1c2c4984cf38a76152c5874cf18d7a0bb417c88ef0d461c144834ad389ba2b4a677c4db09ba255a676c69109ba331a569ccab079a2b4a675c539173d1d1e4fd8b1a81f302cc093874701f133a63098ce31219339e4db899d09ca2642672c253136525d626e895c92db260c457854d0a7a258a081c42b008a040c413881503ca2512219c6ad136d10ae4b6842b086511ae1e3841e88d3030c0668726885711a4235842b12e91d960798c1888571c0421541dd80021d940ee4969840a095a232c3ef096107262cf81c8885725b4215896908ca11ac2fe868299c715241a586ee99bb08241714bf183ca2fc2535c2b714d525c607484c8885725a4215829f19b910ae4b6842b08671a8c4b8442b886610ac36e86a50ca1338637883a08ee71dcc1204cdf857603ac16d4cdd92da119423585fd0d1125d637c897499b70ca41578a73994207645394cd9855e0b0a66bc16f02290b7616e869305a9296e4e787fd18ad1df63be811484ab0d1c115825514b604b41884cd5891e03cc25b4cd38d3a1a3c16b4cd181a22272667c2af1209206619688ee84ab0d1c12a881894b7003452d8b00999b097412b861303a216ba665c9a51362187c4db4c5d91de2986157883e84ab08ac0068a61068e01e4038801314622994188817f104e0e8462e828104aa1842535c37714d533263be82ca94c30d1c09a8a6085230d440b180710521331e06884a2998b0e041874cc38d1211343424c61864a07646304cc18c6619843434cbf8a422bea65dc13502c532e629084a8992b0aa41dc4c418c6a1bba609c27b061d2fc603b826084670e04119830a87cb0f944834ac5939e2b1257dc3370c520764545c6cf15f627943734a7f841e1a123c3c22704ad1cee09a830c8c1b183418543e58d462412138c56909ce164a0d0c73b0341098e3c382d884a717f417682f904e21a9c4c18afd04a624cc48380e910ee25c417e889f14060f9418a8c65062e0ca4457890d118e0c34188829f030609e4345868904c6041c046824d04a2199405b815d07fa029410b43e581a231043bd878313b21cbc4a58abb137626745318a9f06c2199460c86c1135909c6353898315fa094c074887712e209c446382fd05f20bb444f8933120e03441948c410ef61e0c4ec872f12962aec4dd899d0ad20f945f74271853e1a9c4c18afd04a603a443b897104e212fc1f289bb04c605f40c1810501fa241c44f86bd01a20be44998bf3196622bc4868a5f868e0c324a5c6bd17e10f9637e86f9030619943348a8b07e909c63538afd04a609c42b7894b05de11f4342866112c509c60c2898304c726ec07482fd05f20bb444f8a031266241c068836d0d7a32cc60c890d062a0c3465c831084a7094c35286a70bf6269c4c18afd09860bf444f82f912660f94236847f090611d44ce8263118e0a7c138894b90ee25c42ba856f011a0bbc334868484c70be4499819d09b60bb448382af01a2155c43b896f10ea25c44a581d906520b1c52f8c010f061e044dd872f0fae1fdc3ba85750ade2aec5c08583152a02344b180ef0a3e098c33486030d0a282c3098287012209121f2c4c310ee25c41f28a950ad615d453f899c87cb094c35389830d4a269c2fd8afd098a0fb451d89ad05fa227c06882ed120e0abc26183e5118e076416389c70f3e1e044e987830e5e1dec40282f912660ca4360859b12de252c34586890c26182c32886530b66115422885c707aa10940f781f1009630044ce856917a626ec0c4836d02260ecc143865a87cb0be4499829f0d160bbc2b1856f133a09c638589ba84a713144af83f50d4a269c261855704a615a42b58563137609c457e85e710ee25c417c8aa1152a24cc0468329090a231c177868a84e31a9c4c183cd15fa179c43b897105fa0be41768aa1113e24cc483808d09ba034453c86bd06da271462088470ca61e0c37a87d71825094e353898315fa1a944d3899d04a609c41f2866514ff26ec52fc2f90e1624ca1f2c6a5134e231c0ec895f0bce26742e682fd05f20bb4102889f1266241c0688cbb154d09c64af899d04e2034417e889e85df191c31b896284e3179c62082fd05f20bb414f889f126632ec483425392be1a944d385e715fa1a9c4c1899d192a22bc43b8971062a32fc05f80d1113e0bec1778933062e0ca448688c7197a0f9412982710c8e258c2858579826a05921f2c6650cce) (ReplayFast.packedGroup 6 0x27643eb89b7115a34441aa895d18a60b9c2f889050d86263c1fb89ef0ba211dc0f586fd09920d845b742918206011c68b82d5130203444cd84db10e61a443498315052226dc63d8bc306420cdc45687d9121a23143c2838515fe2fe414d82c7102a074403b8257044e2d2c5954291808e345c16a898101a2266c26d810305ce2414361898f062a34dc4d28873021a1a4434786930522257468883cd0fb21f543e9878513a61fd416381d103b2231414d846f070a293c486831f115a0a8430986450b5a177c4d8446f98a621cc51f86fd077226c42ab8189169611bc45685230b050a46629831510e60afc2f883f713de11dc37e838f070a293c14a890d063e0c7445688c5169634645e4807105222e140b3447790e615d42b7808d161e017c23b841f08a2113c3774103808e345c4cd82d5130224c408182bf1a7f043417f4d198a7e153c5874103808e1c444db8d37134a21cc08686910d26040c58d87830fae34444ae8713136228fc4878a9507362442081c1fd10e60c541958329062e346445688c5121a0e545a08aff104e34b4186829d020604d43258b0e9a6f011c06884db10e61a4434985e5161234dc49886ab136e31ec29088ad15ce2d2c69ec321066e2434462829b165534de02387111a631aac4db4d2b8e2626c216acd2b008e0b544d586c11a612cd631f8b0e8a2f263c35f89aa85ab34dc6958d17008e1a3c346869312d621c44cd86ad136e0b9c4828b210d62269469e82a90bd6199459a8cc30df61be45ad85cd0c260d841c2856f12ba07ac4868b0f0c0618dc46281d913e61dec3c089c713b21e444e9883d05aa0c142d986e701d6087c28b83ca9a7b011c3568d3b136d2c86439831506720c8419b88ad121a23141c28aff17f20a6c40a80e103ca01dc12b822f044e2d2c59081669a771c344d84d398ade317a69bcd2b1a6b011c699c98f0d8634c617389049a5f27542d9444188821022696c39505c534ae023893113361c4402384329a431c4c4984d1f86960c3268cc315062e24341ca830d01760b8a68bc0470d7226e25d7c569175e11ec68ac511161d294e2a084ef14a531ee348869318f533fe271859699e30fdc58a4c8b8012004400987e098f714b419c8ae690470044004801310450f0e008801307852c8629e854d161d155623f855495eb138c5904aeb88f22c3a4d0c98113560fd435f8959931e15a427084be8f7715143a3c537161d155633285e90d0510ae32184750d05011e17c86c7008e15541fa86a70d4a1a443498c8b08561d1c5f78d1712b2347c4d0832d19e11d1e2158555008e1d1c1768d048e8f0cb438887468857322c023855507ea1a9c35286a30d22269c21589331306257c5f784c51a22267407487d90e6628d22aac0470d4e1a34349860115d613a40248c8b19fe15541768d191a0a1c441968b1b138e20f4690847f153e298c2b485910b2e144c0bc87bb18f61b9a2aacaeb09d2322c02480470d4e1a8c57a8bef14c615a42aa4af599fe2bd4689c70f133133fe02386a305da346a645c0470d7226bc36082ed12112bae02382ed1a190126022804909892b4e1ce86fd0df615d44b4c6690119155657486f903060a042aa808c808f0be40234819937624d438789b4808f17bc57586a70d4a1a8c08686910d8e0bb467f8b091a0620643328253121e173454f80470df62a541cf8203198625a43a38711191525a618a8cf7065a0cdc4b488b89033043435286a715d617bc36382ed1a061a44349881915a624944958cf1123d2b4e56986a70d4a1a443498d0f16361e0c3eb870f134634444ad4d0f8e1e25fa645c925180a23ba3a3c6a70d4a1d1c4ab4ad38d4e1a9435186910d26269c4c18cf112bd206608686a50d4e2bac2f786c705da340c348868f10320cb4492892b125e247c30f85df15a5206635182ed103233dc08686a50d4e2bac2f786c71a0633fc348868f10ee269c49989831366257c18b8a4b01a2177c68883cd121a1f643ea878513a62b1c2d681d10c26343c5318c8b14c9343e35189331a0f31a44ce4d0387ee28ec2e884bf030a041c1038005145133fe36385ef15d61a9c35286a30d721a4434989bb1352261449a8ae50e222c6c4cf87830fae34443878961136a0fdc23f85d1040e108a575c5ef0d4e1a9435186b90d221a4c17682f91a0e33fc6818d1315d62c246948b1b0f061f5c6888d150e1e343c3328af9008e08144884797937e1e5a694c9770d8623e2517c9e9145e3442693c9fb1a211d1e348869312f21d1c4bc8d11132934964cf85491161348e05d830c9a43265c36088fc9a3f25f435f89769a3b19942e64d1b935a1b044834d1991f21b044be4d1189ba32aa686cd0d1a21345e49386bf125925664ac86bf12a9345647986c312a9344e47f86c3131126864c486bf134134363608d0c9a232404361898a9a1f240c361898c885710ac4c84d0d8d7e23ea215c6bf13590a562158294852310ac14842558856095262cc42b18b124462158910969710ac5a54a9588562a52004c42b0011004621580108fff10ac3ff40138856004a1c3c42b070d28ae2158a2a873b10ac1ce4a6588562992527c42b149d2d362158b4c951b10ac54649f9885627e24f6c42b13d929162158a44904f10ac4134a31885628c2046c42b011926fe21589be9a1305bc1be4969885617bc17c82ed1a1a)) (q (ReplayFast.packedGroup 6 0x1ae402386a3113e1c4444a85690df2199407c46b9808e0bf444186c311251a4e0048c588003000440e46918e22266a347c0dd01ae205228bc1d91349145634180ad0d0911de2a08b0e83ff07fc2e8446f8a261662123c223048e26e435e8904848f011c17e824687371c3c481424791421af44414223808e0bb4105c2eb113903e6387889a808f082c07c80470d7226e41118517135615a43608a891209088e10580f90d72011c4dc810d0d221a4c111898101a234cc362895d09ba091c4d28d110fb21e1458d839b136e34f463d81b511590e6e18a89b90ad221cc15f86f914c6314c3358665070a293c4868477063e22b2123c0470446260407c86b91372082c69985690d8a2574439868d0d26179458489ed0d5626dc69e8b1b0ef61e0c3c887d719da144c37c866b0dfa0d841c28a4f121a281c5d74223841603e435c8047137221cc08686931a6a1ab42b484e1136e12fc59083f712ba1ac45448247115a032416282230bd619944e28a4f0dfd088e4d289b71362332c2ef8222848f13840da854316b9088e2b484e109861a3c3468781138e274c41e85ad0dce0f1c28984ab16ba02dc0d58106841703e435c8047044626e428b8569048e1a4434686931262082c4d2839b136e11bc4c08b1b0f06271c3eb883d1a221c3c4ae89b109c617fc23f85910a261b9c30986290d160a7c462446f88de0e6c023822313561b04482893110e603e435c89b90a2e15a424d84e1134212fc2618515020a19a42ff847f011a21bc29a859088df011c1cd89b70416269411189ab0d822414498887301f21ae44dc85170ad2091c34886930fca260458d87830fae3444387895d136217fc23747e58736011c11189ab0d822414498887301f21ae44dc85170ad2126c27089a10986041428a8a950bfe245228ac047096626da1cdc0470416269411189ab0d822414498887310e2251c4b580f90d7226e428b8569048e1a4434686930d5a298c4c08361072a0e6c1ce80d116362434047877b0f06271c3c887310fae1e7c18383051a22257427184810b2e16440c489bf0a26151429b83b3115a129c5878265178a04941e986031415082e023822313561b04482887301f21ae44dc85170ad2091c34986ab136e1454358898101a22c6c3c189c70fae20f43f289b10cc219a4105895d09ba33b463d8513115a26fc4ed8595073a11e43facc6d161d082e2fb86910d1a138c23f85910a26129c37383c70c2616dc5f5820b0d151f9602387f51261145602386ab136e088c4d586c1120a24c443980f90d7226e428b85690e1e26c42fb846f8dfe27141ce42238a2a1ae402382231372091c07c8693126224144c08b1b0f061f5c3f289a50bca11bc2e6866513621fd63878d308fcb011c48286c3131e1ae44dc86911a222574362c4e319e111be0f5869316361dec4ec80f9008e1b0c4c7846f0b9215a4649897105b9145635c8047137224c435689b70a2a011c11189050d861ae44dc80f9153e263a237ca9f01f110ee2ea843b0b99088e68b8223008e24c402389b708de03e402385338e1e313c4d8446f808e07f44db846f07f214cc2f584b28a67011c4db85cf0a2b1994259c70f136111be07c80470e1e17c443989b10cca11fc48789c508b729c4046422381f2345c36e82cf0b72091c2bd80470d721a44346869312d6251c438887308b612b43568a63143e1b144c08361072a0e744ae87e501a22c6c486808f09ba1dec3c18b070f221f5c1828307172e141411181210a65116e023893110e603e468b81fd048e1a443468693131e1ab44c080d109a22c6c583877b0f06271c28987910fae1e7c55683c708de0d841ca839d121a0c1c08f85150be2017c240842515f212cc2e689b10dee1654288818901422c3c1d9845b0c960a244624515808e1a444ae83f91a22329c4d244b38cd631c2237c691008e263c1238d170d5a2604268869316361e0c3eb8aad078e1dec3ed887301f207f437e86fb18da155c2b6866b0cde2c3c04686ab08f626941e6895d0be2017c20f83ed16b212ca148c63b161d091e07c846f0522341419682471a350a4635c8047052226e2237c04708de24c419689b688df11bc07c82478d72011c4dc8931120a0cac19483170d8622b4462890d131e15241238ce30ad2192c5cf8b0e88df011c35c846f05222b9216ac2bf05aa2ef4196890a85ab0b54499429192620cb4148446f81f2011c35c86dd052211ba23bc549137e1bbc355859508f602b4051864f02ce058c5e48b8485230a44498446f862a15ec43d893506560ca418b88b11a4a232448c8aff104e06cc14e807102c604d4098879903ca214412f847b195d0b5618b891682072494196898281f3011c08189ab0d82241407c82a185ce24c207cc047020626ac36089050a2e12b468b82d5130203444cd84db0d1a1a4c388829116362c1c3bd87830a4614543c8872f146a0a841b08395121a0c1c0b580f88543011c4cd82d513021a4c68b810313561b04482871105222c6c3c1872f146a03a428b810d05420fd427e84c48543011c38889b710e61c4c4d88ad30556120c2ff86fd1a721a2a148c9b710e60c541958329062e22b4462890d072a2d0412a882717f20c3414e8815026a0794587864b1289040e0238d1705aa2604068899b09b61a443498d37134a040c1488b1b160e1dec3c185210a46) (ReplayFast.packedGroup 6 0xe9450f89810e1226c46998d630f0e1e044e989a50b662a1c6744d339abe33ea58cc8730cbe199c4fc87bb0b312abe65e83491aa61d1e3a386ee8417357c4d287091362352447386f1074a227450f88730b72166c38289b7041624146b18d65155e01842ff847f17d6290c1e388c503b233643bd878113b2274c4a585b301d2184c34182750862198c1f589f91a660472557c6f11abe3524473889d13021c244d885b90b3635941d28a1f1ac625741fa8d39079a2c645e4898f03b223143228d690ef627440698aaf115935a66af8d4911ce27644a580e90989359e1a486ee9acb0e9450f8d63130213d4273895d131e34e458c4d63862e0ca4195890d118a22b43228ce296330f345e48ab303b2034c46288ad0c8a2aba105cd5f04152a1e36a8b188f0f2a1c165890d017e034c45681af19c61e1c62f4d5f85fa357a6b0c7051305357e6a48881008e2224448c6a71121356e2a6853d1721352615f8d491ab6357635a89809ab70afc6ad4d499a921af46ad88e705cb0b944824d5b8d462fce3548bf29ab314e45874d4d8c4e16b26a4c88911ce1abc67d4d4783fa0b8a131c263171d351627183f499cf158c67a468f8d1e339a6a0c2b70daa35345354d0381a60cac4e84ced8d5e239a590c34b0692228a57fc5f11a0500a621780288c2f176c59046098c2e1822266c4cd15fd156626685589773112c22686ee96c3011c5b042b380760aca014c08700512a0e5dc8a828da31b2436847c98d861f2258cc047163132b61a38d4896bb1afc5ae4bbf87822efa584c347161130a635f8cac8c131b5c3044a0d808e283249cc6c318511aee023893888c70d1c6a342b5856a118a2acc6bb0ab11d9636187649967011c6594b63808e2d8a545c321151530660238c1898f70d1c6a24c078696301a60bc34918f5119635f846496b3017c5ac4b91868e305a419c047106520c6023883095130e9454442ef8c8a0bba1f3c45307cd031e06382b505892e3e0c980cb02291b4e5c88b8f17691b4636886d3173b1a5c5ce4ce782ce01dc40a48898d4a22225f9c70511d1222635188889567133c4e889fb156522264448705134d22266768d4105fa15ec382889f19ce123c2688afd01a20bb4483836d055e2224079883f179a1f245f987890b3a3562644c21100b63222444c2af06da22245e64761824e1d443b04d59939e2e4a444c2af01a21344079883f17e61e244e788889a6306346984d57855e2c6a6aac4cf1565354e2a2864b0ddd2abe2a48aae99cf15ec67382531321354629c8ac89a9f0c240ae4bb1831a2ec26a6c305038a07ca6a5c9bf02c5352612a816702c201dc09887f89a8f04c40b08d458a72151c60b4d438d121a2c31a86769a831c1438489b29a7b0fec50c4d39935634de2ed8b6a943317fc50c4465891e133c2324d3581720c4a699c027006a2faa698c19b0e79349627485fb0849348615b890c9a3700c40314d17918a03644564b478c821a2a06cc25501b12cee2fb89a493bb2d1c22b8b3b04f62772682cb0b16e6045a5cecb9d159933d629f8b9e8f8f1ce43e34cf185da23ba676cca70e161c144ce4cbb8096085a655c49313ed329e3518cfc990b1244249812698f718ec1178258980f14fc65d43d387a612a2562c9c315890ace34f82b3056a32ac38e873700a52c1e15a8b0691131a5c3688b92877f0efc1dd8937155a222250fcb2b143e24d4601cc85133d118e0638c0308c52f265198cd896572f24595899d0e0a24a2595c6a316551cfe393873e82a305441894bc9980e1c2c5e44c7184aa202a62cc6a9119d301e3518cf4838307040f94a4d81aa0f545268834963b03541ea883513f612a2583c0c7180d20d606a8bfc88c7031c231478786962c1a2a8c28f0f0d092e0ae816100f2092c41a8550918f142c58e413d861604f418848b7918e0c6c45b4c538f9e12825b2c35716c904f60bf813c81fb03f42604c17826232d40084c0789262b9a5e8c07704bd2f263818932977b034c4e84bb9807a00fc16e43e780620f9a5d7c17907412c1e09a8b0696ff13344c04b6f8d4e25e25aeca7d09720fbc4a94b598bfe2d6258cc2b116312d66241842296970a740464b2d8d4a24aa595ccf513352c862cd83cd182e16c258ccc0f150d2b0e4e189cf1585010601e804109712c260058131165a0232583c53f02c12bfe29180d3163115662ac8c2c95f300f40208b0b10c9292e52588e9066222ca544cc0705aa23a250fc99b12621c2c4dc4a0783fa17ac2e849ef81ae037440f49ed97722f424e0c18102f605724d0cb7f137125c6332843a881b04c405e4051881a29ec028453380e6059a156c30b061a089c096808c84e3120c59442478d5a260207cc0d3115902b6156868a808f03e40568047044722741d28a1681f30be4056c0f904462414361898f0d8226ac4988047113a091c056899b04e214cc4db42718ad221cc37c866b0cde27e43dd8270815b03e449880ad14a9245e2f589c0910723143238637161d21be3888930904f18fc3198b0e8fcb15bc37c40ad81f2088c48286c3131e1b044d58873048e1f944d88665121e1be42b78c5f104e1734341868517fe02b4046482781f2088c48286c10bd626aa3f2c0f91a411b1668c88ac8d7307a40f0881481f3088c02380f905fa220c360889881f3011c07c8a17110d03e6111824705fa)))) (q (q (ReplayFast.packedGroup 6 0x87e05f80d1114a32b445941f5857a087c53b41cf83ea073a384c48510a11b4e64d807917210ec619983b0863322dc19883188da3114c68d469d8562303c4f1458581aa075c16544778e42222c0e98aa287630cac474436797be1d8a00acb2118821bbc32280150e76228a133c2d705b207c40f7865a820b1a742d940f988ee1ab423b86ab020a2fcc07c810d074a352417f41ff8996138c13180f3131d04165f989810e1226c423b896b128e099c07c83b1020a35244738047194e03446b1857b08fe0db4553877b0f06271c42187d70f3e07fc45685490b3216440c4855707660a0c1b385ff18be1a242b18653131e1bd426886d083ff03e45f989811a92239c23b8ca70e1226c46b1826708fe0db455389c70f3e1e044e987830e5e034408283b1134a064c1d98585131e07fc4d586d3022603a423f836718be158c26146d38b36012c1b386130bfe2c122c2c0f909a21f9a1b3c283151d04165f989810e1226c423b826701f235244738ca708fe0db40828d63154d041607c826717e611dc4c0870913620ec41b08367121a352447386f1194e034423f836d0b0a22b43798193134a21cc3c187810e5e274c38584d1131e07fc36989ab01d204142cd8113009617fc54a84250d160f1c30985b28e171e0c3eb872f0ef61f6c1b6898111ce03440238ac1171e012c07486d3131e289461683c707da1072369c1ff05c608240fc82051a850ec65f98981134a1c244d8847712d621c44a3826707fe03e437884cb0e16266c23f84e3131e268424786d31a92239c1b680d11ac62a9c3bd87830f02271c3c887db0e5e1f5c3ba879f198e2ab45cb851307aa1f9c45686d116ca23143a3818907622e942ab84b501da211c48682b1150e0c1c2828bbe908f338c3098c5f048a0194603474786e204541d980f10e8d1f9e24780f9154e1e0c3eb8aad07aa331c28980d1172e271c3cf872f17e61c244d8847712d621c413383ff03262b045c7851b076603b40788bbf150e24343a388c50c8a359a3a3c099050a27d2369cbf31302099c385899b09c6263c24786f113421c244d8847f099611dc07c83a9075a1bcc6a488e706da034455383710ef61e0c02587db0fae30b455683ed078e17fc20f436d91ce26940ec836c8b0b0d2c671873b18bd0f7632283491682354c3778b2f161d093e127831283ff0fdc5e585e903fe106c211881507ba00aa295c0c913a10dbe46f871111d10b0623f8b5914810ace1a283431145099e23b86ad05662fcc6a488e70e8e257423b80f9074a2604595870909ba03444d88d630d5626941e68267121a0d9c36a82b1171a1dec3c187910fae0c1c254811f0a261bbc4788c5e84cf2fcc6a488e7074a2cac23b89810e1226c46b180f912ba0acc35589a5079a29e43a584dd0e8e25ac4388947058222b45c7826701d2231432286ef155e0fd4262858509910b066718ce718bd0ace15986ad08ed0ace18a80f917e63524473895d12d621c423b83a513022cac38484dd01a20acc48683670daa0ac45c6877b0f061e044e387910fae274c3cf8307060a0b044628357115a064c0908adf0766013c1acc2650eed0b06486857b11ce26044ae896b128e1b7411e822106b2050c5b580d109ba07641e68d1109521a6c24885b30c561f9a159cbf308ee35244738981062a25744b58871128e03e41a4834b118a22b45b582678326034426e8709008e07641e68ac1059629e4026804f0f061e043a588470fae274c68884a905662ad434b869b092214ac2ed85b30c360dbc160828504ce1b4c37a474788ee1aac5f98cfd17e626946a488e701f2263c4ae84770e8e24341238c3b891e349c5c6474797e626946a488e7131e11dc12380f917e6257423b8709091e26c46888d630fb21e1455381d103b2231414f86450692354c60b874697e71a8c23b4bab81920dc223bc47719f52e6e5018510963318b430e87c495d70d1c5a1873b161d297603c8d4a94a301c46a789d693f316842df450181e627643ed8500932b1c4447e44778d4e11da4a5c0c90d75222607081668957191c345404197362dcc02043e787ce12aa280cc3b107d12c62808495096111de5f9804708ed1e1e23c864717551c16388899488ef22246b0436d94ba2312105c53508ed03e607c86ad1a6503e66af8705136e1aac6af870913621bc41d2889d143e21cc10589ab0bd634cc07c84f508fe2c64341868918be2a5429b81a914a103e66af8d4911ce1bc41d2889d143e260438489b11a66358c10589ab0bd62694439895d05d6241407c81d9118a19145218917090a11e432f8667011a2c3c4fc85370ace1bbc2c9835709ce22b44c780d3156503e66af889d1a92239c02386f1074a287c4c087091362082c175890506da34cc6b189ab0bd621cc3c3877b13b2210c41881eb1a7203e434a8c4b0b9a194c3338b190dea27e423c8557161e14dc2c940f99a7235246af88e7113a1bc41d28a1f13021c244d88d331ac61e1c3bd89d904160bac482894b01d20db441881eb135617ac07c898f189617342618b190ac62baa07ccd5f113a352447386f1074a287c4c0870913620bac48289a512ba0f346998d63091e2acc67480f89a7335246af88e71302227437883a5143e1c244d8820b05d624141b68d331ac61e1c3bd89d9106207ac4d585eb09ce0fe42e84ce99abe3524473889d0de2) (q (ReplayFast.packedGroup 6 0xda41b58d570ef61e04402877513a61c3c4da86a508fe17ec4d48aff135e166c1d683ab02a2093c30182750d1a232414f86370d151a3631481d9048a16cc1208069078e08644588beb0626083402d820702622f843cc4275855e011c39280830f5a20741f885610b8e0b44571804b13ea2fac00b83ea849f1a942728275195e19442b18ae90b22280c1278b2e82a317ec23f843104ea184c22a864708a22f4c4648beb03b2090405282191482054418544ab81f201044dc82ed01f2010406f88eb0e22267c06886dd074a2b94484836906d60abc6ab87830f021cbc3eb89d30e1e26d41d68adf022a03a402586a513521394068887b12e617f426185630ad62a540aa8caf0c0612ac34684a9163a0f344fa468d8a3214a43e044ab90f6023c027808d12c2198c48a415588f21a2c309864708a223245f581d912c20f346138d108083055402082ed0d210a9623e82a509550df630983a682ab01041768154868b2ffc04641558d1a01041b086fd0aae011c06883ad065a1c3c41184d1091e3034074816f02e61bec636857b059e03e443989b10eb61994330808f090a26ac587837d06ca24346968209040a1a2c22a8647068a050c0aa437d92d60df43b982b10a322b9a411c2ed0fcd117e230845e82e713442568af916e62de20b7c17302dd1f860b48cd68ee710c4217896b10e2011c3b9837d0d96168434e47479aaa307c23243458df6198433486fd0ada298c636849b021a21cc58788ad0eb626fc23c8073068a2532346c0df06c21c3c47282bd91ce31b442a8a630dfa1bec3ad88dd0aae199433084d111c60fec46c86bf057a2294065852d18420fbc46a85a389e62d6215ec8e714c6237442a875b0936050c2a381b317a6235423287dd0ffa0af4309863f13d2238215ec6fb10aa31b433088d9114a151c08688ba80af1cec004404181be0d84020831b06c6232c4ca82b10e1e240c3a3848f0fc101061d4870f01be01044ca836b06d21a441b0849b13321c441d686fd0df6237c43586530cc219a433282af1aae265c3bd89d90fb62c444c3856f0aea208c046847d011e0af426584dd0d4a255c2fd8057074e017c6438d24857b21a44b387290f62355c3c1872f0ef6201415780d1008e2b7c08a82d101d6087c34d85a30046254210fc5c70b82100c1f840418e1e01020b7c16902de3032020c90d043e010434c868d0d2e1b2c3668a0f01be0d8437e86fb18da155c2b686610fc20af421e88d90d260eb406884d111d11f8653186fb0cca0fec33086fd0aae31b446589050e8e204c4808b1b09a211e43bd87830fb61f5c2328aad11e60f1c27985fb08350af61b086fd0aae298c06f836906d61f8445b8841104a1f8c3c2878f1aae2edc46b82bc908325944454773928e21c44b58b0f087a282a020c90d043e0104507436781a2355c268826b81e61df2020c361121a298c10f80df0dfa1bec2ab866507f609ac02084cb09ba13443a389550fc22a1a135c3610df6198437e856d18da0eac13583691196241442c881308f20d9c1d3ca9513c10d9e30986470c7e22d447f81d90ee62a9a020c361121a298c37d86651a1a1bf42ab83ad043e037c07c8041119623d442b88590e8e03443ad848f181a023c684404186c2298c37d86651a1a198437e856d0aae31b406f836b12d21d6c1d38485011e21046868969152a17f44a486130dce1464294852d1156123c0798825008230343ee80d1018a033c46b88d111c629d41b3873c9157237434988ab01a20abc22c81b313be2b7a1d3c8e711e21f9a10fc0df06c20e9c1998331065a239442a88a51196298c3ad81b31926237437d8c6d0aae123c26880f30d86198446c8c0d0a8e087a543cb590eb5283e06f836111ca240c53180d1192626344e885570ef61f6c41248bb8df6198437e856d18da1d6c54a88bb129217f458747e18016000c00688550fc226860688825183a274245dc6fd0ada1d6c54a88bb129217f445649698016000c00688550fc223c6068848f11d303cc60648bb88f21bec33486fd0ada298c3ad8a95137e2524039894d068617f427d48b7811e1d6a420c8410f0a20dc3ed88251aae2372459c9bf0a8e276a451c74b1575117e22f8c2d12c91d6e37e86fb0ada25a206fc0df121a0d8c35482e48e1721cc046810d01d202ec47b893d115a26fc2a3853380e6057a0a0c9b10dfa1bec636856d02810d1627d8343952a2c920a0c8730cd219844df808d161e151c039814081bf03e406f82358d5226e206fc3ad07521c3c388836101be08d41a186a902a90ace2878a0e82ab22b44cd89b102aa1f9c08f848f09a20c4c49e80e901e624146968bdd17ed08d6186811f0d520556456899b019614b43f3814b0eb62f1a06fc3610286037c11e88a281bf037c3548345061a04b4185873b0286266c439870b046208d400989bf011a151c29940df868a0c34096830b17f202fc06f8155029e1aa4086899b102a21cc4d88a630fce0734118808d13b602ec24784d10aae34b4159890491470d84156488b9276219450548478c1e2fda3f3ca63131d1d1e53188fa8e171c2c1858b030df51c2e1a286a911590b3661384a6856703cc3618c0c855b0ab43548d16855b0acc35482ad118a22b414e8bf9059a095439d830b102a251411780551176114458742ad85661aa443988c5055a22b215ec8d11415) (ReplayFast.packedGroup 6 0x6635786a9136e1aa425986a90d22006453185690d661aa44d281c909960f020e4c56917822a7c334887315a605e4456852d189e298c0e484e30781072606583f512ba13241e680e9082a12a20bcc873137e22cc6ac89da80331aa435789b70032012635484b280331abc3548a5513361aa435789b7153e19a408686a90d66313c0248a630ad219e4256849b10e6006426584dd098625740c1847f0bfe2a5404681070d16017c0028c8717d50066482801902f1012654f8a630cd207242718631009226fc45641c98cd215a425683f5099201140c1808d039222b23fac7f511f91186230898a8feb204c46f47e7819631aa3e8c483151d10563e88b8e84c7130c264826309fa1054345475f811a0e7433786fa88bf0e743ad441997ba0e543fa43c185c2130a129c25309910d960a684470dcd098e264841907e9094e6a284c283ff11e433285eb19861bfc3418a2b04a505e64c78905121a0adc29689b1128e25ac0658193002a0e943f38a9f189e19a44d581ff073e1b0425181790f9e1f6431889d90e6625741e0811a803300644c7821f891e03cc49e40198a5a26c44a3896b10e621c40658193002a12b45318a9f189e0e64532865313562a5404786c103fe24f425180ef0f9e1f644ec88050f421ccc3af83b3023605341318777003207c41338cd3043e2f7c3d542638a5a032c25187cf13b21b04047894712d61164537869900d6099a0ffc9ab0d8215a400a869f06ca098c1fa80e903fe130a22cc6130c522cec4a44365802a1a7c26480e904c50c0e43983030aca15b40468a95090a253427d83650bfe0d0c330894908b22c3a078cb8d0ef61f6c11f804708be043424d87830fae0efc068872f16f2271c3cf879105620054462899b131e06746008a351702123c1d9809901da03c45cb8c9c8db31b5c36c8b9c90271d944c3451f83b216d21e9c51f07a51f06409876519151ec615782b111d91ca637d82df16d9140636185008d3b05e41cf46939a56266a346c6cf0d3918c623f856919fd145e1cd80150b121d9428b45898e1e2392159c69109660acc00a88e7120a162460c898f01d215a427184c2856718c44568c4f056518c600a8607931e1626473876512091186471876512010ace1d284ad0ad211840c481f903020acc02041818ad212b46758a63153e0e640c0446187ea2c54265801511ce25ac4a3890512ba26ac02380d11aae0abc3bd8adf13b20f06027804d04cd05c60b8847082db1b0c36784d1091e12b407982b705b22f343e487890f1a11841e08793139e1f34182830715f205b228bc70f13190f7661b8b86875716cc1ea871e875318fc2fa8682856715a443982b2838f14e44ed416d8a0e05b430381c708e21fa461b8b9886cb17fc4e24303974a13ec2c942b3953e1984140839f137e05fc0fc8c8f161d094e22a8594847f136c4cd420998f6058a0fcc547174d07264df89db0a7222cc0c0c6610d2501064c78a630d2226da00ac0f9008200544dd86a3137105be1588ae68047192c651401584a61a8c1d683a90d1a00541b380d109a2011c247816f02e6094c0208361120a0eac37e86fb0aae303407480ed00fe24341b28b8d05621dec3c1878115be008c3ed87d70eea274c0258c2d144a2e5c1f68401078e25740c089b10e26266c66e841f0b1210820c0c2b1128e25ac02383610cf228fc35589ab134a166c4fb86d70db20c0c4e58a0b085207540488817039208fc2de86310b5d01fe43984ad0936351c69689ab07f6081c10481f9040a0f741a58349108e234c2878181056602342bb80050a2e26c4338843100fe162c3558a29134a19f44ae43dd90c60f7430786708a2f317c4a4447d90c634b40fc847d108e1bea1eec30d10c61bf437d850f0302211c1ee8576802b0d8428b83ad0029145e26d8823131d00564c783a9002911f6185822f1a8e19c437d403b8df62d943308d18802b2104129868d01a20d8401d8713120a26c41b4874b13862b0c5538b8d0a26148c48680150d56145a1b4c87315a61bf42b786fb0cc22c3c23e8c5f0f8100ee42083610d1a0344023849b021a0da41b582af1aae2b7c3bd87830076201439787d7022a0efc5c082d10e26324c37d887312d626c42b785750ca619843328669161e26ac046843d011e282c39485a10f6121061b0882394c6266a3e0c11501d21eb61718209040a1a2a129c3a90082094c48382ed0f590bbe186812d0616089c046873b05de2d3423e80290efd094e346804106c21f0413a84db0d1a355c3c1872f06c201043d687c104ea28d416880eb055e30040ce89910fae1dec402836b06d225bc43a80d1008e31a45c0825319261bec274856f0ca61984332895f12c626b4637804f087a29d439487b18f62087a3e0cd570ef61f6c4ec82af16211eb602089b68d1b1a3435788e70d461a323b9c60f04f619c2346c04115fa26da255c491094509d64c88a631339093e38988de82a315bc67a40df8a46052a020c0f90082037c1b1824e81bf054407c804101be093e48482ed1371037e06f80f9008223ac02383a501a2123c268816f0e221b74572897310f20da41578d5701e62b9c3bd87830a321f6c3978825022a11c40cd894082a3010407c89191372264c25584dd05da010407c896101be23ac388899f06c20e944dc899309ca034436e8ae512e621e424d810d1212))) (q (q (ReplayFast.packedGroup 6 0x5400c8045021e07241b680d1008e126c086898f0506266c27c80f1121a0e5451f83fb056626aa078c283133600644c784d1091e043c4db804501a20ac40b78c110a2622b45b280f0856721cc37e86fb0aae19a43308b750e8e03a44ae8cdd05c6081c5ac8423011a11d42b98b0e850700644c7810f136e005402281c906da0a0c3328a3f0df20e542b2890d18be30ec2aa895c850700644c7810f136e005402281c906da0fec14189aa82f31bf437d85570ca605e2141c87308be12140688283072a24345c68c3b0f0625743eb805f0bfe11ac5124283855631b437e8c5f0aae1f443a3895c83930afc1f286070eca1a8c4c8410f83920bb4087421f8e1e268a087c10f008a0afc00c8516839312cc087c045057e043c34887110032005417687f482f31f6c40284b516fa1702087c17905da05e43528045003200540e4821f021e123c3b28859050619942f3890f0b9a27141a2428390b2034402382bf07f611842cd868d121a0e64532848510b20e9c3098a2f0b4623ca087c019002a23ec6ab877b13b220c40f5810f0cca2c4a087c01911f6355c4e3879f002a306435281c9043e0afc24d83fb08c217f415984cb09ba043c4aa83b308fe106c50c8283143a00aa159c019002a17f433c8965127621946ab89c70f3e1dec4ec883103e207bc3c187d7183203bc075886701320a0c54a829f07660e6446081931a62216c6308753190a0f7210fc0d1057e1bf437d85570cca0fec230821f0eca1d1c42c88f30b461d6a10fc2bf0df61994230859b18da19843e084790dfa15b402388fb12ca219c49d8d57055e1d6c3bd8781011e27644e983a704ce184c0ed83d50b6507264c4876511fd05e636e804501a20afc00c8015093604344398607131e1adc22f848f09a202240bc8395121a05bc289852d115a06cc181417990e6117c24280870112263c268848f18da1bec3308b0f0e1618fc3d64045808a01261598afd14b1011602480450b11012602480458dba01141b786a90d21011600c817911ce21540228467121e0fe423f8a95165101160bc88e70032237415e801501f2011406588a50392239c2bd816d121a071e42a8a65036612141cb83990bfa0e9c4e2860b0dee22cc0e3404582f2238c473804503930bb4465404582f2239c35288e10032237426882bd11a2235c42a88530af6005407c821f02da0114452890d0aae29941cb8bc1116606cc0e3c1c711b105e635482e500321aa44c784d10af6005407c821f02da03cc456890d02f2155c41287e30f1e0b740f581c912e226aa0e4c6a910e200644c7801509a2087c45680f90af605b448681790aae2f3415c86b3134a123c41287dd139e251c15d83dd0ef203cc3f1878f05ba20e43d088730ada098c0d98089011e1a644b586790936043402280cf0e4207c45d88a9506060ecc289828d08b21b9a0bcc87317821be437e866902f22992022c6c301e613442478015104a2f3460687e30fba0aec15c878f139e0f7416e81f11a61006602281c900320da668386a30d2500660e4836d00320acc0688045002a0e942b4836907822bd420a8a630d460e54438896b128e26c44ae890d09ba0f342ef8b8d0f061e043eb89d31a222ad462b84910b55105617689b6878315a412982e114c50db61b6839b8d462daa1b6c9b70d4a269a1b4c569056604341f28c1901d22ba417f42b395fa239a131c08d14ca2cf2022c67903920114351823f8d8e3392022c0190392011400a88e7136e266c0ce82b3047e199451f87e5072a317c4868b8d138e1e7c1d982830bd61a1211fc873002a07244db801911ce0344022823f13360acc569808f0d5626940ce894712d6126c08689ab0b360e6c1ff848306da0dc4553877b0f061e044e387910e5e1f5c4e9879f146a0da41d980e9072a0a0c1e08263121a184c3748c5f056216cc28883d5023e014c183873917590f062b78c5f13790e6e068899b0936043427e83f512ba13141e680e914f2228a159c3a51a7d011633c80450d46139467240458ad2313c1298a630306011454f8669011a03a45e088e7136e05e435587bb115a26945a7895d079a2fd20e4c1c91a26072400c80150ad20acc5318ae901d20b842c480d10d760e6a159c4b30393006400a81c90d220acc1e0871111be034422380e90d761052223c4c3185e13221e0c7110782105617688fc87830064352870505661c444cb859b11be011c435886912ce24fc2ba8679002a126c6ab82af0ef6271c4ec883d0bfa2a5404c8cef03360b7c046808f09061f4402f82671a4a005c64342df8cd21bec34283970c2632020cdc6df093a27da04ccd570f02274c3bd89d9055e166c02380150132066c13381db07aa2c7437185b2813300546ab877b13b220c40f881eb138e1e7c3c089d3183203bc157859b01a2011c56f83b30096026410b82670eee07441ea86290b650ace36e8019002a179c33285cd0df607ac16f836f132a355c48e88308393006424d810d0ad2313c54f8a630cd2094c07481830392011404686a517de139424283f50b2e17ec51580a505c210944a4810708a200141f541c9802a239c438887312d6251c06881c9032614b435d808d120a023c1ca890d0d9e2e34158877b0f06271c3c887310f3e20f41838305029a2f141d986e7024a09943028447141507264398bc10dba22b4159817908bd) (ReplayFast.packedGroup 6 0x7fc58741418ad22d3c5e0820a80e725644c0404183de1c8200cc04105da0062020c01513021ab44db8041002a0a0c4c04041803226dc15989a50e2223144db825311ce21cc1d2899b008224341ad82b10e1e12cc0a0845f047e0ab2020c99b118a26dc12988e703b218a400a898110e60e5425980410df6117c20c86530cca06cc24282ab00e62f9c52989ab015e132c4ae8ad70bb609241f780e918561fea159c0150d622602156c1b3138a1bdc4ed42838a861a4200cc0190d46060400c426b83b233620c0c015048d006600c8181002a1c440fc418194aa00661358019031200540c0890d0632077400a8b6f002a078c00a81f90d521a9c36782b706c6005446d86a512f618a44f9877b138e276441e883f0dce25dc28988bc830300540c081f98d4e260a0c0c01503ba00540f1801503120eb45b780150e1e31d435382af002a25fc352897b13e61dec4ec883f12ee15a40fc818084eb18a40ec8248803309ac462899b075a00544c08905003226dc35a88e7055e20cc3c489c313e61ac44d2426b849e005435481e303ba2dbc35380151306236c3878047055e25fc13586a512f627cc3bd89d905b220fc07489770ad2313c223426b802a0d846498a630df631b42ab856d12ee19a4330866501e62854415897d03660aac2a3807317ca2f4c2c584cb16ba012c62287e284a700546ae424f802a26041d2810d0d6a0bfa126c8730df631b43ad86610556092e59a8948847f17fc2f585f712ba26ac4d2862903b227cc11ac9d504910826353897e83c71a9c45f41dd8d4e23e20e4c977038f09ac4e8415194e21e5a00cc98101d203cc4c784e11445005600c80f9002a26e20a7c1db18a1006607c801500320e940a788eb0d462b920a7c0f9002a08d2062ccdd054902662b28cea808b15a4129403b811a26fc14e8a50804705940508160802b011435180450dba006418a810d01320cac1948317115a23144868023131e00ec268801901a200541d780c48213130c20984c881b309545fc830b061a10b4113812d16962fc2062c0f3141900ee1f2839507262fe401d810908f9008e0a8802304aa21cc5878b91086e07945e84099808a01fe36e8048808b011402480d1003203641d888af06da21dc4db8a89002a0bb41f282af00fe264424784d101e620fc5e68a0d0f12155c0ce89cf133a34445e386fd12be144c1cb84f30f2d01fe256804500320c5406c8a89149626dc1d888af0d4a21dc03f8a65053a0264683825510ee15a46758155021e207a04cc679047d01fe0228019062a03645448a4b076222bc5fd830b04ea1cec0f2822f1a16258a022c0d900320ec419688a514962a2418a814f072a006406c8a4b15120cb442a8315076222940a78a65053a0e5c04c88e7119601142c4891107f61b1c5ac4045803203645258a89065a215418a83b1114a053c532829d00e20e5c47386a5008a2394127825510aa26fc0aa87f902620822022c09907f2006419680d911aa237407988e70d4a23841d888a511a2214c525823d151201fc23388df11c6148402285db0fbe315406280cf03de07720a7c25510aa2fe4185873b061a1fe4113822f11b204b403b808d053a2fc4226845110a2053c02a40998032036419688e705da006419680d911ce1a945258a890762229418a849b021a07242c484e90c02095442a829f038e0e5c5328aff0906017c3e882011a4a026410b41c981b2006419683b1114a292c54483150b12095442a88e7093617f414f807f038e299415281c903ca1fe40988b91062215bc3f2824d0cca1a2c22380ab016e092a0e4c5fd10aa071c53282a500e20a7c130863711b215bc3f2866507ea1b1c25f41c784aa2fe4185873b0ff208bc46c81e515dd01fe03f88e681b31aa400c82bf00920ccc456831b121a0cc446280d910e60c540f182ad072e2994038829d13ae0c240ae89bf0d2105e60e88ac682ab079403b8551137e095c130822f0c9a11342a388510b2a15b4046410f826231ec5fc8b91072e2972078c56f098502660f28c8680ab01540f2803880ff071c15e4045984a2f1a00cc0f900320e944dc80450d462062022c0f9003226e417680f90032300c00c80f9002a242435488eb0eca264c60c80e915d215ac2b186a31376139426286a51352355c3bd89d9106207ac4e3883d0f02274c3c187d701d60abc0688047129e21ec4b988790bfa2a5403f89af07ea01142cd81ef08fe066c34586890c26182c3738caf0d2e1b2c366843d094e0f544e5407f90f62a545508c4b011a32bc24281550d16029422a8598808b03e400c887b002a242435488eb0eca264c60c80e915d215ac54a85fd0d4626ec35289a90cf2253c4b98879013226ba00cc10f003201fc00a804505da072203fc0f1021e0da400c898f09a2123c07889b1021e26dc4a3896b10e621c400a804503920db406880470af601fc1ca839d121a023c5c682b1187605bc3bd8783149a1e443ed872f0fae2e5c0bc89f7060e167c2ce8505139603b40918b9314f905e65d686d90e72064c029811a80ff263c268848f10e603440238c6d0dfa155c2b6807f13562cc43af87bb161e351c05dc98f021a03a405d88f7181a06240c98533115901fe37d86fd131e134424780d1008e04342cd85d902f21dec3fd8b8d19422434462807f0692348a078c0150032011408781c905da)) (q (ReplayFast.packedGroup 6 0x38c05c819d062a1a8c16a803318f61e1c5c880990e762e7c1888187044e0bb41d0419d8d4e249444386a51256233c00b80e5016e038c26e80bf02a2249c5598cf082a324bc1e683ff10be139426182ed098a15ac47783f513a22a843c189bf011a1f5c242846f095100ce3518cf8802f005c5964027983a30e200bcc59125e070c49486a3005a00cc42f8017062a33e416a8cf7033a2bbc2a88637001204d40a84017925e009c01a81c3125207f448f801703c507f62798208802f33c41e6849b008e0afc3518933038624a401a80270066005c05f892f10ba248448d82af03fa082c0ec81d511720a7c2fe82fd042e221c07189d1156629e40f584dd0f06249c3c482db056a1f5c074872114d212a426185130a52158c3c387bf0c060022105c0bf038624a40fe82af059e0f34351893305921e0c3eb8d55124e082c34d8d11094e221c29680dd114d082e3518933017e0b243c089d3004e00cc49781ff0b66175c2ed86130c5224b445c82fd1436245c54e8c30841317ec5f541ff94660b220fec4f309ca247c55989268387070c51c41f98aae30b20e1c1c303c71a9c49241c38d5202fc0e188b90dba233c67c86a5125618a40ec82cb039314843c189c70fae20f4373869705fa2f0c44341c3806a00b40138033017e24bc35488cf03860bb417e85fd0af6126c0ee892f110e23bc495823d0a42001c50d821703d6072449c8ab1124e247c2748aff04022ffc149821683bb2cac49a41c983d623bc36e8007125e1f3c3ec89d90f0a20c46ab8361062a0b542a882010e0628fc49a41c38be62ce20cec23d14362fc20c9c4830d1106361c08cb6830319544fc415f8562076418e82c282ab1bec37c87e506c20e542ab892717da23ba0a8c5391a95044607c8985002a2282081c0b91969036621784390c9d031621784390ca102162fb8b46810318fc345407380e61a8c00c4055820e03c201dc53d0af100e61a3807700720f841178256803301cc353815101b202fc00a8983126e21840398019047a0e9408688f902aa25dc69480f3018a040c63380cd01860abc454803b121a1b3c1b18a610f121e344e187930f9a33641828307038601540c6811103c61c7a02ac36314c21e244e18cd9055e1b3c3c9830503861c843b7871d0ef20c1c3cd870f04ca0894146842701021c7a01dc015130603141d28103068e00544bb815f14c21e2438889c312f233640e88055072e0e6401d80851429015602a86fc82bf0d1c12a836119262fe43f7807700aa057c4e0857682bf2d242bc405584aa0d1c5fc87ef03ca01dc2a88c6d0ada015450a4155802a03644c18073003204340628c67115212b4388870f12f225fc27285fd053e0ae41418b4f08fe354202ac07703ca0a744a2805513ae114441640d981b20546176807281b300541d280731306031408188f901b225dc0a8819d09aa07220a8c01900e600544c180c511f20e9408180d912ee03cc659890d13a21dec4ec8a6106c21e0c397897918da324c37d856d02a2072408984cb09ae012c387895312fe199469e4151802a06240c988a9068e09545fc87ef0006079403b8551142a0a744eb8709128a0554324882c81b301cc00a80c50e2223e44bc856919261aec0748ae8818b00543ab40bb8c960a4203ac77d13a101ce0c089b7096626dc05d87111336005400c824f04a6239c0628193019201cc0a18679065a25ac4398871047a117c03a808f072a243436782b113c61dec4e387910f3e0c1418383b302420d6205dc0150032093c4db825311ce03140c980c900e6050c1b08711133601d6636829f136e094c43983a50df6117c05d86610cd20d74587864700e902ee37d866507f61bf42ab8661131e094c473832d008e00544c08873074a04340a8820b08be15b420c895d090a191c26b87ad01d202ec34f8adc818b006412780151302043445681dd0d22150c14f8873018a117c0d9848513b62c8c37b8565162e2c3a062cc6d01b221cc37d86fd08be057c330856d161e23dc062415f8df619a414f845f0a8626fc2428c6d00e2057c057874d15ad077600a807281b30e54439834715d6191c06c415190e607742ff847f09de150c0a841e38a12141c25a41dd853e11fc27782c11646082a0a0c94504c5006600c82ed03b900660c089b70282006446280151302077435a88e70e22266c25988ad01920cbc00a898103f213bc4ae83f903fa26ac439845f0556121422c81e303fe26940ec8235059507f60fe8c3283ff21cc22f85f703fe09342b2851106c20e5408f890d0d9e0ac45aa8ada83f322b406481f883ff121415585f71982092a0fcc8730d62117c4d282ab0c520764165878113a607e45ac827107f507e64ae83f90492281c4d541e38a26082c5ee8cc1121a2bec4d24141802a260435689b70e1e26dc00a89b100e71a44256898100e605040ff83f483bb0774351818103bb093c0ee80150e1e07e20eec24f002a07e400c824f0e2200540f181f9002a08fc0ee833118ea082406489d10ef62764157801505660ab441f83610df61a9c332897c855b0ab45b782b98d4e313c4bb42b3819227443c1872f055e064c00a85b9055a12b407983fb15da045456e804b09961a9c4a98a1912f10ab6353897912ee15a42238c9301d21aea141c3f516de1a9c5f78976847f1a9c45441ff8cca21cc2b487e51782) (ReplayFast.packedGroup 6 0x12545f183cb1a99040e10a841a81e30f7c1ed83c281cb03cc4a540b783d620c2058cca113aa057a053c01500e6261435389b8813309e430840558d9e27da00bc92f142e17f43638016808b0324605403789760fe2019c0cf15a1005e4438037002e24a448f892f10be1a9c35186a50d522494499892b119e034429081dd15621f3c3ec87d505da27643ed878513a623bc4e88ac7055e0c5416a8cf700660744588829f15de249c022892d07ea27a425f86130aea0502022c665197a05544914017806e247c4438017125e217c35386a30d4a1aa449289331256233c02283f907ea2a8402a831505aa33dc01989bf04aa0a7c65e846310162fc403b864702ce14e4491405585da23bc1e684dd01a2217c6ab87830fae12a4289852d114e05444df84bd0b25011617688ef055e011c1e6888709ba0344499857b10ba24840228ab314f2355c49387890e961e0c26287d701d212a460c807505b6045c29687e104da025c5c5404585da23bc2bd8887062a0b546328033008a249c5f784c5097e280c0c2830d1a020c42022c2af008e0f3426e80d110ba24842478d5501e62f5c3e787d9009e27643998a6105b604543f0826d171500de35382ed125e015417a88cf124a011c23f888710be23bc157803709a2249c35186a5126624ac57f892d0b3602c454a83a70d12184c3058099088e01142b1893512461b2432388b900660764551877b138e066c5a8409988fe02c43528107000a321c0fe841b00be12f42cb85911aa206f201bc92f00aa0bd447788cf124a221c068804708fe217c3528099124e2bfc0538c89006e2a54058c56b15d205dc2cb40378d121a2c6438007006e085c13f8200814f24bc06886a5125624b42cd80470132249c351893308fe217c0fe841b0096016c02f820d04220fb40538689101e212432985c7016e03a416884470162155c49a86c90de902de068892f022e1d243a589d9138620cc4e88361062a0b5467b803306161cec5778828813311fc0798099078e07f420d804b07da341204cc48f094a2f5c3e7804b0fb62c3450c405598b21a9c1768887125224940ee80b70d4624cc49786a50132217c47780e50cc219a40788a95011a120c5ac87d1084a0fec6438451000a015400440f1925e03c4491847508460fec2ba8c3f098503c62b986fd06c20e640c1810f01e21d9449340e581a224bc42f86fb0df2061c54a86850d12184c24182631216043c0e48ba2816f1a8c499892f08ce199468e83f70e5207ac493893911dd0266497809903ba081c68e409980be0bb447789290d52233c0258887125e217c35386a3124a077449980d109b6148404c8927016203a450181170e921d2c4ec8ac310660c5452482d48163111c2628575082e116a053c933002e1e1439989e313a2045c4858cf7006603a42068c708133136c06880f317aa2b3a00bcc5915e60afc363892f033a247c2fd801710be043404c86a30d4e039407180b7017228ec22380a7062a0b54019810317f20c440c38227169a023424186890dee19da053c19d123e0264352892b0d8e24bc00b810d057e1a9c07280b7147624b42cd844701c624943518933008e17ec05f885f016211fc2b1856b014e023414b86890d162b24331827b050209fc6438599124634d417181fd03121e1c48587b1009622e43468adf093a2bea053c47f0bf606cc5e9854715920fac05381fc8163067448f892f01321b1c00b810d057e1a9c07280b71476111c49286a512561a8c49985fb017e217c49481dd0a4215d4058890b197e1b3c5d188b9138e2d3441e82df0dce320c04640b1833a247c49780990d8e005c08682bf0d4e039405b8a3b088e07742ba885f04c6120c678819d123e24bc04c86c7002e043415f86a701ca02dc51d844703ba15d449489250d4624cc05f885f1aae0df40e440998132077408682bf0d8e067448f8017125e217c23f80b10d4e039407180b903860c540198c7b0b3206cc52241c3924e1a9c492819d013224d449086a5125633c424784d1055e27fc1b38765149a025c0b4837913e902c6493892f033a247c36380bf1216043c05881e2821f1a8c16a40b1856211fc268848f174605bc3c185130fae16645568189078e2b7c02581fc8133249c0868047057e005c05f885d1242246c35286a30d4e24ac499892501ca134424780b10386026448582d505621a345738a4d0b3a167c4e44099833a247c497847f002e0afc35380e5124e249424780e30bf61b1c05f885f01320bb447782af14e21e5c631885f062a043c01941c38d4e24943518933017e24a40e18acf0aae1f3c3ed882519e1070e0ee89251252070c5678a3883871f3c3ec89d90f0a070c48589e31471070e37e8361072a31720cecb2d05da3164477819d12520ffc00b80bf125e217c15f81c3125a0fd4104820b124e0bf4353892501ca038c05b80b9099215d42b78a95055e1a8c499852115621f643ea878513a6274416389e9062a0b5401981d10c260c443bf88288417176c2cd82af033a24a405f84d30d4e1a8c4928933079a2b5455986e1104108260ce81dc838706740ee892f033a02fc2fe88ef12520ffc42f866503860fe43f286a7124a08242ba8a950d461a1466189330c26248c31b88b9006607640e48aca84132a4449741c388ce24ba0cec2fd0d520ffc00b86a50d4e0fa449788cf01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x138c2b646998d52260221dc43b0d0d1a4e0d581bb01191a462ff868480070d0462085530466000a346c47f0845103607482d1081a130a13ac9d504e91a0e24286868cef1b3c4f346758bfe1642338c05f042d19be22f86888cd70ce40e34023826a008a2dcc47f0582138c18d858b0b7215ac21183890055162e0dd81ab0b15030609180c10295199e3d787ec84c70bb4131466587ae1e9c2f2422d845a18ec12c465f8e42178a162c04705620b143bd89d9175215f441f836713fe0dcc251c0970c09084624784cf0945006600c8210821f006408740838032020a32dc0191631195600c89ca84cf0064133463f80321dda0d0c019034118ce00c87408c6300644f6462f80322f3a1bdc01906f5181e00c87448c0b00645c545fd8032282a2f9c019107514c600c85308be300645da4429803210a22f7c0190e3517b600c87228bd700643ae45e980321f122f3c0190e79179600c87be8bc7006439245d5803229d22e9c0190cb5174600c8a828b9f00644fa45cd99a226022e5c4790ad51076240841c8b93151427384be803300644b545c1890206ec10545b98636138c20d45ab88fe106a2d1c0f10849167e2a0856a8b33121422345978ae602ac2b645958a8a2f022c9c5330ddd164623f868a8b1f07dc27944498846108422480088b1b15b42b5817b0376162e046842d06321a222c4c4f5037215aa133c6c104cd161e1bb8d40898f0ce4263457b808e1a3228fc6230a3d0d0e043834281f713ac07d43a988ea0ea2135c32904d515e62fb8b3289fb15ec27e44f98af613e20dfc57b037d154e2bd8552891315ec244448d8af61232243c57b090d082e2cb820a8aef165410545738b26082a2b6c591041515ae2cc820a836f06dc10541bb8376082a0d3c1a7041506a60d4820a835706ac10545638ac6082a29cc539041514de29b820a8a6b14d410541b98372082a270c4e10415139e273820a89c7138c10544f589ea082a2b4c58f041511ee23d820a890b121410545678b1a082a240c481041511fe23f820a8acb161c10545618ad6082a2aac56d041515262b3820a8a8f159410545458ad2082a23cc479041515062a0820a8a87151c10545338a8a082a239c4730415145e2a1820a835f06bc10541b38366082a28ac549041513c6278820a89cb139410541b5836a082a277c4ef041514261768a9a89e70c6c14944d589e6082a00cc4d50dba0bf417c888f124203e400c897289ab1a8c4b741118d4e0442053c0f9014d0846108862e851f0a74147808c8047008c2138160800300042b0414980ca0522269c12d0119015615b805484df09bc2b0444f889e112c21244c781a614b457344bd98fe0232105c99b041612f417e88948417082c4cd44bd81f201cc4cf40fb863603ea25dc28d0df112ae17282ac893b0fb42df447d85da1842237c2e5055218d4176868483e729ac32e81f301d62e52235c28d05ca1bec37c86850a2a061c2268273073a0e7a0c1c10702ef060c0bb83b888cf10641864463866a305205bc361016d1186047808c84630c7c164420b85f224a20e7c2f905fa24bc44d80f900e626d209ec231039d003e007822b04aa04f2001c003041503c600180f085df000c177434380060d0a22fc0031529116e001882e88b3000c3ff4435800610d2229c003146d10de0018436870f000c1c34451800628aa1cec003073911360018a64888f000c527443b80062d32216c0031519109e0018a448833000c518408d8006023214ac00305290ff620c83fd103d044e025811288331b7407c80190f310ff600a83fc882f17fc2418884882b0324209c33913a110362ab86f487fb1ab43f743fb8cd20e3437f43f7959a1b9a1fac6990d3e29ba104c5b9041107762dc87728387070c0ee43e99a3a07721f0ca9903b90f7e2dc8d4287bb327c0ee43db940e07721e5ca0503b90f0e48b81dc878310ec0ee43b1898e07721d7ccbd03b90eb653381dc874f174c0ee43a1922607721c0cb5b03b90df662681dc86df312c0ee4369947e07721aec46703b90d6e55081dc86b32a040ee434596520772199ca3b03b907ee0fd81dc866317240ee41f783ee077218dc3f703b90c6633381dc860719bc0ee42f58cd60772176c65f03b90b962f581dc85c717940ee42df8bde077216ec5f103b90b1e2f681dc858317a40ee42bd8b720ff215cc5b90ce108062dc8200856717540ee42ad8b9e077214bc5cd03b90a4e2e881dc8523172c0ee428d8cca0772141c5b90ce909c62dc83fa84cb16e433b400d8b720fd2005c5e303b9000e001887b01f2099442f400390e60034001800b04ca202c03982fd109d099617c887284c718cc341425385522cda127c29b0771093628c84aa84970c7c5de423f819a2ff20aac013047502e605c8154823b017408e41dd83ba0bf44d54235867214b456141dd935622640ee82f91259085604b840e8423053c3df420d85620c84161420b946202340968d1e8413120c04485ff0d1231e43e841fd81de062c08a41e380ee22220eec0f900e626ba0e4c1951755070e2f48c48837b177c0cec0171261066e25f8a970ade287a0aac50f13f90546018845307d5020e07980d1055e011c3e787d913b21f6c3c2873314c20b6c58582c7022e04543f0826d0036025c4fa808307de1dac0e04141808e0ac436a89f681f703ec262410f892e) (q (ReplayFast.packedGroup 6 0xbe400b8073001a0ccc17e874d11250cce24d867905f2005c354862b088a0bf43528332888b166c2ed844510d62dc2222c07303b601462ed83cd0b36133c1f784990d7e21cc22287b314f6014420447f989ae123c3fc423181a608c2335c0c90cd5213e003823b04b50ff600983fc90371c1c0e74333866625ea067c3d5019e2ad2369c9330e1a005a1fec01100120ff440d4499891e166c1e686bf18a50cce199892a8047008c36942a38546126219ec33d09310a5e4278498847b08f414b40d9847a036221dc43b09311e663cc84988e831d0424c46e18dc21262116c22d09311b4e36984988db31b6424c400f801e1262147c28f09310d661ac849891532d0c24c43af875e12621e1c3c30931093e127849883c7078c24c43a187421262452ca5f093106360c68498818b08f406247bd8f7a1262042c08509310bbe1778498807300e424c45518aa2126205dc0bb0931228e6ad84988af315e424c4899996a1262423c23d108d1a3e3478498912f305c24c489597221262447c23d19f1095612a84989117333424c40298052126209dc23d027522265ab8498910b08f45fb488197b21262414c8290931116622c849890ff2d9c24c487b9602126243ccaf70931097e12f849887230e4424c47d394861262038c071093101be0378498845308a424c425184a21262117c22f093118ee31d84988c7318e424c4651847a1942327c23d0c9d01de03b8498845708ac24c435786ae126214dc29b093101f611e807c847308f411c4237847a08da12dc25b0931097612e849880f301e424c46498c921262325c64b0931096612c849884c3098424c435f847a0d7a31bc6370931191e32384988c8b191424c4349869212620f2c1e50931077e0ef8498853b0a7424c429f853e12621a8c35109310d1e1a384988e0b0d8438584188b53139c2b942b985020ae20c5c48f01960adc18f81c701ca27fc0c8818b06e62d7c2e741cf839e26c2118c6cf0a5a12a43ec87d30f0a20f411887050b522882382c7d3107a1f3c0ea81db008e1b3c1588a2113ee18643138704844f089c24c425784ae12621a9c7ad0b950a8e3258353054627745b34877856e27da43ac5630ae51ffe24084fa893f1a6c24f849309221ffc0ff48738b3621ca2c5c47f0582162a439c9e910d71afc3fd46838c6a19843088bc10df609e42aa808d08be1a0a434c6a31139219e2a286fe8c83190424c41ed86e607b4418486587da2f6a428c47f10a11dde1c1877690c71624285820a90c3123c079883f09a229b22c4c47f0b11217e36486290dcd216e29b875f8a662c3a19ec33d036a14e409a875f02c50f16009800900220f123cbc335182113a607980d109a23412199c015112d0b1e274831b058e0ccc3cb829290b301140648cc890ab1b045f447bf83b21efa429c2b1063e30420f3c1e7093118262d08608842b18ac473409f813e0852428c7ad0415213e31d861104f208bc1cf4849856e0ddc53b45c5967212622e1c6c113b220142e285c30ca62e8466946bf8d7e0fbc3ed8805181211923e4c59b091e1f22411c2a309310d76146835d10461be2420c4d709691f1e19e84988e8318dc3a0462b85f2233c63a801505fa2202152c2a5093109ce13986fa831b0cf40c64297960608dc13b829688bb0d4c24c440f8192118a08cc04f081e027c08c405188ba1f1c02845e789c212fa0cfc61b0c5617aa0c7c18f033e179a382c49309221952191c3230daa316c0fa87048e7b069c39e476f88fe1dba41dc6a3130120be079829303d61d7226fc4df113920b615089048d23173c1bc82668b5719e450d8690821f1a6c08743d789de16aa1b5c36b05b100861eb8021003a046a415ca030985208e2a283f886d30d841b448218d961b342f242bb857632aa221c529088520660a88424902f0b9434443fb87f61a4c2bb481388fe15b22c7c2dd0b1d1ffe0a785e48ff3020c6884499918a0be43fc849911711fe643f82fd1189126607c8073119102d605a80f309310d0e24183428feb091c4db47ef8ac6144200cc6190c4e00623f6c4d10c52325a0bec17d0a211f9617587c1913a1f0449847c58f061e043eb89d318ad0a86175889d05421f0607c807313711efe26680d3148d1a362ff868c87d3151c29b857685670fa414682c107f20aca3ddc5eb18851a3603084f50d191ebe07c88b089ef0ac43d74231856208c2276c4f709da25723d7c31d15791eb60db81a901191a762cb8573073b1be437e839d089a0a0434e47a1890215aa3cdc287050a178a3ccc34701ae2fe42268397073206b458443b189e60ec43cbc1eb01d21d723c3c5770ae611fc27d477f89de1df623f856a812f025c2e747798b1615da3bbc139061d1dce24b80f5096900b60b0802d02c5128e08a84a3022d0dee168826d019227443c1872f03fa045c03a809706f51dbe23c8062835706ec0d5808d063207ec1e5476b88320ee23afc07108cd1d760238ad88eb70d6c04647578bfe11fc212474d8a8a139627284be8b2317ec2c8474583d60a5a3a0c6611782155421d473d8366023239dc0e906651ce620c830a8e67151c25d472983561584105420985560822392c5ff14e11c8e27a847f037215ac105850b0e3717fc1548ac88e17023c13347098ae6112c10547058246049432a46e387f20a42370c29f151d1b6614683c28d6f) (ReplayFast.packedGroup 6 0x1ccc00685db0b36172435f898e805b14a431386e6804b1e444ec83cd09fe011c084801f136e21c44a38105002a034426e89310542241415784450c5606d419e88810a720d44486836106421b3c4f18ba9060e20c418282b50f02047c09381c502c61d543908065029e0134012401f821219e436e805109fe14dc355817f074a21fc4a389a5003e00b40cf884b0e2d007e00f877d064621a435681091302014429b817f0d5e085443f8209121a0c745d187830fae1dec36a85cd0d56269427f847f01da162c2cd8141091e04cc4c740ed87fe1f6c158804710e215ac2bb84cb09c6155c4c7848f144a29f40768b97149a1ebc2f9420980a214dc0bf86af0646085408486ad0b9a21fc35589a503b22604104886b158e18ac1bf89048413014429b817f06821bbc309802d08fe21fc357821502121aac4d281d9003e1dec3c087db13a60fa454283410bae0aa41048a1107be09ec39c43e980a214dc0bf83410dde184c016847f0d5a04244c0832310d21aac2c585b90aee263c2ab850f104a2a94482402d80a214dc0bf86af064621a410a81090d5a173443f86ab134a07644c0802d12ba18ac1e684dd08c60df63e287830f021f5c4e9837d0b650db618c868486a70d043b541338ac61ada083c0cb0192236a016c0510a6e05fc1aa81b50dde0c8c356887f085e007c08485c3090a1a0401683b90a1e04d40978133070e1e1c1d1810709321322191c2f702fd01f62a48a00805b0d540b1802d00f909ce278835284670b943454051803e1df408480510b4d05fe00f877d0212169a028c10900a2175c62f82a900e61a2c4ae8479161e34dc237405180a208cc0bf862a8133198c04c42338a2a0d54620417f80a218d43568109130205fc039895d09ba0bdc434417f80a21abc10a86ad02122604069817f121a0d0431a82330d261bbc28986dd06da1abc10a86ad021226044a383a5054224142378a1700e63254157886912ba2c741e68705183612a20bfc0510c6a1abc10a86ad0212260400f877d0dba0c7c17b886906da05fc0e881d905421174411890504b22e8c10c81ff8ef61e44424417f863e0ac4069810903fe2574039c2a90ce901460848c5f161e14cc2c98ca50d5621fc18a8341069e18ac4d2890d042a07641588051037216242e5895d099613c44c080d303fd014608485330d5626942c9834f042a0d0448682b110fe0764652862b062a10f44388947003e1df443480c905921dec3c187810f221f5c4e980510d5a26040bf80cf00e60c8a0bfc53310fe042435589a503b20ac4164878113a601443bd843d10e2251c00f877d0996137424f85cb12ba05042cd858a80e70ddc41640518b3a186c2d7401f8212014400f854718bd007e039801f07f6166437e407380a2042429b8c5e80a3007c17b801f0d5a05fc028869304e60fec0398555073b10b433a427382fe007c028869307d21a0c084875e82ff007c24284470dfa155425e407382120fec2b5854509f5014614c8b44803f042400f817f00a214cc23c85cb04e61eb44348073126109ce33482730d0d01463418109161e007c02841b78a8e1a720bfc01f0212317c028c5470a6e1a7200fc683021205fc2a3801f0c862c3a00fc1090d5a007c434839d002a260200fc46b02fe1514084898f0dba0db408486ad130205fc27a810d0aae19e44ae874708ca1f743fe8051003e2dc20bfc683021206dc23c84850ad21bf437c8669011a05fc68a41b7836e0e760848930836f0e7434181091122005443481b70aee0fa43af48918212091a1cec6830212216c1ce8576911b0344268848f07ea2b9a43ec0f90ef921d614781e504ad15460f285508b4f03e449840239146008a1a2c47f06891126399877c86fb1a6c2d384a483ff0f3416481ff0f061a6c3eb8ca881f713ac03085ff06fa0c6c07d819b089121ce20b808c90d7034c23142fb82120bec0e7477188521dc217dc6a30efa1c0417d4845835e18aa17dc77d01f20bec49948198e021fb608481ce8efb26e43be86a7130900e607080388f7b0d44315477d8efa228417e89b88efb00544dc82f91269163e1e687c48a6314dc43a45178a2e18aa258c4ef0b161df2220c1b50c5508b62ff8192840b08b410287bc887f12c4298843f088103ee16e80610b1e03ec22947af8dae2112315c62b11591d3614087ac8c570bf417c887d114e01cc3d745fb82120ce445645c38ad615dc2b184fa8b230bb4509408188f2020225dc4e10a6a158c2b98693097e1266006835a888b03442968339095227ec6ab411186ee2432084c2fd021219e417c8111002d009e0138d56820b18a41e680d103b20414688869f0d3634bc648410583b218a43ec87d50f0a274c0828c9087a30344162436b86761fb21aec15f121903de07b836a84630f3426c823082130bf417c86a30d4e042433c80170e220cce44f801513050b8640c80ae82130be419985fb09aa11fc538835d021215142a382e10ad60aac56442e1814a02a421182710689042617c833309aa11fc2fd8a7106ba021c17e86a50d4e12ec37e820b08a202942c88423084a321c1388109000a0b84083435d811a15541ce820a866719e417c801700e622341ae867905f2005c039833305fa2242000c3ef055e166c02386f1065207641358bc90ef60f444ec88050b860b642df81ef03e203d400043338cf2))) (q (q (ReplayFast.packedGroup 6 0x145618d8c7707da0c6c66a892689ff0de41e841a78ae6165c0d3808c89f7117c46644f185ca0a42274c43108a1109e218808c837f06cc2134143828606fa269c1430aa50d7e0a1835e80f7050c03d413f828604fa071c14301c5058e0b1862a82cb0594315416182c218aa1abc3570c55069e0d3862a836706cc31544cd8a2a18aa25ec5430c55128e29c862a834b0694315407180e218aa0acc1590c55056e0ad862a80ef01dc31540dd81ba18aa0d8c1b10c550d2e1a5862a867f0cfc315435586aa18aa1a6c34d0c55035e06b862a80f301e4315449f8a9a18aa24cc54f0c5504d609a862a82a7054c315415782ae18aa097c12f0c5504b6096862a825704ac3154131826218aa1d1c6f107450a0e378828284cb1bc4132447d8de219ca235c6f90ef9118e37e877c88a31bec3be444d8dfe1df2225c5550ef90bd617a877c888f19b43be4397872e1df21ccc3990ef90e3e1c7877c871b0e343be443d8ade1df221dc5750ef90c0e181877c870b0e143be438b87161df2218c6690ef91036330877c851b0a343be43e98dee1df21cac3950ef9062e268818a85a70b4c20643d196f2128a162c0150589000e001801e872700541e8420583be08121b4c6c310c10d9602384e886bb0c8433b408389a2020a199c52307d10cb615b836884eb1b5c13a40f78d8603da195c3bb0cc90ca627a885085570ce44a5423581a608d2116c2ab04590a8e21882a284c71b0c3b9400b8016098a019c4dd0065021614f8084862f0aac3e842fb80463362177c10911050a76084882684ab18d423e42278212317a0f1c2f902e906b60848c9882eb0d74492415d8046144c29a867701a60d72070c95d0212256a06dc73d0c5502a62978364814b21c4084886c80bb151c3be40578e2600e201dc46d0b0500e644e8109113500a64a381091285008e01180290d5a0d7400a88688053008c195862b062e0ca418a8029010e01c44868039045e18ec147825c807321f41948317065618ac0118029121a06b40388c070072153c3518b0e80730ca418b832b0c56008c014890d0f3206b412a83150d461a3a014c317121a0cac3158329062a00a4096808d044e21f2014c32b0c56008c68f844d10f9008e195862b065a0ca418a83a505aa008c0148039136e0bec226822709a6229201cc25513de01c402e8879035a0a740ae80af026a112c4b14029874a0b54195862b065a0ca412a8315086210e41178899112a04b401c4023865618ac19483a505aa095419683150666126c06d8023103e01dc014896d045e00ec0458087025a0e4c187815d089a2eba01dc329074a0b54196833309360cac014896d045e18ac18a825501b6008c01cc81f00ee21d2014c329065618ac1d282d504aa0cb418a833301b6008c40f807703c605940ba80e1014a02ac054887504aa036c011881f00ee00ec117830912c6015c014803881c3095419980db0046207c03b816503c605d42a8808c81b7038406d881e80af0bbc454805687af0c844c085cd0a4219da124c59b049216bc2d9895d0bae0f1c1eb43fb83b20cdc56589e510bd0fa60658195029906e627a847f0372218a1efc10905871c4c0e7403f8b0a031c63982c2807b00f401f875d10ad0dfe184887486d30d8c16b406f810e0a3c03781e504c1010602085e284b70af412d4347868e18aa113c22714ad0d764c086a3130626040848d0e86a3011c36782b117110d162a2877c867b08544e889048647133455c84ec82cf059c31542b38d860adc3e142ad863209f415642758c361d0a139ca6b123a092a104c7c7061507fe315835102c107e62718563041502b624180ac836f0c9448641b58a7e18aa0d7c53d0c55067e415851082ff0bb41e14141844e1a4c12740ed926200042594099860a0c1c11281250ee1014619081ff0419000608485a70efa014407680010b2a139c2a28b0f08f2082c2b687ad08aa19a4343845110cd0006084882d021203b404c827100021a344ae4001813201440848001161e11e44c780ed0b4e1df44988047003e26dc1f785db01fe191c0bf880f0f0a05040458669087505fe2ed83ef0b3616fc329829f0d0d05063d686470b3611e40848047053e1a1c32985bf101a1f340a082730b9615dc4c084cb03f105062a085431302340c31540ff83b209d4565409980a204240008b0f1262169c3be809901fe1dec4ec883103d60aca07fc26b0c8e1b6204cc1090b4e0da43be40018212169c3be86611782155422f800105ca0d1437140018212169c3be8b3f06c22f042aa8871126203b44c780ff120a180c4a3867904e21a344ae85db00021d0431b84850132023207fc1090fc9014608485a70efa24c42a3805101fe227400a89810a6a13bc40940ff88fe04242d3877d0a8e13d4392885080a304242d3877d004a260407684f100a103b608487c080a314d40db4025821225741e6849b004a1dec3d98051017e1734069862b035e14e4076898f099e03fc2bb846d05ee169c3be87330bb6323207fc5390a8e143c3be81610b4e0d4419f835c81db158c2d440518f9e1dec084895d079a007c4db89e31aaa24344c78051113a041400a84dd126212a419e852d0c5501462b18109003e26dc4f1890d09ce130c07f8905055e2744648832d0bf60cf4498402582122574012889d00a21df417b85a680a304244ae8025113a) (ReplayFast.packedGroup 6 0x304c27d418382121154587860b021505f60848535004a26020bcc1090cf225d401c41778216021e17882f30c16115404385350d3205960848679007200544984137871e0e34046410b8bfe11fc50840af85ca11ac2288565030e19ba008c4490021021e1fe892280ff0e2c231403b821219e44c784d10071004e12880ae80230f141484005836e26da001c005051a11441c7842d071a02340c9846b000610f41fc84f08013243418e8214800b01fc1608009000a089c5094005801200141a78355068201fc008842d03260234356801f021207ec1d381788023004c043807f00761ab4008403b8ae20eb2008c005069e0d541a0801f021205e2004c005069e0d541a0807f003e0424004831b0d5a05e2004c03b063201fc241808d08ea0bb4002834f06aa0d0400f810900220024356810b0ae205e2085c013063201fc01d8483011a11d417680110012021c3568005069e0d541a0801f0212042a043c18502f90046009803b063201fc241808d08ea0bb4002834f06aa1ab40438165002204dc28881850179059603f82c105da00ec23a816502122c3a0b2c43503ee0a4a043c2f701c500ee15186eb0009004e002807f05821bb4009803585320db2009c035000a11741a08109002608dc12a8cf2802700d429d854b08de004a01ac6ab000a0d3c084851306aa11741a0831500fe0b0400f8679006a0c6c04384eb099600e44d28981121a08540ca810717460ac40ec8adf158a1e0c025874b0fe61f5c08a84a901d20f1c1d6841f0aae00ea043c74f0712134a01ac109131e00141a7835508ba0d0418a801f021226944c0890d042a0ac43df400582ca00d4322807f000a0c6c1f686ab02121ab400f86dd010d059601a864500fe001418d80030d5a007c08482f709f20aa421c86ab0582059409c835b011a120c116805f03960b841db830a82cb0aa423383110112072c11640ad8872022c11c8776810f01244d28981131e24342ac8c1d02bd00d603f80050636000c08486ad0582007c05684170dde1abc286846702f1001617b807f05820a4c10386ad0212007c03f82c10d56000c2178291010e19fc01584f9052610e432288850dd20f6c15481eb0dba107c6438151006a00140c184c90a1e0c440b28049130220b4139890c810f01fc16086ad00061abc14883db06321aac084801f015a105c377850d0a16021c233810b899205e2015c41b0056108a043c2a90386021c0bb808c810f021c17b810a83870aa4217874f09d6060c002810107d621ca0bcc981131e24344298214800701fc16081cd02f2000c1f0823280070734356807f058209dc198842b078a18d412a80ad0386000c11e882284ef07340bc807f05820dbc119c4130021073603f82c104ee07341b7823288b7333c02441cd8582073419882550856004a13bc07f05820a4403f82ed0467104c00941798d5a01fc160817904660dbc22d4233858208cc241847500120bb431a825500061a1413b8237104508ce16085090466002222dc009082711d4119c643054505e6084881480ff1ab4119841300fe10bc08486ab003e26944c0882d05520abc22682a3082e12240698ab7084a028c3ec845d04c21e140bc444d803e04244c084d9079a0df417b85cc86fb19140ec861306fa2b1a212c1d901a62adc19a8a46882f0d540da86ee882719e4070423388de04241198b0f069e190c5dc82a385ca2aaa119c67901c208541198109130108ce08486ab134a0424587864308260a8c1a48823177208ca209c01f0c86104c55c87d90f0a21aa209c35509321bba204c5130a460ef61aa86ee83270b040c94017802e24c21a3c28d09550bfe270834509850b7e188850f0aee028c43d887508b5036629b85a706821bbc06c82098282082216ac39902120e5c0468395090608b418b87d3051a184c31e89a50d5e08540ec859b00be120c482821505fe09ac3c089d30b660f1c20b842509d609c20e5c8470472072c33842c780e2058a00bc0170d4e05d2162c1f10c0908ae210841b00be1232007c3470456003c09a8310851f135c578427993b21f6c61e41bf8ca611420dec653089904c6098889880fb127426040178d52233c00b891b10ba1a94495807d123e0f340de8cf1142e221c06884dd0ff2249c35186c71266187c3e28d5705aa06fc52d8788837f03441e684dd0c3e1f1456381d51aae0c541578835088a1c343fc82cf008e0a3c62b82790faa1edc204846d0e020d14261820b140606fa147c4dd01a220043eb86e5095109e61f689e905be0ef43d582930e3a07ac66f407d80fa1a8c369407d80fa33c20d9c05f0902069e03880ae80fb1a8c49980170e021a8c35488cf059e06cc13c807d05aa242c00b86a5125624cc30f84d50212217417e888701a2355c162835d0ef6249c28989d9058e0d1415c81a7088e11aa13cc0170d4a24ac35189330c3e1aa4467804701a63194209852d05fa1dec4e3888713b2201441e888d0e02288449383450d2a0b1c272846b0bb221920d9c6a9119e0abc00b86a512561a8c4998601008e07644478aa314e61dec4ec87db058e249c17e88870a2a20ba03ec34703660c34188827900fa20a403c84bd037e058a03ec4a30a2201f4670805c83670d1c0968131026a0a3c007880b00b601dc2a8808d03661204057453380f2098215cc46b0572118a272c34509c9)) (q (ReplayFast.packedGroup 6 0x1b0c0798871128e112c14a805d0aae0bc40d48215067203244d080e5055e10544c0877b0f061e044e389d90fb61cbc4e9883d05b601f448686cf028a2574277814f011a065c2cd81ef00aa125c10481cf1996176463e835d0b5a076c2978c46841310c408541ff83420b742d1414f837612042b585130e36332c37341458d8603cc26b828f04c612d425c804f0806100434d8607029e16c203ec7c70411006600a8385121a006410f824100fa0be441681730f12270c0af81b880fb0d140ff4019802a04dc0dd8385121a0d8412083450aae087c13681ff05f2251c438882d02e603cc36182b70f121e345e687cd1302098c25a849500fa270c0a2820d0c3e0062136c015070a2434367813703760fa41208345099607fc26884d705f220b44ae898102e6120411687890ad6332c41c85130a2e0c9c3734241802a088e17c822283ff0be44c7414586421b3c4e187931072278c18386e7017e047c0a2851303fd084e36686cb065506a622087bd0771068617a8450832f13bc228846306060bd4225805d0d26023458784810b3d05ce1b083851a4220fa097c0e901e60bfc4c740ed868a138c2e082388127011c06881730725005600a86ad002a087c35380ed00fb1ad410a401580fa0bf400b8175002a21a4351801f039e087c15089050126139c03f831310b60bd466d8cec81270bf400b81750d460a84482807d003e073c36e898f00921b0c43889470512087c311801510d2008c0ec8cdb04d60abc3bd878113b21dd44e980f70482091428f895d012601ac034812f06c20b5c16c8269038a03d432f412f88c6114422583188127087c13589c70f3e21a4136890d147a086c04981a080fb0bf400b8175043e005443486a3003e073c17982eb042a011c011812f01a62414681877b100a065c1a284e700fe118c189865306c2216c35d82f501d2166c2ec807c832f005443482eb025e0bcc10a86a3120a340c4e3879f0ef627644a380d30046007c0e786dd131e2acc4ae84f500c206a41388353078e0f5421082970426083c0cb428b83de19520cbc2af01ee118c15c8361112e1744486828b032e28f214bc01510d20bac351890505e604bc10a8d030ef6276401180d3131e2acc4ae81a904e2018427a8947003e073c36e8353078e0a5a1a9cd030ef6011c157848f0b3627dc2ec878113a61e0c3eb880501a612942d684a70c2a188433d851b0b7e17b42578cb30db50a5e02e844b02061074239808d161e111c14b8450835313d435182dd06a611ac18c82f50352216c2b9435385e6085448282af008e112c18c845106c21d1416b412f803e0d5c26686ef0c76192c3518b0f00ba144409a812f08d6118c15c8303073d0d3e146881685fb087c17e801685db11fc176867485fb0bf40ba801506161c3c01c42fd85e6085417e80ed81da26da19dc6ad02e90ca614683c2863b1ab435389b6863313d418182f50f5a023442d87a085c3103403f408b81160b82189c34500fe15cc3a68462861721a444f41f7872e13a20c9c19303ed0bb6000856c85c3112c19442c18e0e1fb2105c2a905ca082a14cc385067e0c2a10fc9a505f224ac1cd89a70212087a13bc4630772112c22c426d899a0d2c3778845003e13d42b9856b08962ee4240864f011a0e5c30642518c160e0211dc64b0a65058e09a82c702c61064128830e80bf118c0e683b8802714dc14d818d0d26093c1a98b6905be120402f8012800f001c11d887484ab07bc461423d870a1142114c0d1045108e609b84628453020c5e341579046222412c8261045205640ad815700e201dc04683b9163e10da11bc4cd077908ce22b8260825b119c096808c84170a34344848503ed06f62ab81bc80f706c4046402f84ba0964017807a840f112c23141f7826e059207ec4e7089603f20e6c44b0529072e1a2846283870b0c0848a54838313844c741b7839e26942ef895c82fb0a4403f83f882cb0a34228415d81a2123c079836916160d943f18b5f0f0a1e3c1ec8ac705b61e8c1368767038102be28b84e108820f9c0b3408785ca0dba03fc34508d500ee1a285e68003000410a803b0d6a04244c082f302c900ee0dc800180fe007c08489b700760a744d28455161e182c17786130a26000419b81d902ee1cac4ae85db015d01fe00f8109136e00ec14e89a505de144c2d382f1042a0fec416403b821200ec2d38177036e0bc44d2817d042900ee251850b003e04244db86130076241403f846b1262021c2318215072a0574486403b803e04244db85351302128c28586130a2600ec4c7846b08c6021c1b082150672034c5de86bb0f06271c07487d7107a130c26583f68077142c23581090a6a260424784ad0946142c00f89b70cfe021c2188215055e131c265820b0f5a00ea0dbc109003e26dc30985130c820a742858535094626040db81b985e208520dbc33b01a60d744868185138e20f437386c9070a118a0c2c9d11059060e084898101a619e401c817907ea2c6c26389c70d2e20f45104177803e04244db86130a2619e423f8177042a060c320829d0bea1ac419b850b0a1a06e44c085cd00720d74446890d131e138c0fc85c10e521a4c20c842d0d1209ec1894183803e04244db8177042a11fc30985130cf2060c2868535094603140dc89810b9a0ce401c835d111a24344c787c709c607e43948693076e) (ReplayFast.packedGroup 6 0x29c06bc1cf0d46085465088030f0a076435680ab842a20b42e68ac6814f0854084882d0d5a0abc33c8039014a00a408481d9008e166c2e68981158e136c3bd87830afa27643eb898f07a62e04051811d08d6118c3298361070a04dc16b82d9121a023c0f880ef04ea17f2051c38d09d1026e15f8048812b109c228407783b2148c212869f0145015e1538295026e015a032c2f7006f00dc00b40618e6e1fa4029855f0136160a01bc18b002a0194357803680af10ec231404181ee174201bc015014e015c030821f002a00dc0e1833b042a0104351882d055e10943cb895d131e03ec161404180820f7c4164041842a034c29181d9008e0cbc0cc8cdb05f60abc0e787ed005202943bd8783138e10943cb89d90e621e7c070898f01be0534035806900ee243451e832d0242048c142804080ef17fc16a81f7023a118a01bc0e30d5e005c00a80a700ae087c030821501c6005403b86ad002e0424416826b0ef62764055883301d220c43c089d30fb619e4052802903b2011c0ba803707fe17fc04a81f103de03d44c784ed01ae10c4261811d887a10ec1138317011903d6135877b13b220cc4e3879f055e008c5bf848f01ee03d452687210e3a1e6c0c783b281af166c084845108d6155c0c3845f0d0a184c11385af087a16f44c78b7f185902ae084836106c624341a580ab081a1b14377830d026a089a055c36108a102562ff81750212011c146816501f611ac116898f0aae061c0468b7f185a0fb41564037821220b433c80e116e20b94146816507ba11ac1b080d7030e20cc418845f01d207ac1a78cc3068e12240558037023901de00b82c3002901963f68a5480c3005410f80e3002e06a403b81cf0c8a0ca435786dd035a0294416821500c20d24486833b00461b040cc85231a06034c3bd8783138e2764398879f065a037c0a68a3d03e2048404a863e80c31b740d680a7113a20b415780230332073c14f86450dde1ab428981751a06034c6088783131e1cc43eb814d06462ae403280e104c201842ff81df03ca113c22988c709a501de0e7829f0c8a1b740d683570dde12640da8b0f0542103403b86850d0e11442ff89cd091106a600b818b8e26005203bc357001e01dc098843680ef01dc0f2825e81bb10f41d640d781ba035c40a40e381c6005c00a89b7021231a2071c0170e220052051c4d90c2d017e09a8b0e803324140848902802b006435680150032017c1da81cb0682087c1aa890d05ee21a417382f905e2062a02fc019002a0bdc43482e705f20bc410f86ad01c6072c051805f121a062e438898f042a24144c087f90315017e220805e8147005400c80e303960bc435680a305ee21a417382f9074a087c1808161020e21c44c78215120a260407984d103b20cd435d837b16c5058623181cd0289038e00a82f100321ab405182f710d20b9c17c801f06c20e141db80e30dde06a41a2807f0aee182c0b041a9931e0854482898100121d920b9c90d131e085448289810012024a071c015070a0bc400c86ad01460bdc43482e705f2007c0e7821f0a2613344868107037601fc42d821509ee0bd2051c019002a0bdc43482e705f20bc400f821f08ba1ab40b9834503960e141c78137071a0edc07186ef0b2e15dc309863b0996138c05181b7000e04fc4868107042a24144c0895d0b1e092a09fc2c7170a059a071c173039604dc1c7838506c2117435682f710d20b9c17c82f1099a14dc48680e3027e1ba403784cd10b608544828981040a0c7c60c8a09086d05ce22e82f710d20b9c17c82f102e606a4377846300ba02ea0d4c6ad03fd05ce35682f710d20b9c17c8137076e06a40b982f70d5a0bc417c82e710d207fe28981bb90e2263c10a8905045226020d4c3610d5a1b740cbc557131e24144c0845b179905ce2cb87ff0aed05865dc864e8033006405c801482bf0a6c0d440b985f226da016c071058e02e40b34019805a0064231402d843e005400c82f906c20e1409b8241005a263c0a7c82d01e60e1448682b70d9e04dc0dd836105e20ed40b982150f120c8407287650d761e4c4c080bf060e145c086c11f02c100b648682f9105a0adc367894705e208540238321021a03241558415025e1dec4e3898113b21e4441e852d05ae0c14510802d15f6071413486190131043604780ed12ba01f427085170b2d01f61908047021a0adc3678871128e26042e684dd079a2e8c60c8a79056a1dec3c189c701de1e243c887d7107a0b5c182824d005a09a43194019803209042258345002a0a542ab821f05f220b44c780f300fa18a40a786cf064a065c1b5898104161ad4277830108960a5402e821506be07640af83b90f020624349856713a62bb4104804b039e31f40ff420b843e0054120801905f2155c1a2844b052a01f40a786cf131e065c1b58981060220b44ae84d70d6a08541af8b270cd5065e10f80150aae0d1422582950482053c192882d0c52263c22083b9069a085404981d902be26043bd87810a2e1f6c4e9820b0efe073c63e81968417087c0ec8629105a1b0c079801512ba135c07f84b504161a6c0db85ae829f18a44c7882d0d8603cc43883a5121a0bc410a833713420abc0ec898113e21dec3c089d913a620fc16d814506f6135c4ae819704e2328412481ce828b110419f83b880fb0d1410f80150482006417c898f105a)))) (q (q (ReplayFast.packedGroup 6 0xccc58e81c900d21a42016c1e31301002610f821503b2005407c819d0fda073c41682a9055e0024043802d088200dc4c085170efe0384551803d0ef624344ec814505ee0d8420c8039090a29840e0856a807b00541bb8337055e087c0ec8aa307f603fc0288c610ef6141410d89d90f22161c32e8769016605ac5dd4037805a073c10a8009010e1fb4416801501f2067422082af0552087c0ec802915460fec3bd85130a3214a44ec8037121a051417b8361083200e4242810514c215ac4ae84e3131d00de10f81d9055e2a8c3bd89d9002a0ddc32e805118c20884059816b024e1d642f4402d8012021c010c7030029002610a87ed105a0abc00a80f9033a073c15482a1043e07640528029003e000c17b86ad0b3600e407189810b9a02ac26d877b0f061e044ec87d713a60f4c5c0800900421064382831707aa0df2010c35507720c340a98135044e1bba004c79113b20854157821f03b2011c00a890d00121b541bb865d060e18c415d81f517520eaa00cc43d08c5005601b82f1042a00f40168021006e005410f80650e1a1fb415080c90672065429387ed005202944d88019067a1dec3c189c70e5e1cc441e80450296047c029890d070a1f1c18640538192065451383390a4e052c15780470d9e03041ae81250152184c30c83290bd617b42cd873700aa1cb411884db15c22c74048805280cb00b400a870d004200dc3de803d043e00b43f681cf105a0a8404a882301ce243419086cf055e1ef41b08137076e023c038834301c201f403281af093e2c3c177840d14fe0982032c071058e059c08f80bf060e2d4c19e406188621a1201ec223006d00b603d831d005a02e401b402d80ca008401b802d002a087c01e80a100c220ea050c2e90541018635189050536148c10a8c6708ba251c438889d037601840e881d501420684231843d01762c3c11986ee81430abc29184db163a06541b08385026e2834486808f01d60c7c125871915c21e0c39a87d71572014a030c2af0a46136c58e8871045206544a38ac7158a1e0c3a587f30fae046c08a81fd157212a41e98b8100960184074895d078e17ac16e831b01ba180c20f8bb9161d00f641d82e707ca148c051867905360854633845d007a07440ed80cf0772114423181dd02f6095c0508142819f0abc1c2890d04961dec3c189d90fae21a426d83bf01bd00f62ec82af0b362b1c3bd87830f0227643eb89d3007a2ae42d883bb07aa1a8c44e80cf01be06fa051c29b08ba1fb40e780390c8a21fc0dd80a301c613f400681d10e9e098422b84d28147028c18b811d0471025612781a50362025206fc3610e1604da016c037042a00843de8015043e037c33c80b905ee00b43518871105a0a844c0889d0b9a0a6c081895d09fa1fe44c7810d0a2612643628411090e06840258137076e069a086c6ef017610f40cf41038d460a8444e82dd02061144235838106c2065a081c2dd054208542e6889d130220b443882f50d8a1bbc32580bb0206263c27c8083144a15f41e380ab045607441f6833119760d92081c43d17360372016c0370042037c17b86a305421a8c4c08015113a136c01b8021053608542e689470cf21ef410f83e508b600b40ee8103001a257427e867d131e12fc21e83e901760ee4377815904b900b63de8451047a11ac1b08137076e023c038802d0a261ba458e826104ce0744562878882070ffc01b80210f7a0a6c2e6889d130221c44a38679002a087c32981dd019e074412c823b04ae18ec05d807102a20ae4246843d04e213e408140cf89b617642cd8ac70f061e042be87d713a60f4c5c08b83019e2d842f240df8f7a0e943f681cf1436021c322887f0d8a055c2068a7e816f0d841db810d060d021e4db810913650086010807b85e200da02bc28d0552064a010c057043e08540ec803705f203d4416877b13b226dc0108037002a1c344d882e5051a0aa466186850ca2021c05b816480af1a8c02b8065042a005410f894710e222744168247081e1e0c3fb87d70e621cbc3bd89d9066a076442c82af0192065429184db084a0ccc06f8ae1160e2c740fe8b8100d201842e787530e3a07b40944057806e0be4123803705f220b4032889d06aa0084001821f039e188c10a81d9002a126c06880ab0ef61e042be89d913a6263c2da805712ba0b7427981eb03f62d8c41880e906c20eb41dc843b00f503ee30488090301008601b82f10041029e15b860704cd01b615480e68043087c10a81d900ca00dc00a80a700420cd403587ed1942200c3c2870d113e0324165406b842a0cd40ec859b105a26dc44e80f50c5203fc293819501921e0c3c089c70e621f5c4e9883d029a035c2d986e700d601b424d82128043008417c80b1842a20b44ae80ff136d008610a83ff0042073c058890d0532077411e40f5842a20b456589b6804308540ec859b0cf2042415480a5007220b44db8629066e2b2c3bd87830f02271c39787d713a620f42d980d70936008406180cd01f61b3c373852504aa311a010c0f5004203ee073890c8043011c02a8a8b0a0614942c08075038e008407587a90e5903d6073890d0d9e15fc37340e7870a0cfc0fb83b908c605ec03d40d78b9a260426d852107ed029e10f8015006e0194053821503b20b9c06b80e3842a19e408486ad01c2006422680ab0b9a260420480e6814f) (q (ReplayFast.packedGroup 6 0x744107807916e201a201ac01501f2005c01a882d05d20f9201ac01501f2005c17c8009002a00a407c801700920abc167830b002611043de821f136e007c2668237049e02ec325836102c62da448683a30daa0224140827d006a00f44c787c9078100f62718530806b122c2e14013802a03e400b82f9105a00540098819002a03e400b81b9113a0054364821f01f2005c0298415039e271c41e8a210c2601cc0bc895d079a1112009c30b006a032c00a80f9002e00f417c882d0012005407c801700920c2c3e3821f10e226dc05d829b003e14dc06c8013076e10641c1895d05be1fe418487ef131d00f600a80f9002e0be44db801f0542002400a802901f2005c02482bf06161f1c10f89b705361bbc0c6851310b606ec11788970c220744101820f050602ac27987830f0225740db8b7a806b243410f80350a5a011410a80d313c60d743bd861f0c32189c3c883510fda00f44164045802a03e41788016806b005436a821f01f2005c18580cb0092011c18f82b117461dec3c1878113b21e445c487d713a602e400f81cf008a144c5e3804b04e621245548269038a014401a81f303b60f541664051843e188430a803c80970be4416403d85620c7c00a86d500120ddc139884904d200f2022c01f039e002400a80f9002e117418f8ba30f02274c02382b10daa087c3bd8b890f22276437780450c260ddc13988490eca2aa401a8269038a161c0f9876903b60f543b685b30b3a0892022c6a3105900d600a8377043e27a401a403d838a026201bc0f9002d00a618e80530fda00542d382f7005100be31b817e8053073c004829f00a21fb441682a1113a1ad410a82af005211fc01b84ef0bfe01cc17683390192000417784b10efe158c0c4898f04e203cc211804b15c500a610a82af113a02940148009053e005436480e1005e0b9401e8045131e135c032851702be11041b08a610f12270c3c98055121a0ebc20c82c7054a017a02ac32113c602fc05b404585ca0024270804509760bbc0bf8b0e807b0b9400480150f8e00f402a890d0ef6263c1bb89d909c220c402281eb097601a61b78b0e805f0854157889d002a1af4004829f0d92087c24d859b0bb60034034898f00ee00bc20a833901921dec3c1878113b21e444fb873113a632c4035890d0e0a32540a08189061e222c08f814880d70ddc32e8a6b00d60c1a03bc21f0bb6166c15780150d92002418a87bd0f8e00f4064890d0ef61e042bd837713b21e444e982ab10620c1c658806b81d607bc092873e80d3087c2ed859b055e005435e86c90012135c07983ef0fbe1a840f7805500ca057c1b08a610a021e2c3bd87fb0f9608fc2df8659021d019619c866b186a039202ac009002a0c543de87c702220392017c4e1005d01460e787ed003e26da022c54108f2163201ec3150a561ef2017cc31015d000e00a8703002a0b0400a80f9002e26dc00189b7002a206c004801501f2005c22e802b113a0a844c0829b043e191443f84090d5e06ec017800d09fa038c3a781d104c2115c2698157161d00be00a80f9002e002443f864508ba0a6c2d583170dc211d401e8009002a134c017843904f6099201ec87f0c8a117414d86c5040a055c331860f03ca023412e8437020204ac0ad80bc8007000c40d402b802a03e450b4009802a03e400b82f900120054380831d0012014c04d801501f2005c4c0802b12ba002410f821503b2147c401878505ee02aa015c02b0073005407c82f9002d00ae0288433136e1abc0154035843e166c00a8657056e1b5435e8791100a210c01a8307157e1bd4248812107e2199c2ae402b936e002410f8215008a0cd441682af03b2260406982c90f02274c65082dd0ef627641ff801501f2005c33c8223007201544c784e3063601944868341007a0ec42c986ef0aca00aa032c73b0cb901561578015043e123c4d0876513fe0d9c2688a4d0ab60de404b40538e020052028c0150e020022022c009002a1c0400a80f9002e011435680b8808b005407c801705f2005407c8017136e00e411b8981001219e410f809b105a08540ec8a17113a1734055877b0f061e044ec872f13a6328416e803d131e134453080f30fc213fa01ec38104a213cc13f847c807300243838014801300240e740378882145c3bf4009806e0bc400440378212169c00a40358daa21da004c7ed1362005401b86c9043e18a436e8009042a0764052802901f2067441682af007a26040228051007203d43bd87830f021c0c1fd87db0e5e1dd44e985130a3a14bc25880e1006a1a6c02985ae806b0b9419a8047002a01942c6805508f21a4c0fd803506de1942032c047099613844c780e501e61bcc25a405585ca15cc2c68557090a01544c780f3108101562b0875a80a70324157833503b2011c4fb85b3080e10140fe8371022e06440a380b50bc6090c10e85e480a3005407c82f70339011610f8215001200dc00a86c9105a0abc01e8981136218a436e81d9008e03e40ce859b05ee01ac01c80f5016203243bd87830f0213bc0858073100a210c39789d30ca6182c00080c5049203c43bf83ed04e21d5c0c485c705a6044a01ec62901a628844f28c90806f1fb40438247010e1fb410f89b1003e0854004801501f2067400180770a46034c19a81d9005220b41578ac70ef61e0c4ec872f0e620bdc01c84db03fa) (ReplayFast.packedGroup 6 0x271c39787d7107a003c4c084fd0b9a05cc06b80450a422c1c6028033049a110c30e869b05162152022c007042a257426f889d001a260427e85cd02e632e42038b770989010e4db8215136200bc19b8905113a355c016c00f005900be3de802b003b007400281cf055200ba01cc029152500be04b81cf005601a200ec007055200143de803500d6025c130804504b201c415e8043042d001601482f9136e0bdc00a800f003a0014017889d042a260408383390a5a00e44d88981042a03b44c781bb09a2123c446816f0c4a243403d87c7072100e600282150672003c44e810713020074017847f00a206143c187d70fce263c27183450e5217042b68001003500be38086c9001e0074002889d136208544c0810708fe0ce40c28783138e1f5c41e87e71442263c30984e30e520e72012c2a10679007601082f7136e00541508007000a149c1ff800f042a0ce46338871128e22744828981032a301419e82af09b611145618ae10d2e124c2488783138e01d43c4801d0e6220f407783330152052c02580910f461e9c3a880a70251001601082f7002a00144db889d005e0a8401289b1001e1c0400980ed02e500961508441001e11fc0398177012a15dc2b1802502e500be01789b108821c0404d402f806a01ca002c2f7002a001200dc42d00c20232002c2a1000e0124017849b07fe006c4a389b7113a08544868005120a148406884db008e1ec436783d71746024c3818c0515862c1c386861d0c5a1dec34d84910f12201c2f784290bd61e445d48811103a1eac31783f104de00e42df401b809200bc4db889d042a243406884db13c61c343c189b10fae006c0354049936e1c0c386806d1361009604c802500aa014c21a4025800e04d404c8439004a0cfc02480ad086a0a5402d8217040222146624049826a10e4012833f027a04b41538671110a0c42017c00f1301006e1e38cb8800f0084150800680231d840d1400b82e22c2a003c02900ae001c4988011136e002c2594007802a26dc17b8006801301742518572800f241410a82af001e260402b8011001626c444e800912ba1374003852d0672105422284c7138e0f1c34b883d0dce184c3128088800f002410a889d005e003c2e6801100ae260400589b1120a1104009890d0642024c4c78345000e18941ae85130aee004402b807f03960bd409b847b161d001e00880068013004402b80ed05ba0ffc10a800f0b9a227448282af008e2604438898f0376123c26880f3010614a4556800907da0fcc14987ab03d61e945b18c230036012a017c905055e004402b800f1302251c02e846306c20e1409b890d011e1b3c190816d174630644c7877b0f0603a44ec87910fae03744188305060e257413481c5023e174c2888513006500460148015136e1c042d3801100fa015c4d882a901022c3c04a8590802308544db80570b4e26c4008802f066e003c4c08905009224341bb805f0a26128c000850b01a60bdc15186bb113a15a407484c30375017e2d38049121a08544db8057136200440178337010a0bdc482837712ba003c4c0894710e2015c44e81790b86355c3b28c1908da1dec3c1898f01d227643c887b90ac6132442481f507da086c0f983cf009a102a024c00f1302241410a89b700ae26c4008802f066e01f417b889d1aae1e0c3eb81790b9a0d6c02485130002142c0dd84a905460f1c2428569007a02342618101010d01264d8835b00ae26dc10a8011005e0bdc042800f0b8612141548419011a05142a48062802326c4154805700fa2414007898100be11fc33a8723066e000404a889d0ef204cc2ab89a1131d002e14682e5009211fc037800b002101a601a806880c714445b4813906be3252017c29b012e01f40078081006a01ac017807906b61b4403187c7109d01ee34980a080bf11fc41180350d150126146817c800f015c009807b01b6003c14d80970f7a093c051838f026e012402f807104ae001c0aa84a3027d026e14d815f036604da02bc029136e21bc4db8a931a7601f414682a900ae1a1404a829101360fe203dc30300f5028e00780970536028c044406980d2028e368826080f707ec03d40a1870a1f1c13b402b8056073a04dc43d08d5026619f813a801300240ae400384a6000a040c0810005025e0f38002812b0a74001408986b2000a043c6b9000502160d580028017002c001407d85c6000a03dc3cb000501e61d0800280ef0214001406f8752000a035c579000501a62e2800280bf18e4001405583c2000a029c1e9000501462fa8002809700241ec40498c92000a022c3e3000500f62db8002807300242f040358c82000a015c5f7000500a63558002804b17e400140218d4a000a00ac6b30005004e1c28160801f1ac400140098b4a000e01c800900061fd2004c0210011000e24d800300130024014802c801300ac00a80f9002e0be441680350dba005401480f9002e004c22080090f7a0a6c0af82f1004a243420c8383001e01c401e8045097a0004326822f10ea04c440a404580e20b1c1bf813e807b01c412e806f045e04fc25e84a3161d009644e801501f2005c009844100120bc410a80d1006a087c19089e301261dec3c0898f13b21e444e98a6b10921c040f58219039e00f4177802508fe07e201ec01501f2005c00487bd05360bc410a821f00e6096412e895d004a))) (q (q (ReplayFast.packedGroup 5 0x22740098905003600440018007000a2574006803b131e135c1f7812f008e0c7420a82ab0ef60d843ed8c29037a12e2009c007042a2414157889d00060044023800512ba251c4388029002626dc4868321003a260426e8d57004e1dec3c18039131d00760038003005226dc10a8011002624341908905055e00144ae801b0bba2274023894710e200341d2849b007604bc4c783ef09ae1f7c0f8801f0c4a03ec00e80250d762b743c181690085007600387df03de135c1f786cf0642011c06680c3003a1c843a487b3106e1b9c21f87e30f1e0464053401f805226dc0a7815e80370a8410a80031362007c4db889d002200144ae8947074a241400d8337005e032420a87830fae00cc4c08179088a14b412687150792060c425861d0bd500ce00382150006007c4db84150ef62764008800512ba21c4006803b131e135c1548032805f085400189b1003e26dc00d8337120a0abc44e8011008e00144ae894710e2004c486802f130205e40b98d570ef61e0c01cc9d90e5e2ea401c81ca805f001c0088013121a085400189b1003e26dc00d8337120a2274002895d001a0e9401d812f131e0fbc26b802f004a1aec3c1837506e6010e39783d0805f227409789b1003e26dc10a894710e20334061801d0ef611dc4268714803b001c02389d90fb609e45d484b7097207bc24a847108d21fc200dc0031362006c008c2f70542004400cc029136d004638080070d92085448282af113a00144ae8947039e004420a80c90ef61e0c4e389d90e5e1f5c41e800f130205e42228a21049a07f401783c7079e0f2403582670c3a0de42f84011839e0aa43648215120a0abc44e8047000a25744a3887100060e9400e8337001e26042e681791aae1dec3c1878113b21e443eb8775049a010c48683770cba00645d4830703ea03ac09380110e3e1d64033809d03ae196c1224043800e355c3c1872f0ef6276415783a5028a0d8420c8705183220c40478c6f01de0b1201cc007074a0d8409b80df05ae023c1628c6e8027000c0094033866e1b741d280f300ca03943ae835f06020dea00dc035005601dc2428137040e006a017c1911765007603b848500560bdc0af87bd070e0072001c029000500660038215105a0abc44e894710e2009403a8adf0ef603ac027804d13b2029c133872105a2074c4614003945a00a417b82a1000e26c410a889d000a257426f8039136e251c0068905055e00bc19c85270192065420a81c700ea2b7c3bd8783131e03a402689d90fee037c00c8095000611b42c18557099100be00389b7042a00e44d8802f066e2414157889d000a257426f894710e201b4021877b0f06) (ReplayFast.packedGroup 4 0x960088215055e0084011894710e2270c4e7883905f600fc01281d1078e011401e882113d500b6008800b003e00bc01b8215055e00840118047128e21c401d80390dbe00b43c487dd01ee013400287bb0fd6010c607803e805b004410a82af0042008c023887113861d8c028805900910066005894708c6002c008836107320e5c23080068013002c02d89b100aa0d1417080090e122c3a007c00f006a01ac14f8018800b001401640078082001a009c0fd0025016e4228012807f00fc01640598b0a00b202bc21100590156273801280a7340c01640038006066a028c0c70059013e583802c809b001c232802c80972b9c01640498baa001a022c3c90059010e2d08006807714a401640398a3200b201bc48f005900ce0f78006806316ec003402f899e00b2013c0d500590096250802c801b0034003401f87de001a00ec52d0059006e069802c801f003c00d806a8003004c045801d08be000433a401d8026001c23f84f50d1a15b41a2827080371dbc03b40198026001c04b80590062096c10b4017804226dc38880031261004e00180210f8100460018016801700dc001c01500420bdc0014005801630b2001c2a10032001c44e800512ba006c4c084dd0026085448282af000600444a384450a5a08d41e781bb0f12037c0e5401b842a)) (q (ReplayFast.packedGroup 2 0x3c002801b00a600743c187d700ae263c02a82e10026000c587845f01010016008800b004226c4000895d005608541578023008e251c4388009131e00dc017801f005a012c0278027004a1e743c487dd0f6a01342ab8019121a1b3c1b1832d000e00cc1438727147a1fc404f80050062141c1598795060d) (ReplayFast.packedGroup 1 0x5401082a10052004401089b70e1e004400580211362005c4db8905042a00ac000800d12ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,Z1822,(R u84 Z2693 84)⟩,⟨⟨(R u7 Z304 7),Z3942,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),Z2055,Z2901⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,Z1447,(R u37 Z2278 37),(R u64 Z3266 64)⟩,⟨⟨(R u71 Z746 71),(R Z4137 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1581,(R u64 Z2451 64),Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,Z1868,Z2765⟩,⟨⟨(R u71 Z362 71),Z3959,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,(R Z2138 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z602,Z4068,Z602,Z602⟩,Z1507,Z2341,Z3322⟩,⟨⟨Z780,Z4153,Z780,Z780⟩,Z1604,(R u57 Z2499 57),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1098,(R u37 Z1910 37),Z2792⟩,⟨⟨Z441,Z4009,Z441,Z441⟩,(R Z1309 u28 28),(R Z2218 u105 105),(R u57 Z3014 57)⟩,⟨⟨(R Z651 u69 69),Z4090,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1530,Z2366,Z3386⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2616,Z3666⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3921,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1128,(R u37 (R u7 Z1973 7) 37),Z2834⟩,⟨⟨Z484,Z4028,Z484,Z484⟩,(R u92 Z1373 92),Z2250,Z3167⟩,⟨⟨Z701,Z4113,Z701,Z701⟩,Z1553,Z2408,Z3469⟩,⟨(R u84 Z894 84),Z1756,(R (R Z2673 u20 20) u60 60),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1005 84) 92),Z1839,Z2722⟩,⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2059,(R Z2910 u128 128)⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,Z1487,(R u37 Z2294 37),(R u64 Z3273 64)⟩,⟨⟨Z758,Z4141,Z758,Z758⟩,Z1585,Z2466,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1053,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1226 84),(R Z2143 u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z625 u5 5),Z4072,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1511,Z2346,Z3328⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,(R u64 Z1610 64),Z2548,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1107,(R u101 Z1932 101),Z2798⟩,⟨⟨Z452,Z4016,Z452,Z452⟩,(R Z1313 u58 58),(R (R Z2222 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z673,(R Z4098 u60 60),Z673,Z673⟩,Z1535,Z2371,Z3432⟩,⟨Z833,Z1723,Z2639,Z3701⟩⟩,⟨⟨⟨Z261,Z3925,Z261,Z261⟩,(R u7 Z1141 7),(R u101 (R u71 Z1999 71) 101),Z2841⟩,⟨⟨Z493,Z4032,Z493,Z493⟩,(R u92 Z1427 92),Z2257,(R u122 Z3201 122)⟩,⟨⟨(R u7 Z713 7),Z4125,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1558,Z2414,Z3500⟩,⟨(R u84 Z906 84),Z1762,Z2679,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1013 84) 92),Z1844,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z335 7),Z3951,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z559,Z4057,Z559,Z559⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u64 Z3280 64)⟩,⟨⟨Z769,Z4145,Z769,Z769⟩,Z1590,(R Z2482 u128 128),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1060,(R u101 Z1892 101),Z2777⟩,⟨⟨Z387,Z3979,Z387,Z387⟩,(R u57 Z1242 57),Z2191,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z631,(R Z4076 u60 60),Z631,Z631⟩,Z1515,Z2351,Z3337⟩,⟨⟨Z798,(R Z4162 u60 60),Z798,Z798⟩,(R u64 Z1626 64),(R Z2565 u58 58),Z3651⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3902,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1112,(R u101 Z1937 101),Z2804⟩,⟨⟨Z456,Z4020,Z456,Z456⟩,Z1358,Z2227,(R u57 Z3116 57)⟩,⟨⟨Z681,Z4102,Z681,Z681⟩,Z1540,Z2376,Z3441⟩,⟨Z864,Z1728,(R (R Z2644 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨Z287,(R Z3933 u60 60),Z287,Z287⟩,(R u71 Z1161 71),Z2035,Z2855⟩,⟨⟨Z500,Z4037,Z500,Z500⟩,(R u92 (R u84 Z1431 84) 92),Z2262,Z3211⟩,⟨⟨(R u7 Z723 7),Z4129,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1563,Z2421,Z3524⟩,⟨Z935,Z1787,(R u84 Z2683 84),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,Z1852,Z2758⟩,⟨⟨(R u7 Z340 7),Z3955,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1217,Z2086,(R u57 Z2925 57)⟩,⟨⟨(R Z571 u28 28),Z4064,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1502,Z2335,Z3317⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,Z1595,(R Z2487 u128 128),Z3613⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,(R Z1072 u69 69),(R u101 Z1901 101),Z2786⟩,⟨⟨(R u65 Z418 65),Z4002,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1250 57),Z2195,(R u57 Z3010 57)⟩,⟨⟨Z641,Z4086,Z641,Z641⟩,Z1519,Z2359,Z3359⟩,⟨⟨Z803,(R Z4166 u60 60),Z803,Z803⟩,(R Z1656 u128 128),Z2594,Z3658⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3906,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1124,(R u101 Z1941 101),Z2817⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,(R Z1364 u28 28),Z2234,(R u57 Z3124 57)⟩,⟨⟨Z693,Z4109,Z693,Z693⟩,Z1547,Z2388,Z3449⟩,⟨Z882,Z1735,Z2648,Z3715⟩⟩,⟨⟨⟨Z293,Z3937,Z293,Z293⟩,(R u71 Z1169 71),Z2051,Z2859⟩,⟨⟨Z519,Z4041,Z519,Z519⟩,(R u92 (R u84 Z1438 84) 92),Z2272,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4133,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1571,Z2432,Z3546⟩,⟨(R u84 Z948 84),Z1813,(R u84 Z2689 84),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u84 Z998 84) 92),Z1828,Z2700⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3943,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2056,(R Z2906 u128 128)⟩,⟨⟨Z535,Z4046,Z535,Z535⟩,Z1462,(R u37 Z2281 37),(R u64 Z3267 64)⟩,⟨⟨(R u71 Z748 71),Z4138,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1582,Z2457,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,Z1869,Z2766⟩,⟨⟨(R u71 Z364 71),Z3961,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1223,(R Z2140 u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,Z1508,Z2342,Z3324⟩,⟨⟨Z782,Z4154,Z782,Z782⟩,Z1605,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1101,(R u37 Z1911 37),Z2793⟩,⟨⟨Z443,Z4013,Z443,Z443⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2219 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z652,Z4095,Z652,Z652⟩,Z1531,Z2368,Z3388⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),Z2618,Z3668⟩⟩,⟨⟨⟨Z189,Z3922,Z189,Z189⟩,Z1129,(R u37 (R u7 Z1974 7) 37),Z2836⟩,⟨⟨Z489,Z4029,Z489,Z489⟩,(R (R Z1393 u89 89) u123 123),Z2254,(R u64 Z3172 64)⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,Z1554,Z2409,Z3477⟩,⟨(R u84 Z901 84),Z1758,Z2674,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1008 84),Z1840,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2060,(R Z2911 u128 128)⟩,⟨⟨Z544,Z4050,Z544,Z544⟩,(R (R Z1495 u89 89) u125 125),(R u101 Z2304 101),(R u64 Z3274 64)⟩,⟨⟨Z759,Z4142,Z759,Z759⟩,Z1586,Z2468,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3853,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u101 Z1889 101),Z2772⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1227 84),(R Z2165 u105 105),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,Z1512,Z2347,Z3333⟩,⟨⟨Z794,(R Z4159 u60 60),Z794,Z794⟩,(R u64 Z1615 64),Z2560,Z3644⟩⟩,⟨⟨⟨Z141,Z3888,Z141,Z141⟩,Z1108,(R u101 Z1933 101),Z2799⟩,⟨⟨Z453,Z4017,Z453,Z453⟩,(R (R Z1314 u28 28) u58 58),Z2223,(R u57 Z3110 57)⟩,⟨⟨Z675,Z4099,Z675,Z675⟩,Z1536,Z2372,Z3433⟩,⟨(R u65 Z843 65),Z1724,(R (R Z2641 u113 113) u123 123),Z3703⟩⟩,⟨⟨⟨Z264,Z3926,Z264,Z264⟩,(R u7 Z1143 7),(R u101 (R u71 Z2000 71) 101),Z2843⟩,⟨⟨Z496,Z4033,Z496,Z496⟩,(R u92 (R u84 Z1428 84) 92),Z2258,(R u122 Z3202 122)⟩,⟨⟨(R u7 Z716 7),(R Z4126 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1559,Z2415,Z3505⟩,⟨Z917,Z1763,(R u84 Z2680 84),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1014 84) 92),Z1846,Z2753⟩,⟨⟨(R u7 Z336 7),Z3952,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1212,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨(R Z567 u28 28),Z4058,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1499 u89 89) u125 125),Z2329,(R u64 Z3284 64)⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,Z1591,(R Z2484 u128 128),Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1064,(R u101 Z1896 101),Z2780⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2192,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z632,Z4077,Z632,Z632⟩,Z1516,Z2353,Z3339⟩,⟨⟨Z799,Z4163,Z799,Z799⟩,(R Z1627 u28 28),(R Z2566 u58 58),Z3652⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3903,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1118,(R u101 Z1938 101),Z2806⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,Z1361,Z2228,(R u57 Z3117 57)⟩,⟨⟨Z682,Z4105,Z682,Z682⟩,Z1541,Z2377,Z3443⟩,⟨Z869,Z1729,(R Z2645 u123 123),Z3710⟩⟩,⟨⟨⟨Z288,(R Z3934 u60 60),Z288,Z288⟩,(R u71 Z1163 71),Z2048,Z2856⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,(R u92 (R u84 Z1434 84) 92),Z2266,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z725 7),Z4130,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1564,Z2424,Z3530⟩,⟨(R Z940 u20 20),Z1788,Z2684,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,Z1865,Z2760⟩,⟨⟨(R u7 Z341 7),Z3956,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1219 84),Z2117,(R u57 Z2926 57)⟩,⟨⟨(R Z572 u28 28),Z4065,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1504,Z2336,Z3318⟩,⟨⟨Z775,(R Z4150 u60 60),Z775,Z775⟩,Z1597,(R u57 Z2490 57),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨(R u65 Z424 65),Z4004,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),Z2201,(R u57 Z3011 57)⟩,⟨⟨Z644,Z4087,Z644,Z644⟩,Z1520,Z2361,Z3382⟩,⟨⟨Z804,Z4167,Z804,Z804⟩,(R u37 (R u1 Z1666 1) 37),Z2598,Z3661⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3908,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1125,Z1957,Z2829⟩,⟨⟨Z473,Z4025,Z473,Z473⟩,(R Z1365 u28 28),Z2236,Z3129⟩,⟨⟨Z696,Z4110,Z696,Z696⟩,Z1548,Z2401,Z3454⟩,⟨Z884,Z1749,Z2650,Z3716⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3938,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),Z2052,(R u64 Z2861 64)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R u92 Z1439 92),Z2273,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4134,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1577,Z2435,Z3563⟩,⟨(R u84 Z950 84),Z1814,Z2690,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z1001 84) 92),Z1832,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z319 71),Z3944,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,Z2057,(R Z2907 u128 128)⟩,⟨⟨Z538,(R Z4047 u60 60),Z538,Z538⟩,Z1469,(R u37 Z2285 37),(R u64 Z3268 64)⟩,⟨⟨(R u71 Z749 71),Z4139,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1583,Z2462,Z3570⟩⟩,⟨⟨⟨Z61,Z3837,Z61,Z61⟩,(R Z1046 u5 5),Z1870,Z2768⟩,⟨⟨(R u71 Z365 71),Z3962,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1224,(R Z2141 u58 58),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z609,Z4070,Z609,Z609⟩,Z1509,Z2343,Z3325⟩,⟨⟨Z787,(R Z4155 u60 60),Z787,Z787⟩,Z1606,Z2541,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1102,(R u37 Z1913 37),Z2794⟩,⟨⟨Z444,(R Z4014 u60 60),Z444,Z444⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2220 u105 105) u123 123),(R Z3024 u60 60)⟩,⟨⟨Z659,Z4096,Z659,Z659⟩,Z1532,Z2369,Z3390⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),Z2619,Z3670⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),Z2837⟩,⟨⟨Z490,Z4030,Z490,Z490⟩,(R u92 (R u84 Z1422 84) 92),Z2255,(R u64 Z3174 64)⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,Z1555,Z2411,Z3495⟩,⟨(R u84 Z902 84),Z1760,(R u84 Z2677 84),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1010 84) 92),Z1842,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3948,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1205 u20 20),Z2061,(R u57 Z2919 57)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R (R Z1496 u89 89) u125 125),(R u101 Z2311 101),(R u64 Z3278 64)⟩,⟨⟨Z764,Z4143,Z764,Z764⟩,Z1588,Z2470,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1056,(R u101 Z1890 101),Z2773⟩,⟨⟨(R u71 Z370 71),(R Z3977 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,Z2170,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,Z1513,Z2348,Z3334⟩,⟨⟨Z795,Z4160,Z795,Z795⟩,(R u64 Z1616 64),(R Z2562 u58 58),Z3645⟩⟩,⟨⟨⟨Z156,Z3889,Z156,Z156⟩,Z1109,(R u101 Z1934 101),Z2800⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R u122 (R u92 Z1329 92) 122),Z2224,(R u57 Z3111 57)⟩,⟨⟨Z678,Z4100,Z678,Z678⟩,Z1538,Z2373,Z3437⟩,⟨(R u65 Z849 65),Z1726,(R (R Z2642 u113 113) u123 123),Z3706⟩⟩,⟨⟨⟨Z267,Z3931,Z267,Z267⟩,(R u7 Z1146 7),Z2011,Z2847⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R u92 (R u84 Z1429 84) 92),Z2259,Z3204⟩,⟨⟨(R u7 Z720 7),(R Z4127 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1560,Z2418,Z3519⟩,⟨Z928,Z1765,Z2681,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1016 84) 92),Z1849,Z2754⟩,⟨⟨(R u7 Z337 7),Z3953,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1213 84),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R Z569 u28 28),(R Z4062 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1500,Z2330,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1592,(R Z2485 u128 128),Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3870,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1067,(R u101 Z1898 101),Z2781⟩,⟨⟨(R u1 Z402 1),Z4000,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1245 57),Z2193,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z635,Z4078,Z635,Z635⟩,Z1517,Z2356,Z3351⟩,⟨⟨Z800,Z4164,Z800,Z800⟩,(R u92 Z1633 92),(R Z2567 u58 58),Z3653⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3904,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1121,(R u101 Z1939 101),Z2807⟩,⟨⟨Z460,Z4022,Z460,Z460⟩,(R Z1362 u28 28),Z2230,(R u57 Z3118 57)⟩,⟨⟨Z685,Z4106,Z685,Z685⟩,Z1542,Z2380,Z3445⟩,⟨Z873,Z1732,(R (R Z2646 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨Z289,Z3935,Z289,Z289⟩,(R u71 Z1165 71),Z2049,Z2857⟩,⟨⟨Z509,Z4039,Z509,Z509⟩,(R u92 (R u84 Z1435 84) 92),Z2267,Z3237⟩,⟨⟨(R u71 Z733 71),Z4131,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1565,Z2427,Z3531⟩,⟨(R u84 Z944 84),Z1791,Z2685,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1027,Z1866,Z2762⟩,⟨⟨(R u7 Z342 7),(R Z3957 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1220 84),Z2118,(R u57 Z2927 57)⟩,⟨⟨Z594,Z4066,Z594,Z594⟩,Z1505,Z2339,Z3319⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,Z1598,(R u57 Z2493 57),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z1905,Z2790⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4007,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1253 57),Z2214,(R u57 Z3012 57)⟩,⟨⟨(R Z647 u69 69),Z4088,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1528,Z2362,Z3384⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),Z2604,Z3663⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3909,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1126,(R u37 (R u7 Z1962 7) 37),Z2830⟩,⟨⟨Z477,Z4026,Z477,Z477⟩,(R Z1366 u28 28),Z2238,Z3158⟩,⟨⟨Z699,(R Z4111 u60 60),Z699,Z699⟩,Z1549,Z2404,Z3456⟩,⟨(R Z885 u20 20),Z1751,Z2653,Z3718⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3939,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),Z2053,Z2862⟩,⟨⟨Z526,Z4043,Z526,Z526⟩,(R u92 (R u84 Z1440 84) 92),Z2275,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4135,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1579,Z2439,Z3564⟩,⟨(R u84 Z952 84),Z1817,(R u84 Z2691 84),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z1004 84) 92),Z1834,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z320 71),Z3945,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2058,(R Z2909 u128 128)⟩,⟨⟨Z540,Z4048,Z540,Z540⟩,Z1470,(R u37 Z2291 37),(R u64 Z3272 64)⟩,⟨⟨(R u71 Z751 71),Z4140,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1584,Z2463,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,(R u37 Z1885 37),Z2770⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1225 84),(R Z2142 u58 58),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z621 u5 5),Z4071,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1510,Z2345,Z3327⟩,⟨⟨Z788,Z4156,Z788,Z788⟩,Z1609,Z2544,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,(R u37 Z1915 37),Z2795⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u123 123),(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨Z667,(R Z4097 u60 60),Z667,Z667⟩,Z1534,Z2370,Z3424⟩,⟨(R u1 Z830 1),Z1712,Z2620,Z3696⟩⟩,⟨⟨⟨Z259,Z3924,Z259,Z259⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),Z2839⟩,⟨⟨Z492,(R Z4031 u60 60),Z492,Z492⟩,(R u92 (R u84 Z1425 84) 92),Z2256,(R Z3183 u58 58)⟩,⟨⟨Z704,Z4118,Z704,Z704⟩,Z1557,Z2412,Z3498⟩,⟨(R u84 Z903 84),Z1761,Z2678,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1011 84) 92),Z1843,(R u101 Z2742 101)⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R u84 Z1209 84),(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z553,Z4056,Z553,Z553⟩,(R Z1497 u125 125),(R u101 Z2317 101),(R u64 Z3279 64)⟩,⟨⟨Z768,(R Z4144 u60 60),Z768,Z768⟩,Z1589,Z2472,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1058,(R u101 Z1891 101),Z2776⟩,⟨⟨Z386,Z3978,Z386,Z386⟩,(R u57 Z1239 57),Z2179,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z629,Z4075,Z629,Z629⟩,Z1514,Z2349,Z3335⟩,⟨⟨Z797,Z4161,Z797,Z797⟩,(R u64 Z1622 64),(R Z2563 u58 58),Z3647⟩⟩,⟨⟨⟨Z159,Z3896,Z159,Z159⟩,Z1111,(R u101 Z1936 101),Z2802⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,Z1341,Z2225,(R u57 Z3112 57)⟩,⟨⟨Z679,Z4101,Z679,Z679⟩,Z1539,Z2375,Z3439⟩,⟨(R (R Z859 u89 89) u113 113),Z1727,(R Z2643 u113 113),Z3707⟩⟩,⟨⟨⟨Z285,Z3932,Z285,Z285⟩,(R u7 Z1149 7),Z2028,Z2850⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,(R u92 Z1430 92),Z2260,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4128,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1562,Z2420,Z3521⟩,⟨Z932,Z1773,(R u84 Z2682 84),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,(R u84 Z1019 84),Z1851,Z2757⟩,⟨⟨(R u7 Z339 7),Z3954,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1215 84),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R Z570 u28 28),Z4063,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1501,Z2332,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1594,(R Z2486 u128 128),Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1070 u69 69),(R u101 Z1899 101),Z2783⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2194,(R u122 Z2998 122)⟩,⟨⟨Z638,Z4085,Z638,Z638⟩,Z1518,Z2358,Z3352⟩,⟨⟨Z802,(R Z4165 u60 60),Z802,Z802⟩,(R u92 Z1638 92),(R Z2590 u113 113),Z3656⟩⟩,⟨⟨⟨Z180,Z3905,Z180,Z180⟩,Z1123,(R u101 Z1940 101),Z2811⟩,⟨⟨Z467,Z4023,Z467,Z467⟩,(R Z1363 u28 28),Z2232,(R u57 Z3123 57)⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,Z1546,Z2382,Z3446⟩,⟨Z881,Z1734,Z2647,Z3713⟩⟩,⟨⟨⟨Z290,Z3936,Z290,Z290⟩,(R u71 Z1167 71),Z2050,Z2858⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R u92 (R u84 Z1437 84) 92),Z2269,Z3257⟩,⟨⟨(R u71 Z736 71),Z4132,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1566,Z2430,Z3545⟩,⟨(R u84 Z947 84),Z1799,(R u84 Z2686 84),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,Z1867,Z2764⟩,⟨⟨(R u7 Z343 7),Z3958,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1221 84),Z2119,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,Z1506,Z2340,Z3321⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,Z1600,(R u57 Z2497 57),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1097,(R u37 Z1907 37),Z2791⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,Z1288,(R (R Z2217 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨(R Z649 u69 69),Z4089,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1529,Z2365,Z3385⟩,⟨Z806,(R u37 (R u1 Z1677 1) 37),Z2615,Z3665⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3910,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1127,(R u37 (R u7 Z1971 7) 37),Z2833⟩,⟨⟨Z483,Z4027,Z483,Z483⟩,(R u92 Z1372 92),Z2241,(R u64 Z3161 64)⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,Z1551,Z2406,Z3458⟩,⟨(R u84 Z891 84),Z1753,Z2659,Z3721⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3941,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),Z2054,Z2888⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,(R u92 Z1443 92),Z2276,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4136,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1580,(R u64 Z2447 64),Z3566⟩,⟨Z958,Z1818,(R u84 Z2692 84),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
