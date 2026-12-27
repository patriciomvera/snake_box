import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2401680 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 55531042086981) (lf 108203214782563297027211302)) (node (node (lf 918820095555379332) (lf 3539315) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 15906480269) (lf 130307900350637)) (node (node (lf 954848893111279748) (lf 100066027552796) (lf 954848893111279748) (lf 954848893111279748)) (lf 3691405347) (lf 53332287348821) (lf 2056419)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 1826911) (lf 3187075))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (lf 100617059377319) (lf 15503909063) (lf 132506789404901)) (node (node (lf 2214731789) (lf 10201653272) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488437388) (lf 16175079633) (lf 62129856929895)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 14564368537) (lf 1769656)) (node (node (lf 1318945) (lf 17046683715) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 6510338141) (lf 3211529))) (node (node (node (lf 581639) (lf 3490135) (lf 581639) (lf 581639)) (lf 57727112224777) (lf 972891882010476680) (lf 1925227)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 32437673631771) (lf 11543371820) (lf 32437673631771) (lf 32437673631771)) (lf 31339772715033) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 15100813457) (lf 17046683727) (lf 15100813457) (lf 15100813457)) (lf 17114325167) (lf 1013431976446263456) (lf 3375385))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438747504683) (lf 5436448837) (lf 68726792478765)) (node (node (lf 1677893637) (lf 100065759117336) (lf 1677893637) (lf 1677893637)) (lf 11879686313) (lf 990910679573217476) (lf 1085498367919587536)) (node (node (lf 51129505521677) (lf 117659958689846) (lf 51129505521677) (lf 51129505521677)) (lf 94905178115550791936065562) (lf 123709890977949) (lf 139104060407996)) (node (node (lf 55528088969251) (lf 126458870415456) (lf 55528088969251) (lf 55528088969251)) (lf 12416589985) (lf 13134568226422340206660) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (lf 1026915284114751620) (lf 11953940561512599404548) (lf 131407143526567)) (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307602444) (lf 778319) (lf 132507057823917)) (node (node (lf 47830433718291) (lf 10469629980) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 123709622509781) (lf 1859763)) (node (node (lf 6375596055) (lf 14362001475) (lf 6375596055) (lf 6375596055)) (lf 4094009373) (lf 105785658228184424664121374) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 14564335815) (lf 16175145191)) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 8855446076609906966672) (lf 110621361578709332567638062)) (node (node (lf 84628054252200188107210760) (lf 13892911144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855638) (lf 15101272217) (lf 2056315)) (node (node (lf 53328528777241) (lf 14362001487) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 6510288929) (lf 3244301))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (lf 89464347826477860678582280) (lf 1044953874766004360) (lf 15906726115)) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 51132995624981) (lf 62129856946225)) (node (node (lf 10404368998033204142098) (lf 123156845821996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515703) (lf 68725718605909) (lf 17114816699)) (node (node (lf 87650737709102135901454371) (lf 125358553464916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866551) (lf 7181475939) (lf 3195163))) (node (node (node (lf 42334217805837) (lf 3539303) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 5167947789) (lf 68727060930637)) (node (node (lf 46731190509573) (lf 10201194520) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833297) (lf 1761367) (lf 1085497268139327664)) (node (node (lf 88521223397525) (lf 131953610063926) (lf 88521223397525) (lf 88521223397525)) (lf 138001528610971) (lf 123709890928845) (lf 140204578824415)) (node (node (lf 24741763391493) (lf 126459138850916) (lf 24741763391493) (lf 24741763391493)) (lf 104466222547104) (lf 13134568226422339960868) (lf 3391789)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 14295801989) (lf 1071984270166769830)) (node (node (lf 1302663) (lf 3441021) (lf 1302663) (lf 1302663)) (lf 103915460059301) (lf 1827023) (lf 139104127590605)) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824083) (lf 15101272279) (lf 8523800663)) (node (node (lf 12819112095) (lf 15301640259) (lf 12819112095) (lf 12819112095)) (lf 12685107357) (lf 140202833862815) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 14564335813) (lf 16175145189)) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (lf 7449600047) (lf 5704933395) (lf 132507192090799)) (node (node (lf 101715094446217) (lf 125355600674856) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530086) (lf 104576584825608357357961242) (lf 8389615675)) (node (node (lf 10805829789) (lf 15301640271) (lf 10805829789) (lf 10805829789)) (lf 11732696719070564040734) (lf 123710025212065) (lf 3244303))) (node (node (node (lf 22541666164741) (lf 3490145) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 1925325) (lf 16040943787)) (node (node (lf 1677893651) (lf 16107233392) (lf 1677893651) (lf 1677893651)) (lf 62125695639569) (lf 12544200349672429731908) (lf 7583965233)) (node (node (lf 120407194837147) (lf 138550008840236) (lf 120407194837147) (lf 120407194837147)) (lf 12416524441) (lf 68725987057749) (lf 68727732019261)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (lf 9371806279240076607646) (lf 15772459235) (lf 3490077))) (node (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 129204361732267) (lf 14832771277) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 123155503644696) (lf 117108525670547) (lf 117108525670547)) (lf 16174686353) (lf 103367511432038939215052822) (lf 974899)) (node (node (lf 121506572230805) (lf 12482895930) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150620029098) (lf 123709890863261) (lf 140204511576254)) (node (node (lf 55528088969221) (lf 131956831289446) (lf 55528088969221) (lf 55528088969221)) (lf 581699) (lf 1062975421309026468) (lf 3309873)))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 8412670172895966150788) (lf 57731273498665)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 12396716465226540220432) (lf 9298240007368016167116)) (node (node (lf 6715326495144419672198) (lf 138548935098396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387139474911428628) (lf 14564384921) (lf 7986667575)) (node (node (lf 14966579355) (lf 16107044931) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 15637979273) (lf 1974505)) (node (node (lf 14027202705) (lf 1105999) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 14698586323) (lf 140203773485287)) (node (node (lf 7969822186296669536392) (lf 139649252048936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855784546461073558) (lf 14832853147) (lf 8255266875)) (node (node (lf 10805813393) (lf 16107044943) (lf 10805813393) (lf 10805813393)) (lf 17114325179) (lf 1013431976714764496) (lf 3358995))) (node (node (node (lf 9731907717) (lf 3424613) (lf 9731907717) (lf 9731907717)) (lf 8560118005452542083208) (lf 1925315) (lf 1941613)) (node (node (lf 5704425491) (lf 17046757502) (lf 5704425491) (lf 5704425491)) (lf 132503030849709) (lf 12544200349672429617172) (lf 132507192107185)) (node (node (lf 120409073868947) (lf 13087719478) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 68725718556701) (lf 139105000063196)) (node (node (lf 8338730055520019054755) (lf 131955757547606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819308721) (lf 15772442787) (lf 3457315))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 129205167022243) (lf 15906480325) (lf 132507057873125)) (node (node (lf 702645114753925252) (lf 138548666662936) (lf 702645114753925252) (lf 702645114753925252)) (lf 483379) (lf 972895731106496662) (lf 811091)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227823600260169882) (lf 139103053717661) (lf 8523751521)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 1630403) (lf 108203214782563847118798918) (lf 3473717))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (lf 774711505958748292) (lf 46734412128261) (lf 128108608643239)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926672416811) (lf 8707854109071898083468) (lf 139104127639725)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 48934106603545) (lf 2056403)) (node (node (lf 2080595991) (lf 139650460008506) (lf 2080595991) (lf 2080595991)) (lf 33539064438813) (lf 69825498701915) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 8486466157489704943750) (lf 15638257893)) (node (node (lf 2214731785) (lf 10469212167) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 15101206673) (lf 69826572574823)) (node (node (lf 13745439023113) (lf 11274838056) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 14564368537) (lf 15571026104)) (node (node (lf 18144022470681) (lf 17047249022) (lf 18144022470681) (lf 18144022470681)) (lf 1135011022429847708) (lf 53332690051105) (lf 3227913))) (node (node (node (lf 1122439) (lf 3539287) (lf 1122439) (lf 1122439)) (lf 89462576903014139050622984) (lf 1044949476048404616) (lf 7449976939)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 8043744303020015894674) (lf 9372026984762365821102)) (node (node (lf 32437539397651) (lf 13892943916) (lf 32437539397651) (lf 32437539397651)) (lf 3825541145) (lf 1810525) (lf 16980598971)) (node (node (lf 8264866511433774596240) (lf 17047347326) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17114325151) (lf 1013430876934635680) (lf 3408153))) (node (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (lf 58827026571307) (lf 5436448781) (lf 68727060930661)) (node (node (lf 46730922074117) (lf 102264782405656) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 990910679573217428) (lf 1085498367919587504)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276715) (lf 139103053766869) (lf 2089087)) (node (node (lf 3020202019) (lf 131956428636256) (lf 3020202019) (lf 3020202019)) (lf 855787295642878112) (lf 13134568226422340206628) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (lf 1026915284316102788) (lf 14295867589) (lf 1071984270166999238)) (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (lf 97318390292645) (lf 909391) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 13892812828) (lf 30238650343447) (lf 30238650343447)) (lf 12282388643) (lf 14564384981) (lf 1728691)) (node (node (lf 6375858207) (lf 14362894422) (lf 6375858207) (lf 6375858207)) (lf 8389107757) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 15638077639) (lf 1908967)) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 1728595) (lf 110621361574202983892762670)) (node (node (lf 84628054252200188107194376) (lf 116559507521576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104703966975552176150) (lf 1777817) (lf 8523849851)) (node (node (lf 53328528744465) (lf 14362992726) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705591) (lf 106389051217826615441096736) (lf 3326221))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 89464347826477860678565896) (lf 12175328519692063703106) (lf 15906726059)) (node (node (lf 14161240211) (lf 15435874311) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 46734814781461) (lf 7584210993)) (node (node (lf 10404369013426501148690) (lf 125355869110316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107875993) (lf 51133398294557) (lf 16846250171)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 6778806307) (lf 3244315))) (node (node (node (lf 9887797112474236461060) (lf 3178857) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 7315628109) (lf 68727060930605)) (node (node (lf 5704491029) (lf 13892780056) (lf 5704491029) (lf 5704491029)) (lf 11879653521) (lf 103367511432038939215151174) (lf 1007735)) (node (node (lf 88521223397517) (lf 138550679928886) (lf 88521223397517) (lf 88521223397517)) (lf 102816351084699) (lf 139103322218709) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 104465954111648) (lf 1062977070778040516) (lf 3440941)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 15369543813) (lf 1071983720075411622)) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 1958095) (lf 139104127590573)) (node (node (lf 100615985504407) (lf 125354795368476) (lf 100615985504407) (lf 100615985504407)) (lf 837769598262853778) (lf 123709622509721) (lf 8523800631)) (node (node (lf 14966595743) (lf 15302418532) (lf 14966595743) (lf 14966595743)) (lf 16980091067) (lf 140202699612375) (lf 3457285))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 15638077637) (lf 132506789388457)) (node (node (lf 14026940553) (lf 12482723847) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 5839151123) (lf 140203907735783)) (node (node (lf 6789122479188201341064) (lf 126455112319016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530070) (lf 14967087323) (lf 8523833451)) (node (node (lf 10805829785) (lf 15302516836) (lf 10805829785) (lf 10805829785)) (lf 12819325111) (lf 123710025179297) (lf 3260687))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (lf 128104447385737) (lf 1794255) (lf 15772442795)) (node (node (lf 46730922074131) (lf 16912449543) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914795126800) (lf 12544200349672429731860) (lf 111225344864161882050265136)) (node (node (lf 102814874558611) (lf 139649520484396) (lf 102814874558611) (lf 102814874558611)) (lf 1515689) (lf 53332555767837) (lf 8389500989)) (node (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (lf 12819341497) (lf 15369789603) (lf 3522845))) (node (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 15906513101) (lf 59930162339885)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 8855234388183685070992) (lf 122610110881943) (lf 1007715)) (node (node (lf 121506840682645) (lf 13893058618) (lf 121506840682645) (lf 121506840682645)) (lf 9224227824150620029082) (lf 139103322218653) (lf 140203706269886)) (node (node (lf 3020201989) (lf 138553901154406) (lf 3020201989) (lf 3020201989)) (lf 680003) (lf 1062977070777794724) (lf 3375413)))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 1630279) (lf 62129454243881)) (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 15101206733) (lf 8855504637150434525356)) (node (node (lf 7895918115861830975622) (lf 139648446742556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141673934684180) (lf 15101272277) (lf 15638143161)) (node (node (lf 12819095703) (lf 16107724912) (lf 12819095703) (lf 12819095703)) (lf 12684992669) (lf 9371954918371161129118) (lf 3547567))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (lf 57727649128487) (lf 15638143185) (lf 16175145129)) (node (node (lf 7674638256168252833928) (lf 1695879) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 14295916691) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 100067101294636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 14967070931) (lf 8255135803)) (node (node (lf 15100813469) (lf 16107823216) (lf 15100813469) (lf 15100813469)) (lf 12819292335) (lf 8302034753247350751392) (lf 3490067))) (node (node (node (lf 92919001391241) (lf 3457381) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 1925339) (lf 62129722712165)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 121510330785989) (lf 132507192074417)) (node (node (lf 981871590655615122) (lf 12214460470) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 68725718491165) (lf 139105000063164)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 12819308705) (lf 1876069) (lf 3211559))) (node (node (node (lf 112710479093893) (lf 3359091) (lf 112710479093893) (lf 112710479093893)) (lf 1053937981860438178) (lf 13758931085) (lf 139104396091627)) (node (node (lf 954848893111279762) (lf 139648178307096) (lf 954848893111279762) (lf 954848893111279762)) (lf 417827) (lf 999917878962077846) (lf 811059)) (node (node (lf 8117414157133615939724) (lf 125356808634426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 139103053652125) (lf 8389533793)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (lf 1728707) (lf 108203214782563847118798886) (lf 3506485))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (lf 1026915284316102818) (lf 55531042021381) (lf 131407277777095)) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (lf 59927477755949) (lf 663631) (lf 139104396091621)) (node (node (lf 17044108140563) (lf 10469531676) (lf 17044108140563) (lf 17044108140563)) (lf 3959840803) (lf 53332287348761) (lf 2056371)) (node (node (lf 4228112411) (lf 14227767363) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 69825498701911) (lf 3227907))) (node (node (node (lf 78582687194285503361908741) (lf 3244363) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427555) (lf 14564253893) (lf 15638257893)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 16174948497) (lf 62129856897071)) (node (node (lf 84628054252200188107210772) (lf 13087604776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93694038668630720082395158) (lf 1843417) (lf 15571026104)) (node (node (lf 53328528793625) (lf 14227767375) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 6510321753) (lf 3178765))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (lf 89464347826477860678582308) (lf 1044953874094915720) (lf 7315742763)) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (lf 12416639145) (lf 53332555817045) (lf 17114816747)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 1859683) (lf 3490073))) (node (node (node (lf 24740957921293) (lf 3457383) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 6241755205) (lf 62129722662989)) (node (node (lf 5704458261) (lf 10201096216) (lf 5704458261) (lf 5704458261)) (lf 11879686289) (lf 972894631594852500) (lf 1085498367919390896)) (node (node (lf 85837127663780156267462668) (lf 125356540198966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105015911211163) (lf 121510733455517) (lf 8523735103)) (node (node (lf 6778298403) (lf 138553498501216) (lf 6778298403) (lf 6778298403)) (lf 104466222612656) (lf 13134550210374361710628) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 15369609413) (lf 1071984270166999206)) (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (lf 97318390292621) (lf 1712335) (lf 139104396091565)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 119311441764505) (lf 137454121795762)) (node (node (lf 10805829787) (lf 15033172035) (lf 10805829787) (lf 10805829787)) (lf 8389107741) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (lf 8486322021408760414342) (lf 15638143175) (lf 15638257833)) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (lf 4228243499) (lf 5839167571) (lf 132507192090855)) (node (node (lf 88520954929301) (lf 117659019165736) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407757334) (lf 1794139) (lf 8389615723)) (node (node (lf 10625756950164884652048) (lf 15033172047) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216672799) (lf 123710025212121) (lf 3162383))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (lf 101716705222823) (lf 1695949) (lf 16040943843)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 51133264076869) (lf 7584194641)) (node (node (lf 87421711769747) (lf 126455380754476) (lf 87421711769747) (lf 87421711769747)) (lf 12416639145) (lf 68725718605853) (lf 16846119099)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 6913024035) (lf 3277083))) (node (node (node (lf 9887797121270329483268) (lf 3195245) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 6241755149) (lf 62129722466349)) (node (node (lf 5704425477) (lf 116558433779736) (lf 5704425477) (lf 5704425477)) (lf 16174686377) (lf 103367511432038939215151126) (lf 974947)) (node (node (lf 121506840682651) (lf 139650191573046) (lf 121506840682651) (lf 121506840682651)) (lf 138001260044443) (lf 123709890928797) (lf 140204511707358)) (node (node (lf 2751766533) (lf 138553766936676) (lf 2751766533) (lf 2751766533)) (lf 103366442483872) (lf 1062977070778040484) (lf 3457325)))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 125908377247941) (lf 1908841)) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 130303739076749) (lf 1712209) (lf 130307497500845)) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674337452068) (lf 1777879) (lf 7986798679)) (node (node (lf 10671579287) (lf 15435874371) (lf 10671579287) (lf 10671579287)) (lf 103916399599773) (lf 140202699612319) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 14027366537) (lf 1908965)) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 6107586579) (lf 132507192058031)) (node (node (lf 7969714099905612644488) (lf 131952670539816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 14832853203) (lf 8523833435)) (node (node (lf 15100813471) (lf 15435874383) (lf 15100813471) (lf 15100813471)) (lf 12819325103) (lf 123709890961617) (lf 3293455))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 6789194545579406164104) (lf 1925327) (lf 16846250155)) (node (node (lf 1946329107) (lf 16912539772) (lf 1946329107) (lf 1946329107)) (lf 97318524526761) (lf 12544182333624451366932) (lf 132507192107241)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 1515673) (lf 68725987057693) (lf 14020088513050138345532)) (node (node (lf 12013854883) (lf 125358687682646) (lf 12013854883) (lf 12013854883)) (lf 12819341489) (lf 15772475619) (lf 3178785))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 14027432077) (lf 68726792233005)) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 999917878962176198) (lf 1007699)) (node (node (lf 121506572181645) (lf 116560715481146) (lf 121506572181645) (lf 121506572181645)) (lf 9224227824150619963546) (lf 139103053717709) (lf 8523849841)) (node (node (lf 6778363941) (lf 139653412798566) (lf 6778363941) (lf 6778363941)) (lf 811075) (lf 1892455) (lf 3391797)))) (node (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 12027664488512300269574) (lf 62129454227497)) (node (node (lf 1187857) (lf 3211649) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 16174948557) (lf 9298226494919463764140)) (node (node (lf 7896026205551489900678) (lf 94569274638376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387141674337337364) (lf 15101272277) (lf 1900760)) (node (node (lf 14966579351) (lf 16912449603) (lf 14966579351) (lf 14966579351)) (lf 16980091053) (lf 9371950412022486253726) (lf 3383707))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (lf 57728185999399) (lf 14564335753) (lf 16175145129)) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14698602707) (lf 140203773452463)) (node (node (lf 7969822190145161560200) (lf 102266124582956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 14967070875) (lf 17114833147)) (node (node (lf 10805780625) (lf 16912449615) (lf 10805780625) (lf 10805780625)) (lf 12819292319) (lf 1013431976714764448) (lf 3211543))) (node (node (node (lf 10268844169) (lf 3506533) (lf 10268844169) (lf 10268844169)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 68726792478821)) (node (node (lf 1946361877) (lf 92369177608216) (lf 1946361877) (lf 1946361877)) (lf 132503030849705) (lf 117112149942421) (lf 132507191877809)) (node (node (lf 981886983952621714) (lf 13893025846) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665770) (lf 123709890978005) (lf 139104999932092)) (node (node (lf 24741763391523) (lf 139652339056726) (lf 24741763391523) (lf 24741763391523)) (lf 12685090993) (lf 59930162520133) (lf 3227943))) (node (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430763) (lf 15906611405) (lf 132507057873069)) (node (node (lf 954846693886673028) (lf 92369446043676) (lf 954846693886673028) (lf 954846693886673028)) (lf 417811) (lf 999917328870719638) (lf 679987)) (node (node (lf 8117414157133615890572) (lf 126456320278586) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094124077) (lf 9298167940976811344076) (lf 211114689167456)) (node (lf 95119098552453) (lf 1859779) (lf 108203214755541699262988326) (lf 3522869))))) (node (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (lf 1026913085091496068) (lf 11953868503918561476612) (lf 131407277777063)) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 90673421238059478307651620) (lf 647239) (lf 132507057823949)) (node (node (lf 30238247673875) (lf 13087506460) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 53332287332377) (lf 1859795)) (node (node (lf 4228112407) (lf 14228676692) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 15637995717) (lf 16175145191)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 84628054252196339615170568) (lf 11274936360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407855654) (lf 15101272217) (lf 15571026104)) (node (node (lf 18143888220177) (lf 14228774996) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148527) (lf 6510321697) (lf 3195149))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (lf 89464347826474012186542088) (lf 1044953874766020744) (lf 16040960235)) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 51132995625029) (lf 1974385)) (node (node (lf 50031738707987) (lf 117659287601196) (lf 50031738707987) (lf 50031738707987)) (lf 12416639129) (lf 53332555816989) (lf 17114816731)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 6913040483) (lf 3522841))) (node (node (node (lf 24740957888517) (lf 3506535) (lf 24740957888517) (lf 24740957888517)) (lf 58826892337187) (lf 7315497029) (lf 62129722662957)) (node (node (lf 1946329093) (lf 13087473688) (lf 1946329093) (lf 1946329093)) (lf 16174686381) (lf 990910679573102740) (lf 1085498367650955440)) (node (node (lf 85837127663781805736230924) (lf 126456051843126) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 138001528610987) (lf 139103053766813) (lf 115457101795695841518534718)) (node (node (lf 3020234789) (lf 139653010145376) (lf 3020234789) (lf 3020234789)) (lf 104466222612640) (lf 13134568224772871192612) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 15369674949) (lf 1044962122311188646)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 130304007577771) (lf 1695943) (lf 132507057627309)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 15101272279) (lf 8523800679)) (node (node (lf 10805829783) (lf 15033983072) (lf 10805829783) (lf 10805829783)) (lf 12685107373) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (lf 8486322024707362447494) (lf 14564253833) (lf 16175145189)) (node (node (lf 10805715081) (lf 12214255623) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 6107603027) (lf 140203907735787)) (node (node (lf 88520954929289) (lf 123156577386536) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 6376104027) (lf 8389615707)) (node (node (lf 88521357631641) (lf 15034081376) (lf 88521357631641) (lf 88521357631641)) (lf 11732696719070832476190) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824393) (lf 1794253) (lf 16846282987)) (node (node (lf 15944596496403) (lf 16107044871) (lf 15944596496403) (lf 15944596496403)) (lf 62125695672361) (lf 48933972254741) (lf 7584194609)) (node (node (lf 102815008792731) (lf 131952938975276) (lf 102815008792731) (lf 102815008792731)) (lf 12416639129) (lf 53332555767885) (lf 2072701)) (node (node (lf 12013838499) (lf 138552693194836) (lf 12013838499) (lf 12013838499)) (lf 140200551833759) (lf 15504023779) (lf 3440925))) (node (node (node (lf 9887797121271134814221) (lf 3211631) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 102816082665643) (lf 14027432133) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 103367511405016791359471638) (lf 974931)) (node (node (lf 86322065875085) (lf 13087752250) (lf 86322065875085) (lf 86322065875085)) (lf 7010609527555859234970) (lf 139103322218701) (lf 140204511707326)) (node (node (lf 6778331173) (lf 139653278580836) (lf 6778331173) (lf 6778331173)) (lf 565315) (lf 1044961022799544484) (lf 3522861)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 117111747289221) (lf 62129454243941)) (node (node (lf 1695903) (lf 3359103) (lf 1695903) (lf 1695903)) (lf 6936768500368374268044) (lf 12396644407632502292496) (lf 139104127393965)) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674337452052) (lf 14564384921) (lf 7986798647)) (node (node (lf 12819095707) (lf 15436636262) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 140202699579551) (lf 3490053))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (lf 57727112241189) (lf 14564237449) (lf 15638241449)) (node (node (lf 14027071633) (lf 1597575) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 14430150867) (lf 140203907735727)) (node (node (lf 7969822190145161576596) (lf 138549740404776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 16846135515) (lf 8523833403)) (node (node (lf 10805813401) (lf 15436734566) (lf 10805813401) (lf 10805813401)) (lf 12819325087) (lf 123709890961569) (lf 3326223))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560118009301034123428) (lf 1794243) (lf 9224444023324234498218)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 12544200348022960848916) (lf 132507192107217)) (node (node (lf 102815008776339) (lf 12214362166) (lf 102815008776339) (lf 102815008776339)) (lf 12416524441) (lf 68725718556749) (lf 139104127525053)) (node (node (lf 15235080355) (lf 126458199326806) (lf 15235080355) (lf 15235080355)) (lf 12819341473) (lf 15504007331) (lf 3359011))) (node (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 117108525670533) (lf 131951596797976) (lf 117108525670533) (lf 117108525670533)) (lf 450611) (lf 999917878962176150) (lf 1007667)) (node (node (lf 6936696433977169445004) (lf 117660227125306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224218816401005428890) (lf 121510330736797) (lf 8523849825)) (node (node (lf 6778298373) (lf 138554572243056) (lf 6778298373) (lf 6778298373)) (lf 1614019) (lf 57731273252903) (lf 3424565)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 12027736546106338197510) (lf 1621357445551800420)) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 8707709974640019669132) (lf 132506252353741) (lf 1957999)) (node (node (lf 7896026205551422750854) (lf 100066832859176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 1777877) (lf 1900728)) (node (node (lf 14966841503) (lf 16913031292) (lf 14966841503) (lf 14966841503)) (lf 16980091037) (lf 1843297) (lf 3178761))) (node (node (node (lf 319495) (lf 3473751) (lf 319495) (lf 319495)) (lf 57727112241161) (lf 1044953874766020804) (lf 1908905)) (node (node (lf 82814444134824463330082835) (lf 14362001415) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 14430134419) (lf 9372026984762366017742)) (node (node (lf 1269787) (lf 13087637548) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 14698569883) (lf 16980599019)) (node (node (lf 15100813465) (lf 16913129596) (lf 15100813465) (lf 15100813465)) (lf 17114325175) (lf 1013431976714698912) (lf 3277079))) (node (node (node (lf 11342651529) (lf 3539301) (lf 11342651529) (lf 11342651529)) (lf 1400875) (lf 1679437) (lf 59930565189677)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (lf 16174686383) (lf 121510330671253) (lf 132507057856721)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 1139548160517701820)) (node (node (lf 2751766563) (lf 125359358771296) (lf 2751766563) (lf 2751766563)) (lf 12685090977) (lf 59930430971973) (lf 3375401))) (node (node (node (lf 774704907479523460) (lf 3473779) (lf 774704907479523460) (lf 774704907479523460)) (lf 1053944579064422562) (lf 14832738445) (lf 139104127639781)) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (lf 3959873587) (lf 1777753) (lf 13651140118577370775602)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 8265136760400524181660) (lf 3162371)) (node (lf 125905692598437) (lf 1613893) (lf 108203214782563847118569510) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p2401680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ec32c86910d2e2d2c4f789530fe61fd43fc87fb03ea1e743c787950f3220ec3e1885b106e1a9438e871f09fe1454292852b069227744f388fb12da12b438c80e5021a134c27685a38b460492352c6150c561a942f147918096092a352c5c713e910ee39e873f0e86260c4d189c315de2d1c17c87030d4a246c07583170fe61fd43fd879d0f1e214c43087c3106e2b4c47d843b0a8615bc4f385070352134c09286ef0df212b408189dd0a2a1c8438e8abd09f20d4c1a4861513ea106c49c8b3f12d910ee39e873f0e86260c4d189c315de2d1c352891b01d60be418b87fb10a620dc56988fb0fee1e443e787f50f1e21343e187030ec210ec1ef8b6313ce154c28381a909b2134c0b3812507fe12b403181030906277424a851509ee16042d54b638a4a2bc25b0c667166910ee390871f087614944f3443b89fe154c0d484d902ce0ffc031843b09052d7e29587208d4b1a941cf876096bb0d545adc5190e412d662928b578c6a1c725aac6350bd92d4e1a78b518a521c825a7c39d0ec12d2e3a1873d13060be44d189c315de1cfc5a54b4d87421d825a5c6910d2e2d1c4f78a4112a52d2607284d4825f04bc12a463d8c7a1ba25a3c9c313460dec1bf837d1236254c3528b458d2e1d820f4c1e904952d0e03e82a09683084c1d38326967f08542fe47c590a61f1259ec7f70ff21e443ca889110b61d5437985e296770df417c8a469673173c21086250c1d2c3e3158b0e966f1c5c10a8326966b18542f085e90b8e07d40f7894d0c5a2472599c03d007e0caa598c619042a0912576caed0eb611dc5774b2f8c5e1c7a596c0e506392cae44c883a84170c241d98372840b0814003820a96530e2c18a4b2788fa192c22e4b25837a0bac1a883ea901f1ecc438880e9647064c590c0b501352c7e3578b1d8cf61b8258dc11301350b7616e809a96331c043b74ac58e7a2b1258bc2f105be026a410c0b50572026a3c0c7811042112a58ac5c70bc52c4e44487829623191c36182c5057e0dc2576c7610eba19ec3458aec961f108455e87070c1d2c3639b835c95ab1bcc37b85e5110b285418a483391220f1e4428832878b1c4c1d58328809f013c04d814f078e0dca027c26f078901360278b07009a2b52585c40f0bd52c26257854909ad2c1e1a98ae49047208c22543c5878a0dc2582c5910ee11f463cc87d0879b25541be893a87970f2c1e6809a96071ff418d4b018b1a1dc257fc70309ed2bf63ce880906bd2bee139837695f315e425b84e295570ed45554af785aa026a290c3990eb904d61e4833281eb148407a813495eb18e438e4af38e7a1d72578c49b0b852bbe39f8aed8e821172575c57915d30e7c3ae4ae786762b9631f871e95c70f9c570c3c10786026a56fc25b0396097256ec3b306652b6e52584d495b3292c18d4ad786220c3c00a4ad591ba2b4e2958ad186aa1c82567c5cf0bd50f3e1e78332959b11e423b87589597147c38e4ac98a4a1c72563c5290e4d2b16359876e95871cf43ac4ac195421114223840d09512076438881c957f1d241bc4abd884213e255bcab7152d2aee28f872695731494393489390f2224a55bc447088a102c2544ab586ae14ac31f872695670efc3b74ab187ee0fe42224aaf86322ab650a85e495570edc04d4aa984422a9e1dd8336954b0adc0c8809a95471e543fc4aa1891a123c2234a9f8a561c9a3e9c79b0fa51fb643c87ec953b0b6c04d4857911e215a54dc3b906e52a66346875a952f111c222846f08312a56315893295270e342aa816695230d545404a8f895a1352546c4a10dd12a062958a8095170e342ac87548f9322243e447e9911e1fa2544c7f7110a1faa543c52b02752a1617082ed129d2a0e349875a950318d43914987930e005253fc8bd134e026a53ec4a10b852166442885892df25bc45a801494f706fc4ef45278a4e06fc09d4a7985da096a53bc73d0ed929d617686e694e7188c38e4a718206299c1954a6f943e1f7a536c5d30bdd29ae0cc815a94d3142c3904a67824a1ffe3ff88990f812996044844b0f5e22244114a638ada138a530c62f0e39297e2bc875c94bb1cf43ad4a5b8c461c7a428c85310a1296625b84f8900f1e6c40348979132225a52bc68905d20a8405686e88ffb1e6c3fe4a55896e13d22fbc32b0bee13ba529c12714a31fd4527c88f0f8529361df8770949728c43fd4a0786aa1c7a43dc3bf140d1e7e43d86fe80af022402b87ad110e1e7a524c07505411ede40f878d81121e343db4a4783ce0c52522c0750175290e1c58a4183ea0c5251fc1d3046128f60da81c1013528ee32c8754940f0d441e182ed140e026a51cc3531439281e02d8a06946f07bc18a4a3585f21d5418b8a33940a2242518c799106d28be17c8316945b0a8414e81cd04fd2236447888c94570d3c514c5230e41289e25385be898313043864a258e2e171c0f582150bc617ec511c855144322644304a1f91321ffa50ec63b0e3d286e0b3816300ce050c0a08a19800202243c188890f5d1e1e00087858f0e1e1250bc5e3142b1fe4509c87910b5284617b8316941f158c2ba845c941b223c4184a0b8002112c3c28883104928262b58758940f096c12e81cb046128163c887f69407223c3fa4a01872a0d9414e49ff873606ec1f4445988b20052352c5670af6117210cc2190d4a17ea4fec40f09c1) (q (ReplayFast.packedGroup 6 0x21b243fc8bd130d2196460886490a72334429484b914a212a422c8c91089210646c8840904f22a44134811915a204222ec8bb08b90fe602483f88577011c15d4423891e108a20fc487083d1076243841c883f0fc420f441d87e2107222ec8b708b9004e009845c8013002422e40118022117200ac99b002921f64c7801490f3267c00a487791ce0052436c959002921964c5801490a7265c00a484b920e0052422c993002921064d18014904f249400a4811927e005222bc45700290fe61fc801487f70fec00a43f787ee00521fec3fd00291e2e408878a8f5720443d5444b9096112a044c84b0111000642580008fbb220c3ee481b9106206a411c88910451e0e44487829027222443647a791121e9a3cbc8870f2d1f9640987e48fdf204c3f747b5911e1ed23d6c8530f591e2642987888fb3214c42047b190f21ec2012c87900491f5e43c88768f7721e44324531913214c20e4c899039102fe44c80be8dff21fc37f47b991021bfa3dac87d0dfd14c642285308897209c22541c98fae07223d8c7d9039102fe3dc80be8f5b1eec05f40898f6a02223cbc7ad01111e4e3d88088804b1e4c01247898f2e0092000c78900011e2e3c5800094370e0c50d4ab195622ada56bc45715ad2e7e5cf8bca97432e845d34b69807a2da2027c309009d2bb61fb8aec9623124c5884a9795622a5a512c6191449015e01d80569627140c589446f8ad211ba605c3090665086638b8218973f0b9c5e64b9387662e7a587c515161d0f1617f83c48a4f0d54293421d807e087210dc03f04351aa624586a88933121424c440987de1022353c48b0d4d1aae24586aa8b0f12242c3458989121622203c3ef080d015601d8054883f010420f441d8082107224bc485092d044601e81109647124c5c948218926208251fc49116450186021806089531234254411b808a046a08fc045023d04660228118823b011408e42bb857628fa117c047045d08ae023822a8d83124c3604229808e08a2118c0470461166e248859a89870fec26146bf89261afa361c4930d851676248859c8b3312442cc442387f2108a362c4930d8908b6023822c97230afc5c84c098946026a603c6a3180b171c2fd4c03877e0faa600c4210c152c4e256810d09d91ece3d980888f7b000458987bc8f071e0c0004bff826202ea5fdc35f17f60c525fec35f17f71fcc404c89910112a9605a8aa497f322443aa4bf78df6178a3cfc8990f3d0ba617482d901352fd613983708f971d2c1b8478580021e143e54bf386ca0a5a08bc11706652fc638287708a6f14dc299877095472a8c18b4bef88fa11fc14e4bed80160114001804301fe04ca5cac97317292fae323876c97d31d2c13a837097cf1abc3b74be591ba07bc4794be388e211f43724be183de27aa5efc74b0c8e1dba5d5cbab0ee62b845ecc2f1094e1b925e5c39117b22f2a5eec38d0702240a582ca3d16092f6e1dc8772960b0ee41c78b05178d2f663a483b907220b7c58b814f06de0dcc1878b910edd1f5604487ad110e1f525ebc08f011a0f425eac0e511f52c163a48b049633124424685c090e3108427d480f85960b441d7c3af101e02223d9c8710f650dd63598b1917110dbe1ba870506dd291617381b914892f4e0f7894a97a311f42be4bcf85ee2cda56bc539177605dc03c8ad6977714dc29c8372948b12945224ba7974e2eea20cc3f708312f361c78bcb87720fa25e4c6290d661b9a5e3cae101360b5c1f4450f8b1a143c57f8770978b0c645e1c7e30489132e37c84cb0bc92f0632c85f2977f12b42694bbd8926123c3084085805e02125ddc6e70dd211f4323845c95df0e445774bb98336026a5dbc47708e210fa5dac103066d2ece1de83bb01352ec61c88900975f2dc459e8314975b07d40f38930975716bc2c88b170dc92ea617b8a46974f0fdc1fc843e974b0bac54e4ba3822a04ea5d0c493091a1b9a5cfc30907220dca5cec4ad09dd2e6e338866b13d52e6622d857c8c6318c42f54b978de21bbc5c14b95916a026a5c9c5cf0ba21b125c8c65104f52e3e0fc8273052d2e3613981d897170be41c0831a8eff221c3bf8000902f220c40b47a391061e8a5c4c6b30c152c9e38183fb0eba1d6c29a8b2695530d145544b8785c20f925c2c51109ed2e0e18b8a4b09a52e0631d8724905320a42254b7b8a0e03945bd4b7f83de18741254b7d8d1217ca352c5c70c322cc435285e296f704ac528831696f30d4c3934b7785ee0caa5bac4f7085e13f25b9c7070c252dc637b86fb0eaa216c2f14b6f8aa2134a55cc63915712db637a84d296d70bdc5944b698216041c50c4b6783de2d9617b8318945f0e045174b4b86322a8e37e84d28fc72a8c3f148338eaa20cc2694b478a221c8259fc10d0e320ca2577c3b7029e0dba55ec6370bdd224e17282d70135216e449885a949f147439047c78c5e17b23cdc79b0f8d1ebe3d78088941f1cf421d89d11346270c577840b0e7a268c4e1843b13a21cfc50787030a3e1382514ca51025521862e385f890770d545144837942a0c6a237c7030b8611bc270483185e60fa2412c19902b91fde315871c8f2b1e543f147f5811220ac44387ac85670acc13e479d904a112a3ccca4f10611a9642b87e088771a9421d478f86761c82352c73d06761c8438f852b0c7e23ec1a1893888771cf44d189c315de) (ReplayFast.packedGroup 6 0x7bc36685e29a0721345068cfc9a0318d44f6464f93ee16ac2c0877913f60efc3b887730e0a193c198860705861b0260fc50710721e6c0d48125021a307a67fc18f023133f666c8c1e99f7085459b85ff19f31eec4014cf78192047a604c5bd0b8616446044b1b8aba162c2de40db80a2036c0954227868e2ecc1988333044e2c6a665c65f199533d613c81d899e707ac16786670d490c0618083030f0533c620785ef0e0e139235dc6bb0edd32861a08717042a17ec34f8ca1064d33be0f785e299db18ac4be4ceb85ce33a61cd83e899cf19c462e4ce58c1e182c161822899c7144438e4ce1894214942e14cdf8fb2201266ec349168d336e4a4839b12212a3e2818a8e99b3140c5df41a38282068c0b14cd785ca0fb266ac349077e0f9a669c34917660f9a668c50716dd333e1d483a70f25333621089d294930b945244ccb8b923172664c075157d1a9e43786a696830bfc5a04cb185fe042c6584cc78f3a172c3c34cc58ba217c23f8c35f055a09aa169c7f105a5330e46b89a114c906960d2810b025133061df8332997f2ccc4574c9d8b96327265ecc6319222992350c6a10bf107a602881e899770774107824499730c9c6078328996f32cc6074cb5883a17f2659c05103e2092a39dc6f50e721cec26a882899630ea41944c8d9902323433288228feb1fd424b4caf937e004c004801110f1223e4d3888e983b1d0439f88eb00123072617ccab185d0b36166824a834f014c0d3812a995b1a3434b8ca899571a143488ca99376004c0048011002930be4f589b30d16004c0048c2e994f08342fd4ca5894216fa651c2f9185932861d2876e993f0dec1ce8b2d03ce24f264ec1e10bc53076475873f0e82307264dcc8f05fe255a116c22d058d326640b8408992f0fec1fe870c927f20a43c0878b102a0c1449f8408992b119c26c44d589a6119426a4c938f061f6a648c3f307de1352297c4af0a5e134a3dec4ad09621ef408847d58f2e1ebc40a87830962134c26a8465081106b63ea81ac991f0fcc1fa879e991b32042f484011045322e0b384d900c60ffc01c4c89925200240098011104d31c61ce8c70990f067408d47278a2a1c9a642c7dd0439320e06180fc9903196c2e485e28a8b12bc2a284d298ff10343184625881a18942f54c7d8bc609142e2820d0c19223e004888e98f7179442f885d0ffa28c418c86fd169131e60a18360820b079c1a18b2d0ff21fb43fd8c3305120a1c0348067020931de32c85dd0eb21ca450787110f7131d6144828700d609a43c087a498e70d24638c3ed07ce0ef44494c658c56171c4be47ad93c231944eb410581ca0be4132826104d21e7441487870f1a12c40a181050f5931be49d8c6d86921c7a635c613136d31a63498b4e98cf18e44bf4c65895a314a60cc00918312f4e0f38bd298c700f401d812698c32d24010846900d52ed61068bb498bf1eec3fc482b8b8e18642f1449989321e044154c5d83d6178a62dc6470d813166060811a98af25740098009002221b262aca0d18a51f0659587c098a7141c06f855309a531462e786230bd9313e305860f05861b0a626c5450a9e20a2625c10d0e320bfc1a087f30ff6287c59587c5167e0cac277812707520e9c10a805310371e4c40d841e98931c5c10a86191891168e08684ad0a0e1fcc3fd8b2b0f8a28c42d14c498b8e17f22d1c8810b46134a623c51516ad31163448c438c5e1b8a620ca03167525be004896e987f18ac3064c3d873a306a61dc39d0d1a1d8261cca9b06312dce02981ab025512d65b984fc84730ea41d3878d0f260bfc144828700d2019c1ad826504d220a43c38b69096a02fa0b0c3410e32140c08681610656049c11c82888b9b09942e681c8986f014412341618a0612b408684d302c2049261ac4b1020e02fa619c2cd00ca0a2260bc9a7073a309c60b4c319286253c3458c238012308a617c0111089306e4b98c1a985b039418b4c2b8c5630a628a871c9837309c60d400180021f9c1354c278eba1d8439f87410d2e0022612c6270e3d308e0088013102130861d5871305fe0d041e28c0f064d307e28a89da983b004c008887698371d743b0873f0e821a5c4b7c013002225ba60cc0130022212a60bc75d0ec21cfc3a08697111f004c4474c0f8426303a60aca1f1656304e59f8881074a16043b846eb874e1baa608c2611431303e1078b68981b07ac58a4be98c4e1c721e8c3d1011a0bca5e5c713064d1bae17f821304c20c9c375835c974f0654063811e97270e5403a829696271c0c2714ad787660e3c1a383e31126044c60547cb84e61f2c0094ac186222fa40084abf85ca2ade25180ba95630bdc45d83171537280c40049a38e9a15024cfc30907922afa4cdc311061e115a4cbc1550e9a2e4a17dc2fb05fa1e1a44cc74d11320dca4c9c3090792263e3a4837093171d2454d4987871e0b5c172890692b317243cf493f8b961e7a492c9310cc624d2483caab0136053c1b748a58a721d3445288e7861e0dda462c70309c9143609e81330a1a047a45ec8fd03de244a45dc2f7065122de17b8326914b1d3422b889906220dda44cc15908ad223e008887e91130a7414b867d0d12004c0048206910f2b04558487b878221ea441c39515ad013e1ca804e91031c64589401591a2005243ec8c510f921e646a887890ef228443b486d9162))) (q (q (ReplayFast.packedGroup 6 0x175c1608228819f033c3c34d4b86020caa632c58d0a2213ea459cb5712f505866a5892111c614ac69e895502022604459897106aa05845ab872512f618e4315897f12fa0cf417b81ef0cc61c5c10a8c650d4a215450f88b70656061c40741619a96248469e8955020226043898d4d0c2a18e431a862b12fe25ec4be8663042a1a8c2e385fb02c2218a6a6ca0711c5352e55a88e29a930d3450e4d478a3e2bd26a2c66303de2dfc3f08a0310ae2fde5fb83149a87198c0f78b14879f0efc58b86db15661dcc382819d079d2fc60c7819317e134ae0dc81b1176634aa6a0c34d1a7f18dc38f4d3d9a7225fc10c81011302149469dc77b12f134e631c8c6c9a6f150c2694ca78d3e329a69ac61d03de0912699c63f157534c625680e516dd218630b870f0d462182603c617180d25be1a0896e9a5f18e45644a6d8c5e29b25f8cbf1066534b61a48cd5077e06c4695c89307c934a63af87010bd9299e53388ba9a4f13e427a819d018204623d2c1e704951cd63cb87a500d51cce399873489d712b42754d258492012c09d4d23896e138239ac73514c9348627586f90bf1347e2b184e29a2718e438f4d0b8a3e1c82683c6f90bcd33be37486e105721b1266fc639185120ae0f7882a98cf18e45034c1b8c1e072c6724c0d85ee03942d18c2c976b18b438f4a3785ee28da57cc7410ac61d723ecc51f0fed1ede60d893c82c3215c677410182021edc3ec8d07176a25fc0b089790ef2260c507875d0ac6337c32388358eda1dbc1e185988fb31f6468887d90c6a25d45da897f0f6e2b4c471810112ee05844bc897b03de039441a8cd90a8630343ae4835976a25fc3db87d902c225e441a8a1318ca196457c4bb58c721f623dbc7d918ce05843db89790ef2260a3dbc7d91a222b4c471816112f20e7c48181a901ba0e7449e837b020225dc28287d90c2a0d0c0f382cf0f6e0c744aa87fb0ff20d241df87c50f2a04945da824499a70f043604af9981a1d6a080c10116ba238a080caf902020d0c4904af98fb22be468841018c7e1f6207dc0fb000a040254ec35319fa334c5d981b1153a0f9267ec1b905d60fb257ccaf912aa33b628a821898d31cfc3ad4af98f6e033406e80e5120625d42858af88f6f1f6430a862b12fa1c5c10a86350c7225ec4bf85c716ce07bc3db87f30ff2288450985fb0d92178a606c77908751f6638e87d90a2a25da3ecc7d912fa1c7c1a9892106aa238c19d871d18da2554606851f12e9303617b816112f203942d1831916ce30344bd47d9985225dc3ec8a0711c605846368955159625d40728215067e1c5c17b8979021a168c195831916ce20040f3897b141a24f466c854318d1327e285871c8fff0cac3ff812698ef154c61ec4ad09a613ac506883c981b076c0f38c510d2624f24b7c0e50b462d9a3ecc9210dbf0d4c38f41618a4a058439046cd85ee085419e8bc488df1f643fd416182c22d644bd416186a62484366839d127a079c1cf890306f611bc4ba833b06aa238c1a489550dbe1fe450987ed0ff628c43e287f3143e1ff417b80e512de338c4bb84ad151e33640b0854318ed25be49e8c0d0c72199c4bf46cd88de25d419d835511c60d4c490834912aa1b7c3fc8a130ff628c407286cd12e61d6c67e875d0cb225ec2a1856f0abe33644b789770d06303467146df81ca327c5b38cfd12f51b364b987410e7e25bc2b78c3d127a1b7c3b08cfd0d1625ec4bf86cd06760d4c1a4892112aa33cc4be8b638a4a1fda36fc9730e821cfc4b786cd0ade0f7c5b1446f92e614742b58a4f0dbe1d0439f8d1312de342c1ef846e8dbf147438e86150ad630f449e8a4f06a624840f3821912aa20ec471833f05ee1d643ae839f07be240c2e180dd0dbe25fc1678bc5042a33b268ec51d0e39346e51888049a330b143604d1781ca2ac2632c61518ca178a606c93d0c2a18fc3158921181a25f268ac1f50639344e4b987030e821cfc270847912dd193e072864e9a2318fc4904d0f8f3e1fca686c4d70df21792685c9730eb61d843a0873f0ade25ba684c7410eb9341e3ad87610e7e337a682c61b042a1a8c1958cf90bf5337e4b9856319bd340e0d481249a031a143ad8aed0e0217aa67ec9731a021d0439f8cfd12de15bc3b04d018eba1d6c2af8cfd92e619fc348896e99bf15d44b74c7b92aa1cc44b54c1f86f20dc41c8815a97eb141c17b80e5067e2dbc525831695bb0b04161876e8f1f07dc18c401f803a007c3c74a71861e2fd2433c31102a60dca177cb3f19be220216ec2ef05b9069e0d3863f126d069e0d38d0090a30c2456e41a7834e18ac4f9464f868607bc32786fb0df21e3e56d8318834f18e44fb81a701be18542e385250f1e1b444b58717042a21442fd81ef0f6e2d9c3648a1690a31e3c43487fd16cd1ede0f782f717891b461a486cd8a4a1c82327c1ef18f5069e0d3896b0c9e08661a48720834f340406f89e50352154c327878f0a0e18544de88d30c7e24dc31c862b13ee27cc2e38717042a069c6298cd909561bf44ed8a71042a1c5c2e384f909ee106c2c085fd10ce21442d586cd0da207bc35241a7842a1c5c417883914421e6c10c85fd024a069c086810b0f6e1072327c9e50c9e25ac19f855301be307c67e464f93ca18e44fb871b0aa606a428380df0c2a18fc49b8d030c9e18ac31a89f313da171c67e88351426) (ReplayFast.packedGroup 6 0x33ac0cb815c9bcb1d0c3ad87430d1619ec62b8de38ace1d725dcc5670cf6315a3dfc67b0eb51ece02183ed07ce0adc0588bb882231ecc3df81109bc32bd44e64ddf80ea0a720f6c51d0431077e0f681df0f0d3776308860b0e02175c5598d550451376e3438679195d37661a38332971b0c3c2eb81f917191e4630c85c703de1e54509882b0bca19641ff86e908920b243c84d578c32355a6ebc80710bd375635b86e29aaf171c38b821516ce317c2fe465784ea19f435686569a8b154c07584ad0a022e0a4d1c155134534ae50785630eb1345e30e8d44916b0cfc45a4a198e8e2862606c33f1a2d28de19f8c0c8f7b0fcc3de4303867a28da069c0d306050566005815899eb176467a4239870608e249fc3ef127d1f5664887d4820b0e240824235868208d265cc341197122d628288b49433116c50c4d05873634aa533c33f14cd058601f816099f71c4c6824c098e2e33ea00fc0ed003d2a8658c8c08910f2a844434c39867e30e26a1c61b1a8534c61f78d569a5b0e6c69647bd807a1ef2661c9c11985241e1c889068f970c3c3e548b3867e22ca664c5071a612e2631c8b8896cf0cf45b34c35838233222e6c3050b990c0e1818c34957f070455f41598e9a0562622c2e7188933d61878cf48c4b173c3124c7f8d0e31fa524c39b149130c66568c30980318a46004cad8d0632b2655c67f1955308e4a18c22884701242114ab7872a05f40bc807902a62102148c9c300120a423c5c075156d1a8625784b10f161a826e9c1d304551a8640f8829083a1a8261cc2f701ca30e41954dd18fca09126afc27506ed356649c834113de076c46b89a1040e0bdc0e2832b1002280c42b8b671abe17942f180e11ab1373e31b8b789b9b1a0c3ad4dcb821a14146814dc98cc62cf242dc85b0ea9366e2ae856900250a464e1801300222102039c073000a00dc014829105160a4c1b980bb090605b40ad48998b0a0bba0acc1590622003c002845b1132366c1bb4dc787660c24198442d89fa10b427b4dc58e7e19fc3ad4dc387661d0c6e141179766045c04d4dc387260c2410580c7066537061cf857b0ec136fe0fa86671b1d36f61cf8a9c970f0e745c34dbb87ca0f9c16d8d1a9b730cfc1a1891e9b6f24c419e89649b6b23e419f896a9aff1ba46bf86e69447288c2fc4db38e920f243b74db187da0f941e08d1a9b5f12b42ac80df106536b633381f5106e363a1d1c047066d0a6e14d83a29b570e2c0fa831a866b011402383349b53095c014825a9b4f1dec4fc4da586fa25420cac04b0885031e06381949b4711cc2544da18c7e14945bc4d9f8a861d726cec33f12d90f8e1f182c71a35366e15e827a9b330cfc4b14d978eee27426cac3b307c9364e1e086b70edd36463318d8f8b8e185c2f14d8d95be08c26c5c77711f136263878c069b0f1ddc4b64d85892612443b64d8383261dc26c0c33f12d135fe32386c49afb35f46bf89c70a0a27126bfc5070a06274a6bec8ed11e2140447747cd8f661f3453281490e720d7a576c68515da1d6c38085f0832b065408d4d7b8b1635e63a38770805700ac20c4d778ab233626bac30b07f135ce4f389e51ae31dd44f14d6f800a003c1034c1981d60374476488d9406223418a86f70ea9242e4858c1897fb0be43988bfd16512c860c68b209adb0af416081d89ad71a4c52e4d6987060d7a6b0c0131ac1359e008800901f1359649d8d6383ce247a6b0c011001211741898c9694fb146c53e4235846a0caa6afc1ef05fa034418c4d5d8df21782663c5c9198d0bae1a882eb05b62ecc04d8d5b82260cda6acc4671aaf1dfc40a84069aab1af41e0876e8fbb1f743c942a585520a942fd4d5381aa0c5a6a7c1ef0bd134f62bd868b0ebd346e0dc8d1a98031ab42ea8c009a771ab42ea860c9a3706c404d4cd382f205dc23f808297e30efc1f383e517e2208250cc5330a6e334c3b649218de61d52080c10112420d4c50c871e9a2312dc28584e295930bac16d82ed06a62b841f38a3f0ee21dcc3a28bb50d81294e0dd83ec9433040468848b38a06043417b80e514a630b2423c63f0e390406459897d0c5604022c4c8470b112606086879b100e04a40c08b3e9207294c5b341618426083c50c4101916625f408087d912e9040669e895502c2240c6a7810113022b244bd8d1b16b225e268dc0e50a0612b4086871906822dbc45a85a310720c643cd8235846a049a564c90302c234f44aa896f159225e2565c19d0231240e4bb88b3185625f2459c1611a7a25541a0810113021c5c10a88b309fe149428f851512f225d44bb88b5821a0bdc6988d1b065522ce45a8619116522d60b08101130222d44bf8acb1aaa25d425b8d53019a037427189030ada34ea6a9cacb116a25fc69e895502c20d040808d531301355656588b512fe34f44aa8161068204044c080e51aa7354c623897a9aa72d9c50a8d42959722d44bf8d3d12aa0bdc10a871702c20d04080898112ee0434195880110ae350c45948b59a7a255417b82150e2e17d40b08341046604840808981116a18e466f8977084604345c4832b12f220042828a0d1a622b2c4ba4d51943e288419585fd0206106c27c4d4f9a7a0bdc4aa43758c4e0dd26a6c58d09ea13ec38184bf0232066c3b84b898a4a128421f84470056018405780b119c217042998ba086eb1acc1ba8b890c22)) (q (ReplayFast.packedGroup 6 0x258c3bb887312d92bf6338833b07d20bb448f81eb070a0b2406682890fd6281451746878ec22b1c3458c57010605440bd41cd85da25744588b17059224ec018807b0676067c4aa80cd02e635940e683cd063a25943fc87ed0d0e21b407b802d12be05ec0a88ce112c62bf44b58761158e1a2c62b4afd8aa231a2343c031127605cc00280c302f6018c0418289090219c46e0896a839b18bc0e6886d0406030c0bd808308f612042f941cd806600d401685f302f619e4343815118ad067e03d8031127605cc458895d155637944b5819f12ca0fa458b82df029e241c0bd802d0106114423d848104f6174c0e685f0833f2574458833b019a19c4555838b03ea0c743fc87ed07d20b2416f828704be241a03dc07b07d9053617c8daa80f7257445881ab12da00c40b98b1707ce065c0cf817b005a020c24084751b8216fc6f6896a806305cc0bc803100f6065c1f3407b9162257458b83ec806305cc0bc88b112ba00c4555814f162e0fa2018c03102e605f42408dc112d624ec4aa838512aa0cec0b9817d006211d4240807b08f6018c0bc893b15fa05340cb886d07d20b24176891f167635943fc87ed051219c44b2862f0ba617aa57ec8b112ba2c5c04d83e915db0b14372403182e605e409f817d127622c44ae8083005e00c458b83e907da0e945708aab067625b44aa8de70e6e2bb44b58a451aca2ff2576c95d15da25940fa82f917f500c60b9817d006200bc0bc8063029e05440cb8de718ae255449d83e907ce0b24176833b123e2b1c4b58d6505f2291c3fc87ed051219643388cc512c92b1e33d876094db1abc3b948738d661dca0d5cdb102ea06c458b41298356014c0944477811221ca159c3b504ee0dc20bac3ed07ce0bc457041739a8e0acc6fa8963158e2f040ba895f02e618e453688e1148a11dc1f48b89171625541c08afd1b0d2e2e458895d155601d40bb8a010a7211f462b4b8992760e2c5c4447785ce11dc1c5893a95fb0e940ba8bc1148a05cc31c8a6d11c236e4072874f116225745cf8ae112aa31ec03a82f9145e05dc3f9813f15f92e266dc80e50a86359459687fb14623364614896088ef36e407285431162257458b82e707b224ec6b28df7165a25b43fd8b9f0a6e28c44aa8c5719b231a423b847d12c225942cb85eb0e021dc2563cbc102ea0acc458895d07da0f9c58b83c31bee25b2536c8b112ba0d5432a83ed07ce258c58b83c31b0d0ace0ba8bc1056618e4228874f08b615f44af8a45123e150c32a88e101ca36e42928b59094225945d081ef05ce2cb449d8205180129161a98df28cab0d54563465395720d545c44633916225744b68ae109bf1d145f342b3916225741c0838b12aa24ec1738ceb0cfa09d46ef8aaa82eb2f04458895d1a3606c458b81bb02ea258a13ec6390dc505d63bb896d07821adc6c985370e8a2f8c62b4173916225740b981751772137c5cf827d0c961954159875b12d50ace5dc817302ea137c4ae88b1173e09f4329864b079a255449d80cd0a861d3c6348b8b056625943198df089bf29144b5896d1bee116c228896b177205d449d80cd0a862f642be80f701e2137c43681cd04f229b44aa8c6912c92f665dc86510c9605d449d838b019a150c2b68bd912be37e419d835306aa247c5c588e112aa09e46f78c011aca2cb2600c7fb0ff228c45098cd9180225826fcc17512760e2c0b988b112ba0fb41f382ed15562e2c4aa4df78eee258c6fac5610ae2315a5a5ca0d169537ce17683ec97570cec1f642b3973e09f4228845b0c9619445d5857c84fb09f415982bd07d12ee60ba88b112ba2ee417682df05e2241c4aa83cd17162f06522896a9717359449d80cd0a8631a45c5836712ca1fec32c8a31178218bc6f985f30bd600cc0e882029be7257c066854307fe135c2568c4712c12f0626f8df50ba218c25dcc175127605c4066854317722f044af857901ee03c426f8df512d621b42ec88e712aa31a44b286790be131a61c5867103ea0d9a473c74b11cd2f060ba893b02e603342a188b112ba29144b5838b07da0cec1a98d65063a1fec5028a3111222f044b2867106ce1d544aa872b173e25b25e0c62f0e3a13fc26984d90dea0ffc5e08754980330044b285d10c5e19e42f64c018ce220ac6008966948b159c2bd8a4518d2315a5dcc0cd02e205d40198bb902e637cc6f783ec9beb15dc2b28c569be70744007803307da0d4c1aa820501fa18bc6f8c4df0bd537be019835304052ee60ed893b0a8622c432c847d148a25ac1c5836712aa229462b874b0cf20ddc0e78208948b11f45dc43678e6237c20bac175019a150c173836712aa291432c868d12d631ec6f7829703b60e046f8cb8b14661d526f7c68d12d619640b9825f0a860be41c08755111633ac40483a506b929161b38a4505ce05cc0ba829d0542073467583ed057a0d4c13f82070ca231121b3ca4505ce05cc0ba88b112ba2e7c6f7829d054209cc43680c5062209bc13982e719d60fb41b38353040e3114591870c9bdf25b4346847d0cfa25ac62b85611bdb1ddc4b14a4585ce05cc0ba88b112ba001c019802705420a5c33e8ceb057a09fc5228aaa9bd709bc14b4de98e9a05541b94de79bce25ac1c089549bcf0dec6f28de70d1a0f326f3c37b1bca0014458895d0ec237042b38c57079a0b9c03c829d054209c40198d1b02ee) (ReplayFast.packedGroup 6 0x1c0c1b883b90a3e0034003827d061e203451384a70e0609cc1ca83710bb20ddc0cb8889053e1c1c0fc8a6d14fa0a7407a824d0b3a16ec34384c507662aac02e88728b7715b42dd424d81662bb207ac3950a3e129c18782730e060dc4444824d001a289c1bb819714fa0a7453681cb0e0e07e4003827d053e1764406844908e6004c3238aa5088a184c30a8aed0f1616641d984c5174e03d43b6887395fa2c5433c887313c92c564b689ef13ba23ec4fa8719042a171c0868d58961327a45b3896695fb24bc57dc9370ef624d2576c51f0796368c2ce856d0b792b1e3ba8938954b10ac306842294fb147c55282b7013602c405c824d08931124220862b084529b61ca851f094e0c3c139870306e2222400684dd930e0a5a126c4dd09b605f20fcc273061e34cc0fc8b8f049a076214fc1fb0dca0a7a2ecc30f04e60e541b88377032e2224006800704fa0ba42ec876a944f12dc28584a68dcb1a04372498f85ee2cfa444c00d00ea2aaa2ecc273001a001c13e8395061e07e45c78b9300fa004c2ec88e71ada065c04d48738ef227da406c00d000e09f41ca87430af21d7c3e3c6970d06004a3b5c29d0d1e2222372c6950025129e006800704fa0c3c25380130bb21d2c38646878d0e1b644f4861b13d51b6630c861d13e11a1e49889350c2e24ca33cc7771ae518ce17b8dd7166d18c6270817109c917ce50a831c8a83198c2f444a7881615dc27042258396074c1128b93120d120639e847b8eb611f43ae447587562f2a20ac4511731039e07382fa8763294418e438587421a4c3a0875e84fb0e540aa874d13362bea13cc39b02f601d45e3417381ca134a03dc3b9131d01c61da836e805b257401681b9116201c4570896d0376258c0b9827900f605fa13cc9630ec205fa038c02d0376258c4ae88b103622c5c0dc8d1b02e601c449d8c3b12d61ddc4b686b71b2618cc3a38c570c7205420d5c11909f101c60b9802d037622c44ae8d1b03622c5c0d5807104f20a040ed895512c625741a9820506fa18bc13e8d010dc625ac35b8d8684f300b4038833b035625540dd896312ba22c40d88b171a3605cc17c827912760f341a9891f1aca09f43b0896b18f62ca43fc8a05142622441c284150762259220ac6711056259c3bb8d5512d90ec631785f30dd210c438e43858e020e1433887c712c90e1638187550eee15444b6895f0d6e1b9437184330e36138213ec95505f20cec4b1865900f625ac63d8b29140a22441c242798356255417c807102e630ec4b58c7b070205cc61d896b005a0cec0dd896312ba22c40d88b171a360d4c48f827912ca07bc18a8a05112209f432c83858eaa15446a3895e84fb0a6415f827c84f3311434482bf053106ae458895d005a346c03b896d005a06ec4b18de502ff1ddc4b541518dce11cc37140ad8c4e184437384290e3901de3a48d9280e300b4458895d03622c5c1f2402d805a33ac038802d05ce05cc458895d155601d40bd8a0102aa1a3c33e8c5680e305cc0168c3b12d60b9c458895d12aa31ec17c838100e205f40bc8075027e0fa41f683a5032e0cec1af809b10160b145028315148a311448f81ef12c901c64ae802d02e630ec4b5895518f60be41c080cd00e20cec517807700ea22c417383e915c205fc4b640778fe620240bd813f06be0e946754071805a0b9c1f6402d82e622c44ae893b005a0bc40388179027e01dc4b681ab173e0fa44aa83a5015a25ac1c2833b148a247c0f38bfc815b05cc041ca0f0eb901de016817300e205f403b817905e21d8c041896b158e0fa462b815517ad020e3b1802d02e601c40be80ad02f202346f68a270b8614f4288859c80e300b417883ed010625ac19d815112da00b40b9807102f6030c13c84a71bd909e617880bb0262009c0cfcd4701f901c619d8151005a020c4b5817300e202b40cf41cd84f2239a0cfc2f107d22f5c4b6808d0eee258c51385c306aa147428880fd02b216720bfc77719c2258a0a8c08312d624ec1c580cd005a0bc40b988b112ba2e7c1f4895518f60e9417c8a2f0fe61fe45028809142622441af813f02f601dc056817f12ca07d40a8417f833e315c0bf86590c5e1ba20bfc17f0ea9067e33c86af0dc905fe3a3817f0ed618bc373417f8a8216fc25c89630aa2257a0a8c96b1276176c33881510d3a191c37386150bc6171c5e4896682a31b9437486b30c2a2c544b3408382e61d8403dcac70d1600c66848c56805b24ec0b988b112ba00c4066807b0676067c4aa8151074a2b844b6873702fe25ac3b086850d1625941e682f903ea0c643f9880906be04fc0bd802d010505fe0cf895512760e144ae88b102a22b844b6873700f60f641d28031067603340b982f9145e1fcc404835f027e05ec016808308a2120423a86e50dd22bb431386c482a300c403d817307d20734007800702a229f40bf4151927600c403d819f12aa0fa40e6817312ba22c458b80070d0e25ac63d82ed10e625942e98d6502a205ec041847b090218c20bfc35501f905464b180cd06760e1418e87fb14621fcc40482f912ba22c458b813f02de05440cc8bfd06c209a41308d8712ba22c458b817f12b6255c3b1877314da0ec436c86dd18ae203422f848310460ffc20a8b0912bd21ce1f482ed123e25744588b17019a05cc3388afd00c605ec0cc814d0ff2284c4158967194a)))) (q (q (ReplayFast.packedGroup 6 0x1c6448d89f513ba219c42080790baa0a440aa836f06e609bc3848d1b02f605dc2b28561019a00cc01a89d113ce334441c87fd16ce27bc31185ee8bab025c2498a7110ce210403c88d90baa195c13a89f906e20dbc4c382970e16080401b89ef09f603944e8850b0c61105e07b8d11079a14742cc43cd81ee105c27341ab8692250c0d58101079a0df44aec7170e322534615894683570dec24981210692283c3ad847b0eba24a41dc809717be14dc00981aa9287025c1bd849302420d24507875b08f61d74541868d0d0624a44a181011ac20dfc2af85631432159c47e890d12022444489896f1856243a4a1c097077214dc53881ab8022002422e83fb07fa025c3b8853718ae002438b871910a60fe44328ce50b2e1c6c0d54929892623ae4b687170e321f764fa8c2b13b91f2e1be81008e0f138401a84e28d7f0d4c48f45d986921c922ebc50b096e1bb43788d1109c203341ff8aae8a43188c64f44fb8dda1bc40f7861d0cc6285c18c44bf8c721c92249c70f0e261c4424944b594960c62249c49313ae33b44b344938c5630ac6368960891f1bb424744918c3a178a247c6670c3a3172246c51513a511564eb8d111395114e2bc85630aea242a226c3531a7d025e583809684af18fc12b432987261d6a128c393101a0ecc38f825107c908960868c0c812f025c49441d3842a301a073c0e7063902663ee821c812f1f2c11280970686026204bc2250f96025c04cc8eb1286148204bc225012e026429289ae81331de43e54097843208944ae82f7012e08cc247849109ea26ac22a89b70c56175a04bc12106520e941128233091e114c04c809709261c1c38587030432257417b83ab020211344d58455136e184c11481d3001e307a22ac10d0f9633ec2e38b571365074e0e98228889b123c04b8491097d0ca611287cb0eea1de44df89af12860ca417c82f7020225741a48cdd1b850ca611287cb0ef226bc19486d112b90ca6226845308aa08943e58775137e12442468779135e1764485894311d6037438983291002280c5068b6713661494226845308aa08943e58775137e12442468779135e1764485894311d603742dc85430ad6269c66c8c4713550ca61948b3f135508963e584910926270c3b98a271b0a0e944ae87030e7a12d419e82f7137e1dec4d784fb10020c9c112871902062e144d544fb8f96270c6c2873d137e1dec4d786bf12e60e04513895d14060c0c5ac89b2897f13ec25f8118928714a44a147cb9376124c24687cb0c721b82563c1e70639294602a87a30f2512d6380848f0926083410a8c6a88eb0bfc23a4329891e12442498b37064e0ca44db820d020612d2513c491092629424a1c1bf16311f2e51382331376123c2298455128626cc6178ddb0c5e2b1c3e589c2958f123424884930ee61c7c529c3d90dcd250e51389bb14a618e44a181eb0466196424684930dce0b24636895d0bae26dc53ec33d0d49175e24780990926182c5de85d70451294e52989ba94eb07bc19e824694a7123424982e714a529b619e8bce94a718e43734a51877e1dca513c92913761234249863b14e9239e1a682568f971ddc32989ae8f170cf45d446bf8922124c5ed467983de221441545d9837615cc2df45218ef226ba26ec7430a410f8e31f8c2881eb0e6407a42e39b7e07d444242c7872233f45558dba843f04c400680070136053c6694131843e04c214fc187024909f64e480e511e50746174868f053904c60e8845100ba0e54006800704e60b8c187800f130e01ec14e8bef0d1e11cc35f8131155606e40be867901f904c6139839505c600344c382970396074414e847317de0174003800f07c60b1c4838d1b017605f409880fc849b08545e241d1872a003413982e3094e0e541718273001a001c13e801311ce053c12681d1061e176414f807b158d0a7e1718273001a0a7c1ca81db09b90a7e2ec800d000e09f432c839505c609cc3e583a503a2017414f830f130e01ec10f83b3155606e45d5878b0eea27ba3c5c1b90f16363c444c77513e91e2e42f87fd10aa18cc5138b088c67287c5e7877512d91766006800704fa004c33e8659072a0b8c13988e7029e09343e583a5053e27ac49a8987043e0ecc14b868713e225a40ed85c70bc60cf4319432d83de27a2192c61d03e210142a04225865a1bc4192421f861e09cc1718395001a001c13e805d043e261c3b588890bb20a74112807b0bae003c52989ff06aa03f40bb83690f15289e513877517aa2742513c35507d92226006800704e60e54171898704fa07443a7830f00f6087c3b584ee8cf30fa41f68bff155517661ca800d000e09f41398987043e0b8c3b5830f00f607443a781bb09df19e427789f88b77294409244ef8e9e1dec6b941d180ba0e54006800704fa09cc171829f061e003c2dd87c7139e27b42ec8b8f052e24dc0e581d100f62bbc4fd880d12d61c4c32c84ef10e70d540db83ec89df25ac47c811901ca2d9c3f987f91656284c41589f30c562c3c30789db0836140c277480d8692371a3c5cb11187d17660068273130d13be256810d09dd16ee1ca800d04e60b8c253c98705390b8e006800704fa0e5403e88890f95087e10f8b8c849b00345c782e315ed07e65f0893481eb1d0c52f405d861e09cc1ca851f094e1c0c1b887d900ba0f6c390405d84e60c3c1ca851f094e) (q (ReplayFast.packedGroup 6 0xc00682e1102109e624981ab17660dec390871f07462c9c1c081010e920ee43b783e50db60dec0d5849317662c9c1c0810107720f9c1f280b50e921dbc15c82f30d82114413c43a3877e33541f280b507461c1419a8331056a045a1d1c3bf15661dc45f884f307452c5e1bd8acb07020e341c58101171e2c5c3a483b90ee21dbc1f283e705720b9c0d886c108b616625d9c37b11b227ec4fa84fb071a1c5c48d896d15af2b5c55546f18c6206ac39086f106862eae573851517192e2631f89388de30dec31881ab0e3e2eac436863f096b124c507875d0a8606ac39084ff0a2a1bbc3788b8b17122e3407284d303de12d25d5c1ab1a15297e5078a5e963318c458c4ba593ce15cc48d4b1193ea1c5428a89dc90db18d438f46318356175e315871e891f159c3418c88858f27d438a89dc83570d4c2eb84ff03560cec37786f1091e039461687fb146218c45b782c68c630d2458885d6858f0cec24780e50bae13fc37881ab185a1fec51886ef1706150c1a4871b058e314c6148631174a21b2588c5150a4a2c425d2c73d15d1123e1a485d70e36123c4af8719173f30a44e24229839608a25c5c9cb0e2a271258cc5150a4a2e2a54acc850f511bb6359860c8baf1c741a485d7123e1c5c54a45d786921c7430a848f058e06ac19d86ed0de22d5c3fb85d7174a30b40f787f9142618e42f18b190cb2199c3318b9e964f27cc38b896a8baf257c38b89ca891f0d4c28f87f7091e24cc1a48717123d123e3fb848f0bad2c664f88717069225a22ebc71d069218e458c448f8fee2c9c38e861503560cec3788b57091e0d245d281ef0cc60c542eb854316792ea63318678891f1fdc5ab871d0c2a0b1c0d5833b0dda1bc41a48ba503de0c543fc8a13091e178c32c8b9f97521c5c4b58b9f12752ea64f98b9f12992e964f4871712c92c9e1a48b15962a2c9a5cfc39d14b92e661a48962971f243c38a8914971b24cc38a892c9717278438a89d29713275438a89e8962b1c5c58a4b2792ce1c644eb4b2192d21c644ec4b1992d21c5c4f84acb9596276a58bc9470e2a2532010c02102cd2c5638a89609623274c38c896295971c544f948eb8e7a0e8452f4657975a2f4c48e4521862221f2277cacb09e90b1e24984ef13ce148416389388a430d344b687170e3227d44ee862d19c50b1e24984ef13ce195c4a981ab06761bc452387f914261484249848f058d14865ac89ee89df06ac24986ef0a4227ec2778939069a25b438b871917ea27d44ee89d10c5a327a277c4930a4213bc1a4896c8a43124c4758493141e195c4a981ab06761bbc3788939148e1fec518852113a203942838b8318a6150c574891a8a431bc40d584930cae254c19d8939148e1fe4509852113de123c50b452189260d244b687170e3227d429089dc942f351c4fc46578926195c475c34d11d5195e0d5833b092624e41a4896d09de0e74507865689df124c38c89dd0e2e27d40d586ed13f613bc67186150c46189c4f789f903de0c0c3318a1689df124c4fd871913ba1c5c4fa81ab0dde279c5fa89d10a161c7431384ee858f34bc4fc4097812e0b1a10fc097043d04c604b813083a3025c0e847b3812e1eca584c09717491f1e04b87c68dcb025c3724b05812e36c20bac09702e92bf604b8d9a80bb025c02e4af7812e2c82175c09705d52bbe04b8dba95db025c6de4ae3812e359a570c0971ac1045e04b8116953b025c54e4ad7812e3412564c09715910f3e04b83ce9583025c6964aaf812e346a555c09718e528f604b8d00844f025c11342dd812e0b72513c09718e1002604b80088023025c00849ff812e309a4e1c0971581224e04b8892930f025c4c34907812e241a009c097002526fe04b8ad69377025c5d943cb812e0f2a4dbc09715c126ce04b8b9e85d3025c17449af812e2c124d5c097164d269e04b8b1692bb025c51e4929812e2b8a027c097009d21ee04b8aaa8ed7025c43d409b812e026a32bc6ed0de21d6c54186590d1a27bc4fc81ef0c3a175650b831483570d4c0d5441792021c5c48a41ab83560d2420b89a70716257449d44fb92a6129e1c589fa882f0d240d5841702020e044d344178692124c20b874911d5105e1a48493094e17541a481ab06f624a43b789a7071a105c436890116021c5c48889150d661dec48b44178ede29c419d8867082e000c45887170e32214c43286b3160200543bd887c882f025c03e88670ee21dbc53884510cae105c1378d1b173e2f343608893051e0a2c2cb814f18a205ec0bb8577019a26ac38c892d13b213ec4ea4417812e01f4227836f130e0a5c3b58bef12e6053c4ff8201082e346c35e89ab0e2e27c43bd89e09357247c4b4896512be039427d49a792d618c438b8c2b13e524a61a4892892e701f414b8bef128700cc0be45d5869206ac19d849304f2129e1dc88ea84f30dec53885d50ee2129c29e85930a6e16541b7837304de0c44318838d10da09e400188b10e32219213cc0971a3609e2436c9010e32243a318c96b0e32276a253c0970ede0dec5388ac10c620e3443684a7000622c422e87170d72214a436c90112161c5c35c8914894f025c560877114e2195c004807904ea2f7c2534657812e21b438b871910a621946aa85971a36224c5e6463192d632bc38b86b913e5175604b837b14e2124c377893913f623644b6838d0e2e) (ReplayFast.packedGroup 6 0x2ce28f8b5680c3103c222843f01660184014802719e1371e0868ab0945319fc447467581ba28a418e46618cea19844144dbd81ba2ac26ddc0f702f936c607880f710f900de01b83f69b530c0c6d1ca9b14d9367e3458c1c9ab315dc2b28ca48bfb010401f85fc9727054c1b280fd00662e4a29fca9b16cd04460c180bd0221032e065853e998f00240098c968807100c26c47f5880219946ac46a1895a1a82039c44f00e5121624287f48e6b00ec39a4bfb822e2fea602c71718092f662808bd88ddf1cf457546a18dde1a82039c08d00e51fd601d87f4882f0d1420b4735813e1cd21fac3f5198d2fee2808bfa956f04c455b4a67822e299a45ac71911692ac608b8ab09ac30e546b042e980060ba21ccc0f50731301630c8c04891f11f424742258e32089253ec1ef14f9074e38781d29873045c61c436787020d9a606c1171819206e020881a994b0e5465243858ace0e12329cda10ca535ae1ce8d6a9177045c45d48b7822e22da5cbc56b172d0ca63a183289b371a146ed4d878df2135a6c2c68d17ad35d617b8c2c98471a446114b458ade2d126b6c69718ad359e1f783f50bc135860a98d6102f135963a688668bf71be42fd47f580a61fd26b0c5610ae23296652874b0021357637386e90cf61b126accd5d09ad0fc61f883f50bf1354e2e3861918b9044601e8110998b038c66242e984020ba25f7c6890dd12f8e12f828688ff2fbc23f8be31a7b0afc516475f8af61d7a696cb9d0f82049a638c93518e223f2694c8fd123a24d454c868d0ec21d0439f857b19110c061808cb88e6b006439a47b78eba1d0c3db4d1f87ea0fbc2f389909a370afc3624d0b952e106403080b3087d34263a6815513360dca682c2af0bf534065188cd88ebf1a443af4adb8d2634a231bc63715b53316028812a87331d0c1cc8cc499f712bc258814891cf100426c42238c5a088c4734ced8af6159c38a4cdd9a7a1d743ad856719b9339e2e885ec99bb19ec38a4b4b8d2e1d7a17eca031695036617e80d899ab0fcc1f7898516922392235c46508d617a2669cb9d1032107a668c5c70f3d1efe3df89e2993f12e468f4adb8ba219fc2f6478f81da101456d878e961703b4202878f1497292c26c40d981b2327a3c7c0ed0f1d0b5616a8dea866b200442b85e480bb01741ca870b0e0612e425d83fb06e20cd413a800882b70dc40ad8376832f18d4585415b832e056a260c311098133163ae847b0eb6159c33d888e994b0c440a98d5f0021327e2588b82980b08546024c85842a11d263dca97006e1112622c1f118892e5e2b18b9698ef18bc51e4c7381d62842638c75d08f61d6c2b3867b191131ae3498bd6988b10142f24c278c760b7412d4139808604e22eac6f70de61752603c779122d30063bc894e8a7f14fc26141af829e06ba073c0e705fa354a5ffc5c70c32339a5fec9f91b7e254a5fdc0eb18ed2fc607980ef10f90ba634482e905412f7e3bb89f297af1d0c5eb4aa39406283455141af835e05da5edc57b05212f662a980eb177d039e0ef80e697931a244ef481b890e206a5dcc03d00822e7445f40e781ce0c525a3ca4b0639165e2cb877094ab0e7454147158012004c5ed4099807e0262336c4a51791175e11182ea8b2f165c04d40698cda01a4144441784460bac12d43a38e92219a163c1bd0366026a0d5c35516a1045e08b852b15a2045e0d585d717be1c541a48b470356175c38a8bdf069229a416388f114aa0e8c38f8117143a23dc3bd88f90e7a0e7c20b4a558356175c10c8bde858f2ee41638a548baf2f641aa85d697cf1dec47b4bd9985618ac0d58c6d17b12ee61aa834917712f863a385930ed92f7e470871711e92f6e008887697b3238438c88ee9347002400880131089220e44189a297af0e5c3ad448f91fa123c48e4bd592921a0c5884bcf8a2a1c825e5c73d0edd2f1e1a68ae497830d3c3904bbd869e2d7a38ac8ef0e2a23d25dcc8fb0e262382163cb5b058e1c3c38889d694ab23ec38788f48abb157452a4bb38e7a072a4bbc9db070225da5d5c9cf070225d257ec7090446183c6d48afc972f15d45884b8f82aa2c425c6c3c906120ce25c5c56305212bf61868d7494ab15a42848afd001200441fc8a54964f15a428d8af096330dfc48c4b1780120044009886496230044004801310f92b2e00482028de30dec1c48a8312891b8622e86318022004c1fb46298022004c0048852892710841e6c6b30c52377219ac577079904d6184813486671acc31486e085731d24184870c85370dec6cf42798ef627320e5cbf1156506ae0d5872103962c6208bc4b50e7a045a0e5c1ab0c62072c1a18bab0e41072e15c82790c6206ac2498720822f0efc25a87050e921d1419a8333066213cc3b982c3022e08ac3608dd305e2072c36a8c03037202a414d449389fe147c28a8b8b159603942a88b96857306ac38f863f0571105e1df8ab30ee213cc2c98aa90d821144323857f15850ae615c8493141e18c40d58721082e0d0c6dc8b8d096b0efc3b884f306660cdc1858add0455105e0d587210a2a06ac39086310a3e09e427f871f171618d40728b97096a154c1cf8b8e8573124c31881ab16221c8213cc6310b3e06ac390849306f61bc45d98b17057209e41d18db88573167c58b837b0e420e8c5938381071a0e2c08084170e920ee4433809707ca))) (q (q (ReplayFast.packedGroup 6 0xb945e641d98b1a2c0469187450ab9073e081810d125a12dc5c2417985ee045c066851b039e07bc5b381790fe61fe446789f111ee287c5108795142608541958c05166229d4415810b0c860aa40528476839f0bdc08b89e9122623cc10a838d14221fcc50f8a6d06560e94081810d0a1e27520bcc0cd098a198c0f78b670ff2281450988911a86353c6b385e3190226d448a83ff0de60e343aa85430a9a11ac27087810976205407c8017080d05964b489651202259c48f896b03de350c1c685f282bb1d143b881990b5e2a82096c12d018233fa02ccd47081e0f6c0ae8a4f1b422d6468e87d90676016446888c911aa22c445488cd0cc60bdc33c4059949e0cec6bd883b0fb22d646d0815d0a36102c320874503322c043b7877112ba08bc58a869f0c9a1644550809b0a8615b42d7805907fe104421c84db0e1a0bd40bc816519ea33e20b2cda10202073c32b81f9117a2f9455f80dd00c60c5c3f987fb140a287c51087d1112232fc25c81650e621d540a1814519362494331866903be26c43ce41cf8d0e10d43f987f9140a2884509889109721cc43aa8925039e27ac4b289e911e6244c367821501ba2f120e7c5410bca171c4f841799ade073c01b40598fb21dbc328869f09ca112438584bb009601640bc8c97020207640ed84350fe61fe45028a210f2a224423484b993da25ac49b8c0513e511a634387310eaa249412586cf13d625a460289f0886b182418a440b8a36102c27388c509ca15a4234440b8822102c31841998e8a1aea0bcc70d0976307a0aec37b0a361f6421a81010a7606ec2b6817902ba06642de44358e9238543b787710e160c443288a6314d60dba1edc40f074a146c1dc83c3020212e45278da116c61c745ac883b06760f6c0ae853b086a12dc6f7842709c914ee5ee8b18886b182421a896912ca259c48f8ba912d510d621a853a82bb15b40bc815d14c510d630b89fd125a10d447e49fd9b520c0c4eb8cab0fe5185e4ea8435122514ee46e88f51b5223ca25cc3d3149d10d60868dbc881f146c507856b0972327c4fe8a0f1412146c2b584b909ce138c69789f9141e102c3858cc7081e12ac341895313de0ffc507875d022e0dec1cf839303ea246c4c182f90fee27d42e38dbf0c2e2ab442a80dd0f3e23ec56a81bf0676170c21a813c897334bc2b5851b141e033425c8e2913f228243ae853b06f60e4c1ce845d1306254c33f82f913de07d418d87f9142636fc3fb89f48a7715ac28d8acd15e2126c2708d230a7538a62b589fd8eba282428d8a4f07be0f4c593876f0c8e117225cc56b0a3612e44fe845b089e34bc5078a090eba0e7434d445d88ba004c004801107ee0fec2704e278c2a1c72663cc9f198d11a63858cc685a319cc14484690bd109261688248848b079c1224e2594621362711c69f0da538860d485aa9c3f03746e54c55895a384462a87c29c3b12746774a23822e171c30c8a2310552ab6556831a97f3281437a8bf89c3718bc5be499f933e3842365c6cb1809386616882cb14c9385e40b882c9c2b1d241b886510edd37a625286e68a7716e40c9853a9a3316142784bc383ce0bdc19e821517862ca24e1cde9138529de53b8d191af5384e17c81f506fa0c526d2c275130e0a72038c395155e09bc0384a778b1629da2e8c3811b49065e2e88196969b15e45a64e1181be372a707cc051c1b1b245984e0b8ec21d743a087c68fd3113c22d869a86031d0c3ae423987061f7c3f08a1f0fd22d046588c3305121ebc11c8067060138262858d229bfb14246914df5859e37d26eec51d0ad6282438184e08273011409c415d897612e40ae4189831222ea354c205006600bc1cd817688ef122c23b86a89a43210c4348d209aef04344ed4ce78d02339a67cc31107ed32b64e3850b13a51bee38b8843107e201c3dd832b0df61802655ca1f131d0c4e0e783129893351c4f145bb8b762842617ccad186219ec4a74a67821a299a5c6c1db16c9167634f8c048a7714ec2ce499f8f8628344aac0df1aed031e1e480c691cf153c473460985ee0be44aa4595995630bc33d89ea86731cc46ee41d78b2a1dc209acb3719f23122065c2f91705031e3b88bcb0612032c6fe80c7033a0e5c4cf811b001e2e42065c77117960c2409a8b8d1bfa0d340eb839706722e4430480ca9c0f15bc34b8ac29c0b2b343488ace9c070bd45c18e018a862bca5c2c58d170937fe29284a30b85304e6ba87f31656287c17b8c129bf337e43ae44c38d1615ec56143398ee2130c19c4dfd8ede1d7429b847b0eb6191c66346518ca20afc3604cc788ba331a261cadd0456075e00781d70e1a14ec26146d58daa1d626fdc4af09a537e6580847b0a6e15fa663c011198d37de2a28cbc9beb18740f5824483bb077410885cc9be724642b889e49773154c0b147c1988e277a15cc4891bd90a7e28184e917721f0463140cb933e032c15c418183020a7a31ec0e51aea140c2ddc10d0b750b7616e863c9be31fcc59588809bdf14446a64dd18c322ffc0f58dd110bd37b624384eb135129ae29e8a6a8807038c2014d079a0e135a6f3c5811101379618282651619377e3a080109abf1d2c6af4ddd85f2343c5174ddb8262214a6ebc73f1345367e6cf87609ba7002c00188768e0f147c42340618a3e18d403046e18e0e138420586e099e325340988ca510a5) (ReplayFast.packedGroup 6 0x1a5c1be894c81072ad449980f11396033400389f10ef2020c15f839f073a0dec4be8915129a0be45ec81e715b10b7e3ae8779141d03de1c0838b071a25f44a6891501de03cc6ed40f181e213fc38e883b043223d428289d7096e109c70440f185be25f4078800713e21dec3bc89f313ea283c41d86ef158623d422e8915035203dc28584b709b6382207bc8f5019a275c2dd896706922acc62d80950586316455340f186f60dfc1c0837d122a27cc4a680f701e2382c42944db84321c74213c4271a4d117647a834315ce24ca174c27b13e50b7e00389f10ef627cc15fc74307261d72159c77b13e509ee003877b13e109de098839b119a35642bb856510a618a403c8da4845b0be41c08314800f0ba451c893303de001c4be82f904ee24541bf822d062a1fec3e2863918ce337c63688f513ae387c4b3427784ee27cc1cf819f0aba15a43ae42779a8e272c003897d05f20ba451c893303de045c4da88cd07021cc42a8822d062a1fcc3fd8a05143e1f1451888910eaa1ddc338866f0cba27d44a682e707362b04582896706aa2d0447a850701ca32c45b98df6845b28e4499833b0aa9087e1c8821f03722abc43d84da843f0f9c27083ec800f11741c88a39119a140443d800705be087c3a582b30d6209dc184830f0459087e466845d0a0221ec1c8800705be0fa431c84dd043e1ba4371849d057e18a40aa836e843f27cc22e82e90bb6233410f869d0c520554038421f85be054435b877713e9067e3458dc0800f233422e8c670a0221ec1c88aaf120e33ac320827b001e001c0cf821e8c8311744668501155e26cc4fa89070c960ca45ef4501919a023c17881b9094a26cc31c8d7e89c30bc443d445d922a13841bd8393071e27cc4a682e90ce2140451c893308ba15561a1855488bb140422e8555839e23d222ec2e9147224cc0f7859f01ba0c743fd86391a8e28c4392845d139514062aa82e9147224cc1a4835512ce23d418180dd0ff6281451888911a8e1d544e5850716d9138648a86410cea138428089f48ceb0b9c4a68389119a269c1db82df05920ba451c893303de0f9c57b82c7031e0dbc47a8c0b04be03744b38b670ff21fb414386590ce20ca44f94641922a0ba451c893303de233433a89f509c236541f2822f12ce0e9447a82f7067a037418c87f3143e263c32044e186aa23d419d877713e61d0c3ae847b0eb619ec31485630a72272c105896719be138233ac3b907ca140619d8d47122a0ba451c893303de167c4e580eb0a0227cc1c6831d0ff618e438e8a3108b9140648a89cb01d61d241dc859f153237e43ae847b129a275c2bf83890a0212b47018bba8c630d4411744dd8e8618c426e45698eb6159c2b4443d85da18ec1a98725148a0f9433a819101360b041628c27087a1b9a33ac08f011a02bc6c68c268b2f26dc2cb42e993d20ba433a46bb8c5e31b2174c2e913e61a1435d8329122a0dfc4be42e986f623341c6838b070224544a6897d02620ba43c0840b80ea01e403e887b10a6102c4334781919a1a241738da5053a346c62143cb955e01c4137816b05390ba64a6813105ce2f341dc83a3079606c417488528ceb27a433a89cb0f0223d43178c6d14c2259c51b87998a2a275a3c0c62f140d1aee3428dc1073e15743ad4675816627a21b0c2f906c119a61a98b2e8c9b0d3c0e7464199be275a318c5670af615a43ad43cb929a0e54466807900ea01f467883cb1a1107a616781e88c2f287c5a087930f0e034e0a180d2883f107c40d88190426352a29ec7290e5614f458089f48be72d6c4eb45af8abe18a22b4c67b0c5115763a0873f0c5114f6398872b12fa0ee44fa44e18b3e275c3d687991c21136e16f83e489730fb41f383bd161111a653b862888bb14ac28a87ad11e910e64f9837b07160e341c0894d122a25f40dd856d026210e442980f11ac110e603c8dba88230e54038817a88171d343a58628828f34bc49989f516b227a40f588f5067626d44ca88cb13e21a1c16786670692259c02c811705ee272c0728319178a1fcc3fd87f9041e084c50f87c50f2a284c5bf81e9092232046a7805319721bcc37c840107b6058453283af028e034a1edc1850302062c06984cd0a62282a1bcc1a90ce904260848cd280af14f4412401d821a039417b8117105e20e450f87fd0f36263c1958319024e04940c082af046a007405180568673045c17c87370f3d0aa60f382cf06362a24144416582ca2ffa117c3ed07ca06f443d41df8e6e0d7c5868141028630420ecc777139d073e31c8a9e82cb19c442d415d873a2a6208cc95d15410166207851b00b203346a38a4f16b234743ec833b0c7e20ec08c81650ada06ec58d8b271bfe170c22e817902ba234446488d5116222a44668b67142a350a0bcc3a5136e0ee400688c911aa22c44548dd302020e044fe41198a3612dc6f78b85084e030408c819b03b105962078059019a351c5ac87d9149e0cec68e863f02ca20ec28d811705ee05e447c89ed126e27cc5b382151aae1fcc20d8a1f1a9a35dc195417996b2045c41d8d1d0c7e1854527833b0fb2033428d8179115224c449a8933124a23f446e85c7071a28443fc8a05142622446df85e1123a0ffc0e78ab1074a077c270870b09561c0c25d83390ee21dbc53581010ca20de20efcd7b0a8615a43aa8ae30e620664080895d135e)) (q (ReplayFast.packedGroup 6 0x18e470e432d801a000c005832d10fa0f44454827700920c7c1ba8007042a010c0068003001618e46338d47093a0ba46e9887f0dd2110c28a834105920b9c20688c1115a232462a8dd11096130c46a43d18c76011c021835314f10cb624f852505d301240218639088d0b661a98b8085ab01240228c64856715246fd427f86fe31ca13bc00d0006002c458827f04ee210213fc00d0016000c13f887d11621de469c88d084ff1b444584277808e01141a483bf066d092e28f821883571de443e40f7809201142858a58818709fc14c40578186015a003c00713c206ac07b41af8e921dba0c2c671167a2dc452341478e921dbc3b8814717220dc40b7c36f062229aa0a3c00f061e29ac1b9411985b2375208ac2c50d8903f61c68559154503de00389e101ee368449940f781ee27cc00389e1119a04541bd8439071a0e041c5891512fa25340dd816f01fa15c42b0862919e209d44c383e9052e21ec0148c3481fb05f407e8410822b03dc4f9800713c204540f6834913962ae408c89f0822b06bc08a80f713e6117400389e112ce28445028891028e272c0c289f10c72194c55c8ce1084606ec1f0853d122a2a342ac8a3a830b051c4e580f713e61b1c08cc889000e278429281af01ee27cc4668b59023206141e085591af6066448a862903762bc20a3c0f713e6001c4f0814713e21dd402c89f4835f150c08a823301ee27cc22e800713c2051c4f881af139607b44b38a11016627a4343832d1b9106be0a3854301ee27cc0c2800716b227820c2c9f10466117447a89e90d0e0cb43318b3d1659051e0038d2f13c1045647a80e51396033400389e101ba24542b6851d0e3a139c0dd84330b8503de07b800713c2272c0f6856b0a3a1c7408a84e908461c841a98933057e25f426d896708ba23d42078061075627f44f44115800e27844e5851d13ae11546fe84b7084d03de00389e10a4a368410c89331a5e259c4f8811513ea06144eb8ce3188e051c30a89e9065a157407b839d1689061600389e10a4a08644b38da1126623d4072845d136a232c28184ad003a33642a182bf09b625f46258a10828f04544fa800713c2368469789f10a4a08644b3893316b21c8438e89e90d0e0cb40a380f7073a0ebc2d7875c81ef23d40728b670ff2284c64087d70f2a1fec3e287f3143e0bdc22e8007022e26d44ca88cb129a03dc3338df5059e10042028c5d193a084c12586f30df2014c65c83db090a1d9436941478ade11ec1ef8af0822b001c4f08da11a5e14943b1873d0e42051c4a68e07075e11a2003c00715a6117207bcb61129903c602f811501e22aa416340838e7a2932003c007030a23d4041835505d21d0c19485f308fa13a42804007800e27c4159818511ea03dc5de896681ef061447a897d06aa17cc27482f9035e03dc0418007063e09dc4e58d45122a06dc1cf85670af60f9c1f6855d0c520adc3ad83af05aa0f4213bc185107623d20d7c185156a23d207bc18511ea145c4f980f701060e3448a837b036e0e044be838b129a05bc0bb85390b3e06bc098815310a609dc5e888cd137e224c23e862904ea0a5c014850d86aa143213bc8cd112605bc041859f04ee0a74150857d04de00a423880bb0135145e0c288f50106145c3a1855d12fa15ec1bf89148a2f0d542f984e906f61d6c23d850185aa145c4fa42d58106001c2cf8a19106a191c31441858106001c4f8877b0ef227cc4fa8a0f143206141bd8a5d090218a41d78647129a2f2c1be83b912f9061600389f10ef21dec4f98a0f01060b544fa8543136a26544658501030a272c06c8aa30fc22c1c49985550ff61fe45188a130a8a33640b984d913ae1be45e78c47069227a4196868712ce10142008c810922282c367820f1a6915564e581211aea328c4b3897d0692086425a80c6830b001c4f88779010627d450c877b13e6283c16a85750c520ebc4a68185063a076c0f381f5126618dc4f44185800e27c43bc877b13e6283c04189f5143215d431483af129a15e448a81a905aa150c3f987fb0ff2287c3e8879502c626d44ca88cb0a3e2d5c39082190e3a27a41a989670c2a24cc16781848a03001c4f88779010627d450c877b13e6283c16a8543136a265446584ff0a0e16a439082190e3a272c1a989670c2a18d42bc8575126627a448a862906060ebc3f987fb0ff2253450f87d10f2a0b3c0c2816288170ecc184837085ab037407282d4875f0e746e6418585ee045c5bf8d351966014c1098cb9030a0ebc0a1816085ab272c2bc89148107001c4f88083056505be09888cd0815020e041816f0a3e272a0b7c4db15a6117400389f1057e25f417c82d51a8a05bc48a42d58f32020e569845d11ea0b5400389f1022e26d44ca88cb0106272c07282bf0432136c4be896719461fcc3fd87f9143e1f145188a130e421c74658854506a618544998b7316821ebc31a89e9065a3232041c0830b3e344464f84e71626138c38585170a0227d228bc0070ef227c2280cacd0eb220d43238cc685ab140416a88f48a03020c283850508a90b5627f8ad084f707f416a40f18a2e2e8a041c0f1000e27c404180fb04f627cc0b7c39f05bd03f607d81690186053c0b780fd112600cc5f983e882d305a403844e187da0f9c172887a89bb0d2456b4083800e27c4159808306aa17ca26dc37b0eba0c043b0855d12fa) (ReplayFast.packedGroup 6 0xc61346b580062eca2ebc0030bad1ace0018882858f000c16341cb8006072a20bc003082d074600181d0812f000c04b46b180062c22356c003160905d6001817485d7000c175469d80062bba343c00315d919d60018a9c8cdb000c56443cf80060f3a329c003158117d60018aae8a4f000c55542278006089a27cc003192d13be0018a2689cb000c4cd44a98006224a1fbc00307ed0ff600183fc88af000c22b4459800611621fdc00307f5111600188a48887000c4c344418006241a20cc00313750f4600189b686db000c4d9436b8006208219ac003134d0b560018a3e84ef000c494404f8006013a0efc00310f5074e00184428137000c04d40f794d61dc2061c38303bd024e19e8a10812306ac22485ee81170e24563407380060e54238847d00f2053c0b6889312e60a84500826f06da0dac039809a805b2404016896880b3037468140498a3e1392023c0dd071a2842022c4ef09f1010e35b83c10ee500562ac80eb071a002c18d87fb140a28c4448800d96da1d52005c6f70dfa20ca001c0030c7e011c001c045001a000c005851f04ee03dc4328719104e0054061808b0092010c02c887700c20d0408688450b9e351c10a85c70c3212a422083ff05ee07bc19a832a80b320ec022c0150186022c0248043001a000c005805910ee14ac5ab841900890166006800b00060164432808b002a030c02480430122106428a8045808a2a5a048c00b0006003402c8c4710c90166006800b0006022c049809114fe005443e850704ee209c1a088b9095a28dc4b782f701ca0dec422801d0b4618d45b78173063221e42a181db03ce2b6c4084045888218e425440158a4a3684024800d0006002c02286530029011602280430a4e000c006800b104e030c024805910820b5442281d3084e173c68542d584ee000c006800b104e0114021852710ee0d0404980910116012445c8c4700c218d44328a7f088a140c25683ff003a2d220e9c277001a002c00180450086149c43b834107a2074c32c886310ae20aa02cc00d0016000c02280430a4e21dc4138277063e024c048808b00921d8c16a8b5910ca0164422810d03de29fc54b8c39042a109a08ac5f5022910f62fa843c8ca317d432843cd8bea3852003c3cd000d190637680068c6f3814003462d8bea3572315c7f7000d088e11180068c53306c0034627984a001a2ebc5d7000d189657e80068c4719b400344b58bea12d2199c333000d124e2498006882f105c003462190e2001a309cc3f000d18462fa86d88c1f17d434340ad815a001a306cd55000d182e2fa8cee8c0f17d450c4605989e001a301cacf000d17ce69d80068b9f1f6400345af958a001a2d4cbb5000d0dd61ba80068ad333940034227844e001a2aecccd000d155631280068a7b3144003451798fa001a280cbe9000d13a6615800689cf2ce400344db94e6001a210c421000d130e35a8006893f181c00344858d7a001a234c6b9000d1176356800688ab181400344498c46001a221c5f50ed510e63168006884f18ac00342bb8bea0aea115c5f50455108e2fa86c0846317d411843e18c26001a1edc60d000d0f5e307800685d3182c00342598d66001a104c603000d06ae2e7800682f317d4211413b8c42001a09cc627000d03fe52d8006818703fc061847308f201240218525088103fe061847308f209dc0248043001a000c005887d01fe1104221851f0a2a18fc31a887f11820f6c45440ff9142030c23984790092010c2958440808f011c021835304b60b8412c800d000634fc10440c381fe113c048813b0b32030c4548353001a000c005887d05d22344228809302722ed436084270ed904ee06188a901fe0ba404580490086000c31f8515110d04e6468877911b103fe0618da11151030e0d580c3114203fc28c817881ff0d5441d804300060114005813b027206dc07f4179808a010c293844f012216640068003001621f441d887f06aa1d8c17488d102f21dc43bd88d5090237041eb8bec82f310ec1f040c383560ba4228844f0126030c464862516b218d42068c470d8217ac3808834818709dc1a0812103561d8c11982e908a2113c18f80930122022c02480450bb6030c53f87d90a3e296436080590b3220d43b9873d02f1030e17488d10c3a09dc1a081ab08a2010c06188c10872140c292849b08920ffc327443988a20ba40d582770682030c460800d0006002c4b7887c8187176c11988d104ee024c0248047001a000c022800b0a2a2c3c27c80070d821c84381820719e606bc061876e88670ee43a48770884f1cf41f0c77b11a906be1dc81ae81870f641e980c310210cb61a0890283570ba4468832d035618ac46641ab91b2010c0068003008a002c1f081ab11410f8646c827706820f4431a88c88357149c0d5432d81260ba422886c30092011c308800711b2234413b832d11920cf41e8c277042a3624431885710d2201c0498091011611d45ca83291a862352196c2e9009223644688043001a000c005840d0886126c0d542e984ee0124021800d0006002c196861507a222a424e82e90a2a14ac221851f0a4a23046e9840d10fe21f41edc96f11910cb619683db0116024c04883e10fb229fa1f0c3d111520034024804700860f8446686270c1e173c5f48c25119213fc1aa8dd30c9e0ffc24e844287c30cb42fa83db88a2))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc3b587650ff2284c063855d13be19c40fa86d106a608e46c789e30c761c9455a851511e2263c4e947ab8f5623c2368c9490ed615744ef82f70eca1fe450980c7125e2ffc21386d10f57263c3ccc4e913a5157617b88b7041a11344978b37089206ac1eb871f06aa23c44c7855c8ecb031c1c587648f031134497476b85ee031c4a4838b1002280c3b2ca47125e290422689de8ea309643b747339222077c03a813103720e440be841117e236c45c9470b888612a4146814f08211bde59e831a8de713fc28c8bbf13a51bbe1a08c8483af0f440eb809a84a30d1412846ed972e1b8210dc475078a086c0838c928d970be41bf831486e7077c1b9456388320faa290c3891a290e163658b30865b0f443b84245859e09120e5c30f0a4103d6295862a818f2b4c4f280f5065a283c4f389c711e2031c0e5856314ba2bcc24083e3070a25245ea8a990c0e13a21c2c92f03ce230c4d683848ac7271c0e588c3135a0e744a48bcf06a624bc0f38385988e18444ef41cb97322f3a063c9e501ea0cb44f3839711e2283c4e389ad13a635f41c2896317322f1c63681cb018e24bc1bd839d0202344c31a842712920be44f189df0cce19e21c2c0e5182600741bd8e0119b10cb64e3838513be2b4c47886ed06f60e4c1ce8101129207d41968bcf13a612b437985628ddb271c1c28ad311e2277c46189ad0dda07d41968bcf13a635f425686f312c61bbc572892e8de72f3c6368dc30c72109c08089e30b8e0ce442a8dbe8ddf0d0c25680e516ce00746258cd90202150c15f432d938e0e1456988f101ca277c08b88c3131a26b419d8b9906a60ad417b892f0fe6287c595861113a635f4256810d167e1e3c61c832d173a0eb410a8053083d1bb64e3838515a623c407289df118626b44a486ed125e07bc3778b99056a1bcc308ccdf09d2184415246f38ff628c447889c7118626b44e98d7d095a1bca377c8f112921bb4497834303de271c07288c3135a2f3c4e98d7d095a1bbc4b18b67003a1bce6258cd90a861eda377cbcf13a612b463684dd1b86109c48881010b8e0dfc19c87f309951bb64e388f101ca0d4c31f83e305c22e1c63689d31afa0fb41d289630342299a36cc37f06351b162958c67156a086431589e3125e258c23bc33d19e50e164e384770a860e14080874306520e4c635847b0cfe252458885670a72244410586c5152223c2362c963071203ac6cc8c730ff628c466c8c4713a50e164e386c506f60df41bf894912221a4c5418dc1070a1cfc5884477857e040423b875d06f61b12368ca0711e11b1631a8c47140e31b44e988f10ac7258c1d5822488ef1c043a0873f16221a440cbc40d0c6a17aa07ac9e501ea02cc4ef883b0d8a24bc11c8197172e158c4a482bf020223c4573835314d2274c70987f30ff2287c5098dbf13c6352423b89628d8b065c5cb82bf0202158c4a4837d05f2173c33b86790cce312233bc34311e228ac19e89628ac70e7470589ff169e1d7443e86971bbd11de08683c4832f1cfc1d7894915d624441c4851f0b9e08644b1819713be11dc423892e832f19fc0cb4477867a1cfc6d48cf307561efc1c9810084730d4c2d440f593ca08e407a810113ce23ac488837f10760e5c17c8a0f0a3e173c38e8b570c7e277c49786790cb20e743ad423993ce279441d80f50202283c4a48239072f11dc478423991e20df4377891101ba08e41cb82f90166277c52087f31442092c4b185630e0e24ba2b1cbcb0d3e30142e74397898a0e941e983bf0e42258c6cc8dc7195908e647886ef122203741be82f9022e230c4c689ad14ba2bcc32c8b970ac619fc32387bf13be2acc3b7883503ea258c6cc83e3074a0f44558892f013a0b3c30e8239196e2f1207ac9e701ea0e5c1dc8393028d0e5e1cb8bd715e61a0c5cb464391e236fc0fa838b0cc626344d680e5084e132c3fd87f914621e543f6871f06760d4c5cc892f05ee187424882cf030a0aa42f48ccb0df22dfc16885490ab2133441480530f563182265c8f1165a11de1a18ae7125d0ad61a98b9916ce24ba142c3b31b2a02d61f382b5031e02d404d40a58bb607e449a89b9119e184415289350c22171c19e85db03f226e446780a516ca1fcc3fc8a1f0f2a284c62282a6814b24d405283030fe611dc3fc40a581da24d410a86110b8e0cf417b85db03f2045c4dc88cf0d8a1e5450987bb166229d4153882b0bca132c6028285014a200432184670f6a01543a887a1102619da362c37b01da24d430885c705ee176c0fc81171372233c40182a70fbe1f8442b882b099619643cf87290ea21d6c4fb42a7842a0cf417b8117065629b40c38b3114ea0a9c0528a5088ef24d450f8a6d144230141588215067a0bdc08b832b030e18442e385db03f226e446789990f2a284c5988a751056179426580a50c86119c3cf873308ed0a9610a85c7067a0bdc08b80e518722d946ab8bc5021a042c3f987f9083a28843ca881f054a29d4029878c8367138411781b30951056e00782730262056a361c10d13b11b064f1856b060112e623e85391951000e00184b881e3000c0784169800605a2270c00309c1137600184dc843f000c10f4631800618c221ec0030879165e00185968797000c1e544118006104235ec0031b4901c60018070806f000c01b422f800608ba16ec00305b90176001805c8d73) (q (ReplayFast.packedGroup 6 0x3f44f189c7015a24bc4d688c303b608044ef861d03aa0a4c10f8993036e17d44b188f1054a18320eac01f040200cc13b8079071e02b41e5817d0d5201cc0ea42778516110a12bc0fd13c61dd4063421f803e04544bc8131018e1d3c149829506de054c0aa887d17a2250a0ccc01f071e0a845a1807903960e5a08ac0fd058203f44f189c7039e02b449780c7070204544788ca30ff2284c0cc821f13be350c274421f988e0666063801f033224443298963138e045447880e50702073c65180ad125e26b446189d31afa12b46254199938e031c1c081cf022a23c46518a0511221fec51880fd13c61cc44aa8a8b13a6198c3e04115818e271c0e78355022a15640758a2f0ff628c43798720822b244400f8281036e045466d835519ad0456488801f050206dc66d835504ed03f608a80fd1222007c14082e719b621ca08ac0fd1222271c0e7801f0502031c4788cdb022a087c4bc819909ba06841c089630c7a1e6210fc01f05ce03f448882570333045400f828101fa271c4788cdb05ce073c056892f0272149c1f4827b12c603941d289df0a7e1eaa08ac01f050203f44e388f119b60b9c48880ad125e031c3a784dd01ca18e44b1819912f2095c10f8bcd07d20e943998a6d082a200408a8a030dc60ad45e4419985ee02b44978215022e007c17381cf018e28bc3f98a1f14da11d419583a513ce043467589d3033217d21cbc01f026201e403a887d03be270a0eac01f02ee1af45c740ff8422206465a40fd8c7203f427f871c808b10842b4800f008903f61e480ff138e073c07580c701fa218c1c681d511e2007c1738117015a24bc1cb8c6d0d12258c37182f7042a1a7c2fd82ac872f271c07580c7071a073c056892f13be07bc18e871d0ff614541cb43c9938e073c07580c7071a075447880ad125e007c09c827b13be07bc18e87fb09d20e5e518895513a503fe4e381cf01d6031c07e883d100215641c681d511e202b4497801f0c2a03fc13d89df03de0c7400a87fb0bbe389213dc2e70d12136c30184310dd103fe30a8117039e02b4497861913be31b4623896313a60bdc07f41d5839e031c1c6864d12c631cc07585590ff628c43798e27015a24bc3fd8a310de629844ef81ef0ff2284c3ca87f3143e3434056892f03de04844d688c3080a0a9c07a41cf815a24bc19d834311e2073c056892f03aa19dc4e341d5818e02b4497834311e207540db8911071a278c2ac80eb04f6277c0f786630c3a0d3e5b886f684f702b4497834311e20cec54041d583aa02b4497833d12c60cec063874f180635ca0eac0ad125e0cf44b1834311e20cec00f84a905ae0b9c08983bd066e376438281d504560b0438f849f0edd04be1638221025e2aa2056c0ad156a0e5a056c27b12f20be41a980ad1222031c1c3863f1a661c944e384ff0a2a0d3a193cd930b2d075e3a381d68583031c3a78d7284f709ec00f838f068a0b846ca427b84f6031c0568911071a045c00f838f05c21d3c4b182f706a60b0447880dd14221fcc50f83c9011a02bc1f283a507720c9c10686b91ae50f261a9801f071e0b840ef83e48583007c1c782e10c6109ee00f838f05c20d5a056c01f05c20e6c056897906ae007c098839b0bea01c40a9816b04f621f212bc01f07360f2c038868f0cfa2e3a056c01f073602b41a9869c815b007c1cd867512c60bfc17080c7074a045c12b81db045a1fcc50f8327041a0d4c35683ed13ce17d41628d71087a02b212bc01f07360b841a983ed0bea0b0412b435786a60fb2184c30907920f321a7c9d3095a0ab20a3c5590019028603b80a1028d06f623084071c2e125a0bac17507ca06f41e8401f86ae007c4b1834f083e2a044ef441f92921b141abc01f12c608644a4801f083e278c1ab863513be07d4063838b0a3e271c3218a1509950d5e00f8356883f18e41abcb990e3d02862fa836c803f25242ae801f014103fe256810d0bed007e063838b01fe24bc3c587f91426007c317813917fe277a00fca07003d0ab60758559170503fe55a801f81fe19a42ed88f1067e0bdc063838b135a230c49781e70f161fec3e28a310166271c0728c4713a635f408684ad1166060461c801f00a60abc10787d481ff23c419f83a505ee031c1c589df14861fe450980ff125e2ffc2e789df05ee23c419f80c714861fe4509838b074a03fc4978bff0ff61f143f98b2b143e271c28080e5067e0bdc08b898d118613fc28a818113a604342568b9d0b7622cc3c780a3083d03fe19f863b06a60bb439283eb0342147c4e3863d091902862ae82f7018e25244f1866b01fe23c419f80a113be07d452187f91426190c6c785cf138d0286478833f018e19ac17b838b06ae2ca43f987f916561fb4226892f059e0a1c14482ad0c6a23c419f80c7135a230c38e8c47016613fc4e989c7002a220431e818b014206b21abc1e70f0103fe063894913c60e2c1ab892f0f160b3c3fc8a130dfe031c1aa871f01fe18545e146ff818e25244ef8bff01e91b46213871e8ba7174c1fe435786ae1bfc4a4455d9292157419d833f067a23c449786d10dff11344ef81f5018e278c33582f70716045c3b285c71b22217c42c8a130ffa224441d8dab138e03ac488809712f21cc437f84c90ea91d9621c8a9e8da30cfc63388f083331adc5f081990d6e0544588413b827606ac320455d9292) (ReplayFast.packedGroup 6 0x80a2b5c7410e7e1c042b586910022004c00483f70c6a17ba2b5c70116a915861ef84868abf243461688da81f3057c07c455d80262b2a29fc07503bd0ef61f383ed077a12a229dc40f0382007a294c421051610fa292c2ef0ec1147609a851b852a1d72261c09b066a130c37342a58c320a92022c4270089007619f801c830b079c0c24351867e16ea156c38d055904be1a8812e81430ee40504513867e387a288c7111a31143e19f863c81e30d1c0784003868a000a284c33f131d13ae19f8d74826b095c09a44cf86b214ea0e1c59f0385132e2cf857e8947167c2be44a18b3e166a24dc59f0b31007e2e0801e891b16fc00f448b8b7a007a244c5b9003d121e2e1801e8383070400f41b5836a007a230c561003d11762af801e889316dc00f41bf837e007a220c5b3003d10f6284801e883f144c00f44158b6a007a207c4a3003d0f26250801e874716c400f43978b1e007a1c2c591003d0db62c5801e8667163400f43098ae2007a177c56f003d0b9624d801e858315b400f42b98ae6007a15ac5ad003d0a562b5801e851f14a400f428b8a22007a0ddc1bb003d095e28d801e846b0254046844080ef0db403b85f483db117458e41cf8d22155209ac7030e7e1d0437640f783da0d244ad81cf11d204d449380f70912121c08b85cf134a039427489a9046a140c275801f10862d643fe8b67136108d60e788e90a0e039417b8135124e0d0c08b89a9057204342d1884306321e6c403823483db07b438f421f8a4a007a0f6c0f7084d07565a9877b003d073e07b80f4826b08e407bc13501ee0cec5af41cb96a2007a09ac0f711d20d0c573892681ef03dc4938ab5026906ce32a801e83330c0c62f8c0481ef04d407b81cf140d04d607b88e9026a0664493801f0912121c08b81cf03962694283855101ca06cc61e83491352256c28a8d5716ae26c20e7c48b090e18e431a89b91362198c51141cb91d2072c28281ce8397249c4748abb0692256c10a81cb039f30a44d441cb8912122c243810d0df613c20d9c489090e045c283855101ca30f439389a88333007c36f863b0ef626e209ac52511d203dc08b821912b60bdc09a87751a5e26e209ac21912b6122c24389c10e3a1c8430a8353124e085460485ff074a21a4403832b0206043428789a881ef04d427f89bd0916121c08b8199156a249c38e86150c7218d44dc89b10b8e288c0f780f70cb2199c434886312821ff442b8bd70bca25c417c86cb063224242678b4d1349066609a84ff137a23a40cc871d0916121c08b86150c7e18e431a8927137226c42e38a2303de03dc32c866710d2218c4a087fd10ae2f5c2f2897107fe0be46ee831901ca26920ccc135137a122c2438117003e141c28289a513520f8c6148c4719be249c30a89b11372171c51181ef01ee1964333886912821ff45a68bd712121b2c4b84135937a12242438135134a0664493863f156a23a41a98c6d1b422f3c4ad801f13520bdc1778bfb146e0e94484837b0d39066608b8489033237b441f87bb107a283442187fd135212b40d988e901ca05cc2a182bf12e20be46518b3b06320dec4a081ef0ec21a4c4d841b38916121c503852b0c2a08642ff821512b5066628a848704322d74623895b11d226c40728d56826b26f409a89c1033206cc4d4850b0e3a1854285848b090e045c62389b10b8e288c0f780f70cb20864434832914ba1ff41bd8434836712242458487022e351c28f89b916ae186c4d88d21144607bc3f282190d9e2cc44ad41998e0e249a09ac9bd0332007c3bc89b90a3e08644ad82d9124e04d453089b0826b0bdc2458487144604d432c83ab065204020ccc4890916045c28e856b081e0afc0f6897112b61cdc1d587671136201c5368847124d055e3f18244822b0e2452040fd929e351c4a240f7890e122c2fc40c7929e29844a540ad88f61d743418b8a80f70e3c0d94035893a0cca00fc01f13c6351c01a401f818e1d3c3638d73039e02b4497801f00f6277c0f780f71a86215442f8a210ffa1f94116838512f2258c1c7830881ef173c01a407b816600d2027c1ab089231b431440398cf2173a01ac01f022a25e412b89e70e920e3c1dc8a71007221f40e5898b02ae12a409f807b04de031c4e38035122215640e7838d01d62f341f281a1058e058c47887cf140a35d45cc4039806a04544bc825713ce0ee400f838f0e92001401c80f706dd00e6063803512220e34027811512f2007c13789c70ab2095c4f383b901fa278c0e780ad125e2f3416388f101f606640e180af015200e40ed8201165a277c331861d167900e6063804f003e04544bc8275071e03f43a78039054211e4209869883331d246c1404f822a25e400f826f04ae279c1dc874905ca013c16a8770809f04544bc801f071e095c4f3874909c2165c4e389d3095a031c01a8911071a073c5cc835505ee35f41564035822a25e412b89e70e92007c1c783b914e203f44f180c7138e073c056892f074621f403c81d5043e09ec137828b14920664027809b0592258c0a7898b02ee1c2417a80cd17e200d42f888f113be198c0f786a516ce13a43f98c1513a50a2e08a8979003e095c4f38749071e0ee453883a310fa01e40ea827b043e0a3c5e6427b871e110c14b421f871e06c42fa84a91bd5075608a897904ae279c3a4801f071e0ee453883a310fa))) (q (q (ReplayFast.packedGroup 6 0x29240ef863d05ce27e406282910ef61182062c38f1492077c31e82e713f21dec18440c180e601c4098838f03b609dc2bb83a503be0edc1d9807512da05dc0668033108203bc06280c111f636745b287f3143e14244ee86fb05220c2423884a116ea02ea37dc5330de7145427b407382aa01cc1484577871e09dc1e583e880e704c40a98073108115962bb8565052118f60988b4305420a6403c82751082359414840ad8dee27ec056837b07260e7c1ce89831236254c17c80dd0c7a0d0c0f3831d0ff61f14379871d185231b410f89dd1b9625b2379c635084e0b8c4f740ad93f6283c37b875b0eba19642a180ad12a61bcc4e886fb0e3e1c845e78635084e13fc4ee89ef095a354c42e8a3102e51bee46b833b069225b407281e716ca1fec5188cd913ba03dc62389ee8de71bdc059851f1a8e173c4f7821913f225b41678a7c815b27ec37b80ad0de6274237bc93917121b7a379c9fb08761d743ad86830dce246c23d82910a72117454189ef11ae07bc56988fb0de60dfc4c1820b12da25bc07b89dc8de727ec21d875b150627bc32c81ef15a623ec1a1868d13f22cb437987f912da284c6368d8f084d1bce18187fb146207bc4fd88d70de6274407282a508761d74274854319b22772379c9fb015b283c056875a83e307c461b46f1822e2dda124c05304911bb6376867b141e0e7c3ad46ed8dce283c57446e78ace2f6a362c3c917411ae607980ef10811ab614a87588d5336cc653880c8d4306c41db83e88d331174177888e8d2706d41cb801e8cef0bbc3ac46758c7e169610f87248287050c0a285e48b4334f414e4431889e116c34c441f88ba1d721ccc62f14ad07660da81c10135047e099813d083e0f9c1d9811e800f045c689833b06aa0d241a988ed12be24ac17b81d9042a001c3f98a1f0656043466f89c4800f344c1a9892b0692257c0ec821505ee0d54476833b022e001c2d085a509fe1c6c28a89c5021a0cac40287c500b2243421883150cea25141be838b12ea0e644e74675800e274408b8d130692257c1a9892b03b216842d28515138a0bdc10a833b06aa23b4086832b10061eec38d8431062a0dec33a869f1002215c17386e30cb21a2441589c88ceb30143bb89c918ee273a218c1db03ce07bc4a289c919ce2df434484310c1516963638de08b43087c0ec8d1306a624ac1a4895f06aa23b419d800713a229844e4830316ce0dec06e890d037616841d283ab07d233ac4ba82c9128a29f41c586590652273a2d0ca6d100618e41e4879083b314040ec821e86170a2c38e41d9800e27440ec813906162514173815d0d1a30ec39f87410dd211c4447430b9a260d244af800713a20c2c1d5835312560d54476833b09d227142848c4110010c2e689834912be0d5447689750616140427f85a1139e1d0c0ae8399128a24341c48c1903520d4427489c48b430c2c0038d96861704e4330422b866e0c2c11544dd8eee087a249c39b09b9001e31c8675147224ac24983b907a20efc4ba82f112be168434f82590332272459783d3147a001c2528bef1289168624984f187a20bc431c8de8892728e4495863909261d243a387450e7a25d444784f102a20b9c003894489e3124c3a28747111e1c04689834912be28e449586750d3e09640cc8c7f1391124e689834912be0bdc51c892b18ce23b41a18675022e19a46c987510ede1a7c0cc89c90a5219dc48688010bea280c675878b1289001e11982f9139e1cc433a81170c7219a463388ed06862cec3f987f9140a287c5958a13112219dc4e4867117fe1d5400384930b42169420d89c509e20434636895e8cef319c47686bb188e257c4e2810d0656083410a813a8ceb0dec33a873d02ba2514050837d12e919d64e78bab071a01dc48646698c72198610f871c8cab1cc451a464d91da2b9c1a1892a8c870a3c39245298c6a31b44af8b9f11da06a460c85050a52273c0cb86f106a114a61c68350888f0e3c27083e50382077a142c80d050a2142015c3c902720a2c21084c30a52121c2238bb70055130e0e081b5098518f64fc81e70686285c4e880e519be18e44ee8c6d0e3a25b410f86318b462d9230bc81d1091101e203856d902e162a231c6831ad901b6231806c8ad7087c5ab450f84ae1c7218bc7870afd06b608b82f9062e1fcc50f8cb10b462cfc28788b3074e028e05181ac8abb17ac2f683ff03b62d1c26c4197889a15ac2ae81fb0ada15ac3a0873f0e0218d40cb85eb002200da308c2ef183a180e1aa81ca8bff1de4654455d8ad61d0439f81970ab917ee1458218832f15b4380819681ef03dc30842a781ee0a9a152c0f7054917e607b8616813303dc04c401d81ee00722fbc0f71c31030e07b80c2893303dc24c45f181ee19822f2c0f71415044607b81108bbf03dc39a43f581ee0fd22e1c0f70d41170607b8c4c8b7f03dc3e6416181ee05822dec0f70e7516ee07b8cce835b03dc0d645b981ee32e22dbc0f70fa9041607b81048b6b03dc53245b381ee24fa2d8c0f7191916b607b8c748b3f03dc65e444b81ee112a2cdc0f71045166607b878c8b2f03dc3d7408981ee02222c8c0f70f2d163e07b8c4a8b1b03dc607458b81ee1e722bfc0f70f2515f607b8c208ae703dc407457181ee2da2007c0f714350016002800f040515be0e084188adb15ac3a0873f0d2200240098693089a) (ReplayFast.packedGroup 6 0x1b1c1a889d1141e18342fa82db011a0e7c06084e915e6120452e82090ace2fac44743518ef203021a5c39f069627246df885f0ffa1f947098975012e24ac6fa8cf3041a20344af4097873e001c3438353012e08e44e6895f12ea0bdc1be82e313920d2e0cb82550ebe1d6c2b38a28865f07d42f442eb8a8a17920b5c1d90916121c1c2816a85d312dc21e84e285b70f4441842c3985e1d8215dc4c90f3d008e396872f0b15006e00d8023048d09ee2ab8c9484ab065c3ae40b5816a0f92127c43d1a450346068816081ef06ac17486050c52191c29e40c7849e253c0638a391239031e13d8255018e03dc4a8824f129e0aec1a4893b058608a628382288577095413d824f129e03dc4a880c70c4e0aec49d8215116a0b0e66f89468577093c69c894e84f725141278d47129d093e07b89510ef6031a114c01d199104d610a86f081ef04d44a582550242045c07b893b18de0d2410c827b123a195c1a18229073e1ad44a98bcf0a3e109c4a38dc3128a171c49e80e5095a0be439b8d0f063108a607b8c6f049e031c47f877904aa037413d891d068604d432b80f7127608641a48953141e1ad41bd8229063a1d643fd8543179e147c518894719b2251213dc0f70c7e31ba07bc0c704f623fc1cf80f706a61a7467e83d112a6287460040f784f623fc1cf8255026a252c063891d01ee251c4b7894515d615e452f873f0e821d843bc8c3081ef195c48e894b04aa031c4558cdf01ee253c4a2877914bd09ee12a833f026a252c06380dd04f6247432b8b670fe61fec3fc8a210f8a1e545098513128e13a466f8c05166220ac364894e84f70d4c13d8bcf128d09ee1a9825501ba031c0d4850514ce0d441d2837b07ca2a14336827a826b0954148893b026a23fc063812101ba02cc2948c470a0e154c4a3801d19b10a4631a8c6c84f71de44a94135832e0e7c3ad875d0ace04d2063c0c1043e086449d871d0e42031c31a894a826b19fc61140c786a624740f785db018e254412a88ab054a251409a851b04521ab2063c0c704ef087c39040c7843e0d2449d82f706a6247419d80c704aa1c7430a8635084e252c33187750b8e350c33c895310aa0e0450f8a2102021d2465040c7929e031c4a3828b15e9031e063891d01fb0d4c33a40c781fa087c06340fd929e34e449d863904aa087c1e480fd0b9e130c4a2848701ca12b4281801d1a6d03f62ed82330cae095445582a501f909d612b821884df0d2460183cf0e3d095656988de84a70efc3b887730e0a1d1421182c30661093e31c894e846b040c216422984522c1c48e422992961d5c32c837b17a60954129824f072624f417c822901ea237c06e826f084e0ffc3fc8a130ff628c43e2894b11561c7463784ff04ea178c37c82350b1e2514704894684eb18744a78cdf1a8e087c4a38e11128909be46f87f9142622ac59a85e70e3a31bc37c84ff09d2163c4a3425592961d5c32c837b1056217c3fe824f04a70e7c47f424f849e0afc080424f97a60be411486ca846b314c060422997a60cec1a1872111be14641478523128e07444a240c380ce019417f80c2844f1d1c24d422183b20faa0e8cbd901d62b620dfc6910cfe00420c6c4d50a5e166c2c4412f828a05042da40f1851e2f0202fc7771231016e17c81d08007000c02d834b00be03c431f8d33150214ac0bc8c7a82270be436c40a98ef227aa001c34b0152000c0c68a868187379406140038006088408940038152000c1a581bf0d620f546ad411382260cbc592809a815302a4097422393b227746c489d4841314cc24d41d186fa36b20c6c18d049e0baa0c6c34b0319016e2eb82230bae0d2c0e8805b04a6189411341d18872105a0dfc34b04aa0636097805b0ac505de1c986c082db12ec1fd416b881e026a0b4c2ef08ba32a208fc5c713d5043e1c088f881d3245c4a7870b12fd0316259810f09d902a616d82c6814706fc1f54079824a028c09340738e9e0e041c684fb1306009c48d40718d561b4a02ec0e9080a361c6224037967a0c0a014c38f09c21d0c1708251170e077c05480af052e095412e89ab06c60aec104870c804f0e3c098802708a2116c3a58275194a102c11a884100f21af413d8683006600a40398071006e23ec28684a306aa047a01bc07300e204c4013845108b63294420827500f209ec1c7874b081625b40fe8939067a1af434089ef0cfa27e434189fb006e00cc3238649088603144e881690452147c024861300ba350c1d2863310a905a61da83e8818b01cc098802708a2116c652884104ea01e413d81fd12720e3c35e86830d0227bc0ed874b081625b446b84c509460a94060c21f0c5501c60b6807080e704c4013845108b63294420827500f209ec1c786bd0cfa27e434189fb00662adc3bd81ba804f0e3c039870b018205a401382910e9a0554208807500f213941b94027826201f40bd8153029e21040198973004e0a8413784730176026a060c0730e160e3c55b8071037606341e585f502d60554137829103a21a5c4fc877b13f501ce1c7807300e2030423e82910a6a14cc06286b30a7e05da062c0c108fa0a444cb846100e601c42b289d10dce27ec2a18131019a1ae447d85071b3a03143448da6818b265c4b682f7022e0e3c4d089ef08622c2c5228ceb12720e940ef81ef013a0bf440085b881831b9c4fd838f0182)) (q (ReplayFast.packedGroup 6 0x7444e6418b846618fc1b141898316062211bc297018d088e46d810d121d05de2548ce882d327dc0b4897e82af0e741118157018d006e10a8c0503de21a43fe88070fca006c5b3416982ee0e4c4e680a513d609546e281688037006c153422386f60e7452380c6833f0b1c1f5408981120b4a0b0c22302c2351c4764161832e23cc11b80c7147223740f58c1d0d161d0c471816111b60e0c04188e105fe1cfc39e81210c72337c24e88ef0c1610e20b0cc1d02c2067c47b42378e86307439f81ed0447058447b41ed8d2e0e74173847f18750586090873d03d9020e090816106921c84636862711ee07b439e8083077e2acc24f8331066e0c342798c8682c334e40b04209873e33720cec73d01062acc25a819d04121b520fdccdf11dd05861a4871f02c218d447940c981922aca0b0c72111ee145428f816102421ad40f6c77911f505866e1839d073e238c06388db1832016a09dc41907c9049e17f879e8243087c060813b02c223cc10c88e1024e23dc09082bf0ec21d744718c1d05fe1c8434b833b018e06961be82e2824304ec0b088f30432238409388f705720a54090861111b60ebc06382f7183207d46df8389106d058612a8dc5024104ee390839d018e08641bd88e1024e23dc19d835311ba030410a861b025709143f08a030f15049e093812b0792087c2b084be8257049c3b0868b183a1d72093c12b024219ec14a82b911b60bbc60e812711f60ca40ae88e3018e306409d816111ba0b7431d82ed012a18b20b0c1e702261fcc50f8d3911c20eac536413b827207b2095c1210cf60a5447682b911b60bbc60e812711f6105416c875b0652140446e821906f6238c47083ab14da0cf44008a0318e5049e31c812702422c7c20a871c824f2b0c345867b0e2a0db4093821f0911049e345867b0e2a0db439e86d70ed9048622e82ef0e29038e37480d18d12031a037c0e30b821514201859e80571cfc323875a804b11744d1401f88c21202002c1fb027608540028615063e08cc00f802b004a03941238007130a136c07b84e909fe106c06889c4804b085401284db09fe176c015801f027608fc11b823d042600fc5b287fb0f8a06945b9859110d61de430f4025805607ec09d823f046e08f410a8b650ff61f1401289c9044613a44ea4025847a08dc5b287f914261fec51887c503f604ec090823f042600fc30e80970a0e1514095812711ce33540d28b730352041c2cf859702c217243d384050bce009432f806e848f048413e80e50c3a025a111c10d0a06049a015c21f1c4d007e0fd813b000a08dc11e8615042a27440728b650fe62cac11180e113de18744fc83c90056087c261801f1bce2772111c1fb000a274409d823d042a168c3ee40d185ee08fc11e810d0a22210c3cd898101a107ee10a85ce827704ec30a81fb140e23da0fdc1fb042a18743bc8615140e038447941fb842a001407a88fa8277001410682150c2a281c47d823d05ee04ec47c8501043e173c30a8a070be6001c0fd83d70836088c61488ee844716145fd88db073e33b46cf82ca83f71c040ae80c719be23bc165832119da236a09dc6150e3a001430a8a0709ba23ea094c72b0ce21d52070c21f09b502160fd80c6800b088c042800481a308fc11e8127025203840684085842a083426d821f0276139c042877b13b1021610a820d0c2a06ac1eb84db0e3e087c1aa85cf083604ec11f823d04f2045c1238be6800b085430a820d03560f6c23483d708360c7c119871f0b9e0d54042873d0c6e001405dc013001200441fc4085822e08fc11e8215041a273c47c824709ce276a002c1ab07b612140eb83d71ad61d1c227871f09b606ac2178425085217bc00283130eba0e7c1ef83dd010a02ea189c7470a6a14dc38683b906250c861c48d4485970afc3ae8101073e128c46d42498e8e0db41964247821a03942818d2c844708cc18f820d042a1854111861d048e092461489d8849308cc18f820d042a185411182470c3a2b4c2e780c111ee25bc4e642478c820dd412c8d1315ea1c043b7842914a5088e11b823d0c2a08542e789c9018230a407a89d511e609f431841f18a2603741d841e18c3a04344c48341042a088c3ef87f3049207c4165857103c2091c0918b668597088c3ef8341042a0b2c69a4223821a088c19089da8447288410a86c70bb6088c30e85c7143e1cf417b8ca086430d0410a8a1f0de2287c536810b068228841908663042a362438b861d0b8e17f453e8679070215ca25dc7171aa1128e17c837f1a8912860cb8a8283ff07fc063423195be08c2240c48105de37ca240ccaf0572242a239c2ff07562c32115c4ef018d046e5738db881930d241df82530ed2067424d845b08462b7455383310192046a0cec3bf012a06741158cc0809f113402742278ee6089c3b7404f809e0242238ce1b018d114e17380c688870b2416783e9071f0e3c063432d8a760cb221cca3703a203d446d443186f60e7417180c6885b0e74063441784ae1c82208c75d075e114a1a2c003068a1ad41eac8fb079f1d3c05643b781ba14821dacbfd13dd0dce25884af0bc90ac61588d0486c71b7c49a435198da247a1a5c3830e6e35a46f28142811b02342bc8aeb0e061cfc3a082db8a3e1b82046c08d0c9a14ac55a821912560cf44af408d811a025e00389cc811b031c1a58097073e) (ReplayFast.packedGroup 6 0x5ac12486c481a31c741cf8393043e24042518100816f1b1c1bd8255005a25ac1c4815c80ef1dc46a380070c72319c0a882590d5e1a7c6c98215033a0cec17b801b0086298427f821f00ee03b41bd8a3d07d217d40c981c3016e133c374810101420342076c0e505ee28dc61687fb140a28c444880ed0dd2196434289db0aa20032076c4a5093a075c58b407786762394477889f095a067c1bd83df1a8a236c03b820907b6040447c81e7148e1cc42a887f30ff6281406c8b830b9a28c444880ed0efe13443aa881508ce10220cfca3d07d223e42fa82ad11b5006e30c8041113e006a0cec2590d3e2cbc1f2804306f606620bac0e509d62d941bd81db03ce0e620a8c4f10edd04e6118825a808303946ab8041014707bc1524095845a0402021ca391262028c04a88f3008627b439e85af02ba2eb409c8965042a351c66f800713aa043461c41398e7a364c2d78349043231b40ce82208087010c09c821912c904e604a8a391262010c6a3800711e60d0c08b80a309be074c4d18139042a18e424e8ba102a21ba434f86b70cb20cb423c816b175a0e2c21f8551111a2fd420d88630df21802021cd470146137c04a88f3000e010c0e9819f1345010e3b186c700da25941a4826f02ea1104021419f827202540038a3911e6067c31c832d093a1ba209cc259027205420e9cd7906da164c11489d4833f24c410a8bad1872043428a89d482eb025400380a30ec61b1c1f2822106f601b428a80e68147028c51c893081470f4404a862311e60efc4b2834104660ee408082ff074a2cdc4008a031a260f4c1488a2f13da1cf42278bad06fa0c7204ac3550c4e05d41bd8095074a067c1df8931014625920cfc3550c4e18ec0e940a39b46024a04ac355033e028c04a86b716ba089a049c33d04660bdc3c5809306060c54229829110760d54003817518e60c3445e42919a8e09f20cfc355033d038e363876300da0e941dc83d10202188c1c082911b5229b44008a030f16024c1e88d4718ce18e425280e304f90a46363876300da24b46a38c67000e08a446e42538bea0c3403a82dc81cf275451b88f280db34e451c806d12ca094c12a80e718ce2382073c91f03de0d0c59687fb14623324073425586f60e34016406d94c21aec4b6806d04a7351c04b406d8d762cbc1aa88e101ca154427f833b00da10cc080860907022e0c25680e799be2582036c6bb165e0d5447080e50aa222bc226891f12ae13fc19d858119be258466c8839078e1ff43cd87d3109e28bc5b9810100ee24041c681a901ce022c5498cc50b561ea403641f98eee1dec4fc832b04aa25a41488349012e062c4f581f9052e183c129858105b2171c08b8551133210bc28380e50686193c17e840110c61f0c42686a916e604041c08655019631a432e84af082a12647108916852f0d2436842558ef60cac04b8255052e062c4f580a511ee08a4254c4e913b109563bd82d90ef60cac04b822904a90cae28f877b0952276441d88f7031610bc39082190e3a0cec4b48b210c2a0bdc086862b0166047c10a89eb03f20cac4008a0310ae0c0c3a985e289531dec28584a904321c744b4861505ee12d6534833b096e142c217862b023e085425d44a98ef6142c10c8969085e1fcc42a862b016627ac41587530605047e31580b3023d10be0c5893481af12c406b84d2875f1cfc1d74247885e17b2063c247018d05de0bb80c683db07b4063428185021fa2046c28101190ed614083b4882310440634027804e031a231c463018d12865a580c6888f111c063449f8b42031a014c029018d124e24980c68913361406343998732031a03dc07b018d028614080a082b7056c06343bd877a031a1d7c3af018d046608c80c687970f2c063448189c2031a23fc2810ba105760ae80c688c3357c063444f9532031a098c131018d10e63e380c6885f1b94063415985020562214cb87018d105632980c687d7149c06343db99d6031a1ebca49018d0f2625480c68763305c06343a185022cd21cecb4f018d01d603a80c684e309c4063426d84da031a146c28d018d0b5e16b80c687371a0c06343958d02031a149c293018d0dd6140869a84e709cc06343638742031a170c2e1018d080e140820280ff0a0403f42f385020bca1a5ca2d018d0a7614e80c680fb01f406343378d2a031a198c697018d0816140820485330a6406342a18542031a196c68f018d0c4e34680c683fb07f406342018402031a186c39b018d0b9e1ca80c6859b014c16642c5858a108a16ec3d107d10b6656988f685a71d046f142cb8942031a14bc9eb06aa14ac392863f014a03d2141c3b907c909e641c87fd01ba05a44f5827906f60e241bf87b7018e04043a18bd7075e12e410589691b022d9c5b2893503b60d4c014427982d220e43fe80dd09d625a4636863f126a07e41a1831c82d3037412380c7071205a441c87fd09d625a46a089350686022a0b4c16917b2095662389d882d3091c063838901ba1d3c467821f0182311c10c8dcf13b225a449a8503095a05a42c784ea848f065c52a423d8cb219c44fb823f047a245a11fc39f1b821d6c39f8741195108f632c867113ee0ca408082f906fa19cc32f81f51332233c0c58935047a0cec1aa83491c2623dc4b487f30ff20eac50f88090f2a11d4239834b000a0a0c659423d8e42087c5e7851f13b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1dd448c408386520e4c0ac81be80df0e2c03d8bdc80bf0e3c141404b8b0200ee6f884ea804f0c7451781e7004e260a003cd47000d00361d58da8800f03b468983490cd2319c00386c7012e00ec041804b11b60034489896f008213a4487400d800e00ec025891b001a19a402f839318ed012e00686c7000e19a4689834901da025c01d80830676012c07280d10652043c5b285a300de042c3bb80fb988e2772037cc671a261b1c04b86690096141c072833b000e0d24076803b01060034068810f16ca1fec5188cd50f8a2dcc3f98a1f00a2045c1a9811101f601bc3bb867113dd03ee33486c7000e344c1a480ed012e00ec041804b01ca0cec00680d1021e2d942d1832901f504461c8845302621a841e58177074a077c2dc83d7002e081a087c39103b6079c1eb845303be0f2c1f440d18d8e025c334804b0a0e344c072800d000e0d24076803b0106014419d865900de0344256896f003a168c547817306320ffc2a181db03ce0afc23889ec81a3196403780d10d0a042e62389da81a3196403780d101f7337c4ed40d1809600341c886c7000e19a4689834901da025c01d80830d1619ec06882d3008213a458b406f8d8e025c334804b0a0e344c0728007069203b401d808300a20cec2a8806f07161e2c5fc8b8280df19a400680070eee009a025c66918ce001c025400d800e319c334810100de0034025c8fb1b16319c0b08208801b040403786c7000e319c3348d13069203b404b803b0106014408b833b01ca141c02584eb0fe61fec50f88090f8a28c465f8b4119622dcc2a28cd50b2e16643e485bd001a0eac1e2835f020e0522006c6690a0e039427587fb1462151408b8d1306761fcc50f8cb1140a224440480070dda27ec2a88bf5001a33ec13d83610c8a330a025c10100de001c1c0804b0dda27ea025cd1302020df4003834918ce0cec33480ed0d8e025c01d80510106012c03783ab113203ec66f897681f70ebc16981ed19be2c5a037c00718ce344c19d866906921b1c04b803b00a2020c46d891b0756226466f890e8097045c1bd804b11b6246c45189050abe039428383ab0fe61fec5588a1f10121f14518810702162d0423a8b730a8a16fc2c6854f0805012e1bd8117073e0c3459d87f3143e32fc0258b3b0fe6202450f86eb140a22443fd8a310f8a045c072850719622dcc66a859901f627ec2be847304d201ba07dc5450aa217c4006408392da00b4480839f02fd014617b8609176200b201dc0071a2619a41a4803b010619a40038c671a260cec36380970076012c0768051133e1ddc4ee8c4709d201044f740518d8e025c334800718ce00ec025850719be276c00e8bd88097362c47d403b9a26319c36380970cd20d2419d803b11c2058417b815d064207ea01dcd1318ce306436380970cd20cec087803b0202128c088403b821e19a40d486c7012e141c6338d1302be03ec60c855301da0d4c19d835909120e4c1808329040a2eb41c4808b08fa0bf41bc80d90ff6132c3e1803b009601443e88a310a5a05640928c8b02c6335422b8183029607143c241118cd206a4283855301da344c08b835306920cec080860906fe328c0658b7b15461fcc3fd86f50df200ec02880530f861f44092816702c6068c03181190222114c21683af062618e424f86e2822320245d6826506ba072410782af022104661f985f90f79043e33481a90d8e025c2838d1318ce30642a980ed0676001c2ed862f018e1a1451e81e70712022c19483dd05fa0de42ae87f30ff6040437187c30076014402981ab16461f4451884a3024a0a8c0b181a319aa16dc088858d0b9903b6076810f16ad03b66a38d1306a60d2448f8c670cd20cec363809719be237428380e505ee24b403b8a37003a168c1bd8bd901da0c62087c6391a260d4c1a4891f05ee319c46e866906761b1c27f851f0a2a025c49680e500ee28dc00e85a306f62f6418c8a3d01db2eb469440e381ca0cfc0d640d1873e0b4c2ca875b1b82375a05bc37b073e28dc48040a3815a23ea050c66f0802155c49085e6812719c400a408382fe25b2036c2170422247a021c08311c100d609088f8800f010c39e80070cd234e403640078cd2010c3a481010e8e1d1451c873d0e02351c6338d1319be001c19d8077012622fc47789db162e25dc072855118fe19540738659014600d2049c0430e7a28e46338cdf1a8e001c03b8af509fe18e43a4810105f2045c3a387450e521c0425680a111f2043c38a855118fe23cc04987f30ff628143cf8a31112213442ee8754814325bc51b837b070211fc26789ed1b36114c08c8253069501de49688dd045224da021c15100861b6c03b871e80db1d8c363806d12d501de6a3800718ce054402186db05e20f4419a877118da0e141938d9303ae1b74176845305920964357869f06760f740508077016e247a03bc10106fa01dc4968a3711b901de080837d02f2006c0f38b3b042a039c3fc879515c2090c2068194808718e438f8d47000e364c0768c6700861b1c1a48353123e237466f8507125a28dc00e822906f62f6463889368087337c689833b1b2603b46a380070c72319c119815104b21a7c05b807700360e941e883d301c6010c5368a3d100223e45018174816f351c0038d390c721d8c3638961016e01b44b5815d01a2079c050802d0c120742076c639043e) (ReplayFast.packedGroup 6 0xf601e803f0de222ba0cdc2e7003506561998002831f0374045417f8dea1bf41c1816706ba019413282610ae105f60f585cb04ca0c1464e81c904760a1a0bbc57f0b6a1e1c134830718f105d60be801a82c30df40b0416f91e6187447b416b88ea2a6c13f4105859e0be41be80cb16760414154846d0ff21fb42d6416985ee00141a180e5021a140c61c82410ffd02ce00385db016605a400d4161867a0c0c54d847482bb159c00d401f803e006a0acc38b0f15055e10f80c116ae016c4b2415191c203741c48d631b720c743fc8a13123e001c4b481510a1e030431a8d4312c905461c4895f12c225a447085590cd636e4005414b939e24dc4ed88f912d603940f3888108de2d920a2c0dd0712022c0cc87f3143e04d4086856b13a9038600388f711ba038447688f30c3a0462068c35d06be09ac0a280d08293155c3378754825b2714086895e823b063c09682e90239051e2e4865f0bc504f614a8698825f0d746b48261025d04de00388f68017039428184ad00162e0a00fc15f003d04c63d28936821f043c4b5412b89761f7a088c42f126e3644498410f94fa24da07bc775004d024e0fa809281a3112c3f3407b86aa01ea000c645000103365b38303019a0dec09e87b3026d02d60fc89f68167001c11f839f05a61652012c42d075e0344012875c8147085402b812a811b2e9c1bb836f033633da025c2e1085a0fb2001c00300960cf437b40738676072a025c04b0c2a02344fd80730216087c5bc40738096001c4fc89390c36173c025800713f224e430d861d13de000c18f861501ee10844ee808d13f601cc4e8871d0006087c2958a3711f5023602586150e3e0d541ea404b8146012c04688fa8097012c41d89d08147012c4e882570e3a028c05980b513dd028e41d80a281f70c3400d40b5800e27e4331807300060bdc5c480ad8cf2109a025c14b0096023608580ac8097023400d804b13f610ec5d28ae8809703f4001807309d61fe450987f3011a006c0dd80e5000e27e449c80b513de198c6a181ef069e150c274821f13ba012c24540b59272287c00180e1026a043407d408d81ca000c04689ef015a01cc2ac84eb0ff628c466c80fa811b039400389f9011a1fec5028891146202d428383cf13f601cc3318559023219540f781f5130624e405cc353022102d607280ad000e27e40398663028d023600182f7142204545b38b6500e60dfc49c81db13f6260c1a9802880af0e24046801a804f001c2174003800627ec02b8027000e1dec2174003804e24e44b680b5000623ea05ac96d004e24e4087801b01ba02d42168344816b02e44f7896d004e24e41a685a9000e10bc02d80b4821f25b40138687127102e601389391a8225b205ac251130502ae160801a80af009c49c896d069a19d2013c96d00ae009c05589fb00e6124c1a4801b082e27440758559043202e44c1880d07660e3c05a8850817313fc147828b11f627741a184ad019502ae02b8027141e0d242168721045611243ae4027804e015e00389f90ef6043a013c34901e223ec0a4801b04ea274407281bb004e0e7c5d283e707da0ecc20c80ab017205f40bd80570919009e003834313f6129c01387f9142604c20a4c14902972b4c47d41498686001c06e808b0ff2284c1e789fb03f20d24098c21f16ae1c941da842682330e342ac80eb069d043e56980a280d30b3c0f3806881db06ec00d40d185de1282064c10103de1b2a04ac3c907d1017e39c8958809f0d1c216822b058e0eec16b83e48037001c48b804f12361de400d8276809f006c390821f009e246439e801b0e421c7c02f8b0711fa001c31a852b0a3e2f3c48988db121a0104064890080df08540ab405f80361b42027c007122e2c1c47e804f122622f4076806f11b60d0c02f809500361dec05bc4270b49025630e81171a86171c42a885f14421ff4354809480bf2c1c47e806f11b60d0c027891301da001c48b8663117a006c48080b701a21a9467982c900bd02de00d84270e4a042c10f406f809e244c00389170cc62c1c00d88fd00de02dc480833d05ee19e407a40b7800e075448b404f90da006e1aa8349016e006c2e7890c80372c1c47e8007122e013c489861d016e240400d876311b60cec48280e5117a2d9c3f987fb0ff213a450f8b2b0f8a28c4509890f0a12220464084ad0a0625bc0c0818c809f02dc48088db0676136c2e7890d01c203940278c47084a243c04885a31719013e2e7890d01ca136c27f8901009e311c1ff890f003a2a3a05bc90100360cec58388fd000e245c05b810f01a2246439e875d08f6181c4858dc5075e33cc48940d18202240417b8b0711fa001c48b8bdd01a22ea448940d181a22402087c01b120202dc08082f706760dec08780d11225043e1bd8b0711fa001c48b84310cf2198c48c40d191b6228c0598c47121a038c48740b7800e245c58388fd0c360ee421981af0ca202dc1c983df071e24642218bc2816f05bc1e6401b92360d2448080b7000e245c19d80d1160e23f410a8007122e1a8c46d810f0036244c0598c47018e243411181e71871006e17b8b0711fa001c48b801b0862147448640b78692240417b88db06762c1c47e85cf121a0394076891909d20304487896f0b4602dc489831903ce0b2a088c2e1088d043e0038c068217001c0fc40ed9236001c3ba891681a3)) (q (ReplayFast.packedGroup 6 0x268c1d281910e822be401280810eba272413e815f0a6a14cc04780af005225ec1bf806f12ca02a41a2406f91e60c7c19f8ab101ce08d409c4029885a00a414981fd0889013e55a804d926203cc479804f175a01bc00b8659009a03bc4b28219020a147c4e4410598da185410c84ff0692001c4f583431322231c0728b2d0ff61fe43e28a310f2a2dcc2a281e9048a08345e7880d13aa25ec256810481df0134498804f000e27ac16780f311e62eb403781cd033a072c4e480ef04910736003860f0b9e13a407389c8839724c400389eb059e23cc5d6819d139203bc12982de81df001c4f58343031e1fe43ca80ef0b9d067617b893111e60d0c07380e5178a0854274404d809a25940bfc21f04310136498804f000e27ac16780f3175a01340b8c2f7000e24c4479834304fa0304307824c82672a941f040f381e62ef44b240f39262013c41d89c916ba27541aa81cb175a01bc17b878b03a21fcc12481b7143e0f9c1d28a6d01e9013e498804f11e60d0c216801707360cc44d18af904fa27243a0806f0eba009404085430a6a14cc2838aa30f86016408180f312ca02a414840f38de6039a027c06f009e36dc027896505ee10b400b839b0662268c57c89c90e822d7401280811a8a2752061c09b07d101be1bd893100de0cec1a18db711e6013c14287ca80df001c4f5837b1262005c0378b5d11e6030c3e5805705022eb41c482bf0e8603942a18259048e141c4d182fd0c961f84205896509d2183c077c2150489030e00389eb06f6005c1d7833113461d043ae8025010214cc1bf81010ef202c6113824280df001c1bd801713aa01bc3e5805705020e2415f8743098a150c12389a30c96102c046896500fe23cc13e80a3803a336203fc00706aa06dc11783e7056e0bcc058813301e603bc0b881cd08b101be1bd8017075e0cc44d1874115f21d740128081139214e4075837f17b2040441c820b0ffa1e6c4b28b651c2201ec5f2406584b209fa00bc0170e7e116c228875b0eb20924032883b06aa05ec0e54065865225ec17c80170e7e1d642a1875b04920ebc1be845b08a201944e4817b049223cc06e800713d6030410f821912ca046c63987fb146233644ea830b07c61854037893080cb005c1d7804d8a3e08644b285cf098a001c4f5871d0e0e18540518930802f0a344d18017139215d43ac870305b5005e00b804d12ca0864054821e809b005c4b2828d13460a0c194897b06fe0be4507847b0eb210b41778349009a35145e789d4809b0d245738931175a0d0c0e888f316b6275200bc28d13460a0c194897b002e283c23d8759085a150c177800f86fe0be40758991118e01346a28c7313aa1fcc3fd87f916ba20243e287d1146223cc28381a900b206746298bb900ce019437c817f0646003c1ad81e30f61013618f833f1b6e2ad44794017802e02a42924017885a0ca44bd83ab0e6e0a0c1bf82f901d6117c4c888c701520bbc14e8c730fe61fec4048b0d1ad2030c6f28269028604bc00b81f3013a013403f878907fe0b94241429d86760cfc0e588f2851b0a7405487410eb60a3469589c901d60ab44b282f7053a1d041bd842d000e1d6429a85330386090c0018239074a0f4c5d68db715621c7c0e8810308aa13f44ea42ad8e820ab414885330eb10ab614e80a9800e02a214ec74108ba1d620d8c3bd0ade0a6209dc3bd036206e41e4813a85330f941f382d703b102063ad875d08f60e6c0ae89a2805f0a7414c802f0101033e1118240801f0e9c2dd80cf001d0aa60ca8242854b281415242a7912a22443fe82a590b22fda151c195000508ae0fa8bae813708c4115809a8523088c121428f87561cdc404889708e637943b3826904c21e0c353428d849205743b042838492091c3b0427f84921d8213dc4b7087a065427b427380ea006a137c01b051a0dba0adc1ef110a353a01bc1ef006d05560cd827302b605541bb415382a61182084c50301ca07bc30e81170fe61fec3fc8b2b1462284c159882b092216c408483f484d7085c12141818ae222ec0c080788387000c162824282bf057c0e1417b82be132a040c15f010101fe0af807e803705ec00d425b86c6006a12cc2b900350956184801a836306c400d407580ea006a0b8c171003503ce079801a837306e400d41b7836e006a129c579003509461c8801a84930e7c00d40ef81de006a03ec07d0035091e2bd801a82ab055400d414f829e006a0a9c1530035000e3b6800284871dc400142418ede000a11fc773000508f61c28002847711a400142318786000a115c3c1000508a62428002844f0ee40014223877e000a110c7450005085e3a48002825f0e0c097421183de0a9a104c6f90b850636648818c80f3318c03c40a3867a028a061c3830185011628a8044823f001c08f41f1867e07c2102c3810ca906161c5818483f7140c6d7401d8a0600720d2c2f90349011e19f8046833b154c0ce41698e3205a2034c38900d107e61f7840683db199c11e4085810a091a0c5c42d082103a622980e8814b062c05241d78e9a13020c7c343031d04d619e813482b70c3c0ad40c58e3203120eac38f0901074e003818a8393315c2318676838b07fc55e41bf800e27aa0ddc007119d06be1b68002835b001c4cc41a38aea12820cfc16302ce019c0a1412983ea0e2c5b58a330251067606f81a902cd) (ReplayFast.packedGroup 6 0xd0c003801b00be003c00c896b13ee007e1a4821f01de1c9408081a5084d00661a18007001e07d41c58671165a1fe45028a131122347c5ff80a1043e109c3928349115e25a427483250195005608b801b00be003c00a801f071600ec02a861d0032087c19d872501de109c08085c71a86016c17c873110aa0aec0b2405591ba03c448f403b91da03c44af401f803e00d200ac007002a04da00cc2cf0ce20e2c0fa82a71a2e0a942ea81490fd60a2404f801900d61ea43d1805480370bdc007805f03ea03b40038071067e00ec49b89cf004627dc07282cf16ce2f1410f87f9041a284c3eb801a807701c419f82f7001e017c0fa838b0ce2290c3fc879514261f5c01d892b012e19e430e82cf03d2109c19782cd0a2e06f4711403b801e017c33881f505ee0cfc52187f91426347c3f98a1f0716001c03c842f022213a449680c500762cfc0808581074a09aa03cc0e505ee0cfc52187f914261fec51887f3143e19c41c5800703ea19e4274807913b205a425685030076051c0c4818c80f3039417b833f14861fe450987950ff61f143f98a1f0ce20e2c0fa861d1bea07a4115832f193a0b3410984cd030101c6003805f001e01c449b803513ee0cf467980f480e3001c17b800f03ea0e2c338807911ba239409b88ed067a1e2c0b78037059e33cc0ad82a50ff2152468b840510ea284c2d88ccb00e101e610f800f0ce20e2c00382f703ea045c076835501ea03bc2e3860f0202178c398885510be21643cf87fd112203340a68755099224aa02fc05f01da03ec05582570916121c11e83c9081e030a02fc07900be02a6051896a80bf003c02f80790152039407d80ed000e028c4b4891f115e255c6dc804f0cc607bc30e81010c1208b41b383810aae056c33c840509d2032e08489608153028c4af4079863e017c07d80ed001e36e408b804f0202001c0548937139e01040728b6709d21fcc3fd89db143e1f14086850319622d0403c40a981da03ec02781010702003c054842f0376273402080e3095102a607680fb01520654145853b01360fa4121823f05ae13a411084228153003c33180ed01f60c7c0278101070236e4062892b138a087c30e80370152150c1d283e9079208f424540c58cc60e0417b811701ca328c05f82050fe61fec3fc892d131222fc2a48557143e1f1450981ef0c3a056c5a08cb1064a327464084cd00f2041c2f240bf822e039414f80e28153142411288011256280c181405f80be0204053c0a311c1017e07d80ed001e045c17b808111ba2f9447c889f026e23b419e861d0cc6013c08083810e6208b41538baf02b619e43f981490a8615242668405098e2cac02f85b3043e13a424580a711dd013e10b804e814f1604062408f87363222043c0d5017d01c63d0886f00aa021c05380708047183c060401b8cce006a00fc0f112d5006e30e81ef0bc620ac2e2801b090e122c24a81950da61a7c099401b803e08ec309401581e225a2007c08f015203f40118931001e0d0c07888f2801f008c00d82751392003c4f6800701962eb45cd80e70029032e0118275139217ec4ea84ad003603ac00789ed0ab20d241c681b1071e25ec06580e789fe0862011cdb712ca24c400789ed00360e344c8800713d6039c4e4855918e603ac07987fb0ff228145d68b9b059e28c43f6889115160a2403486f500ce008c64c84d681cf2594498801b001e27b441d88f3008e1fcc50f80e681e736dc4b28931001e27b400d838d0ab231cc07587f30ff2287c3ca821f01e623cc01489d5032a13a429d81350136040c57f824281e7087c00389eb001e27b453d835500f603d44bd861b042a04d410281030d9e3492073c5cf026a040c086827b13a9005e10b838f00de005c027401b811e05fc00d40a9801e27b43ba81be80372594054808f0036039c079810586a6105a079c00f13da24c400389eb0a1e0b3c30a8bc30b9d039e07e80e681df03b4113825107cd039e00d800713d624c45d682cf02e102be113825106e102a60478602814703ec1a4813a811f003c08589ec8037003c4f6810b0035020607d81b706aa0fb41f38231079101f60a7826e8037006c4bd800713d6003c4f680fb01da01f412b80ab091602041f483c90eea08f2040c97b00fa095c07680ab090e003c4f6800713d6103c3ba809a80fb03ec07683eb12ca003c4f68381118e2724040870300fa0a641f48355079223cc07189d505160c2c1cb8693085613d2040c9c901f603b41f58965001e27b41c088c700fa0a641f4835506a60f24479893101c613ac4ea87f3072e287c27486ef048501f64e4800f13da001c4f58775074a03ec07683eb12ca003c4f68381118e08c41e483ed06760d541a988f31262328c0718c0d0fe627540818a1f0516065453686208037066c00389eb001e27b4076801b0eea013a00dc0ed03361d343a589a300fa095400d8369029e0252027c22704860fa411e83c8809b0c3c0aa402585aa0f9200bc22903b1003e0268353001e34cc4e4400f81020094026801704920e4c4bd800f178e2592007c553001d005e040804d03a6005c4b287790689005e040804f002e01341f180e6810303f40264017802e001c0128281009a074c3e58389057e1d0c12382591346191c3bc806f844e0902014c0e501450096027804d06a616a400b842d05c20e6c198842907da))) (q (q (ReplayFast.packedGroup 6 0x30e02d80f480ab030c00580c500a9032e085800a818b016c11c40c380b62b4c00186d100b608e446e800b0712003c0fa8349123e07c404f400380b6001c507800b0492025400d82810006090411884e9093502de1f283ed0372026a050c55301be035c175405b95a6002c007805b014202bc6df847710be1f9405a8343034a37d4080820d101a042c4b540b5821623e2050c05b15a6002c0078a0f014202d46df847710be1ff40c78042816b001c1c486190b8e23dc0d681bb031e06a406e87f30ff61fe43e88a131996317432c867306521d64080854303ba067a050ca0f00b608cc569800f0492001c04a801b0cb2033c03782410c121f2c05086791b72238202dc00b160e01540078b07004e36fc42f87fd000e2b4c46e81f5141e02d400d82490726016a05ac0cf00de36e43e584348163085c113825100de090c1f383e503260daa02dc0dd00b60402057c007016902861d282270f9636a204aca0f0eb5023e198808e8127096c3ad848f0eb901c6052896880db096c3ad875d02ba30ba02fc00713ed01560038afa809f001c4b4400b801609da015c273190605d2005c3490015006e027875a8017002c507801b0056090a027c47b009d00ae0d780550016283c00d860302420cec0038241005609241c9810101ba017c0ab896880bf002c1c9800f0492040450782410d3e0aa400380c101ba051402d842e8057001c3ae82ef00561d6c3238ae080ab002c507801b085a1d74121823d07460252027c64706e900ae0158037865211ec1ba401b801e002c01b82270202180c02783830242283c1e983a50676001c30481150eb61fcc3ae847b143e0dd432382a30006006c15a82e30c55013e1e98227141e107c1d7803b88f62b8201bca0f07a609643ae400b81fa002a00dc969167e276200bc0ed01f60fa200ac66703d60a942ea880b0fd60d740348269025d002e0058015001e001c41d8275003624dc4fb803512d603745b387f91426005c3338d530b9d005e007801b126e002c00a883b006a037413a896b16ce1fe43ca87f3144207bc00389f7082e0cec01b801702020dfc2e78e0d0331005e10b80170b3a01ba01bc83b006a037413a896b16ce1fe4509882b0b9d006e007800b0a1e185420b833b04ea001c00a838d0036037401b891f124a011c3fd8a050fa22244027822b0075013e007800b002a006c13a8037123e011c3fc8a130fe6287c3fe82f7000e249445381170a1e185420b833b04ae20ec26285430a9a156c027892d021a1bc421385c7022201b42f081f703f234c439684b30f71013e0ca827b023a122a01dc38d000e08143aa81010e52089c1c7804f002e01bc0d0865102c604fc1b74037803603741c6800f0a1e185420b833b04ea20ec26281ef063a1fe43ca8a13007619c41d0818519960ffc23285430a9a093c0a8803703d207e201dc417067609d400d80dd071a003c0f7831d0ff2284c003803b12d2350c2e7403b803603741c684170676003c0f7831d0fe6287c2878615000e0bdc02f85cf096a1b0c09a4037835a07bc1c680370bc61df42a6855b0b92166c44e401b871a003c20b833b04ea20ec470813711ba0bdc33180388017005400589cf0c0600d40d386608017015400a800f003600ec005892b123e024c2fd85031259002e3388389000e063c1a187f9142602844b489cd0bf6156400589d88077005402a801b001e19c40fa80070076046403d860f01ea237200dc00f0ce207d41c4800705ee006c19f80470ff21e543f68a1300e224ac08885590016027e274892c80e3003c33881f5071219e403880970c3a07a40348541030a051c2a681f880e3001c007855900f2002c254401b801e19c40fa801b1256237408c83550c2a190a00dc2f7001e19c40fa8389067a19e400d4055802a01544e7807102fe25aa038c01501d6234c49b800f16ce01c40208017020213a44ed84ad0a06163a038c00f126e00540758b670ff2284c3ca87f3143e001c01188d311f203d42e38c4504210156003800f071a015404f8923114e24ac48f89250ab203ac11185fb06920a64496838f02020be4398836700e207ec5f2409f871a001c0f7809f0686037418e87fb0ff228c450980a112d227342fd855919b22762050c0791a86257c1a480b6813f001c01d807b85b201e60f7861d0cc6046202ac38d000e003c17b80551246229c49589250ab203ac03888dd067e002c102892d0202065410b80b080e303ac2ac8007085e045c1aa807b0c86040430a873106ce2a2c0f281f71116224451083c710b21fd4213820919a101561c68007001e0c0c3fd8a3100aa017c4e680a509d225544ec405f867a0c7c1c683030fe6287c01e87f9142607bc08b861d0cc636445d78d67190211ac00b854d0202166c5a08cb10b2e17dc0298d1680ab001c16c800f071a0c0c3fc8a1303de198c6c8801b81ea038200ac00f00be07d400a800704ea105c287833b0c2a006c48f896b12d20e2c3388055059e0a9417a86090fd6085c5f180ae8037005428784170676017c003800f05ee006c49b842f07160b8c213401b85ee105c19d800700aa006c4fb4055882e0cec1c586710071007e1148240803733cc2e740158036017c0078007002a007c495891f085e03941a480ef043e0404392805b084d007e00a801b00be003c1a18055012e007c4af4055802a) (ReplayFast.packedGroup 6 0x95c02380ab01f603b4024848707d6173c207804f00a604041c0800c80a703ec1ac81df01d20fa2023c275008d01461a481b0808f00140218049026e013c1a080030e2606ec12b800f004a07bc02387f30ff2030408f8a1f14421e5430c8a6d042a2cc415883ad14ea014c0444049807200960028007009209d402880350086003c01280c0809327dc216804880a325ac216829512d60e7457c846280930a5457c82c2808704140028049008624da024c42d052a2be404787608087009c01cc775000500de1d780930e82023c1418c888043098c133831680331de40014005800600143ba80370a3e20ec0108005001e00e400c80350432046c6df8a15076d00e62e78037800a000c3ba80190182006410f8003000a003c01b861d059e07ac01086670d46171c3878d53144a215442f885914421ff43f788750bfa0fc4369818f007200d45e0895e80730b3c1c480eb00d230cc144831b092e019c17d882c806f0084002800f003203f410f892b018208640fa83891b7e03ac48f885f05ee2c0a00ac00f0b8e000c35182ff0e6e1c4c4048a21112e00541af88610ece12bc0a0841d0c2e161a010c003000a1dd400c8021043e03f40608005001e24dc16786670432043a010c21f01da0014363824904b20194243875d05ca1cfc1ba401f86921afa00cc0030ef2001200ac737024d0036001800d001d0016002800f0006001c0138ad303da04dc0c783430ff2284c6a9806f018100160078027000a19c41c58015012e20ec09b83430032095c10c80510cf218aa00cc74f015d00560028027002a007c010831f003203c409b40218006005407680070716003c338804f00a20cf40ac8129015a1fcc2a18b2b036604dc10f84e90916379c4ec401f804e001400a8007001e029400c8ad3026d00563bb8002800b001402780150496025a00ac005009e017c013800f037606b41a4821918da13fc30a8ad3026e0d0c3278bcf084e10042028dc3001e171c00181010f962cec17c86790fe6197c0ee837306710016013800f063e00540028007007e030200ac2f7067a000c02f800f098a001c02b81ed0071001604b831f0006017c12480270466003c003803f03da00143a18329057e00dc3258015026e25bc254401586aa2d6c046807e800b0bdc19e831f001e07d408b81bb035a000c08087cb086a1cdc1d581610fe61fe4002820f143e2024509815b078a0d7c6658401080a02f42f28583051d000e065800280170d541a988dc8007002c00a805f107623e400f800301ba173c41d88f90686003c010824b12d5000e0058015107623e40078003003e017c05485cf004b0bdc1a1861d03de171c10a8021004a04d409181e114ea12dc285812a804b171c400880310ae1e543dd8e0f0921008610a85c705ee18740f78b67178a1fcc3fc8a21142630143648490803f1c1c49b40158006283c21683af0316068c57c8009002220ec07c8a0f075e10b457c81a30026004400483f702da0122005c015003e2b4c4e7800b11f2154c00781a7004231b449b88f912d601040148042804323e40d386de803f2b4c001842d141e0054005800f022e3064012801f11da261404b83430352025430e865906620e6c1d8888f0a8614cc148824312be0e94113809b05ee2d9c080809d0fe61fec1bf8a1f0fa2056c01085b8803f000c2168a0f00aa007c02a800f03de3064001842d141e002c04a865906621d740bd853304860e9411381010c120dfc08981d10fe61fe450f88091426347c02d84e912c1016e1bf81ef022e0cf445b8b41000a083c0ad85e30baa10042e480d080ab002c001842d141e001c04a8331073601543ae402580b600940358239125500962168a0f003f088c1f58291003e0d24012406b8aa608e448f88dd0052027a02ac05502f5016e2168b07141e001c04a839b011e1d7402ac533038500fe03889cc802b000c005800f002a00fc4e780a9010223e4020896f008713a44ed403f8466000c07d800b001e283c021803f012a028c198839b0eba05742318715111e10e4008800912de0fec1fe8045162d010e507800f000600fc07d83af0eb611ec3ae815d0146118c38a8041111d00fe0018080802b000c01f80fb002a24da01fca0f01f6024c00ac2e106a602da001c05b0016003c02a8003002a030c057803f068602d201fc61d059e199c1c481f5054a1dec3f588d3133a23e40348289076e019c3fd87f90b9e28c450989cf193a332c28380a08037042c4e7401580aa030c00a8343067a010a00ac0c3141e000c1c48055001e07d408b805b001601bc33382cf0c3a0a942ea87eb00d230cc144828700ce006c08080c905f2099413482610fe61fe46478795142637d4248803f0df201ac00a8143013208740c387db010e1e0a037c007026e0edc3fd85cf09d228c404b8bd913b1006e0038a0f0726006c037406b8cce07d41c4878b0ff2284c24886f90f2a37d4109861d19960b3c65d87f305ee0a943f5828900ce01a4619880b0baa00540a183a50752090c0bb85810a8e14c2001c05500b6002c00180c300d6040410b82270162090c19d83490b02042c11985cf09d2052a035c00f0016016c02a8003018602bc085861d059e199c1be823303ea045c47c83431c260a943f987f90fd6287c3ca8a1302fa0a2414382d1026237d40f482cd04c2177c0358cb11529)) (q (ReplayFast.packedGroup 6 0x60068b07007e00146368037049200543ae803908f6011c0ae80090002004c019400b803200340128005006e0d44005892d002e0a6c014401b8d9a000a00cc003001a00940bc8005140e003c003803f18da23b4326895f025a2c1c49582150c3604d45378244800f00140068a07000e025c02488f6801f1c1c013400d800a281c00286610006001438e871f18da2c1c01284ff0a3e0cec006810b11f225ac4ed89cf042a00a408680e50de220143e285a7024900364958077123d000e213800d0e3a13fc368803f0b9e2c1c1a480c1067603d4018802b09d20e2460c800f0aa600d455180d90cb220043e1803d002201240d48059002e079c167808b16e6036c3fd87f90fa228c43f68bb919aa13642a28069050e060c0014017803e28dc496401191c223bc17b8320801f0034368803f160e0d24015838909d2173c06080f511da2714495895f03ce07c2001c003004215b2006c42718da003c2e780f5183200c4060800d071200442a98239002e25ac6da88f905ee28dc2838b8313b612ac022400d8182003c2e780f5183200c400c80110aa6005c4b58db511f20bdc2838029001a276c01184bd0089005e08580c08023006c060400f852e03d406084270e3e0cec11c84e9001e006c085896b11f224dc4ed80e503ce18c2007c4e9084e1c7c19d8031001e005c07d80110c12006c085896b11f2276c072801d0b462a3c18c83ff03b600b200dc5cf00350066213803106a6012c17080410e4610dc12e4011884e00c40088311061e0fdc1fc802e802300c400c815303ae004200cc427006200643a5874d007602ec1fb802f809615a200cc04d09f100360188427005e00340ed83ff14960c6200bc01700860062019c20307ee006200ac037049200e400a402b8066109c01b824900721d740ae80bb0026013a007c00f0055008e0078023195d013e01885688003174c000404b838a0002024c0b30001011e041800080870804000404183fe000201fc0c7000100ee0428000807337140004037832e000201ac55d000100ce0e78000806306ac000402f8a7a0002016c091000100ae2aa8000804f01840004025988e0002011c395000100662f78000802f104c000400380061022007c337000100362f58000800b18d400040038bb60006001800f0002006400280030002001c006842d002e2be41d785fe80331de404b4017800a0cc42ba839c801b003400b805e801f00342628001000a003c003801713ee0064569813704f22f644ec851509d2086401f4019875e01b43a08c2f050632a200bc019000100563ae815d007500360018777000300140068001002a273c1d883af02790056000800d00061dd404b4001800a000400a8017006a03f41a189371b7210b40284017800603dc00a8005000e0004007833d068601ec053401580e600063018005000203ec00a80a3002e00e40164017801a00540028001004a005c2a18007001e00e409b80a5004d005e07681d501f6005c1ec81df00ea09cc015817506ca00cc11b401781da008c00b4025800a000c00080a3000e0054007810107021dd409b804f014a13a405f89d8804703ec03e83c8802b001400080fb002a028c054825900ca1d743a08462802b00d4002800101da03ec0078015004600dc49b401585c20d5a000c005001e00041c78015004a001c05c8051123e01e44b44025802a15640078025000e01ec03c8041004f00a42544025800603dc00ac00500020e3c00a805112d60afc3a183af08ba072200ac00f006a000400a80238082030200ac005002a02e449b808f08ba0afa00ac00501720ca449b4001801e000c0808015000215641c3811701d601e40648205035a06ec09b87f30ff61fe432e866f144228c4509802312aa013c10f83490e4a1854213805d0b8e0ce425784b10085008e17f800307561c4c39b8005143e20245a08475041e0342000c101002a08cc0018737001e001401a811703de03241bf82f90fe61fec3fc8809191e1f143e88a311426000441580070046056c2f18c9d0802101437c85c9004a05cc27f862a804b0be41bf80df0a9613342258c630fce050c3f8836080030014001811705f21cdc0078c8f10120dfc06f82330cb2009421680070ec21494011854308ba01740008027085a0fac1d78c56804f00140d081b503b207040b383c9005e018c1368271054200241034001822e0be40018737191e202450f837f000a05ac59980d3168211cc1078000804b017c01281a7043e17644b54015801e00542ac80eb040a198c013401580061cdc0078005006a037c08b837f05f2328c3f987fb0ff2287c4048c8f1462284c0248047000e10bc018854319b2012c0b5847316660aac0e38025002a086c0fb84051a0d009600786650cb60092025c42d003e0fac025891e804b0be41bf80030e6e00141d5816b08e60aac0124031800e10bc002803100050126002837f19461fe450987fb0fa21fcc40480df001e06840da81d903820f24023842d000e10bc024854308ba0bbc0b3806300a600bc11b8659011e076c6c7823880a7000c002842d04be0af4239801f053101260018005008e001c217803186fe328c3f980310756089400a80c0806310b43b0839b0662007c0d88030802b000c1d58014808f03f449b40438bca166c07f400d90760032012c1c701a100360218005004a) (ReplayFast.packedGroup 1 0xa1984001800d004a05e401f800518da281c007800700321c7c583833b0016079c167861b000230642a98011031e006c3fd8d0112c1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401680 : (runProg 6 (evenMask 217) (s2401680,get4 s2401680 0) p2401680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h26 h58 h64 h90 h96 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401680 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,Z1729,Z2620⟩,⟨⟨(R Z295 u69 69),Z3841,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u101 Z1941 101),Z2786⟩,⟨⟨(R Z492 u90 90),Z3963,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z1250 57),Z2224,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z713 7),Z4063,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u26 Z1507 26),Z2382,Z3318⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,Z948,(R u100 Z1799 100),Z2674⟩,⟨⟨(R u7 Z336 7),Z3896,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1128,(R u100 Z2054 100),Z2807⟩,⟨⟨Z546,Z3983,Z546,Z546⟩,Z1353,(R u100 Z2264 100),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z758,Z4101,Z758,Z758⟩,Z1546,(R u64 Z2438 64),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z986,(R u100 Z1866 100),Z2700⟩,⟨⟨(R u65 Z415 65),Z3924,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R u121 Z2109 121),Z2855⟩,⟨⟨Z602,Z4006,Z602,Z602⟩,Z1402,Z2325,(R u121 Z3137 121)⟩,⟨⟨(R u96 Z804 96),Z4130,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u96 Z1588 96),(R Z2486 u128 128),Z3432⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,Z1025,(R u37 Z1906 37),Z2762⟩,⟨⟨(R u26 Z454 26),Z3943,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u96 Z1219 96),(R Z2164 u122 122),(R Z2906 u128 128)⟩,⟨⟨Z667,Z4042,Z667,Z667⟩,Z1472,Z2359,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z868,Z4148,Z868,Z868⟩,(R u96 Z1649 96),(R Z2562 u58 58),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z915 u90 90),(R Z1735 u36 36),Z2633⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3868,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1102,(R u37 (R u7 Z1973 7) 37),Z2792⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,(R u121 Z1274 121),Z2250,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z723 7),Z4087,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u26 Z1517 26),Z2406,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,(R u100 Z1849 100),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z362 71),Z3900,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),Z2061,Z2830⟩,⟨⟨Z571,Z3989,Z571,Z571⟩,Z1364,(R u124 Z2268 124),Z3105⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,Z1565,(R u64 Z2454 64),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z995,(R u100 Z1870 100),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z427 65),Z3928,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1182,Z2124,Z2863⟩,⟨⟨(R Z621 u5 5),Z4010,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u96 Z1427 96) 124),Z2335,(R u121 Z3144 121)⟩,⟨⟨Z833,Z4134,Z833,Z833⟩,Z1592,(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨Z267,Z3792,Z267,Z267⟩,Z1032,(R u37 Z1912 37),Z2767⟩,⟨⟨Z458,Z3949,Z458,Z458⟩,Z1224,Z2170,(R Z2911 u128 128)⟩,⟨⟨Z679,Z4046,Z679,Z679⟩,Z1489,Z2366,Z3251⟩,⟨⟨Z876,Z4153,Z876,Z876⟩,(R (R u96 Z1656 96) u128 128),(R Z2567 u58 58),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R u100 Z1753 100),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z327 71),Z3876,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1107,(R u101 (R u71 Z1999 71) 101),Z2796⟩,⟨⟨Z519,Z3973,Z519,Z519⟩,(R u121 Z1280 121),(R u124 Z2255 124),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z739 71),Z4091,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 Z1529 96),Z2418,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u100 Z1855 100),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z366 71),Z3906,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z2836⟩,⟨⟨Z586,Z3993,Z586,Z586⟩,(R Z1389 u123 123),Z2299,(R u57 Z3112 57)⟩,⟨⟨(R u96 Z787 96),Z4120,(R u96 Z787 96),(R u96 Z787 96)⟩,(R Z1578 u32 32),Z2465,Z3385⟩⟩,⟨⟨⟨Z155,Z3762,Z155,Z155⟩,Z1003,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R u26 Z443 26),Z3932,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1201,(R Z2138 u58 58),(R u64 Z2879 64)⟩,⟨⟨Z629,Z4015,Z629,Z629⟩,(R u96 Z1437 96),Z2341,Z3167⟩,⟨⟨(R u65 Z847 65),Z4139,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1605,(R u121 Z2519 121),Z3456⟩⟩,⟨⟨⟨Z284,Z3823,Z284,Z284⟩,Z1053,(R u101 Z1933 101),Z2771⟩,⟨⟨Z473,Z3953,Z473,Z473⟩,(R u96 Z1228 96),Z2195,(R u57 Z2922 57)⟩,⟨⟨Z685,Z4054,Z685,Z685⟩,Z1495,Z2370,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z880,Z4158,Z880,Z880⟩,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,Z935,Z1763,Z2651⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1124,(R Z2034 u36 36),Z2800⟩,⟨⟨Z540,Z3978,Z540,Z540⟩,(R (R u26 Z1312 26) u58 58),(R u124 Z2259 124),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z746 71),Z4095,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1536,Z2430,Z3337⟩⟩,⟨⟨⟨Z87,Z3715,Z87,Z87⟩,Z976,(R u100 Z1860 100),(R u124 (R u100 Z2690 100) 124)⟩,⟨⟨(R u71 Z370 71),Z3919,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R u121 Z2096 121),Z2843⟩,⟨⟨Z596,Z3998,Z596,Z596⟩,(R Z1393 u123 123),(R u101 Z2311 101),(R u57 Z3123 57)⟩,⟨⟨(R u96 Z798 96),Z4124,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u96 Z1583 96),(R Z2482 u128 128),Z3401⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3778,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1020,(R u101 Z1899 101),Z2753⟩,⟨⟨(R u26 Z450 26),Z3938,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1212,(R Z2143 u58 58),Z2889⟩,⟨⟨Z644,Z4037,Z644,Z644⟩,Z1447,Z2348,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z859,Z4143,Z859,Z859⟩,(R u96 Z1637 96),(R u121 Z2532 121),Z3483⟩⟩,⟨⟨⟨Z290,Z3830,Z290,Z290⟩,Z1067,(R u101 Z1937 101),Z2780⟩,⟨⟨(R Z487 u90 90),Z3958,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2220 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z701,Z4058,Z701,Z701⟩,Z1499,Z2374,(R u64 Z3272 64)⟩,⟨⟨Z891,Z4164,Z891,Z891⟩,(R u101 (R u65 Z1698 65) 101),Z2615,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z911 u90 90),Z1730,Z2624⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1080,Z1957,Z2788⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,(R u57 Z1251 57),Z2227,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z716 7),Z4064,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1508,Z2385,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,Z1817,(R u124 Z2675 124)⟩,⟨⟨(R u7 Z339 7),Z3897,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R u100 Z2055 100),Z2811⟩,⟨⟨Z548,Z3985,Z548,Z548⟩,Z1358,(R u124 Z2265 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z759,Z4102,Z759,Z759⟩,(R Z1551 u90 90),Z2439,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z991,(R u100 Z1867 100),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z418 65),Z3925,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),Z2112,Z2856⟩,⟨⟨Z605,Z4007,Z605,Z605⟩,(R u26 Z1408 26),Z2329,(R u121 Z3138 121)⟩,⟨⟨Z806,Z4131,Z806,Z806⟩,(R u96 Z1589 96),(R Z2487 u128 128),Z3433⟩⟩,⟨⟨⟨Z247,Z3786,Z247,Z247⟩,Z1027,(R u37 Z1909 37),Z2764⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,Z1220,(R Z2166 u122 122),(R Z2907 u128 128)⟩,⟨⟨Z675,Z4043,Z675,Z675⟩,Z1484,Z2361,Z3211⟩,⟨⟨(R u26 Z869 26),Z4149,(R u26 Z869 26),(R u26 Z869 26)⟩,(R u96 Z1653 96),(R Z2563 u58 58),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z916 u90 90),(R u100 Z1749 100),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z319 71),Z3873,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1103,(R u37 (R u7 Z1974 7) 37),Z2793⟩,⟨⟨Z499,Z3970,Z499,Z499⟩,(R u121 Z1276 121),(R u124 Z2252 124),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z725 7),Z4088,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u26 Z1518 26),Z2411,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u100 Z1850 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 Z363 71),Z3901,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),Z2064,Z2832⟩,⟨⟨Z572,Z3990,Z572,Z572⟩,Z1365,(R u124 (R u100 Z2269 100) 124),(R u57 Z3106 57)⟩,⟨⟨Z776,Z4117,Z776,Z776⟩,Z1566,Z2457,Z3380⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z996,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z431 65),Z3929,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1189,Z2126,(R u64 Z2868 64)⟩,⟨⟨(R Z625 u5 5),Z4011,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1428,Z2336,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z840 65),Z4135,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1594,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3793,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z2768⟩,⟨⟨(R u26 Z459 26),Z3950,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u96 Z1225 96),Z2191,(R u57 Z2919 57)⟩,⟨⟨Z680,Z4048,Z680,Z680⟩,Z1490,Z2367,Z3257⟩,⟨⟨Z877,Z4154,Z877,Z877⟩,(R (R u96 Z1657 96) u128 128),(R Z2588 u122 122),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,(R u100 Z1754 100),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R u101 (R u71 Z2000 71) 101),Z2797⟩,⟨⟨Z525,Z3974,Z525,Z525⟩,(R Z1282 u90 90),Z2256,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z740 71),Z4092,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u96 Z1530 96),Z2420,Z3334⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u100 Z1856 100),Z2686⟩,⟨⟨(R u71 Z367 71),Z3907,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),(R u57 Z2080 57),Z2837⟩,⟨⟨Z593,Z3994,Z593,Z593⟩,(R Z1390 u123 123),(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨⟨(R u96 Z790 96),Z4121,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u96 Z1580 96),Z2468,Z3386⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,Z1012,(R u101 Z1895 101),(R u101 Z2745 101)⟩,⟨⟨Z444,Z3935,Z444,Z444⟩,(R Z1206 u32 32),(R Z2140 u58 58),Z2882⟩,⟨⟨Z631,Z4016,Z631,Z631⟩,(R u124 (R u96 Z1438 96) 124),Z2342,(R u64 Z3173 64)⟩,⟨⟨(R u65 Z849 65),Z4140,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u96 Z1633 96),(R u121 Z2523 121),Z3458⟩⟩,⟨⟨⟨Z285,Z3824,Z285,Z285⟩,Z1054,(R u101 Z1934 101),Z2772⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,Z1231,Z2203,(R u57 Z2923 57)⟩,⟨⟨Z691,Z4055,Z691,Z691⟩,Z1496,Z2371,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u26 Z881 26),Z4160,(R u26 Z881 26),(R u26 Z881 26)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,Z940,Z1765,Z2654⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3886,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,(R u100 Z2048 100),Z2802⟩,⟨⟨Z541,Z3979,Z541,Z541⟩,(R (R u26 Z1313 26) u58 58),(R u100 Z2260 100),(R u124 Z3098 124)⟩,⟨⟨(R u71 Z748 71),Z4096,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1540 96),Z2432,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z977,(R u100 Z1861 100),(R u124 Z2691 124)⟩,⟨⟨Z386,Z3920,Z386,Z386⟩,(R u71 Z1167 71),(R u121 Z2100 121),Z2847⟩,⟨⟨Z597,Z4000,Z597,Z597⟩,Z1394,(R u101 Z2313 101),(R u57 Z3124 57)⟩,⟨⟨(R u96 Z800 96),Z4125,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u96 Z1584 96),Z2483,Z3408⟩⟩,⟨⟨⟨Z184,Z3780,Z184,Z184⟩,Z1021,(R u101 Z1901 101),Z2754⟩,⟨⟨Z451,Z3939,Z451,Z451⟩,(R u96 Z1213 96),Z2148,Z2892⟩,⟨⟨(R Z647 u69 69),Z4039,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1461,Z2349,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z864,Z4145,Z864,Z864⟩,(R u96 Z1638 96),Z2541,Z3500⟩⟩,⟨⟨⟨Z291,Z3833,Z291,Z291⟩,(R Z1072 u69 69),(R u101 Z1938 101),Z2781⟩,⟨⟨(R Z489 u90 90),Z3959,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨⟨Z702,Z4059,Z702,Z702⟩,Z1500,Z2375,(R u64 Z3278 64)⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,(R u101 (R u65 Z1703 65) 101),Z2616,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z912 u90 90),Z1732,Z2626⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1091,(R u37 (R u7 Z1962 7) 37),Z2790⟩,⟨⟨Z494,Z3966,Z494,Z494⟩,(R u57 Z1253 57),Z2230,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z719 7),Z4085,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1509,Z2388,Z3321⟩⟩,⟨⟨⟨Z61,Z3665,Z61,Z61⟩,Z956,(R u100 Z1846 100),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R u100 Z2056 100),Z2813⟩,⟨⟨Z569,Z3986,Z569,Z569⟩,Z1362,(R u124 (R u100 Z2266 100) 124),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z765,Z4114,Z765,Z765⟩,Z1553,(R u64 Z2447 64),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z992,(R u100 Z1868 100),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z422 65),Z3926,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1175 71),Z2117,Z2858⟩,⟨⟨Z609,Z4008,Z609,Z609⟩,(R u96 Z1425 96),Z2330,(R u121 Z3142 121)⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1590,Z2488,Z3437⟩⟩,⟨⟨⟨Z261,Z3789,Z261,Z261⟩,Z1028,(R u37 Z1910 37),Z2765⟩,⟨⟨(R u26 Z456 26),Z3946,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u96 Z1222 96),(R Z2167 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z677,Z4044,Z677,Z677⟩,Z1487,Z2362,(R u64 Z3220 64)⟩,⟨⟨(R u26 Z873 26),Z4151,(R u26 Z873 26),(R u26 Z873 26)⟩,(R (R u96 Z1654 96) u128 128),(R Z2565 u58 58),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u100 Z1750 100),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z320 71),Z3874,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1105,(R u101 (R u71 Z1988 71) 101),Z2794⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R u121 Z1277 121),Z2253,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z733 71),Z4089,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u26 Z1519 26),Z2414,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,(R u100 Z1852 100),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z364 71),Z3902,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z2833⟩,⟨⟨Z573,Z3991,Z573,Z573⟩,Z1366,Z2276,(R u57 Z3110 57)⟩,⟨⟨(R Z782 u32 32),Z4118,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1572,Z2462,Z3382⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,Z1001,(R u101 Z1889 101),(R u101 Z2738 101)⟩,⟨⟨Z440,Z3930,Z440,Z440⟩,Z1194,Z2128,(R u64 Z2873 64)⟩,⟨⟨Z626,Z4012,Z626,Z626⟩,(R u124 Z1429 124),Z2339,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z843 65),Z4136,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1595,(R u57 Z2503 57),Z3446⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3811,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,(R u37 Z1914 37),Z2769⟩,⟨⟨(R u26 Z460 26),Z3951,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u96 Z1226 96),Z2193,(R u57 Z2920 57)⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,Z1493,Z2368,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u26 Z878 26),Z4156,(R u26 Z878 26),(R u26 Z878 26)⟩,(R (R u96 Z1658 96) u128 128),(R Z2589 u122 122),Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,Z1755,Z2647⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1121,Z2011,Z2798⟩,⟨⟨Z529,Z3975,Z529,Z529⟩,(R (R u26 Z1310 26) u58 58),(R u124 (R u100 Z2257 100) 124),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z742 71),Z4093,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1534,Z2424,Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,Z973,(R u100 Z1857 100),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u71 Z368 71),Z3908,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R u57 Z2083 57),Z2839⟩,⟨⟨Z594,Z3995,Z594,Z594⟩,(R Z1391 u123 123),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨(R u96 Z794 96),Z4122,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u96 Z1581 96),Z2472,Z3388⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3775,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1017,(R u101 Z1896 101),(R u101 Z2746 101)⟩,⟨⟨(R u26 Z446 26),Z3936,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1209,(R Z2141 u58 58),Z2886⟩,⟨⟨Z635,Z4034,Z635,Z635⟩,(R u124 (R u96 Z1439 96) 124),Z2345,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z851 65),Z4141,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u96 Z1634 96),(R u121 Z2525 121),Z3469⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,Z1058,(R u101 Z1935 101),Z2773⟩,⟨⟨Z479,Z3955,Z479,Z479⟩,Z1235,(R Z2217 u123 123),(R u57 Z2924 57)⟩,⟨⟨Z696,Z4056,Z696,Z696⟩,Z1497,Z2372,(R u64 Z3266 64)⟩,⟨⟨(R u26 Z882 26),Z4161,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,(R Z1787 u36 36),Z2660⟩,⟨⟨Z334,Z3888,Z334,Z334⟩,Z1126,(R u100 Z2049 100),Z2804⟩,⟨⟨Z544,Z3980,Z544,Z544⟩,(R (R u26 Z1314 26) u58 58),(R u124 Z2261 124),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4099,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1541 96),Z2434,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z979,(R u100 Z1862 100),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z398 1),Z3922,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),(R u121 Z2102 121),Z2850⟩,⟨⟨Z598,Z4001,Z598,Z598⟩,(R u26 Z1396 26),(R u101 Z2317 101),(R u121 Z3132 121)⟩,⟨⟨(R u96 Z801 96),Z4128,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u96 Z1585 96),(R Z2484 u128 128),Z3424⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3782,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1022,(R u101 (R Z1904 u69 69) 101),Z2758⟩,⟨⟨(R u26 Z452 26),Z3940,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1215,Z2152,Z2895⟩,⟨⟨(R Z651 u69 69),Z4040,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1469,Z2356,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z865,Z4146,Z865,Z865⟩,(R u96 Z1643 96),Z2547,Z3501⟩⟩,⟨⟨⟨Z293,Z3835,Z293,Z293⟩,(R Z1073 u69 69),(R u101 Z1939 101),Z2783⟩,⟨⟨(R Z490 u90 90),Z3960,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2222 u123 123),(R u57 Z2928 57)⟩,⟨⟨Z704,Z4060,Z704,Z704⟩,(R u26 Z1505 26),Z2376,(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩,⟨Z902,(R u101 (R u65 Z1704 65) 101),Z2618,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z914 u90 90),(R Z1734 u36 36),Z2627⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1098,(R u37 (R u7 Z1971 7) 37),Z2791⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,(R u57 Z1254 57),Z2236,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z722 7),Z4086,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1510,Z2404,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u100 Z1847 100),(R u124 Z2678 124)⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),Z2057,Z2829⟩,⟨⟨Z570,Z3988,Z570,Z570⟩,Z1363,(R u100 Z2267 100),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z769,Z4115,Z769,Z769⟩,Z1564,(R u64 Z2451 64),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z994,(R u100 Z1869 100),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z424 65),Z3927,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2122,Z2859⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,(R u96 Z1426 96),Z2333,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z823 1),Z4133,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1591,(R u57 Z2490 57),Z3439⟩⟩,⟨⟨⟨Z264,Z3791,Z264,Z264⟩,Z1030,(R u37 Z1911 37),Z2766⟩,⟨⟨(R u26 Z457 26),Z3947,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u96 Z1223 96),(R Z2169 u122 122),(R Z2910 u128 128)⟩,⟨⟨Z678,Z4045,Z678,Z678⟩,Z1488,Z2365,Z3237⟩,⟨⟨(R u26 Z875 26),Z4152,(R u26 Z875 26),(R u26 Z875 26)⟩,(R (R u96 Z1655 96) u128 128),(R Z2566 u58 58),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R u100 Z1752 100),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1106,(R u101 (R u71 Z1997 71) 101),Z2795⟩,⟨⟨Z509,Z3972,Z509,Z509⟩,(R u121 Z1279 121),(R u100 Z2254 100),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z736 71),Z4090,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u96 Z1528 96),Z2415,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u100 Z1853 100),(R u124 Z2684 124)⟩,⟨⟨(R u71 Z365 71),Z3905,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z2834⟩,⟨⟨Z577,Z3992,Z577,Z577⟩,Z1384,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨Z785,Z4119,Z785,Z785⟩,(R Z1577 u32 32),Z2463,Z3384⟩⟩,⟨⟨⟨Z153,Z3760,Z153,Z153⟩,Z1002,(R u101 Z1891 101),(R u101 Z2740 101)⟩,⟨⟨Z441,Z3931,Z441,Z441⟩,Z1195,Z2132,(R u64 Z2874 64)⟩,⟨⟨Z628,Z4013,Z628,Z628⟩,(R u124 Z1430 124),Z2340,Z3158⟩,⟨⟨(R u65 Z845 65),Z4138,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1598,(R u121 Z2516 121),Z3454⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3820,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1051,(R u101 Z1932 101),Z2770⟩,⟨⟨Z467,Z3952,Z467,Z467⟩,Z1227,Z2194,(R u57 Z2921 57)⟩,⟨⟨Z683,Z4052,Z683,Z683⟩,Z1494,Z2369,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u26 Z879 26),Z4157,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3534⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,Z932,Z1756,Z2648⟩,⟨⟨(R u71 Z331 71),Z3880,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1123,(R Z2033 u36 36),Z2799⟩,⟨⟨Z538,Z3976,Z538,Z538⟩,(R (R u26 Z1311 26) u58 58),(R u100 Z2258 100),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z745 71),Z4094,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1535,Z2427,Z3336⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,Z974,(R u100 Z1859 100),(R u124 Z2688 124)⟩,⟨⟨(R u71 Z369 71),Z3914,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),(R u121 Z2093 121),Z2841⟩,⟨⟨Z595,Z3997,Z595,Z595⟩,(R Z1392 u123 123),(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨(R u96 Z796 96),Z4123,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u96 Z1582 96),Z2474,Z3390⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3776,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1018,(R u101 Z1898 101),Z2748⟩,⟨⟨Z447,Z3937,Z447,Z447⟩,(R u96 Z1210 96),(R Z2142 u58 58),Z2888⟩,⟨⟨Z637,Z4036,Z637,Z637⟩,(R u124 Z1440 124),Z2346,Z3204⟩,⟨⟨(R u65 Z853 65),Z4142,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u96 Z1635 96),(R u121 Z2529 121),Z3477⟩⟩,⟨⟨⟨Z288,Z3829,Z288,Z288⟩,Z1064,(R u101 Z1936 101),Z2777⟩,⟨⟨Z484,Z3956,Z484,Z484⟩,(R u57 (R u26 Z1239 26) 57),(R Z2219 u123 123),(R u57 Z2925 57)⟩,⟨⟨Z699,Z4057,Z699,Z699⟩,Z1498,Z2373,(R u64 Z3267 64)⟩,⟨⟨(R u26 Z884 26),Z4163,(R u26 Z884 26),(R u26 Z884 26)⟩,(R u101 (R u65 Z1692 65) 101),Z2604,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R Z1788 u36 36),(R (R Z2668 u36 36) u60 60)⟩,⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1127,Z2051,Z2806⟩,⟨⟨Z545,Z3982,Z545,Z545⟩,Z1341,(R u124 (R u100 Z2263 100) 124),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4100,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 Z1542 96),Z2435,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3721,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z980,(R u100 Z1865 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z410,Z3923,Z410,Z410⟩,(R u71 Z1171 71),(R u121 Z2106 121),Z2853⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,(R u26 Z1397 26),(R u101 Z2320 101),(R u121 Z3136 121)⟩,⟨⟨(R u96 Z803 96),Z4129,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u96 Z1586 96),(R Z2485 u128 128),Z3427⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3783,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1023,Z1905,Z2760⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R u96 Z1217 96),Z2161,Z2897⟩,⟨⟨Z652,Z4041,Z652,Z652⟩,Z1470,Z2358,(R Z3209 u122 122)⟩,⟨⟨(R u26 Z866 26),Z4147,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u96 Z1644 96),Z2553,Z3508⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3839,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1075 u69 69),(R u101 Z1940 101),Z2784⟩,⟨⟨(R Z491 u90 90),Z3961,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z1248 57),Z2223,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z705,Z4061,Z705,Z705⟩,(R u26 Z1506 26),Z2377,Z3317⟩,⟨Z903,Z1712,Z2619,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401680 ok2401680)
