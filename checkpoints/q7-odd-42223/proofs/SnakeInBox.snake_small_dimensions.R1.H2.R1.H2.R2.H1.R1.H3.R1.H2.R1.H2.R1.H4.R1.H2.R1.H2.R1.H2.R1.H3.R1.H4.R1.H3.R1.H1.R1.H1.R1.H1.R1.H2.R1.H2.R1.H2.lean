import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (lf 8338730055520019054755) (lf 106115691405495) (lf 130307497435301)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 13960265924) (lf 1957999)) (node (node (lf 100615985504407) (lf 13892812828) (lf 100615985504407) (lf 100615985504407)) (lf 1450129) (lf 5704933397) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 12885549120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 1826911) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (lf 12148121765) (lf 7084410014100092207262) (lf 13208364209366475784230)) (node (node (lf 11879456905) (lf 12214255623) (lf 11879456905) (lf 11879456905)) (lf 103915460059277) (lf 1794253) (lf 16040960177)) (node (node (lf 84122774184073) (lf 11543412780) (lf 84122774184073) (lf 84122774184073)) (lf 12550856883) (lf 6510272597) (lf 1711436586065690716)) (node (node (lf 12819095707) (lf 15301640259) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 8265145767599913156766) (lf 3260687))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (lf 12282290339) (lf 141300197744801) (lf 7449960491)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 13758931085) (lf 679987)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 134702859460773) (lf 14832853203) (lf 9445872510601273245884)) (node (node (lf 87046200935750735069642768) (lf 16912449615) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399599773) (lf 141302345490593) (lf 3178785))) (node (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (lf 11812503688) (lf 55531042086981) (lf 16980484331)) (node (node (lf 86321931657349) (lf 13892780056) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 1712333) (lf 1728691)) (node (node (lf 85837127663781805736230924) (lf 138550679928886) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1107989974220161190) (lf 68725718556701) (lf 9445881518900173848766)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 9298010295745849426076) (lf 15772442787) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 106115691372719) (lf 1099004218327990436)) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 26941055131685) (lf 13960265864) (lf 17114718443)) (node (node (lf 118208171532435) (lf 125354795368476) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 5704818709) (lf 8255135803)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 69825364418591) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (lf 15369412773) (lf 9371810785588483047582) (lf 1108016365720846534)) (node (node (lf 14027202705) (lf 12885426183) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 1925315) (lf 17248919729)) (node (node (lf 720660063086346376) (lf 126455380754476) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 712729) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 16912449603) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 6510338141) (lf 3162391))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 15503646887) (lf 9445602264933595480224) (lf 15906726059)) (node (node (lf 29139004497941) (lf 16912539772) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 8707854109071898083468) (lf 2007267)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 1098977826827436180) (lf 16846151899) (lf 1720444884831944766)) (node (node (lf 106113677910169) (lf 14362001492) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 1153045214564941984) (lf 3211559))) (node (node (node (lf 774704907479523460) (lf 3424633) (lf 774704907479523460) (lf 774704907479523460)) (lf 58827831877675) (lf 15369609413) (lf 139104127639725)) (node (node (lf 702645114753925252) (lf 125354526933016) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751783085) (lf 15101206673) (lf 16443547829)) (node (node (lf 121506572230805) (lf 13087752250) (lf 121506572230805) (lf 121506572230805)) (lf 1531963) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 8265006124671624773776) (lf 138553766936676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 57731139264549) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 140200686117023) (lf 61029942616163)) (node (node (lf 2214731789) (lf 10200743943) (lf 2214731789) (lf 2214731789)) (lf 59926672416805) (lf 876621) (lf 17114718383)) (node (node (lf 7895918115861830975622) (lf 98967589650476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 122609976533143) (lf 16980598971)) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 123710025195679) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 35738356162593) (lf 1108016365720617126)) (node (node (lf 1812111379) (lf 1695879) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 7315497029) (lf 130857723101360)) (node (node (lf 87971199090824) (lf 102266661453876) (lf 87971199090824) (lf 87971199090824)) (lf 33538661720085) (lf 1794139) (lf 139104664527069)) (node (node (lf 35736342749209) (lf 688207) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 6510321697) (lf 3522841))) (node (node (node (lf 10268844169) (lf 3244399) (lf 10268844169) (lf 10268844169)) (lf 11879637157) (lf 581699) (lf 68726792478821)) (node (node (lf 29139004465157) (lf 94568200896536) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 909391) (lf 2023651)) (node (node (lf 981886983952621714) (lf 13087719478) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396149973036711974) (lf 68725987057755) (lf 141304358887615)) (node (node (lf 106113677893785) (lf 16912449620) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 1859683) (lf 3195179))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 1026932878448541828) (lf 16980484301)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (lf 12953460909) (lf 5839167571) (lf 16577781975)) (node (node (lf 88521223348365) (lf 117660227125306) (lf 88521223348365) (lf 88521223348365)) (lf 94905178124558541550600218) (lf 123709890863261) (lf 17249050849)) (node (node (lf 2885984291) (lf 139654889193596) (lf 2885984291) (lf 2885984291)) (lf 69823350956087) (lf 59930430971941) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 140200551866543) (lf 13208364209916567371846)) (node (node (lf 10805715085) (lf 11543085063) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 876635) (lf 140203773452463)) (node (node (lf 2214797335) (lf 11543273516) (lf 2214797335) (lf 2214797335)) (lf 12282405043) (lf 1108007568553951382) (lf 16846250171)) (node (node (lf 10805829783) (lf 14362001475) (lf 10805829783) (lf 10805829783)) (lf 33539064438813) (lf 140202699612375) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 1441187619047604256) (lf 1925227)) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 14832771277) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 12080242740) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 6376087635) (lf 9445872513900345131196)) (node (node (lf 53330676293661) (lf 15034081376) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 141302345490653) (lf 3277083))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (lf 11812520100) (lf 1630403) (lf 59930162339885)) (node (node (lf 83418980732527781374738436) (lf 105563317338136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 1958095) (lf 2056403)) (node (node (lf 51129505521685) (lf 117659958689846) (lf 51129505521685) (lf 51129505521685)) (lf 105015642841255) (lf 68725987057741) (lf 9445881521099734106334)) (node (node (lf 123708011454621) (lf 126458199326806) (lf 123708011454621) (lf 123708011454621)) (lf 139100905906333) (lf 15772459235) (lf 3178801))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 8486466157489704943750) (lf 139104127590573)) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460909) (lf 14430134419) (lf 2056315)) (node (node (lf 121508719730837) (lf 138550948364346) (lf 121508719730837) (lf 121508719730837)) (lf 102816351084699) (lf 1008927827197264028) (lf 1157564759124213952)) (node (lf 11476967587) (lf 34638576148511) (lf 13134550210374361710628) (lf 3391803))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 106115691405487) (lf 1099008066820260036)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 114362498449544) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 10469670940) (lf 118208171548823) (lf 118208171548823)) (lf 12953460881) (lf 51132995625029) (lf 8523833451)) (node (node (lf 8117414157133615939724) (lf 13893107776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150619963546) (lf 69825498701911) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3342675) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 9371810785588751548590) (lf 127008828350631)) (node (node (lf 14026940553) (lf 12214919222) (lf 14026940553) (lf 14026940553)) (lf 130303739125901) (lf 1925325) (lf 17248936145)) (node (node (lf 88520954929289) (lf 117659287601196) (lf 88520954929289) (lf 88520954929289)) (lf 12282388643) (lf 712789) (lf 1711436586065690684)) (node (node (lf 14966579355) (lf 15302418532) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 9371954918371161129118) (lf 3293455))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (lf 15503515811) (lf 869299194305052832) (lf 16040960235)) (node (node (lf 29138736029715) (lf 15435874311) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 15906611405) (lf 1666398938913718322)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 16846135515) (lf 2089087)) (node (node (lf 88521357631641) (lf 16913129596) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021037) (lf 141302345474257) (lf 3277089))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 55531042021381) (lf 15906726061)) (node (node (lf 99516339658901) (lf 10201235480) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 15101206733) (lf 9224480056518695862450)) (node (node (lf 88521223397525) (lf 139650191573046) (lf 88521223397525) (lf 88521223397525)) (lf 1107989974220161174) (lf 68725718491165) (lf 9408965512754617893054)) (node (node (lf 7084274890716363292816) (lf 138553498501216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 8634112179769926238370) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 106115691372703) (lf 9003074083391570215076)) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 13960249480) (lf 16040943791)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 105784551419033653416149022) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3244381) (lf 13221568645) (lf 13221568645)) (lf 15369281669) (lf 9371806279240076607646) (lf 1108016365720846502)) (node (node (lf 7674638256168252833928) (lf 12886007872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6936768500368374268044) (lf 1925339) (lf 15906513073)) (node (node (lf 87971199107220) (lf 138550008840236) (lf 87971199107220) (lf 87971199107220)) (lf 6863008549520194945170) (lf 794709) (lf 141304224768189)) (node (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33538661785629) (lf 53332690051105) (lf 3211543))) (node (node (node (lf 10268778629) (lf 3228009) (lf 10268778629) (lf 10268778629)) (lf 127005875298467) (lf 1153027620231053472) (lf 16040943787)) (node (node (lf 46731190542357) (lf 17046683655) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 663631) (lf 2007251)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 9002857884217955877012) (lf 14967070875) (lf 1720444884026638398)) (node (node (lf 123705863954585) (lf 15033172052) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472885) (lf 9445746397716005126304) (lf 3227943))) (node (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 13758931077) (lf 16980484325)) (node (node (lf 810733705035423890) (lf 126454038577176) (lf 810733705035423890) (lf 810733705035423890)) (lf 12953460911) (lf 1712273) (lf 17114783975)) (node (node (lf 103914386186381) (lf 12482895930) (lf 103914386186381) (lf 103914386186381)) (lf 94902964506261946789871642) (lf 123709890977949) (lf 17249067233)) (node (node (lf 8265006124671490523280) (lf 139653278580836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956091) (lf 59930162520133) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 105015911309487) (lf 57731273482279)) (node (node (lf 3288473613) (lf 10201653272) (lf 3288473613) (lf 3288473613)) (lf 90673421238059478307602444) (lf 745551) (lf 140203773485287)) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405331) (lf 135804116066455) (lf 17114816747)) (node (node (lf 2080595991) (lf 1597519) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 140202833862871) (lf 3490053))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 1441187619047702576) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 688135) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 7315628109) (lf 1153052362329948336)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 1387141674136125476) (lf 6376104027) (lf 139104664527037)) (node (node (lf 53330676293663) (lf 1695828) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 6510223393) (lf 3162395))) (node (node (node (lf 10268844169) (lf 3260783) (lf 10268844169) (lf 10268844169)) (lf 11879637129) (lf 680003) (lf 68726792478765)) (node (node (lf 46731190509573) (lf 98966247473176) (lf 46731190509573) (lf 46731190509573)) (lf 12819226795) (lf 1712335) (lf 2023635)) (node (node (lf 1286173) (lf 12214460470) (lf 1286173) (lf 1286173)) (lf 1396149973036711958) (lf 68725718605909) (lf 141304358756543)) (node (node (lf 123705863938201) (lf 17046683732) (lf 123705863938201) (lf 123705863938201)) (lf 103915996946589) (lf 6913040483) (lf 3244331))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 1630279) (lf 16980484269)) (node (node (lf 47832447000599) (lf 98966515908636) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 5704933395) (lf 16577781943)) (node (node (lf 121506840682645) (lf 123157785346106) (lf 121506840682645) (lf 121506840682645)) (lf 105016045559979) (lf 139103322218653) (lf 17249050817)) (node (lf 2886000675) (lf 69823350956079) (lf 57731139018789) (lf 3473719)))) (node (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (lf 99517413499043) (lf 140200551866527) (lf 13208364209916567371814)) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (lf 103915460059301) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 2214797333) (lf 13087637548) (lf 2214797333) (lf 2214797333)) (lf 12550840499) (lf 1108003719927611542) (lf 16846119099)) (node (node (lf 12819112095) (lf 14362894422) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 122610245099679) (lf 3162383))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 10846928735012479320070) (lf 1441187618913386528) (lf 7449976939)) (node (node (lf 10403111059) (lf 15033171975) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906513101) (lf 1007699)) (node (node (lf 10404369013426501148690) (lf 13893009460) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387141674136010772) (lf 6376087579) (lf 9445872513900345000124)) (node (node (lf 35736342700049) (lf 15301640271) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665325) (lf 123710025212065) (lf 3326235))) (node (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (lf 96768164659336) (lf 1728707) (lf 68726792233005)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 1712209) (lf 2056371)) (node (node (lf 51131384602653) (lf 123157516910646) (lf 51131384602653) (lf 51131384602653)) (lf 100617327796375) (lf 68725987057693) (lf 9445881521099734106302)) (node (node (lf 106113677861009) (lf 138552827412566) (lf 106113677861009) (lf 106113677861009)) (lf 7084401006900703232156) (lf 15369789603) (lf 3244337))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 14027382981) (lf 130307497500845)) (node (node (lf 87421443301523) (lf 10469531676) (lf 87421443301523) (lf 87421443301523)) (lf 11879686289) (lf 14698569875) (lf 8523849851)) (node (node (lf 121508719730829) (lf 139650460008506) (lf 121508719730829) (lf 121508719730829)) (lf 138001260044443) (lf 1135030266232520860) (lf 3162371)) (node (lf 15235063971) (lf 69823216705591) (lf 13134568224772871192612) (lf 3440955))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 106115691405471) (lf 1099008066820260004)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 114362498449544) (lf 13503516619794991923246)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 6241820741) (lf 8523833435)) (node (node (lf 8117414155484147122316) (lf 12885590080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224218816401005428890) (lf 69825498701855) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15369347237) (lf 9371810785588751548574) (lf 131407143297191)) (node (node (lf 11879587985) (lf 12482723847) (lf 11879587985) (lf 11879587985)) (lf 103915728511141) (lf 1794255) (lf 17248936113)) (node (node (lf 88520954912905) (lf 123156845821996) (lf 88520954912905) (lf 88520954912905)) (lf 12282388627) (lf 5839167513) (lf 1711436586065559612)) (node (node (lf 12819095703) (lf 15435874371) (lf 12819095703) (lf 12819095703)) (lf 35738221912093) (lf 9371950412022486253726) (lf 3326223))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 12282355879) (lf 1153027620231151792) (lf 15906726115)) (node (node (lf 29139004465171) (lf 15436144742) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 14832738445) (lf 2023669)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 1098981675319574692) (lf 14832853147) (lf 1720444884832075870)) (node (node (lf 106113677910173) (lf 17046683727) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 1153045214564942032) (lf 3293473))) (node (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 11953868503918561476612) (lf 139104127639781)) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (lf 1369121227842879504) (lf 14027432081) (lf 16980549861)) (node (node (lf 88521223397517) (lf 105565599039546) (lf 88521223397517) (lf 88521223397517)) (lf 1107986125593821334) (lf 105180088500219139439820828) (lf 17249067261)) (node (node (lf 8264866511433774596240) (lf 139653010145376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244535) (lf 1876069) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 140200686117047) (lf 1099008066820014244)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 647245) (lf 17114718439)) (node (node (lf 118209782210711) (lf 138548935098396) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 1761367) (lf 16980599019)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 123710025195735) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (lf 99517413499013) (lf 1581121) (lf 1071983720075411622)) (node (node (lf 1204243) (lf 1597575) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 1053962173398220994) (lf 140753462198480)) (node (node (lf 84122707067016) (lf 139649520484396) (lf 84122707067016) (lf 84122707067016)) (lf 1482805) (lf 696345) (lf 139105067180221)) (node (node (lf 1318945) (lf 17046683715) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 6510338129) (lf 3227927))) (node (node (node (lf 10268778629) (lf 3178861) (lf 10268778629) (lf 10268778629)) (lf 127005875364007) (lf 1153027620096835744) (lf 9224444023324234498218)) (node (node (lf 29138736029701) (lf 17046757502) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 647239) (lf 2007219)) (node (node (lf 981871590655615122) (lf 105565330604086) (lf 981871590655615122) (lf 981871590655615122)) (lf 1098981675319459988) (lf 9224371956933029675162) (lf 14093884496544365527102)) (node (node (lf 123708011454623) (lf 15301640276) (lf 123708011454623) (lf 123708011454623)) (lf 106115557073053) (lf 1153045214564843680) (lf 3309863))) (node (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 15369543813) (lf 15906676941)) (node (node (lf 810733704834072708) (lf 138548666662936) (lf 810733704834072708) (lf 810733704834072708)) (lf 1450159) (lf 15101206673) (lf 17114783959)) (node (node (lf 121506572230797) (lf 13893058618) (lf 121506572230797) (lf 121506572230797)) (lf 94905178124558541550665770) (lf 139103053766813) (lf 17249067201)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 59930162520101) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 105015911309471) (lf 61029942616103)) (node (node (lf 3288473609) (lf 10469212167) (lf 3288473609) (lf 3288473609)) (lf 97318390292645) (lf 876623) (lf 131407411994799)) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 1108007568553951430) (lf 17114816731)) (node (node (lf 6375596059) (lf 688195) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 123710025162911) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 1441187619047702560) (lf 7047274597)) (node (node (lf 10134659219) (lf 1106004) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 100344827939109294114897932) (lf 140753461969072)) (node (node (lf 32437539397651) (lf 12080144436) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 6241869907) (lf 139104127525053)) (node (node (lf 35736342732825) (lf 14362001487) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 12986944728738600452128) (lf 3195163))) (node (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 11879620745) (lf 811075) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 1695943) (lf 2023603)) (node (node (lf 18143888236565) (lf 13893025846) (lf 18143888236565) (lf 18143888236565)) (lf 1396146124410372118) (lf 68725718605853) (lf 140204310257855)) (node (node (lf 106113677893777) (lf 123159664394326) (lf 106113677893777) (lf 106113677893777)) (lf 139100905971885) (lf 7181475939) (lf 3309867))) (node (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 12027664488512300269574) (lf 15906480301)) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (lf 1450157) (lf 102157552558725185994768402) (lf 16577650871)) (node (node (lf 103914386137229) (lf 125356808634426) (lf 103914386137229) (lf 103914386137229)) (lf 105016045559963) (lf 139103053652125) (lf 141304224555201)) (node (lf 6644097059) (lf 69823350956063) (lf 13134568226422340206660) (lf 3522871)))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (lf 125905692565667) (lf 140200551833775) (lf 13208337187768711561254)) (node (node (lf 14026940557) (lf 12080021511) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 1695949) (lf 17248936173)) (node (node (lf 10330320810210796666888) (lf 11543371820) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170915) (lf 1108007568553853078) (lf 9372081034554964132026)) (node (node (lf 14966595743) (lf 15033172035) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 10847144907794593103878) (lf 106115691421873) (lf 7315742763)) (node (node (lf 14161207443) (lf 15033491552) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 14832738501) (lf 1007667)) (node (node (lf 87421711769747) (lf 12080283700) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995749) (lf 6107586587) (lf 9445872513899808129212)) (node (node (lf 53330676293657) (lf 15302516836) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 141302345490641) (lf 3391773))) (node (node (node (lf 95117487743109) (lf 3359091) (lf 95117487743109) (lf 95117487743109)) (lf 11141415048) (lf 1859779) (lf 13429720636300764741676)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 1513254010252525584) (lf 1859795)) (node (node (lf 85835946946058649289785356) (lf 125356540198966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015642742935) (lf 68725718556749) (lf 9445881521099733975230)) (node (node (lf 123705863905425) (lf 139652339056726) (lf 123705863905425) (lf 123705863905425)) (lf 9298023808194401697948) (lf 15772475619) (lf 3260721))) (node (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 13356277897) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 13087506460) (lf 100615582834835) (lf 100615582834835)) (lf 12953460881) (lf 6241820755) (lf 8389615723)) (node (node (lf 6936696433977169445004) (lf 12885450816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7010609527555859234970) (lf 1135028616763637916) (lf 3187075)) (node (lf 11476983971) (lf 69823216705583) (lf 125909316706469) (lf 3522875))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 140200686117051) (lf 1062975421309026468)) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 13289160840) (lf 16040943847)) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 6241820693) (lf 8523833403)) (node (node (lf 8117414157133615890572) (lf 117660629778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227823600260169882) (lf 69825364451415) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (lf 12148056197) (lf 9371810785588751483038) (lf 135805189808295)) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (lf 130304812884133) (lf 1794243) (lf 16040730801)) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 794711) (lf 14020088513050138345532)) (node (node (lf 14966579351) (lf 15436636262) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 1843297) (lf 3178773))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 15503581351) (lf 1153027620231151776) (lf 16846266603)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 15906480269) (lf 2056437)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 1098981675319574676) (lf 14967070931) (lf 1720444884832075838)) (node (node (lf 123705863954589) (lf 17047347326) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 1013431976714698912) (lf 3178789))) (node (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 11953940565910645915652) (lf 130307900350637)) (node (node (lf 99516339626117) (lf 123155503644696) (lf 99516339626117) (lf 99516339626117)) (lf 11879702701) (lf 1843409) (lf 16980549813)) (node (node (lf 121506840682651) (lf 12482797626) (lf 121506840682651) (lf 121506840682651)) (lf 1107989974220062870) (lf 105181121517887267174711324) (lf 141304359002337)) (node (node (lf 8265006124671624773784) (lf 126459138850916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356244527) (lf 59930430972003) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 140200686117039) (lf 1892455)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 745549) (lf 16040911023)) (node (node (lf 6715326495144419672198) (lf 139648446742556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 52232641470487) (lf 16980599003)) (node (node (lf 4228128799) (lf 138551351017536) (lf 4228128799) (lf 4228128799)) (lf 35738222026781) (lf 140202833862875) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 35738356260913) (lf 1108012517094375590)) (node (node (lf 1543675923) (lf 1105999) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 6241755205) (lf 140753462198448)) (node (node (lf 87971199107208) (lf 100067638165556) (lf 87971199107208) (lf 87971199107208)) (lf 29140480991253) (lf 794649) (lf 141304224653533)) (node (node (lf 35736342749213) (lf 17047249022) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810909) (lf 6510338081) (lf 3277079))) (node (node (node (lf 1122437) (lf 3211631) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 565315) (lf 1941613)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 778319) (lf 2056439)) (node (node (lf 981886983952629915) (lf 12214362166) (lf 981886983952629915) (lf 981886983952629915)) (lf 1499191) (lf 1810525) (lf 141304358985967)) (node (node (lf 88521223381137) (lf 15435874388) (lf 88521223381137) (lf 88521223381137)) (lf 139101174472877) (lf 1153045214430625952) (lf 3326247))) (node (node (node (lf 918828892453707908) (lf 3539321) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 125907840311429) (lf 15906676909)) (node (node (lf 810733705035423876) (lf 139648178307096) (lf 810733705035423876) (lf 810733705035423876)) (lf 12953460911) (lf 1728595) (lf 17114783927)) (node (node (lf 121508719730843) (lf 12482936890) (lf 121508719730843) (lf 121508719730843)) (lf 94905178124558541550665754) (lf 139103322218701) (lf 141304358772929)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 59930430971973) (lf 3408183)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056227) (lf 140200551866551) (lf 61029808365607)) (node (node (lf 3288604689) (lf 10470088732) (lf 3288604689) (lf 3288604689)) (lf 103915728511147) (lf 745539) (lf 140203773485231)) (node (node (lf 1677910037) (lf 105564659515436) (lf 1677910037) (lf 1677910037)) (lf 3959840787) (lf 999917328870719638) (lf 17114816699)) (node (node (lf 10805829787) (lf 1597524) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 11806208975238779502624) (lf 197919140266084)) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 14027432133) (lf 140753327751344)) (node (node (lf 50031738724379) (lf 13087703092) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 6241869851) (lf 9445872513900345131228)) (node (node (lf 35736342732817) (lf 15033172047) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 123710025212113) (lf 3244315))) (node (node (node (lf 1253513) (lf 3309935) (lf 1253513) (lf 1253513)) (lf 96768164659336) (lf 1614019) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 102264782405656) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 1827023) (lf 2056419)) (node (node (lf 51129505521691) (lf 12214501430) (lf 51129505521691) (lf 51129505521691)) (lf 1396149973036613654) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 123705863938193) (lf 125358687682646) (lf 123705863938193) (lf 123705863938193)) (lf 139100905971869) (lf 15504023779) (lf 3522861))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 15503909063) (lf 139104127590605)) (node (node (lf 84023517438318590189256710) (lf 102265050841116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 14698602707) (lf 3080296)) (node (node (lf 121506572181645) (lf 126456320278586) (lf 121506572181645) (lf 121506572181645)) (lf 105015911211163) (lf 1135030266232520908) (lf 17248821441)) (node (lf 11208532131) (lf 34638576148527) (lf 13134568226422340206628) (lf 3359035)))) (node (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (lf 125906229436579) (lf 140200551833759) (lf 13208364209916567142438)) (node (node (lf 10805715081) (lf 12080701492) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 1679555) (lf 16040960209)) (node (node (lf 88520954929301) (lf 13892943916) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 10671579287) (lf 15033983072) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 140202699579551) (lf 3244303))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 11745419427) (lf 141300197744817) (lf 7449960547)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154468903) (lf 15906480325) (lf 811059)) (node (node (lf 102815008792731) (lf 117659824472116) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 14967087323) (lf 9335178535360133824700)) (node (node (lf 53330676293649) (lf 15435874383) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021045) (lf 123710025113761) (lf 3522845))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (lf 11812520072) (lf 1613893) (lf 15906726117)) (node (node (lf 99516339626131) (lf 10201194520) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 15101206733) (lf 1859763)) (node (node (lf 85837127663780156267462668) (lf 126456051843126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 855784546461073558) (lf 51132995575837) (lf 9445881521099197104318)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401632412) (lf 15504007331) (lf 3309873))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (lf 837765199746654370) (lf 14027382921) (lf 9298226494919463764140)) (node (node (lf 118207768879251) (lf 10469629980) (lf 118207768879251) (lf 118207768879251)) (lf 1581233) (lf 5704933445) (lf 8389615707)) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029098) (lf 1135030266232406172) (lf 3195139)) (node (lf 12013854883) (lf 69823216705567) (lf 134706081079493) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3740728217002d 0x27224f9c345068e 0x27de4e589f58a4e 0x27e62b685750959) (w 0x97a254c4a9002d 0x89c00b49fb8492 0x71c04649fd842e 0xddc15849ff83ae)) (q (w 0x21c43ec4a018782 0x280e03e82e50f36 0x1f8a502c2f50d5d 0x28264338a0790f2) (w 0x1bdc43b887910cd 0xe44506c7231417 0x1e2c3c44a0f8e02 0x1c0439147898006))) (q (q (w 0x284e3c787e49423 0x285640283070666 0x97c13081f7049d 0x2866255857c942f) (w 0x218c40c4a1b8cfe 0x2876001849b0f02 0x287e2b4856f0959 0xcd2510c7971011)) (q (w 0x216c4214a23860e 0x1e02513c7e7144b 0x1e0e00187818f06 0x1f43bf88730f39) (w 0x21ac4024a298006 0x28b621a8a2b90d2 0x1ada0fdc1fb0bc5 0x8a418082610146)))) (q (q (q (w 0x28c644287ec945f 0x28d61a88a339002 0x20f4423c885108d 0x13ec3714a378c36) (w 0x28ee27685ca9473 0x21da51ec2290691 0x29064018a3f90f2 0x7e41424a43886a)) (q (w 0xcd2522c2b50562 0x1e544134a478612 0x292e509887a9493 0x2936180805104bd) (w 0x293e337822f0c09 0xbfc0468051142d 0xa2c2194a178822 0x21ba528c36d0e46))) (q (q (w 0x219437b4a538f2e 0x295e17f825894ab 0x29660e681e10119 0x93a52dc23704b5) (w 0x8341994a5d83fa 0x2aa530c3ad14bf 0x219c37b4a6380be 0x1e92532c7e30f1a)) (q (w 0xad23c5c07d0f16 0x153c39447a580be 0x7242254a678c9e 0x21743614a6985fe) (w 0x1e663cc84ef14d7 0x23250bc40d142d 0x80c1304a6d83ba 0x29c62b0872494df))))) (q (q (q (q (w 0x2174539c88510e9 0x1faa53ac6c30e4a 0x15ac2564a778f2e 0x27435b4a798ae2) (w 0x27633782fb056a 0x1fc253dc8851001 0x29fe4448a7d90d6 0x1d12540c325002d)) (q (w 0xc7400b4a838b02 0x211c4324a85863e 0x2a262eb862a950f 0x220a545c86b10d1) (w 0x1e5c3fa4a8d910a 0x29ee53d88828feb 0x20e2547c3f10869 0x28d421948399076))) (q (q (w 0x10ea549c3f11523 0x21cc40b4a959482 0x2a5e03e849b0f3a 0x1ea254cc3fb0e91) (w 0xbfc35a47a990e2 0x2a76114825c9537 0x1d1a54fc6e713a1 0xbfc3574aa18c2a)) (q (w 0x2a960ef812e9547 0x2a9e4b488a7002d 0x173a420c86b1081 0x26cc0464aa989ce) (w 0x18d42fc4aab916a 0x139c2444aad8ba6 0x265e4cb8016955f 0x1f42558c6350ded)))) (q (q (q (w 0x281c4014ab390e6 0x2ade112825a956b 0x2ae637286790e71 0x2aee17a82ff122d) (w 0x2af6178822104ad 0x2afe18f80dd068d 0x2b0637383cb068d 0x2b0e3d588730f69)) (q (w 0x20264048a530ded 0x1ada515ca2b0871 0x1ddc35b4a5389ce 0x19bc17c8ac589ce) (w 0x5c06e80be958f 0x2b2636e86df0bb6 0x122424384b708e1 0x2b3633987389597))) (q (q (w 0xd12567c52b1399 0x11743044ad1863a 0x101c1c04ad388ae 0x115c22c848695ab) (w 0x2b6610b834495af 0x98412f81f70469 0x2b76295893c95b7 0x23256fc879107d)) (q (w 0x1e5c3df4ae185d6 0x2b8e360850a8f7f 0x2b9626984d50911 0x2b9e175824504bd) (w 0x232574c40906bd 0x2bb61668aeb8336 0x1024577c6d506cd 0x232574c24515d2)))))) (q (q (q (q (q (w 0x8fc0464af1880a 0xab4263806a95e7 0xc1c1a844c78556 0x2bde51385f895eb) (w 0x1d6a57ccad7002d 0xcda57dc40d0dde 0x299419b4afd860e 0x2aec1304aff860e)) (q (w 0x90419183649603 0x2c1629189869607 0xb9c583c23f04b5 0x1dd42264b09842a) (w 0x21f642d887c9617 0xe02586c52311c9 0x2c461b18b0f8d9e 0x2c4e28586bb0e49))) (q (q (w 0xe1a58ac7010e49 0x234256819b0e36 0x197c24483df09aa 0x7f423486ab0cd6) (w 0x5c4f986090c0a 0x1ba41148a851592 0x3740978a9d0596 0x8a45698a850692)) (q (w 0x18042454a858dd2 0x10ea564c4e70d62 0x195c39148099012 0x200c21d4ad38df6) (w 0x1bc428d4b178f1a 0x1c5c1c34b1988ee 0x1bdc3c8886c9637 0xb6456447919086)))) (q (q (q (w 0x234176825f04c2 0x21b6273848909aa 0x1cda564c68d0eb5 0x2c5c3f14b1d8e16) (w 0xf541a24b178676 0x972590c6e7163f 0x12f439b4b238492 0x107c1b14b25897e)) (q (w 0xbd41304b278dde 0x6740f14b298442 0x1ada595c5c50b9e 0x1812596c2f50ce6) (w 0x193c3584b2f8cd6 0x1ef643c87bc9663 0x2c7e373821b163d 0xd2a599c6790c09))) (q (q (w 0x175c3014b358436 0x2ce610c825c966f 0x5a59dc2d30119 0x4ba59ec329064e) (w 0xbb456d4b3f83a6 0xbd411282609683 0xe7c1d1892a9687 0x2d1e176825e968b)) (q (w 0x23b25a4c2730559 0x9140464b4b8746 0x97c0fb8260969b 0x103c208808c969f) (w 0x2d4e546887496a3 0x2d561cf838b1229 0x2cb44368b410119 0x243448384e70396))))) (q (q (q (q (w 0x2aa25a0cae5112e 0x12b25abc57303a6 0x2d6e3868b598e1e 0xd7a5aec4df0b9d) (w 0xd8a5afc2450826 0xf1439d4b61882e 0x2d96173808c96c7 0xe041c2819b1675)) (q (w 0x2d065a0812e9677 0x1d225b3c1971675 0x100c57845838b06 0x2da60e9812895e3) (w 0x14625b5c2730709 0x4fc0464b6d8db2 0x2a061918a8096df 0x2dc62c986ed0eb9))) (q (q (w 0x14ac4c44b738ece 0x2dde27385c696eb 0x2de620c841b0119 0x2dee4f183a71249) (w 0x22f25bec38d12f1 0xa8c0c14b7f8a56 0x2e06209837e8547 0xdba5c1c3bb0701)) (q (w 0x126a5c2c30f07ca 0x176c3024b87902e 0x2e2e29588e69713 0xd8a5c6c4770a3d) (w 0xb5c12f4b8f8dea 0x2dbe1378b6e9723 0xe025c0c26f1701 0x2345c9c13f082a)))) (q (q (q (w 0x1af43924b959702 0x2e663b88acc972f 0x1cf639e86c70e81 0xd4a3a0c1df1615) (w 0x209c5894b0b87f6 0x1fa43c7879510f6 0x21ac412478f8fca 0x1c94285887b0f2b)) (q (w 0x1e3c19c86bd0d82 0xb64167825e904f 0x7440e989889627 0x1a4417686b49737) (w 0x2e7e3b889ca973b 0x1d22513ca270665 0x1c1c1b64ba18d7a 0x68c2a585a29747))) (q (q (w 0x18ec31f85f4974b 0x79c04081ea974f 0x2c6436e862e83cf 0x19c45ac41eb88ee) (w 0x2d6639e873b0cc2 0x1c8a5d4c86b10f5 0x1bec4874bab8df6 0x2eb63b8876b121a)) (q (w 0x17da5d7c8730efd 0xe2c1994bb18ba6 0x11dc28d4bb38612 0x205424d4bb5820a) (w 0xb3c046477d8efa 0x13b42e64bb7814a 0x2eee275808c9773 0x2b22570c30315c1))))))) (q (q (q (q (q (q (w 0x9243154ac98e16 0x14ac4814bbd8d1a 0x2f06124862e977f 0x197c5e1c5d90c05) (w 0x1adc1808b40978b 0x241c273871f0ee2 0x1b5405f4b4180ae 0x151441385190182)) (q (w 0x24342be83ad0a7e 0x23cc47880ff1682 0x8641148225002e 0x240c44b86050406) (w 0x11b4234845f11fa 0x241c27380570916 0x1e3c19a48278a9e 0x37447983ad060e))) (q (q (w 0x1bd405f88f50182 0x2d0607f85190daa 0x6b40ef8a8f11f1 0x23cc07683ad0252) (w 0x2a941808a84951f 0x1e344018a8f169e 0x243c37d872110ee 0x146437a86ed11ea)) (q (w 0x117c4788b41002e 0x15c245846d1206 0x2a1644b88fd09ce 0x144c37181ff04b9) (w 0x15145a08017150a 0x15f4478853f0a86 0x19ac3378601121a 0x225c2a788270c9e)))) (q (q (q (w 0x117c24488fd1206 0x15c245846d08d2 0x96a0ffc90709ce 0x1aa40e581dd15e6) (w 0x12b42c685c50b8e 0x144e10c86050cbe 0x72c413c1dd10d9 0x15c27388970b8e)) (q (w 0x2a16176808c90db 0x4bc2e081dd0d6e 0x1634256865f0b83 0x5c07f886d0b2a) (w 0x23f444b81ff0a26 0x122c23684691202 0x7fe48384e700ae 0x12b407f858d0a31))) (q (q (w 0x1b442ed85d9002e 0x209e02b88268a27 0xd4c436ca3110e9 0x23e41d183f10e4a) (w 0x1ddc5d6854f121e 0x209c2e685c70ed6 0x41408188f5060e 0x139c44b851901e2)) (q (w 0x165428885c0904f 0x17fc48688f3104e 0x7fc36286e50dd2 0x23f448088970a26) (w 0x122c23684690912 0x7fe48384e700ae 0x5c32f82190c09 0x1b7427b84f9095a))))) (q (q (q (q (w 0x11a423681ff0d96 0x14b446780570916 0x240447e88971206 0x241c27386351212) (w 0x144e291890283ff 0x7fe48581ff120a 0x10ca2e0ca730fed 0x13dc28a45ff87e2)) (q (w 0x15c46748278b1a 0x18a2539c9030a5a 0x1222547c6870bba 0x241423b84e714e6) (w 0x7fe48381ff0a26 0x7fa289c6610d59 0x144a0ffc6f7177e 0x89413f4a738d12))) (q (q (w 0x18141218247080e 0x1994315875b0c9a 0x1b9438585d70d26 0x1b94335873695e7) (w 0x2eb61e5873a9683 0x3643bd88710f4d 0x29404640d98006 0x8ac12e47a7833a)) (q (w 0xecc18d8344978f 0x76c17e844a9793 0x2dc2a2814c9797 0x2f3e1d68332979b) (w 0xcca5e8c0cf0675 0x12f45ad4bd39412 0x2a4a5accb590e72 0x1c8a549c307073e)))) (q (q (q (w 0x2f5e2fb8bd58d72 0x2d4e3a48b530e49 0x273c5ecc52313b1 0x2f7637986f517b7) (w 0xd0e1a186cd0699 0x175c37884770c5d 0x2f7e0828364869b 0xaca536c1cb14d9)) (q (w 0x18225f0c3c304ee 0x287c39b4be388da 0x2f9637286d70bb2 0x2f9e16881fd0509) (w 0x206a5f4c0670569 0x20b43c2c49b0f0a 0x20b63b889e49037 0x2d725f5c24106c1))) (q (q (w 0x95a5f6ca1f03be 0xbfc35b4bef8246 0x1c2c295882c97e3 0x2fd6082836297e7) (w 0x10d41f183e512c6 0x2fb45ae8991035a 0x14b44f288ef143e 0x1b6c3678bf30a56)) (q (w 0x26bc4e38b5b0e1a 0xcd43f1878d1006 0x354184852313ba 0x1c44385897b072a) (w 0x1e363858949121e 0x61a3f1caf71765 0x1b1c3024bed80ce 0x1dc42e74bf38dae)))))) (q (q (q (q (q (w 0x279447784df03a6 0x27e45ad852b0a5a 0x26bc38689c70f1a 0xf8c1b0478d8e16) (w 0x2fde082851a93f3 0x126a5fcc1b50869 0xe3c5fc48199032 0x2ff6085836497f7)) (q (w 0x1ada5ffc2290689 0x3fc05f4c0189c2 0x27cc36c89fd067e 0x9724fec6db0d8e) (w 0x3740728017047e 0x29b40a789fd0692 0xf5c3958b5d0396 0x277450f805713e6))) (q (q (w 0x14b429189e511de 0x1c3436d86c70a56 0x1e3446687110e1e 0x1c2c4d789c716b6) (w 0x1e361f1844a829f 0x1f24f9c4b70d6d 0x1e5c3d849fd8f3a 0x1c2c0a789d28f2f)) (q (w 0x287e53283348f63 0xd125adc3e517f5 0x21f44214b5d878e 0x23243ec5f51087) (w 0xd4a601c2f705d2 0xe5c5234c0581e6 0x301e1838bce948f 0x12b25ffc6e917fd)))) (q (q (q (w 0x11dc41386290bba 0x302e02b84869813 0x17da606c3bd0689 0x36c00b48439086) (w 0x4c45a78c0f81c2 0xd82608c05703a2 0xf241a14c138d9e 0x305e1c88a10982b)) (q (w 0x168a58ac3971629 0x30660ce853f0b76 0xd941b182d715d5 0x3241ca833495d7) (w 0x307618383549837 0x307e184838b0669 0x308618d83bb0695 0x126a611ca330869))) (q (q (w 0xe8c4c8481d903a 0x309e2ad8724984b 0x13140354c298e02 0x30b617884449857) (w 0x146c28e84f70b45 0x1b143388736985f 0x1a343144c318d9e 0x15c2454c338dd6)) (q (w 0x30de02b825e986b 0x203a61cc2bb06a1 0x1dec001480f90c6 0x73c0c3477b90e2) (w 0x1bec3a44c3b80be 0x1b143648bc0987b 0xc241cb83389783 0x31061ae825e987f))))) (q (q (q (q (w 0x310e180805504bd 0x1b24123868f0c55 0x50c0c04c458d8a 0x31261398200988f) (w 0x312e10a82730555 0x3136372822b0c09 0x1a6a627c64b0501 0x1462628c5d70bb2)) (q (w 0x982629c0f10b02 0x14b446c8c5580ae 0x1f945d4872498af 0x316e453808c98b3) (w 0x30ca62ec2ff0895 0x316419a4c5f8bae 0x2f1e0278bc698c3 0x4043ae853f0b41))) (q (q (w 0xd841b386db020a 0x5e40934c638dde 0x111c190825307c2 0x4040e483630896) (w 0x2f2c6318245011a 0x15ea631c40d0dde 0x31722bdc57f0942 0x15fe38f857b03a2)) (q (w 0xdb4393828d180d 0x22143fd887b0fc2 0xd4c3f887ed10d6 0x11340bc812701e2) (w 0x23438082fd00a2 0x101c207841112e6 0x256c183857f07c6 0xa1c2a7832d18c6)))) (q (q (q (w 0x1db44dc88bd075a 0x239c38f857b03a2 0x18aa2bfc52d1312 0x15da3f8c2470d32) (w 0x181a4dcc49f094e 0x1ad2303c60d0d92 0x4c2306c4d909a6 0x103c0468c5d80a2)) (q (w 0xbfc306844b0822 0x1040934c638eda 0x11340bc8c630086 0x15fa631c76d05fe) (w 0x164c2e6457f8a56 0x128c50c4c6589ce 0x2e7453685cc9433 0x1dac29189870b26))) (q (q (w 0x236427388ab1306 0x1732633c57f0a5a 0x1a443b58c6994b2 0x1d84367875e98d7) (w 0x1d863b58c6b0ebf 0x1dac3b085bb0895 0x164c586476185fe 0x23844498760961b)) (q (w 0x1d842078c688ec3 0x1dac44988e1161a 0x144055476189ce 0x101c63183e0961b) (w 0x1d840ef844b089a 0xcb43b58c6705fe 0x15fc29682870e3e 0x1d86081808c8aff)))))))) (q (q (q (q (q (q (q (w 0x2baa631c105025d 0x4bc28c81dd0dc2 0x261c02b8593020a 0x22ac4c186ef0a46) (w 0x107420f808c98cf 0x1d6416d8a6c98d7 0x1bb42c9875d0b9a 0x260c291898709ce)) (q (w 0x1202636c76b1156 0x23d2637c45708b2 0x117c2404c71876e 0x102c204808c98e7) (w 0x2a0e3408a8298eb 0x31de25e84b90901 0x13a434a87610a39 0x122460484ad0b6e))) (q (q (w 0x1bc423b882718ee 0x1d8602b812e8d2b 0x3026124834d11d1 0x31e62a0853f0a29) (w 0x31ee1f186810e8d 0x31f60e881df0af5 0x26e445e82ff1821 0x10041f04c7f8af6)) (q (w 0x130c32184ac9903 0x3162641c6b50d6e 0xbfc6414c598df6 0x321626b853f18de) (w 0x31fc3bb84e70b9a 0x31fe38f8c7d0a56 0x2e2a643c24506c1 0x13c59e4b8b98fe)))) (q (q (q (w 0xf8416a8b13070e 0xf8c225844514b2 0x15ac2a185450e8e 0xbfc35a8c830d02) (w 0x224c46e871f065a 0x21d4442888311c2 0x1ddc2a786fb0e4a 0x31fc4778b8b09ce)) (q (w 0x31ca5c5c3ad050e 0x4045a64c7388e6 0x14625a6c36306c2 0x30640974c7f820a) (w 0x13c44c381050a32 0x13be02b898309de 0x13bc22f80c10a15 0x41437a8c35025a))) (q (q (w 0x148c4c4898709ce 0x209402b854f0a56 0x1bec392887b10d6 0x153c46c8991075a) (w 0x13be296857f1716 0x3c44c6861306a9 0x1b0c47c8b690d2a 0x3544c4898700ae)) (q (w 0x14ac29180c10a02 0x253418386f7066a 0x217443387eb09de 0x221443c880b0fda) (w 0x1c9443a88771102 0x22ac46c89910df6 0x15fc5c5897f1306 0x13be2a783ad0a5a))))) (q (q (q (q (w 0x2aec4c5822518ad 0x15c34a898d0c6a 0x14b44c4898711b2 0x260c4bf852b0a46) (w 0x140627789171156 0x122c32185c30eb1 0x1bb42c98057095a 0x26244c388d90ad6)) (q (w 0x117c29585230a5a 0x1bec47c85f51322 0x1c841d786f90d72 0x21e443d883f0e52) (w 0x1bdc434886710d6 0x193c4c1897f0a9e 0x19bc4c5457f8986 0x15fe27789170afe))) (q (q (w 0xdfa309c0ff0a31 0x3c413b835307c6 0x15ac1e08b69095a 0x25fc06080d511f2) (w 0xe1234ac3071306 0x2096032816d167a 0x15ac25682770566 0xebc10188f90ae2)) (q (w 0x25fc19a8aff0712 0x1fac18388ab1306 0x2c544b2886f1016 0x1bdc434886b10f6) (w 0x88c159483f8a9e 0x9dc42ecb3d00ca 0xf0402b84ad0d2a 0x23e446c85710ad6)))) (q (q (q (w 0x2dd441f80d5019e 0x22ac4c1897f0e2e 0x1fb42bf84ef122e 0x2c544b28865110a) (w 0x1bdc434886b10f6 0x217434a4aff8a9e 0x15ac25682770e32 0x22ac4c1897f0ae2)) (q (w 0x2dd406788d900ae 0x1fb42bf84ef122e 0x2c544b28865110a 0x1c941d788f90712) (w 0x21ec57f89910df6 0x140437b886910d6 0x12b234ac94d0a9e 0x15c42b587ed8e32))) (q (q (w 0x1a542958989107e 0x1bec39283af11f2 0x2c544b28aff1322 0x1bdc434886b10f6) (w 0x245c4c1897f0a9e 0x2534280857f09de 0x164c5b6875c8aff 0x1a443af46958dda)) (q (w 0x16ec0f08a5916a2 0x1a2433186b2907f 0x21a602a80aa90bb 0x15f257fc2f90c19) (w 0x1a3435a4b8b82a6 0x225c5b488929833 0x23da62bc0430082 0x11224b4c96914f2)))))) (q (q (q (q (q (w 0x248a644c3b5080e 0x2b846414c8b8a46 0x31f42e6853f0b2a 0x148c296892311a2) (w 0x1c7c48d889b123e 0x122a646c4e70eee 0x11c2647cc6f08e2 0x130c647447188ae)) (q (w 0x31a2647c4e70d6e 0x320c12d853f05b2 0x323c002800b0446 0xbe457f86b5158e) (w 0x25a2563c77709ce 0xe241d783970706 0xc1c3f5833498d3 0x14b444088d51016))) (q (q (w 0xb6c16a8c690e52 0x151429f85cd14b2 0x153c6378c830a86 0x1ddc35b864f0d6a) (w 0x29e44674c6989ce 0x31a406a80cf11ba 0x198c563804100ae 0x2bfc17c84e70d6e)) (q (w 0x31bc6414ac78eee 0x31a633a86b295ff 0x5f2563cac71919 0x1146084c6f80be) (w 0x26e42bd82ff04be 0x13ac53149b98e3e 0x1274252857694c7 0x150c2a283809907)))) (q (q (q (w 0x5f40328b3c991b 0xac2647c545191a 0x2ea458a4b6f96de 0x324629189d49753) (w 0x2b1c4dc4c938a56 0x80c12d49b980ae 0x14ac29688e6992b 0xe0c36d837c992f)) (q (w 0x2b1c4dc8c9686fb 0x1e8642a87a08707 0x9cc14c8c0f02f9 0x3b24dcc13f06fa) (w 0x1745528131016a 0x13a402980ab00be 0x12942be4ac798fa 0x11dc28e449d893a))) (q (q (w 0x1bec39244a58de2 0x25a44bd83af1933 0x147264dc54f162a 0x291a28bc5170da6) (w 0x219c3f581ff01aa 0x21dc44088791016 0x134c2e6451d962a 0x35463044d389ae)) (q (w 0x1a4c3ad4c61875e 0x20c040842a993b 0x13bc1c1857e993f 0x19bc11286068707) (w 0x1e6c43887c08aff 0x328e06081289943 0x1aba650cca100f9 0x97a652c76d0d1a))))) (q (q (q (q (w 0xf044124ca7846e 0x29e413b87190562 0x16242c38a96904b 0x32ae276885c9953) (w 0x32b61d7839711ed 0x181a657c051024d 0x9cc00b4cb18cde 0x12e426186b29967)) (q (w 0x4bc0298c74996b 0x4145cd8443196f 0x320c2958c93192e 0xe0c5ba83cd0e3e) (w 0x2dfe5ba8b7f05e2 0x320e3b58cab18d5 0xccc13182030559 0x202c3fb87eb06da))) (q (q (w 0x2c5443a8881110a 0x25941848701072e 0x260c4bf854f104a 0x80c1574cab9156) (w 0x1fac1b6833304c6 0xc24442880b0fee 0x1c944b288751102 0x1bec1c483c102f6)) (q (w 0x198c64189911956 0x25fc53c88ab0a9e 0x2dfc1c183e31306 0x16e42db86b29907) (w 0x192c04681010356 0x74c02f816d04e2 0x80c46c82b5055a 0xc245238333019e)))) (q (q (q (w 0x22ac4128965072e 0x260c4bf8a790cc6 0x25945d487e48b73 0x22ac2a788250b72) (w 0x260c4bf8a790cc6 0x192c27386b08b73 0x1fac1998203055e 0xc2458a88811016)) (q (w 0xe241e0817b12ca 0xe0c2a786630b72 0x2dfc4c1897f14f2 0x9dc1bf45b99906) (w 0x209619087e58e32 0x29e619083c10fc9 0x2ea635785c30d61 0x320e02b8105167d))) (q (q (w 0x2aea655c0570261 0x16e62dc8cb989de 0x32ee1e687770899 0x25b462d4cbd83b2) (w 0x32fe082851698b7 0x2dfc2dc82f11979 0x219c28086f68b73 0x1bec392887710f2)) (q (w 0x982280c3af0a9e 0x13b40558ba90552 0x105c280899090ef 0x14062dc88f90706) (w 0x16e42bd8c670705 0x2042138b7f8e3e 0x1e0a633c5010106 0x9ac26387d30032))))))) (q (q (q (q (q (q (w 0x190416081350406 0x1d1c61f826303e2 0x220c3f5836d06de 0x2204442880b0fee) (w 0x31ac4c88b1510ea 0xe0c277854f18ce 0x22ac4be88a9093a 0xf8c47c80d5075e)) (q (w 0x1c7c2dc832d07ba 0x14044b287010612 0x6665c852d11b2 0x20c4fd869b10ed) (w 0x4144c344c780a2 0x2c12280c523025e 0x2dfc26347d38dea 0x16e42bd849d1432))) (q (q (w 0xaaa263c3830e3e 0xd6c1428127005a 0x88c0258257048a 0xc841918a8107ba) (w 0x286419684c7169a 0x22ac4bf871f093a 0xe0c2dc87d30032 0x48c111825686b7)) (q (w 0x9145a683671502 0x23641ad8a6d03ba 0x1c7c24e857b0a5a 0x1f4c00c88ab12fe) (w 0x6665c83830b72 0x1c7c2bd832d158d 0x104076812686b7 0xf760068043000a)))) (q (q (q (w 0xf7424e835b18e9 0xd6e196871f18fa 0x3f4245803501d9 0xcb402b8aa50262) (w 0x31f41ad844b0b86 0x25ea1adc71f0af6 0x147462d43dd8a3a 0x131e20584090802)) (q (w 0x131c0f087771771 0x220c1ee8c3d0b02 0x153c64d8875110a 0x1c7c24e8a190af6) (w 0x131e200840d07c6 0x1d7402186db06c5 0x16ec1ee86ef107e 0x1ddc222844b076a))) (q (q (w 0x1c7c24e857b0a9e 0x14b446b43dd898e 0xcea2e1c51d093b 0xebc06a87251496) (w 0xad4101852d119e 0x32342be84c3098a 0x1c7c2a783b50642 0xf7437d835b098e)) (q (w 0xd6e1ad854f0b86 0xf7626184c50561 0x131e2a1853f0eb9 0xd8a41fc6db0eb9) (w 0x239243bc6f5021a 0xd6a563c5230a5a 0xe0c2dc801905e2 0x4e4000826a8033))))) (q (q (q (q (w 0x1e7443987b50fa2 0xb040ca853b00fa 0xdbc3a38c3d0c82 0x22143fb88831746) (w 0xc241cb8b1510ea 0x24b448a808f0df6 0xf8c206840118ea 0x247c44d891d1132)) (q (w 0x94c540835e8003 0x23408081270096 0x1c7c63e82fd05d6 0x5e448d889b123e) (w 0x1c7c63e844b088e 0x62a781530002 0x41adc52d11a1 0x1ddc29589248003))) (q (q (w 0x320422640018002 0xcb41ad8c7d0896 0x15ec3bb80010e3e 0x245c55d80010e3e) (w 0x627783830032 0x664c48b9b1551 0xe0e3ee88550f85 0x66000852b0031)) (q (w 0x1a1440b8873109d 0x2c2460744ef8936 0x6a4288808d16d2 0x139c5bb8a630912) (w 0x4291898700ae 0x2624455898312fe 0x108a2abc5571736 0x1c82211c4250112)))) (q (q (q (w 0xb6c44288751662 0x6a43a484291106 0x1bec2738b770b02 0x1dac1f180011322) (w 0x10962ab801916ea 0x74c0e78b790ef1 0x22ac4c1871f084a 0x2e6c5bb44258032)) (q (w 0x108c3a9852b1312 0x660008019084a 0x4e400187810f6d 0xa1c55d80188847) (w 0x10960298a628033 0x36c07d84fb017d 0x23400b84ad027e 0x9bc1398277167a))) (q (q (w 0xad41568be900ca 0x1c641bf40fb8782 0xad402f80fa8aaf 0xa8c1be40fb8782) (w 0x19d433184ad028a 0x5143f642a38782 0x16e659e837d06fe 0xac406d80e11965)) (q (w 0x1e061e0805f1876 0x1e761e08b6f0305 0x19c032829d0b71 0xf0407d87810f3a) (w 0x16e6139837e81f7 0x25fc00082a301f5 0x2e6a07dc8ab1306 0x2c5207dc0fb0a56)))))) (q (q (q (q (q (w 0x1fac43a8a470a0e 0x223c441880b110a 0x164c4c883fb187a 0x148c4c38b770b02) (w 0x2e6c29589890002 0x3ec151c9650a56 0x1e0617d8b6481f7 0x3ec4bf83c11372)) (q (w 0x2d923cec9831156 0x3ec3ce80a50386 0x29aa07dc9831156 0x1a9c3af479d910a) (w 0x6407d82a28f6b 0x139c2e24019929a 0x14b446c40fb8b26 0x264200cc0190547))) (q (q (w 0x1be437d898918da 0xc1c2b08c610a56 0xa8c4a6801911f2 0x6402b85008033) (w 0x7740828aea8a03 0x14ac2918989130e 0xc8445589830fa6 0x197200cc5010032)) (q (w 0x126c40a8871109a 0x23e42b0851c8937 0x2594280852b1736 0x1afc2fb40198032) (w 0x6600c82a28a03 0x2bb23e8c5db0401 0x22143fb47d3814a 0x1ddc4cf8c108fbb)))) (q (q (q (w 0x1fb61e6844d0a56 0xdbc3fbc80b0ff9 0x1ff658a81331102 0xab23f6c7ed0031) (w 0x193c156481584ea 0x1fb464b426384c6 0x1dfe3bf80028fdb 0x6240bc24705b9)) (q (w 0x23823f6c7ed1976 0x100422148838a5a 0x26e63b68c88910b 0x2794531c7771551) (w 0x6400089b90a56 0x29ae2b08c609373 0x2a060018baf0f55 0x241a3d0c7a100f9))) (q (q (w 0x1bec1838a6b14c6 0x11dc6054aed8a56 0x2bb4531895a9613 0x6400089b90a56) (w 0x11dc31449b98fda 0x22144dc4aed8de2 0x291a442c019076a 0x147440585070fd6)) (q (w 0x1fae0ff88f710de 0x26e63b785930b91 0x1bd40828cb706c5 0x29ac18283071296) (w 0x25c44dc897b0df6 0x14742e1896d12e6 0x14ac29187eb0ac2 0x10343b6844a8a3b))))) (q (q (q (q (w 0x1fae274808c8b87 0x43f688850a39 0x135c5d240198032 0x5a60b48bcc8a3b) (w 0x1a6a3f6c2d5189d 0x116423c469b89b2 0x168626b85a088f3 0x178a2d2c4d70b49)) (q (w 0x11740fd45e388ba 0x168e26b85a283f7 0x93a442cc9313ed 0xb4452e424f808a) (w 0x43e021810e93ef 0x442089c0430225 0xc7458f41118086 0x135e26b87a694bb))) (q (q (w 0x31423d3c4d9176d 0x1ba452744d989b2 0x3de01d80f6949f 0x11d207cc03b01f1) (w 0x113c2334475807e 0x1196227846488cf 0x1a122c5c4cf0b15 0x132c26e468589a2)) (q (w 0x137622984f48997 0x8ea11ec03d0479 0x15c54e423b807a 0x2a761878b0a89eb) (w 0x2e02585c32116bd 0x18d45d84b1f8642 0x29ce3b28a72967b 0x25a25afc66917c1)))) (q (q (q (w 0x77c531496992da 0x2d9637587f094c7 0x7aa588c3211621 0x11745f241eb8de2) (w 0x2b2e56b8aca96df 0x2d62045c08b16cd 0x13442774ad788ae 0x2d661908b9489df)) (q (w 0x2bfa579c6eb15e5 0x129c647460d8c1a 0xe3c3800295ff 0x1f2012c7930049) (w 0x1e6c03e47878f3e 0x1f63d1807c8f27 0x137225ac81f0969 0x217c36144dd9046))) (q (q (w 0x1b0e43086c28f37 0x12d23cfc85b1091 0x20ec01244b590b6 0x1e8e43c87f8804b) (w 0x1b0a3cdc8790f35 0x202c3eb46c390d6 0x1ece43887b28faf 0x1dfa3c9c8710f25)) (q (w 0x21cc5c3477f90e6 0x202e43188128ff3 0x1f2a3d6c8630f59 0x218c42547cb90c6) (w 0x207e42a88529027 0xa3e2c8350f89 0x20d403e4003906a 0x1eee3ff87ba80fb))))))))) (q (q (q (q (q (q (q (q (w 0x5a3e7c7ff0f9d 0x115c00b445d88ba 0x127e24f801688af 0x5a22dc45b002d) (w 0x129c00b445988b2 0x1ffe4c98016894f 0x5a411c91b002d 0x268c00b4835935e)) (q (w 0x212647e80169077 0x5a425c9a7002d 0x24dc00b48539336 0x216e4bf801690ab) (w 0x5a42fc951002d 0x26ac00b486191ba 0x5e4cf801690c7 0x12b2009c0130959))) (q (q (w 0x54256400b8016 0x12b645684ac802b 0x1146266845108e9 0x27da23ac4d508f1) (w 0x11c22c4479808a 0x135645787fe88b3 0x208a256c8b10959 0x233441a47ff9136)) (q (w 0x20d6460883a9047 0x212a41dc8971091 0x22e44294849918a 0x214e45a89969097) (w 0x216a42ac89f10a9 0x228c42f485b9156 0x2186449886090bf 0x5a431c8c910c5)))) (q (q (q (w 0x2140454017917a 0x21ae1e08b588117 0x285a438c3c115fd 0x19541094873881e) (w 0x1dec3c187c71032 0x1f1e018806a8427 0x2c43cc01310a5 0x225e4d9827304ee)) (q (w 0x18c244dc14b094d 0xd4a316c62d0da2 0xc9c1c248ab860e 0x158c37e8818915b) (w 0x22be39487230aaa 0x2bc4046813f06f9 0x22d636a8b0e9163 0xed417482f71161))) (q (q (w 0x22c638b8ad485d3 0x22e638d889b0701 0x2336185830d0f05 0x237602984eb0155) (w 0x23f61948327094d 0x246e19084171635 0x1fba49bc71b0a99 0xc1c4558335140e)) (q (w 0x25fe29788d492a3 0x264e19487e50025 0x155e13985570029 0x95a4cbc2f10885) (w 0x104c046805105e6 0x1b441b283610202 0x9cc10a82410402 0x3c4651499b8642))))) (q (q (q (q (w 0x1a4c2ee864c933f 0x25c3c588369347 0x1c940c885330b16 0x28fc61e84350866) (w 0x21bc4338a8d1442 0x1e924d3c6fb10ca 0x3c409549ab8782 0xaaa4d7c23706aa)) (q (w 0x18a24fbc3c100be 0x245250bc6eb0d26 0x23da56ac38f074a 0x2bfe56a88f1071a) (w 0x19f443cc01510f1 0x1cec39e870d0e1e 0x54009883a961f 0x540098aa69637))) (q (q (w 0x1c34387867d16b3 0x21825b3c73b0e7a 0x1d1a5bac0150026 0x1b7428a4b7f951a) (w 0x2e1e23b86291703 0x2b0e09c8ac301ed 0x2e5600980150ffd 0x1c34387867d0015)) (q (w 0x9aa5d2c73b0e7a 0x19043eac0030faa 0x13e400a845a975f 0x145c28c804709ee) (w 0xc7c06f83469763 0x24f452e8853176f 0x2e945b34bcd87b2 0x2f86067833496cf)))) (q (q (q (w 0x1d1a5b3c96d16cd 0x2c42d4be594fe 0x2152605c0150026 0x303e00a80130016) (w 0x2e52608c0131069 0x247c3388b958016 0xf3c5d28b0e987f 0x19cc39e4b0f9366)) (q (w 0x2d62627c3cf174b 0x1c1c2c14b598016 0x2c009885e98a3 0x4424aac955002a) (w 0x24ec6074c5b816a 0x132c3be88209277 0xfcc1fa87868997 0x208655a84348efb))) (q (q (w 0x208258dc00b1635 0x302a410cc1f07d6 0xf5c39d49839306 0x2fee1f58bfa9817) (w 0xcca43cc00b10f1 0x11a43014c0f956a 0x319e1ff874898c3 0x10d2636c40b15c1)) (q (w 0xfac3a44a7b94f6 0x20861c5882098fb 0x319a640c22d0685 0x1e72633c7070b0a) (w 0x1d12229c45308aa 0x1d22644c4d1099e 0x3e2647c18f0322 0x20bc2c540f99502)))))) (q (q (q (q (q (w 0x19e4372873e9937 0x32ce3b889b69947 0x32de0d883e90869 0x1b8a65cc77f0f91) (w 0x23c265dc45b08ba 0x20b265ec3d507ae 0xc641a3482d8eca 0xf2c1eb88f89983)) (q (w 0x37c07388609987 0x331e0dc8434998b 0xe2c1b74cc9871e 0x1c3c5ba4ccb8612) (w 0x2a9a5bac8e10e1a 0x333e06f8ccd81ce 0x2062668c3190689 0x19ac4844cd3919a))) (q (q (w 0x335e335892699ab 0x19c400a800b1821 0x19c44c149bd937a 0x26f633589bc9823) (w 0x1c34470800b16e9 0x26cc43c48e18e1e 0x2dd62c0874890f3 0x54005801310c5)) (q (w 0x19c26449c39386 0x336e37489e899b3 0x1e1a66ec0650071 0x31b42234cdf8376) (w 0x1bc45c64c6d889a 0x2eb63738bac971b 0x2a5a670c4f70dc5 0x338e4dd89a1117e)))) (q (q (q (w 0x5a672c5d70c09 0x339e48380df01ce 0x23c2674c19306dd 0x1592675c3c9078e) (w 0x1dac4f5481b9036 0xfec3a34ced93be 0xe441cb893299df 0x1ba41178b5c99e3)) (q (w 0xc7c18e8ccc96bb 0x18aa666c3450686 0x33ce37985df0496 0x1d6267ac2f90031) (w 0x13ba67bc6890e26 0x62c1b74cf9857a 0x1c041ce8a7099f7 0x39c06f885299fb))) (q (q (w 0x1a1440f883299ff 0x213c342481f8b16 0x33ec21a484f9566 0xbdc3d24ab387d2) (w 0x33ee2eb8a4e8f4b 0x1d12680c47713a9 0xf8c3af4d038d02 0x341e23d86ac9a0b)) (q (w 0x1e1a684c6cb0c05 0xd2a1fcc3f907ee 0x2c62685c3d301be 0x1ffa686c10b09f2) (w 0xf344884d0f8466 0x1eec40e4d1191e6 0xdb41b7863d0272 0x344e1b780b30f77))))) (q (q (q (q (w 0x345617c83c70899 0x2a9c667831f068d 0x23dc666822d0436 0xe9c1d48931122a) (w 0x1d22666c3890746 0x1d6a667c6fb07e2 0xf2447b46978d2e 0x2a5654a87289a2f)) (q (w 0x139617d84e518d1 0x31a618883130efd 0x3466191832508ad 0xd9268dc27d0401) (w 0x1af43a34d1d8632 0x173c2cb87ea9a3f 0x139c24547eb8b92 0x348e0cc810e9a43))) (q (q (w 0xd12692c03301d1 0x349e110831b0776 0x34a618383f106a5 0x34ae1d083f112a1) (w 0xa02542c3011509 0x3546954d2d83fa 0xca40a183809a57 0x16e619385b89a5f)) (q (w 0x34b219bc211066d 0x13842644d2d85a2 0xb5c16c875a9a63 0x33361c88ccc9a67) (w 0x34d61d183911261 0x34de1f781b30869 0xd0a69cc6c310f5 0x175c3174d3b8452)))) (q (q (q (w 0x89c10b8aa69a7b 0x350625e86069a7f 0x1ce456b86d70c05 0x1c0774ad78cd6) (w 0x2d9c48a40eb81d6 0x1ab4167869a81df 0x17743714b678d6e 0x351607183469a87)) (q (w 0x1c0e3818705152d 0x21da382c2211641 0x146c61786e10352 0x12f42384c2f8a2e) (w 0x1cfc36b86049a8f 0x352e60184449a93 0xd8a6a6c3a70865 0xfc4521483f907e))) (q (q (w 0x8b45534d4f9756 0xaac32482849aa3 0x88c0328d53856a 0xac01b825c9aab) (w 0x9c019825c9aaf 0xfcc1fa8a969ab3 0x357632888189ab7 0x7540e28c751a95)) (q (w 0x6640ce883e9a97 0x14062808332907f 0xccc6afc0cd1199 0x1ae42fa4d618676) (w 0xfb40df8a969ac7 0x3596219843b1a6e 0x1c8c25985511031 0x1bfc3924d678e4a))))))) (q (q (q (q (q (q (w 0x2bd26b5c5511ad3 0x18a411b868117ca 0x29fc1ab4be58c5e 0xc7c5534d6d8e8e) (w 0xe241a24d6f863a 0x245432b89749ae3 0xd5665383549ae7 0x1bfc54b865b05c9)) (q (w 0x1f6439287290dfa 0x194c3914d758f26 0x20741728d778dfa 0x1f646ba85510ab2) (w 0xfb41f7878b0f26 0x1f6616f825e8aa3 0x12126bac3070665 0x5042a64d7980aa))) (q (q (w 0x1d640d4875a8283 0x1d626bdc68d0dd6 0x1c8a6bec5930ed6 0x20fc3d34d639ac6) (w 0x10343778447088a 0x35fe0e8844c907f 0x2eea6c0c6e50e75 0x2b5a5ddcc191af6)) (q (w 0x139c35a4d838dca 0x1b26c3c7771b0b 0x1b60c0817d098a 0x2326c4c63512ed) (w 0xd344b84d8b838a 0x363e17a8be89b1b 0x364634385dd0c55 0x364e34385dd15d9)))) (q (q (q (w 0x1cfa6c5c1d51b15 0x180a6cac5750ce2 0x36662eb8d978dca 0x17e26cdc2090f05) (w 0xcd22fcc3330d7e 0x23343bf8d9d818a 0x2cb26cfc2090422 0x17b46b14b2d8ee2)) (q (w 0x29dc56f8a3f0666 0x1afc37b886f10ce 0xccc2f486f69b43 0x220443d8a771516) (w 0x17ac6d04da38d7e 0xe846d187230bce 0x12f459545eb8d72 0x12245ac805700aa))) (q (q (w 0x11dc6c98481104e 0x25ba6d0c96d0de2 0x1dc46d089710a46 0x17ac4bc842d02a6) (w 0x17ae27385d312ee 0x2b263b286eb1591 0x17ac4b9852b12dd 0x92437983608bd7)) (q (w 0xaf415d861a9b43 0x1e0c4668d9c9b47 0x6bc0db8da30f0e 0x211c5108a77086a) (w 0xe8437b886510de 0x164c37685149b3b 0x369e3e587869b4b 0x4c409681991509))))) (q (q (q (q (w 0x4b26d4c24904be 0x4ba6d5c1310332 0x36742194dad8202 0x1bdc4378a210742) (w 0x36be23b8aae9b3b 0x14ac4b9852312e2 0x25bc24e805712de 0x36c637a8bf4893b)) (q (w 0x148c296897111ae 0xc1c6ce894b07c6 0xcd41048211060a 0x1bdc4378a770676) (w 0xe84452896712d6 0x25dc31a80d50bd6 0x1d6a24ec96f093a 0x11922f5c699081e))) (q (q (w 0x1d0234cc77b101a 0x25ba3a0c3cf05e2 0xeac106833b01aa 0x21bc53b8741122a) (w 0x25ba3bdc49d12ca 0x1dee3bd88d70a5a 0x2d6452c85690b9d 0x2b14343868f0ce2)) (q (w 0x25dc27382ff1b0e 0x158c6ae480d8c6a 0x1e0c5acc7230aaa 0x34435e830b172e) (w 0xebc19d8333018a 0x2e5c4668b589abb 0x35a25acc3af0d7a 0x194440c8d698aaa)))) (q (q (q (w 0x3143c188af0caa 0x8241088b59066a 0x1dec4bc83af1aba 0x21bc4338a77147e) (w 0x1dee452896712d6 0x1a3c52c801912dd 0x229c31a89771b0e 0x173a457c96512da)) (q (w 0x1a3c33f8a590986 0x2b146c388af0d0e 0x25dc273877705fe 0x229c4bc86f70c6a) (w 0x12744b285e512da 0x203437b48af8ef6 0x22bc3ba896d114e 0x127624e89650ef6))) (q (q (w 0x2b4a2f5c6eb0bd5 0x4041b3477b9086 0xbf41758c75011a 0x1274295897285fb) (w 0x1944391436792de 0xcac65d449d8dfa 0xcae009800b095a 0x203627d80b70a99)) (q (w 0x212a195c0150655 0x5422d84591b4a 0xdba256c4ad0026 0x87c56843998732) (w 0x1bb467048a78dd2 0xb5c10048af8e2a 0x1c6c4e1496785a6 0x11dc318496d8e22)))))) (q (q (q (q (q (w 0x1b9c60546318de2 0x2b4635d874494b3 0x2c6a1afcaef06bd 0xc6c5c149019202) (w 0x86422c862e95df 0x2ff258dc5d70456 0x1bec6134b59864a 0xebc1d0898e9707)) (q (w 0x35406488e297fb 0x964050825c9817 0x33861918458984f 0x2d4a6c3c02b08e1) (w 0x9c0974b538b02 0x1c543ae4d9d8256 0x67c0884da58b1e 0x7c415c8a289b67))) (q (q (w 0x10c60df843106da 0x2b4a6dac05504c1 0x190c34d4db7947e 0x36ee1e983429b73) (w 0x103c6dec6910eb5 0x370616982809b7f 0x12146e1c4bf08e1 0x371e1d38ad29b8b)) (q (w 0xe026e4c229165d 0x372e388831b077e 0x31426e6c3bd068d 0xc7456c4c5187f6) (w 0x85c113882295b3 0x374625f86b69b9f 0x13c6e9c22b04c1 0xfcc34187469bab)))) (q (q (q (w 0x2bb454185149baf 0x2ec6d94a8388ee 0x376610287829b67 0x12126edc24906c9) (w 0x2faa242c04f08da 0x88c1304beb8646 0x964014825e9bbb 0x91420e83609bbf)) (q (w 0xc7c06f83489bc3 0x10c02283649bc7 0x85c113845a9bcb 0x1d640d485a09bcf) (w 0x16c0be4de98eb6 0x1adc6dc86b49bd7 0x37b637d87449b73 0x23b446983a311b1))) (q (q (w 0x37c632786ae9bdf 0x37ce1b281a506c1 0x6126b3c49d1acd 0x221a6fac3c10286) (w 0x90c3154db79b6e 0x175c1274df78bbe 0xd413086090596 0x37e600480271ab2)) (q (w 0x1452616c3cf1859 0x104c1b04dfb8dc2 0x2326fec321048a 0x1ce26ffcc7510ee) (w 0x1bd46d94e018cca 0x100419083609b67 0x9243798d3c9c07 0x1b4436286049c0b))))) (q (q (q (q (w 0x22e46e083849c0f 0xca400880070956 0x7e414048b98296 0x168a0fcc403070a) (w 0x5322a3c1a90a8e 0xe0405584c902ce 0xa414d8295053e 0xa602e8007006e)) (q (w 0x271c00a80131045 0x144089812e80bb 0x292c39441138102 0xa7e6118af48537) (w 0xe12264c6690e71 0x89c1a44c2384ee 0xb2c1274dc181ca 0x9bc1bf4e0984c2))) (q (q (w 0x383616984289c17 0x17256bc3cb15ad 0x208a02ec9c70016 0x61c0c080650286) (w 0x87440a49c78782 0x11d60238474902b 0x35ba3e3c4c10f8d 0x1c644b64d6f8636)) (q (w 0x247e48f8b9492db 0x313a50bc5dd142d 0x1c4c4d14b958ee6 0x313e3398cd69347) (w 0x3442662c0e31989 0x19ac6cc4cd799d6 0x2d6637a8b5899d7 0x30fa045c0810115)))) (q (q (q (w 0xf343d24c3f8ce6 0x34463368c608f4b 0x342a707c5d718c1 0xc9c68d4d0b863e) (w 0x38463728b2e9a37 0x35f25fbc6f517ed 0x1bbc6f04d7d8dda 0x36fe3b68dbe9bc3)) (q (w 0x205245cc71b1171 0x1da457948158cce 0x306e1848c1a95e7 0x363a6a4c6e51a91) (w 0xe746144d8f8cea 0x2bae6f28aea9853 0x35522abc3270aad 0x113c34c4d558012))) (q (q (w 0x134e26987ea8d33 0x352a3f5c4cf1951 0x1bc45414ca9879a 0x10be21785509507) (w 0x22e22a8c5e11a35 0x1bd45da48b9801a 0x266e007899a976b 0x24da684c6dd1a11)) (q (w 0x1a1c3264937828a 0x270a68dc2770cc6 0x38326a5c6750cc6 0x3122706c3850352) (w 0x312619385df042a 0x270a650cca10381 0x3732709c66d0cbe 0x129c38e4dcd81c6)))))))) (q (q (q (q (q (q (q (w 0x109a38eccbb0952 0x37cc1b0820105a6 0xccc6af8d669c2b 0xe8c5038a3f0676) (w 0x35861d18d609abf 0x385e4f583f112b9 0x3741de81d3188d 0x184e27c8612988f)) (q (w 0xe0270cc6610e71 0x387638d8e1b828a 0x255a70fc26f0555 0x255a710c8d50a5a) (w 0x197c3024e238a56 0x22b638c88ac9c4b 0x25fa713c2ff0899 0x25fe0ec895b03a2))) (q (q (w 0x1134223830316a1 0x100c13d837e9c53 0x38b6711895a9c57 0x38be3a482c70e89) (w 0x1cf2718c0650569 0x1ddc7164e338cc2 0x60a716c2ff089a 0xd43034e35828a)) (q (w 0x197c34486b29c6f 0x284c43d8ad29c73 0x38f65128b3c9c77 0x1aba4bfc97f1c59) (w 0x36fa716c6b50976 0x100c1be4e3f8db6 0x1b7436586049c83 0x1c6c47e8b6a9c87)))) (q (q (q (w 0x23325b5c3c1028a 0xc6c1a34e4581a2 0x28fc5cb83349c8f 0xfec1a84e49940e) (w 0x1ce4261873a9c97 0x3240da8b169c9b 0x19f433480149c9f 0xb6c154864c9ca3)) (q (w 0x684435842912ce 0x2de42f088ad0e32 0x19c02f801515e2 0x245b583c1064e) (w 0x160a154c273001e 0x1e0462545838df6 0x394e09f85e1801e 0x2f4e37b830717a5))) (q (q (w 0x155a624c2431891 0x2dac1e080670552 0x2532154c00f0012 0x85415945578746) (w 0x39561e082730552 0x2dac72a8e511a95 0x1d2272ac00f0012 0x28c45468d2918a6)) (q (w 0x395e35f835098a7 0x261272cc4c30305 0x21ec5eb4e5b8002 0x39763f38a13144a) (w 0x22b272fc0e30685 0x9cc15480151ca6 0xf04007800916d6 0xaa4729837c915b))))) (q (q (q (q (w 0x288a5b5c3c104e6 0x4fc72c4e53956a 0x1f4c10a85e10566 0x9cc1548b6b1896) (w 0xaa645683c1001e 0x17863c086750561 0xe9c6a68a4115a5 0x23409f806c915b)) (q (w 0x1b6154800f0012 0x2dae6f98dfd0119 0x2b62548c2371521 0x15b400a4c4b8dce) (w 0x18d45064e598aea 0x17fc5208baa9cc3 0x220e44189b29cc7 0x1e4631a87911679))) (q (q (w 0x1e424d9ce3d0fcd 0x289c2fb4e3d841a 0x399653b8bb2944f 0x295a733c6ed1109) (w 0xfc41a84e698452 0xb8c54b4e6b860e 0x2b9602b8ae49cdb 0x1ce2737c3a31755)) (q (w 0x34946604e718d8a 0x334637383cb19a2 0xd0a692c30f1c95 0x88c7184e4b8442) (w 0x39ce2c587449c63 0x18ca73ac6571419 0x8bc61046339702 0xefc1a34b818dd2)))) (q (q (q (w 0x331e1d08cc69cef 0x1cf273cc3e51991 0xd9273dc573078a 0x2b944414e7d81fa) (w 0x2b961148e109107 0x305273fc3d71a89 0x3941a14c1581c6 0x19407081869d03)) (q (w 0x1b9c0718cc09d07 0x3916722833a9d0b 0x36ce1b08db306bd 0x1ca20fcc1f90701) (w 0x1940c24e878ac6 0x28a2745c0e71d13 0x89c7404a2983de 0x3a3e0e889969d1b))) (q (q (w 0x1142748c3ab1445 0xc845fa4e939016 0xf942194bf58dea 0x3a161eb8e849d2b) (w 0x10d274bc38d1d29 0xc841b24e998716 0x3a661f58e989d37 0x24aa607cc0f0875)) (q (w 0x120274ecc4f0cde 0x13dc49b4e9f89ce 0x1c6468d4ea18ad6 0x31641994d1b8bba) (w 0x28c054825e98b3 0x3a8e23b8bc08147 0x23e2612cc2513e1 0x2ff65fe890d0746)))))) (q (q (q (q (q (w 0x2d144c783ad122d 0xf7401981869d4b 0x542753c0670556 0x5460be81870a8a) (w 0x3aa649683ad13e1 0x3aae0d481a50a31 0x26322abc55712c1 0x27fa756c9ed0746)) (q (w 0x220c04649ff9106 0x21ce4418872811b 0x21aa578c88315e1 0x220c59d486b9106) (w 0x29b64418a6c9677 0x2b825b7c88316dd 0x220c5754ae19106 0x1e06441878095d7))) (q (q (w 0x2d425a6c8831699 0x220c5bc4b519106 0x31ae4418c6a96f3 0x31d23e9c8830fa5) (w 0x220c00a4c759106 0xba644182e8802b 0x266a5d8c8831761 0x220c601499b9106)) (q (w 0x264e44189929807 0x2a009c8830025 0x220c636400b9106 0x2a164418a8498db) (w 0x362a6c1c8831b05 0x220c6d44d8b9106 0x30be4418c2e9b53 0x32a25ddc8831775)))) (q (q (q (w 0x220c6ff4ca99106 0xcae441832a9bff 0xbf2256c8830959 0x220c72a42fd9106) (w 0x38a64418e289cab 0x2b5a728c8831ca1 0x220c2f04ad79106 0xaa644182a88bc3)) (q (w 0x2daa036c88300d9 0x220c72c4b6b9106 0x396619480169107 0x240c38583d91571) (w 0x18aa757c9d11242 0xf8c3ae4eb18d1a 0x3ad62b688789d67 0x240a75bc73b0cd2))) (q (q (w 0xd7a75cc9cb0ae6 0x2bea75dc043008a 0x1a44046483f907e 0x10c023851a95f7) (w 0x19c427086ac9d7b 0x3b063b28b409d7f 0x317a608c6611821 0x1ab2761c9c908ee)) (q (w 0x11c3d34ec58d1a 0x3b1e24086b70d5a 0xcca761cec3139d 0x139c7624e5d9cba) (w 0x2d861908b609d93 0x2122765c6771639 0x3b3600980150016 0x4c0058015002d))))) (q (q (q (q (w 0x4c00a884a9d9f 0x15bc7654ed18016 0xc946704ecb8dca 0x3b4e27c86e299c3) (w 0x24da76ac3c50701 0x9140464ed78b32 0x9246708d3c9db3 0x3b763b2873a9db7)) (q (w 0x9243178ddf19c1 0xe5447c4ddf8dbe 0xe2c4b74edf92ca 0xe2c5534ee1930a) (w 0x26141d189d0954f 0x3b961c589789dc7 0x23da4bfc97f11e9 0x3b7e76f83a10716))) (q (q (w 0x2592772cee5131d 0xcb47728cf10746 0x3b9620b8b7099e3 0x3b9e38587670eb1) (w 0x2362774c5990eb9 0x28fc64c4b4b9696 0x3bb631d8cf89dd7 0x1ac2777c2df0d61)) (q (w 0x1ac22dec6af0b7a 0xcc12b4ef19b86 0x12c6ce812d0fa6 0x35643e981269de7) (w 0x9241af83651bbe 0x16843b14ef58096 0x3be60e781309def 0x10c277dc0530119)))) (q (q (q (w 0x14c77c41b38366 0x934080808c8863 0x3794635836106c6 0x3bf604181e89df3) (w 0x2d3259cc2411671 0x21da77fcde518d6 0x18ba780c08d18d6 0x11ec762424b8496)) (q (w 0x3c0e62f866b19d6 0x2a635680a90d5d 0xbee17d81cf0849 0x12b2212ca8513f5) (w 0xf0c39c44ad8016 0x21c643889369e0b 0x20d24d1c2771345 0x3c1e0058013002a))) (q (q (w 0x232784c0b101b1 0x40c77d4f0b839e 0x2182786c12b0262 0x11a43044f0f8026) (w 0x1b941128b329e23 0x33760708cdc9667 0x4b2789c3e30869 0x16643ac4f1581fe)) (q (w 0x7240464f178e2a 0x1c5c6974f1983b6 0x1c542cc87629e37 0x210e42187229e3b) (w 0xbf612482fd04bd 0x23278fc3030d6d 0x1c4c64e4f218b3e 0x3ba638a8ee8993b))))))) (q (q (q (q (q (q (w 0x2c9a791c05f02a1 0x13ac60c4f258202 0x3ca6124835e9e4f 0x3bd469e8ce106c9) (w 0x1d947814d3d8492 0x3c0e0e781289deb 0x2a024c0e10092 0x1c5400a4f2b8aea)) (q (w 0x547874f2d8e26 0x1840c34f0f8016 0x2ae61e78ab880c3 0x3b6a0d9c0b10365) (w 0x1d725e3c249178e 0x3c865e58edb9e42 0x92a797c143017d 0x85c70a424b8bbe))) (q (q (w 0x385612483190bbe 0xcea674cce91a25 0x3844294d138742 0x3844314f3181b6) (w 0x2ad45d94f3381b6 0x38bc2778744956b 0x39de3738e769c5f 0x34d669a8cf1128d)) (q (w 0x2442553caa710a9 0x2d565aa8931071a 0x2d144a383a71221 0x3cd60328852968b) (w 0x1e1a722ce450665 0x27e279bc1af036e 0xb7c1998433060a 0x15c591825f0406)))) (q (q (q (w 0x21524fcc2490de6 0xd9c4ba4f3981c2 0x3740728cba9e77 0x3cfe0db878a9e7b) (w 0x109c22e82db0c55 0xd241df8217044e 0xd846f286e71982 0x347407e83191be6)) (q (w 0x5f27a0c6f30492 0x23c20a8c1510342 0xe944794f438742 0x3d1e76f89309e8b) (w 0x2327a4c6711275 0x3d2e006814318de 0x10ea77dc0411df5 0x14ac4e44f4d85c6))) (q (q (w 0x3cae2b68f2a9e9f 0x3d46372866b0e7d 0xad2782c7111e09 0x15b47674f538f02) (w 0x5a7abc6611eab 0x31f27acc233043e 0xa2c2fb4c7d8e0e 0x3aec76c835e8bef)) (q (w 0x3c2e0e18f0a9db3 0x1447814f5b824e 0x3a640d984329e07 0x21bc3ee8a2106de) (w 0xc241f5870710ca 0x3d6a0d9c01f0716 0x212a7adc04b01c2 0x214a7aec217044e))))) (q (q (q (q (w 0x5a7afc217044e 0x1f2411d4f6181b6 0x3847b04f638efe 0x3d965428dd49ec3) (w 0x10cc04b82e11941 0x89c00b4f67886a 0xe844824f69842e 0x3bf42134f6b927e)) (q (w 0x1e0412b4efd8336 0x2ad474c4f6d842a 0x3dbe4b68b3a956b 0x3dc63708ce117ed) (w 0x10d27b9c6c30ff5 0x28843a48f758b5e 0x3dde432886f151a 0x23346eb85850f0d))) (q (q (w 0xcec00d86bd1742 0x1ef45038161066a 0x2004401808f151a 0x10542098435011a) (w 0x6e1d081b907c6 0x2baa0b0c4b10d31 0x414096812b013e 0x13467044b18dea)) (q (w 0x1b9c1df83448f7b 0x3d1e1c78f4699c3 0x30bc25887bd0259 0xe023dec6f5020a) (w 0xeec49545478a8e 0x307c0d98bb29ef3 0x273a0d9c86f14ee 0x149c4ec4f7b8a56)))) (q (q (q (w 0x3dfe07284589efb 0x4146174f8181ba 0x3e0e2758488985f 0x19327c2c3c31221) (w 0x1ae45134f878bb2 0x149c4eb4a278d7a 0x3f406d812c9f13 0x3aec74d84269f17)) (q (w 0x10c0228085010e 0x3846d58f649f1b 0x15c7c58b3915f2 0x2c0c07084589ecb) (w 0x3e3e08287bd185e 0x15c7c58f651f12 0x2e43714f659f1a 0x98424580ed0bfa))) (q (q (w 0x2bac3e980a71baa 0x4bc190871117ea 0x37522fec057020a 0x3dc4122851909ae) (w 0x4bc1b1835f0dc2 0x3bf27c8c057020a 0x4bc7c68f910bfa 0x1ef45678057020a)) (q (w 0x4bc0538aea8bfb 0x11b457c8d1901fa 0x15c59c8489090e 0x17f423a8f891f27) (w 0x22122fecf8d1eca 0x3d9602b8f8b1f1e 0x3a6e74d8efd06bd 0x18d437b8a870c39)))))) (q (q (q (q (q (w 0x11cc543cf7b0ba6 0x3a6c11b85fd185e 0x3d940828057025e 0x1874749877c9dfb) (w 0xd845a68237011e 0xd9c21a832107c6 0x266448281b30372 0x149c7b589b5116e)) (q (w 0x219443788471442 0x3df42e986351562 0x17f47b28efd1f1a 0x3a4e293893e8bfb) (w 0x22122fecefd0bfa 0x2a1412f4efd8dea 0x17f677e85fc9ecb 0x3dae3de80db1f1d))) (q (q (w 0xd942398237150d 0x2b3c4428105185e 0x17f437286c50d9a 0x2c0c77984588bfb) (w 0x4146178b591e52 0x3e3444282490de6 0x17f62fe8f7d8de6 0x9243798b1b1645)) (q (w 0x3e3e29589849f13 0x6c7c845fd8bfa 0x156c4108acf12de 0x26c448189d1150e) (w 0x14ac49e88b3132a 0x6b474d82371ef6 0x3042398057025e 0x1ef46178f6b1f1a)))) (q (q (q (w 0x17f444286f5020a 0x17f65458ab08037 0x6a543c6810c55 0x1bd47b5401b9efa) (w 0x6e00d8f8e9d37 0xcea74dce9b1109 0x10d44018a0714de 0x25cc5fa83e30fa6)) (q (w 0x15c09781ad1042 0x272c44280d5020a 0x3a6c48383a1117a 0x6e00d89411312) (w 0x29be06e80fd0259 0x1ef46178b031efd 0x6c5378885020a 0x11b402284568037))) (q (q (w 0x121c56584f51672 0x3bf400d404594de 0x8c466e401b80ae 0x83419d47bd88da) (w 0x30be29589e494df 0x6e00d89d30036 0x3376185830d01b1 0x252a74dc4f91e5d)) (q (w 0x3c1277ec3f107d6 0x66c2144f2f8cf2 0x3a6e07f8e9a9ed7 0x3a6a7bec31b1ced) (w 0x8b44294e9b8652 0xec01e83569eff 0x3e5e5218c989f2b 0x3e5a7ccc0d51445))))) (q (q (q (q (w 0x3cf473b4f978752 0x3a6a73bc31b0e22 0x1b546fd4e9b81b6 0x1ef602687bc9bf7) (w 0x151a744c0e11d11 0x129458c851d0dc2 0x160434086328a8f 0x8dc35e8ba10e8e)) (q (w 0x18ce378835706a6 0x212258cc2c506a1 0xd2a5d0c21f0466 0x3c43194f3d845a) (w 0x2a345188477094a 0x3e6e01b84868c67 0x3e760df82e30871 0xe8406a8e530869))) (q (q (w 0x2d2610d8b489f3f 0xaec15e8d1f06a1 0x8c45af800a9a3f 0x328c2b6857500ca) (w 0x4a651c711078a 0x3e8619481431846 0x4a7d1c661187d 0x5f40c080670ada)) (q (w 0xe1413b826f1ed6 0x36c19481431a5e 0x21e27d2c711078a 0x1ce42b68fa78cc2) (w 0x37327d4c73b1c9a 0xca451c4dcd8636 0x349453f87489473 0x3946404fab8e0e)))) (q (q (q (w 0x3eb60d0814c9903 0x1c0a7d7c3d91749 0x28c43ce8e6b0472 0x13cc07b4239860e) (w 0x11b43034fb189e2 0x24ac1c889149f67 0x6e42ad8f969f6b 0x6e41d484349f6f)) (q (w 0x314e1f88c529f73 0x3eb61bf8fad0709 0x2a3461e85810c65 0x3ef61f88fbb9002) (w 0x3da7dfc6b90e8d 0x86442f4fc18f5a 0x3f161738e1e9f87 0x37407f80570259))) (q (q (w 0x3f2600d8e229f8f 0x32527e1c22b1f85 0x10cc6ba823705be 0x28c45108a771cd6) (w 0x32561f8886510de 0x133e26884cf0e95 0x8644988e9b10a9 0x35127e5c2290456)) (q (w 0x1b9c73f4d458dce 0x214c7af8e809cff 0xcda740cad9157e 0x1e646294fcd81ae) (w 0x14ec5614799860e 0xdbc63387490166 0x28c43ee8a8d1a52 0xe2c383830707e2)))))))))) (q (q (q (q (q (w 0x2b0e2eb8dc88a77 0x10e404682df1c3d 0x12409481ad0386 0x14025822300ca) (w 0x12672a88531e62 0x328c5458ab11399 0x39540248853100a 0xe7c64a40498e3e)) (q (w 0x314e10c88528387 0x21e42ec8e11189a 0x3d443358d950ada 0x70c55889cd0dca) (w 0x151c4e780491242 0x24f402b898507e2 0x3a22024ce9b0e22 0x11ac43c81450ada))) (q (q (w 0x88c032803916be 0x1c7c72a88531e62 0x119c25a41c380ae 0x1d243c587031022) (w 0x16bc2d885b305c2 0x82c1068291051e 0x35d469b84350866 0x70c490839f1f3a)) (q (w 0x29f450388011112 0x22ac3f787f31462 0x22cc74d804901e2 0x3f241f889b1132a) (w 0x14ac49e8885130a 0xb7c52d8faa8093 0x3a6474a82030b5e 0x14ec3f088011766)))) (q (q (q (w 0x1244b78ee10387 0x3f241f881151206 0x24f402b8527130a 0x6240f440498a56) (w 0x96c3d580a501ee 0x7bc06081290efe 0x3c40578203003e 0x281c6948d751446)) (q (w 0x200440182371462 0x6e41d08cc7053e 0x2961f8811502a6 0xe241e281c312dd) (w 0x24f405289030092 0xfc44ca88b3022a 0x15c29389851f92 0x2ac44e740498a56))) (q (q (w 0x160427a8633139a 0x2a346928749046e 0x33247bb88011462 0xefc481896f0e0e) (w 0x2a7c740838907ae 0x26141f888850092 0x1267e4871f0a56 0x2152052c04b0259)) (q (w 0x397a0e1ce9b0552 0xc1c535428f8442 0x259c0d084288523 0x1b2413985b9070a) (w 0x30f2233c6c70d9a 0x22045468a211eea 0x36ac04644b590ea 0x30f229dc0e30862))))) (q (q (q (q (w 0x16a42d8854794f6 0x1bec1f884b50e4a 0x24f41478920896b 0x12d41c483a3074e) (w 0xfc44e88fb71206 0x1242958957130a 0x2ac44af40498036 0x367c722428f9b26)) (q (w 0x7fa25ac9fd0f0e 0x6742d145b3945a 0x204631a8bd28f57 0x296e1c48e471999) (w 0x298253dc22710c5 0x370400b4c679c76 0xefc18d8ad9157e 0x17643328c4c9947))) (q (q (w 0x20145598f66989b 0x36563f08a130fba 0x2a426cfcabf002d 0x12c130825d05be) (w 0x3741a44a91844e 0x38ee00b8dc9863e 0x3e9415487bd002d 0xe841cf8907124a)) (q (w 0x86400b47bd9312 0x19942ec8c4d0c0a 0x3d442b685751d9e 0x1b9438883c51d36) (w 0x3b405680f69c8f 0x96c79b822b0f5a 0x10cc11b82df0576 0x4a451888051cd6)))) (q (q (q (w 0x6b40d787e11426 0x34ac7cf833501e2 0x2214723890701aa 0x26dc08a87bd0a46) (w 0x272c4c483f11176 0x15c4ad8307065a 0x5142b68184815b 0x2d7c01c846b1d9e)) (q (w 0x3d8400b822300ca 0xf1402b8fa50552 0x10d40c68f668073 0x284c51888051156) (w 0xe7c1068d750fc2 0x54c01c89250f5b 0xfc445d89b7022a 0x1244c4801b12b6))) (q (w 0x7ae0f589e08073 0x39ac37b82370c6a 0x1f845038a3110ce 0xe8419a80f1110a) (w 0xe448380d51a56 0x272c4c480ad13be 0x12400d895b060e 0x73))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,995364242830393397),(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,435807185773713844138603446325),(13,1144037463540818073),(18,129659803073003585993244677),(20,22838394147670992534588661047346903572227323732101),(28,628950012780069943908995424309),(34,7305734911436862324868),(36,9371954901324368175201),(46,1144042962843959422),(48,66498484090639526938181777),(54,465521978473571079637641101456),(62,14942214005766452543494),(69,9224218816401005355167),(70,95668115996806),(78,9445764393419662459025),(81,14027112593),(82,84122707067013),(84,140753462198417),(108,1703885825068828578298268649308164),(117,98966516727957),(119,633901773675207329298510200876),(123,10256777031044749778962),(124,1744450650320982405170890815881220),(125,1153061707440685271),(135,819742003801809042),(136,963857191877664914),(137,7896026206651068596369),(160,75566055071195379098968221),(167,139105066270805),(168,472949921383446610264605212812),(176,32946327948270095409659908),(180,121506639339669),(217,7646782886665987351421507783270406),(225,532370740816387577713446125620),(243,1008911880453062808),(245,8265109710211296051296),(252,5071181815188910778404036479852698),(253,1053968771944571045),(255,25234210844),(265,1393944955634238029669111417706056277599240196),(284,309054892041311503551920894333289334871327381810970630),(285,1324087980348203042),(286,1324114368627269666),(293,1108012515215204515),(295,1035927981531652258),(305,6936768500367971164203),(327,13873010007551729508406),(328,4612235504314862706717),(333,1391681011582730300),(335,19647332235249081842450464),(337,105563317510208),(340,102815948365981),(372,58337570675921678262050950),(381,95118293147793),(382,74357461171357091722494086),(405,5071211541165355067697820354396340),(411,11363649242107861958661),(417,103366241058964),(422,127008962699430),(426,11437774034004821295126),(429,94568201232428),(431,104465886920854),(435,837725059920863261),(446,855787295844155546),(449,2498849),(460,777463219196379063835288641562),(494,8154384221869138354346),(508,119686534117683002794442758),(529,1825580282690812405835944039596036),(530,1040432129840840838),(535,517249968874847473924858459855352206852102),(536,86321931649169),(552,21878194247),(553,227057338966066),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(562,1459212463857246212),(563,5152338687982150283564415062409379),(568,125358017388676),(570,15436792007),(572,126456052408487),(578,125908041646213),(589,269902968788186869195566759980),(590,1711436585059000380),(591,923326993851793540),(594,127008492937366),(595,986377388634980484),(596,1058434982672908420),(598,9408893443614365548630),(600,968374537145229460),(602,419244659132234346855631746457575073382406),(611,9445881518899032973502),(612,77380587633871627247648941),(613,32039854998555396720312336),(615,210015244378174),(617,77380661308244733168189574),(618,89070240825423),(619,1004400035360940166),(620,1144045712361414830),(622,15052948535398095282194),(626,1153052360249286801),(631,33551602663466231138893870),(634,125906229444761),(640,881506399244266231986502672420),(649,1153060608801595600),(651,122060220711062),(654,139653010940059),(669,6678505067339951702150),(675,38388006882157006946795552),(680,1058448727910678691),(683,9298023804337721360437),(701,138553499295900),(703,15369535661),(705,14093884498192760496190),(709,12913153249393756520478),(720,1008928926708973726),(721,1144037465621479582),(722,1144036915530088606),(729,5755676919062046441500),(732,9224227824150619988131),(734,1071986468787577008),(736,3121467),(737,1148524020133920928),(752,61964385010237664622903430),(753,1053968771944571042),(757,9445881521098727104687),(763,881444743769184418680585674788),(764,881506399096678750456002289700),(766,28253675621),(767,11806488200064943972400),(771,129757741613220),(774,1153043015273152688),(777,1108007568553484435),(790,130857387475110),(792,130857387614374),(793,124830114270889839400828983),(834,1648378493627318318),(842,9445881507353757991062),(843,77380661420849021597499567),(844,25390246427773483714920452),(845,1144045712696983726),(865,1896082519909613618),(897,2576170576490284032236265043787782),(898,139100369076397),(910,42208100642531449852036821725117202564),(926,1153060608667254972),(928,1139534413736288409),(943,1153061708313116862),(944,10738671766),(957,2576175537318417996189787459264548),(958,119688341966159519812812806),(959,14499438098204019703812),(960,97318390186118),(961,14647012050793696116740),(962,14794766178158820032578),(963,14610172612439680614406),(964,15089733908562725355524),(965,15089787958356128956422),(966,1153027619291398207),(967,93394131665626430660116500),(968,59380540940324),(969,14351918195407746891782),(970,3449173),(971,3547417),(972,8377244297791917118959540488298549),(973,1878068121400131634),(974,1860053722890649650),(975,3481959),(976,14794640053176776130566),(977,3416379),(978,8707732492637753811089),(979,1076457628526428294),(980,3186967),(981,1144037465621479585),(982,137490028554197458259995164181161608151046),(984,16980598910),(985,3186971),(986,9445881505704087896241),(989,234973840395912376422046390803157348393671558875545618),(991,3547421),(994,3318049),(995,108312365498509),(997,3252519),(999,3350823),(1000,8449410519962276364451),(1001,105015240040582),(1002,2150098839976533167854894152990724),(1003,3547437),(1004,11141185585),(1006,3383611),(1009,257522057164172485525500239908),(1010,8670825501939333480621),(1013,2576128491667288936085706539925510),(1014,131403183644834),(1016,1148553160413692079),(1018,3547447),(1019,3547451),(1020,14499618272979467206722),(1022,3144083010451462239192467322085426),(1023,774708206148550700),(1028,468410099401359392),(1029,3252551),(1030,9224371956933029175443),(1031,3252549),(1032,3800484175735572308004),(1033,3252585),(1034,8671001142324062691491),(1035,8781690615065086386346),(1036,14610298737421724516418),(1037,2150173130585465956269840052797468),(1038,15053020595190753755202),(1039,2251609940124814520603068091187230),(1040,4685765761137155244052),(1041,1144003375592931454),(1042,8670825501939333521581),(1043,1108009218089869510),(1046,141304223744096),(1050,1026909785281298532),(1052,3514721),(1053,729668911339962396),(1055,77380661420819881385189510),(1056,3449189),(1057,309521886043808464729033637924),(1059,3383655),(1060,1035916984536039526),(1061,963859390498111574),(1063,1346637318593495086),(1065,89070240825428),(1066,810737003167514676),(1069,864780198695960640),(1070,9445881512850846253229),(1071,819744202422255670),(1072,729666712316706840),(1073,1134996176338190460),(1076,936845490254913676),(1077,75564763632451740893315206),(1078,3121463),(1080,36890519250726862565056394988616843398),(1081,9408875411621857665158),(1083,968378385771675807),(1084,128657491853396),(1086,14056905430107817787460),(1089,1139539363417579677),(1090,1835222),(1099,8043699253277296517204),(1101,8080516166485946712196),(1107,125906699329699),(1109,1396149973036736534),(1110,38388006913682204338290733),(1111,9408938480160462266546),(1112,9408708775686597656730),(1114,1112493574183149722),(1116,986391685037916307),(1126,14647012061241271173124),(1134,792721505616273548),(1136,1139548708125474840),(1150,986391134744920196),(1152,1053962173263609884),(1165,1148520721598988442),(1167,1053962173263740972),(1179,8191345281055680061597),(1181,1053962173263806516),(1192,2287666511357753344020),(1194,1053962173263822902),(1203,8338788606713825362083),(1204,8634089657920746111004),(1206,138002401026172),(1215,869298094389772316),(1217,1053962173263904832),(1225,65893984296366659362726035),(1227,869299194305028256),(1229,842273747243393177),(1231,720660062145798165),(1233,9408902456312050704557),(1235,513166913346747199381035958508466068635654),(1237,71333523232275341860118673),(1239,93697912953314442981335090),(1241,1391671665398423588),(1244,9408852908468738728096),(1246,1139541013557887076),(1249,1135035763589218428),(1251,5152276789468475225108085965226110),(1273,1153051260737855664),(1274,14362091604),(1275,56523776100114064710279313),(1276,792374720953973707284515618869),(1277,127005875372168),(1278,14462598659850004201478),(1279,1013405584475791494),(1280,584365431650461100515561529484),(1281,23575861470594266571079686),(1282,140753462198445),(1283,3416373),(1284,3088693),(1285,3121256),(1286,563017030879215676),(1287,563009334029066299),(1288,1711436585125773371),(1289,3449141),(1290,1445688469426184228),(1291,140203505017030),(1292,138554237493404),(1293,76171071419354801100914844),(1294,2150158270771006118228631549427716),(1295,468407350152544276),(1296,3547457),(1297,1387141674270367764),(1298,3481957),(1299,37178453918299658996064292),(1300,12961311711839042777250506621497425924),(1301,1697892797807722528),(1302,1697892797807820832),(1303,1153051262348337297),(1304,3383607),(1305,2629943),(1306,1445689568937787430),(1307,13171470721769148268582),(1308,75566940623001157109244051),(1309,9445746397716004733073),(1310,1099004215307944084),(1311,3416445),(1312,3121473),(1313,1715907196317302816),(1314,584378427639960483573290868876),(1315,1387177408666705940),(1316,3514709),(1317,3121461),(1318,11141324945),(1319,125909249466541),(1320,517282373208643998530327267998798855946285),(1321,140753327890608),(1322,3375208),(1323,12953370788),(1324,9445872513898734067869),(1325,9002826340875064844349),(1326,139100369035427),(1327,11363649245956354228269),(1328,11363757354887399489581),(1329,123709823656089),(1330,2531432),(1331,1711498165360762940),(1332,1153027620230914201),(1333,4612235504314728464413),(1334,1013405584475758726),(1335,11363649245956354187284),(1336,14020088513048594579485),(1337,140204713009360),(1338,37783433309914493360767026),(1339,3547445),(1340,8670825501389309190301),(1341,9297974255402750197884),(1342,3449143),(1343,3137847),(1344,10293580449398241935364),(1345,115460939186890867376906362),(1346,11879563398),(1347,1108012517094113391),(1348,1108016365720871078),(1349,3449209),(1350,3383679),(1351,135255702692038),(1352,448180540541034610750822735922),(1353,38385793097221178323738662),(1354,37782916774043986845630496),(1355,2150158270771006118235229424582662),(1356,14093884496543291498551),(1357,140753461969089),(1358,1396185707433091094),(1359,134702322122836),(1360,115457101795688694222929959),(1361,140753462198465),(1362,1013416029299327112),(1363,56221692169610204904169533),(1364,140752589652128),(1365,95668115996756),(1366,1603338098971279396),(1367,15101116552),(1368,25233776741),(1369,792376530320781445275872280607),(1370,4685765761137155276832),(1371,1031421083302281352),(1372,9445872513899338145965),(1373,11878793260),(1374,869294245496012936),(1375,1098981675319369875),(1376,1139516820744978580),(1377,1139544861647347893),(1378,129757473153200),(1379,14362542165),(1380,140204712976574),(1381,125357614235780),(1382,9445872513900344737965),(1383,15301640289),(1384,1720444884026638419),(1385,14020097521898190503981),(1386,837764093053476893),(1387,9445872510600803262645),(1388,134153036538019),(1389,8412526042313049309316),(1390,12080390196),(1391,3416421),(1392,106114751643782),(1393,12544200348022021185556),(1394,139103590695093),(1395,106115154436232),(1396,106115154436246),(1397,9076622340864248823952),(1398,130857387704535),(1399,9224227823600461521050),(1400,869299743993495686),(1401,9408979017505716347073),(1402,1396149973036736550),(1403,11400556267445663858724),(1404,729663413110751364),(1405,1148549307223376006),(1406,1387138925356941332),(1407,837764099160416317),(1408,90169080807468),(1409,135252212474006),(1410,117660629770304),(1411,792729752691826824),(1412,127008023019673),(1413,102816619552918),(1414,7674638256168789745804),(1415,77380587606836832525197396),(1416,7010609527556194648214),(1417,16040452232),(1418,1711436584052023349),(1419,19647258416743740181053460),(1420,11437481259347111985199),(1421,9076838541684244783250),(1422,9445881522748867313884),(1423,9224218816401341014189),(1424,1139510223473844388),(1425,127005875273864),(1426,9445872513900344877253),(1427,1148518522240098454),(1428,12148121736),(1429,633893310308972270357711093904),(1430,139103322112173),(1431,1139544861513105572),(1432,130855843790957),(1433,139103590695085),(1434,73751411787513495148585108),(1435,1099008066954502340),(1436,125906363637896),(1437,619026846056096037842839535750),(1438,1603340847884836900),(1439,1013396238090027144),(1440,1153060609606852828),(1441,15369347208),(1442,1135006073687121981),(1443,11745411208),(1444,71333560175307484032245923),(1445,9298023787845046935576),(1446,74355948493304302486552710),(1447,11812495496),(1448,1148524020670529670),(1449,67402300479527328521109564),(1450,837768498280669245),(1451,1153060607928541337),(1452,118209782268051),(1453,11806208973589176360985),(1454,1031430429688086701),(1455,9335110950025413558412),(1456,1148553157460549782),(1457,77380587633871626241007773),(1458,140203236540591),(1459,9445877009802719969488),(1460,8301741982433502462088),(1461,74355837812839861101658246),(1462,1130538761300140182),(1463,9445872506202757030113),(1464,9445881521098324631742),(1465,9408979025751650787518),(1466,1720497661725851710),(1467,123709958095008),(1468,1148522920890466438),(1469,9298167914030587977789),(1470,9297996750854388424749),(1471,1860056473280561214),(1472,1031427131153162388),(1473,14020097521897922068509),(1474,94905178138069340432818202),(1475,1108016365720813783),(1476,1099008066819752099),(1477,1135028616763637789),(1478,1040453574143393942),(1479,968378385771675798),(1480,105015173046408),(1481,75564800543959785789448349),(1482,139102986444973),(1483,1711436584052031539),(1484,9335178535359395365037),(1485,725165861937872960),(1486,140754602819759),(1487,141304223498324),(1488,8486533697737938059366),(1489,94905362591999278646181930),(1490,1153060607593250989),(1491,13134581738870691110980),(1492,1071986468787560624),(1493,1711437685778645052),(1494,9445872513898734166197),(1495,2251510887994791519974630409420804),(1496,74357571982443518782259332),(1497,1387144423317872676),(1498,1040449725516931225),(1499,1098981675319402643),(1500,1153045214564450449),(1501,77380661420840771300737158),(1502,1148553160413692087),(1503,10469777436),(1504,134705678172343),(1505,1099008067222937796),(1506,134156191047876),(1507,1108012517295579315),(1508,1098984424501321892),(1509,1153027620230865041),(1510,76473560880942321618288692),(1511,11363757328498919055396),(1512,11363577188362316185625),(1513,468407350286786596),(1514,1711436585126092860),(1515,940942028867007175288410308644),(1516,126458199326805),(1517,15436791910),(1518,16577388646),(1519,9076766458802244731033),(1520,11363577188362316300313),(1521,1099004218327728261),(1522,4990044759108075060881991611637813),(1523,128655344099495),(1524,71334187369106840803901597),(1525,135252682399907),(1526,66498484090646673965162644),(1527,6494001601654664929431),(1528,140753327751361),(1529,138004548853924),(1530,968378386040152217),(1531,968389381894627481),(1532,11806208975238779346969),(1533,11806488200064876650521),(1534,1135012669683114037),(1535,125906699329714),(1536,140753327726768),(1537,869292046472691846),(1538,11437373172956055093273),(1539,11363757329598632009764),(1540,8523364136589212811288),(1541,83566440718357),(1542,9002853380618328506525),(1543,19647258416744840498020384),(1544,1139541012483932224),(1545,1130507972357013670),(1546,869294244891959449),(1547,1711436585125814331),(1548,1153061707843240112),(1549,1387141124380139545),(1550,1396146124611698710),(1551,1387144423317872660),(1552,9002853380617992962196),(1553,75566534542408513138040986),(1554,9372081002112122069045),(1555,11141415057),(1556,1711436584387567645),(1557,995381289220677764),(1558,1153060605781328045),(1559,139653010145365),(1560,1153060609405452493),(1561,140203236540614),(1562,13960249497),(1563,11812520089),(1564,11437260579116744581167),(1565,66497856833785376866992273),(1566,1720444885033271358),(1567,1139541013557887020),(1568,860288145954103432),(1569,1360017),(1570,16443564207),(1571,68010194762987969937875091),(1572,127006143783075),(1573,139100838863011),(1574,139103993372805),(1575,139104126533676),(1576,14093884482798926389303),(1577,1031415034176110676),(1578,11812503705),(1579,1013391289078743064),(1580,38388006873147058308923428),(1581,963857191877664917),(1582,87971199090833),(1583,140203236565190),(1584,1099008066820260045),(1585,968374535937269896),(1586,1153061707440644256),(1587,38388006913679454955257901),(1588,14499438109751106387972),(1589,1148522920622030982),(1590,9445602263833748177030),(1591,56825896815999337094086801),(1592,7121294495598011400220),(1593,13959225413),(1594,869299743725060230),(1595,14832738502),(1596,1108007019066613958),(1597,1720506462113882234),(1598,1720444882952659003),(1599,9076798001593969991833),(1600,846776247359053957),(1601,1013428125940555929),(1602,1153044114986107073),(1603,1107989974220161199),(1604,210015244730447),(1605,117659287593004),(1606,8154447273364238590130),(1607,1720444884831445023),(1608,123159664394325),(1609,15034138709),(1610,113946276585059739545034805),(1611,15033630805),(1612,1711437685778513980),(1613,14462679751585358856222),(1614,9445881518899972595902),(1615,1144019321196298385),(1616,1947304454500553425822304321011718),(1617,76473561110642398577500256),(1618,1148547662855282864),(1619,11812274215),(1620,77378373722802569438535814),(1621,10738671764),(1622,837755300986986549),(1623,720660063086346385),(1624,125907236135076),(1625,141304223498319),(1626,1153052361323290800),(1627,11806208974139200626713),(1628,10883876259756947587076),(1629,619044377583409274917980520580),(1630,1139514621720625180),(1631,999917328065290393),(1632,1098981675453816980),(1633,1139514621720789020),(1634,815240603533221912),(1635,11806353092076257058845),(1636,11806353092076257107997),(1637,94905178138070439944429594),(1638,1098980572048924733),(1639,14093884498192558989367),(1640,76471679358095995268432018),(1641,2150158270771006118239079124484100),(1642,1139541008322428956),(1643,869298635421351964),(1644,71334740861516989100040349),(1645,1135041808419487844),(1646,1703885830812074789711195846787076),(1647,980472087565787576298069237766),(1648,1139513522210095268),(1649,564532698138107373520033136656),(1650,1099008066954502308),(1651,8264956585624875040796),(1652,28683330126454147512456834814838543505086860197911),(1653,139103724937412),(1654,1157550457016320096),(1655,14093884496544365240375),(1656,1135012671696379957),(1657,130857387352227),(1658,477897147109416773485173669941),(1659,1153061708850094302),(1660,33551602663466231138893873),(1661,127008962420909),(1662,1711436583582261277),(1663,815240603533221972),(1664,1040454672580345942),(1665,1720506457818873950),(1666,1153061708313116735),(1667,1153052362329874629),(1668,129757741736132),(1669,9002826354621578190995),(1670,127008022913171),(1671,69217681669002059599462444),(1672,134155788370125),(1673,11363487112520337170452),(1674,1153027619627049120),(1675,7121294495048188510236),(1676,887309743919513732),(1677,129208119943341),(1678,1107986125795147926),(1679,115463853326514027334344751),(1680,15101100168),(1681,819743653069250706),(1682,1396185707433091110),(1683,134152969429165),(1684,11437553318590417379350),(1685,38386531012021222826549270),(1686,128654404575399),(1687,9224227824150619857043),(1688,1062970472097415308),(1689,9445881521099733590183),(1690,9298023806544730660925),(1691,11806353092076122857503),(1692,1715938534814793778),(1693,125906699329684),(1694,74357461333486678307946630),(1695,837769047567384634),(1696,1062975420973555876),(1697,75566940623006105717063858),(1698,9334899277544727748761),(1699,125359158239364),(1700,9335115476717939425444),(1701,1135037412856406140),(1702,11806479192865823391789),(1703,38388006945207401595723808),(1704,56221729112648395598741562),(1705,465521676315952699018382164108),(1706,56826376503412194704334981),(1707,13221806213),(1708,11141292165),(1709,21103644591356310488466182758950109190),(1710,63144577091456966753701091441725644806),(1711,4649875535349871093515808937756015044008812550),(1712,8052879221495280078494403244793862),(1713,940942028867007175288410374204),(1714,3568263527607189239452275158109090302256349190),(1715,8032775075259351700320075597234236),(1716,1711436583984922653),(1717,1711436584387829820),(1718,38387896273748508990029846),(1719,99517815881786),(1720,1098977826827436093),(1721,8412553061708635938874),(1722,1387141674270367780),(1723,1711436585058664493),(1724,114362498449553),(1725,1153061709118496927),(1726,1148555359906701527),(1727,9445602263833278390425),(1728,9445872513899338367164),(1729,140754468774076),(1730,140753462108336),(1731,125358017388681),(1732,1035930175923855418),(1733,869290396399935622),(1734,8523427188634202849338),(1735,923341289315139741),(1736,135255702692006),(1737,15772475607),(1738,28226610847091563164929716848638708675310220673030),(1739,1139540463466594500),(1740,1139540463600836804),(1741,982954919004746136508650536964),(1742,87971199107205),(1743,604182445953955005702612222048),(1744,127006345191602),(1745,13208337187768711389231),(1746,9445881518899301408958),(1747,10883930309550351187974),(1748,8523220004908194398342),(1749,87421443276936),(1750,824246703410585736),(1751,127008694263944),(1752,968378385771675801),(1753,7010587004609114628248),(1754,11812503697),(1755,14130777986340447813677),(1756,9445877006502439813294),(1757,815246651317002388),(1758,9445881521099733713071),(1759,1148555360443310255),(1760,1098977826827346053),(1761,130307430326404),(1762,8744783626015865897092),(1763,14020097521898190544941),(1764,1098977825887821971),(1765,1139515171880214682),(1766,1098981125563588761),(1767,1144013822228578430),(1768,1153035867575066800),(1769,125905893654661),(1770,15369371781),(1771,14093884496543895527471),(1772,982944340424173133789904551940),(1773,1108012514208530582),(1774,96768634192005),(1775,1108012514208538800),(1776,140200014921903),(1777,1098977825887854739),(1778,135252212596871),(1779,950359038251647110),(1780,633902378359595186578265948374),(1781,56825417187140972093513861),(1782,1720444885033402462),(1783,9298023803244316696600),(1784,140753461706861),(1785,1107986125593821343),(1786,66497819940297229112336524),(1787,135255904018595),(1788,9003042532351494234245),(1789,122060220711091),(1790,135252481073327),(1791,64986884071755370049175686),(1792,77380587633871627247984828),(1793,1107991623756079270),(1794,127008962560183),(1795,135805525598372),(1796,8486322020858803273864),(1797,75564874335441879278411949),(1798,42208060020751284890425981485664583834),(1799,1099008066954502349),(1800,139103590695076),(1801,1135037413594972284),(1802,628947897418140034792131305635),(1803,9371972910221762240575),(1804,9445872513900345123004),(1805,75565944255605904046964893),(1806,8080529691580627828893),(1807,56826413396900891879309452),(1808,12215058486),(1809,12214607926),(1810,1099007517064446116),(1811,140750441906336),(1812,9445881489759759761542),(1813,75566534564927061634728111),(1814,140753461944496),(1815,7748194942241065255946335701008450),(1816,8707709976289488380037),(1817,1153060608600146108),(1818,66499000599488434414002316),(1819,1062975417147891845),(1820,9445881512852255801520),(1821,604182445695624027477013200992),(1822,486445391383273517),(1823,1148553157863170223),(1824,7121289991997915218074),(1825,129757741736100),(1826,983017480915942727563134345222),(1828,15385147558008749203476),(1829,103366241132692),(1830,9445872513900344877244),(1831,19647258416743740181028889),(1832,1139541012483776675),(1833,1445688469426184212),(1835,1396170314471628838),(1836,8264983616569360810080),(1837,995401079154278453),(1838,309517654655852327595355291684),(1840,4612235516962468044860),(1841,38388006945207401595723824),(1842,1950094376739184676),(1843,17114783968),(1844,125907034874022),(1845,11437553318590417379366),(1846,144294678971646624732516993322805295824902),(1847,14020097521898660306997),(1848,9445872513900546457788),(1849,7748747065010334141907482415120414),(1850,4612235514763310235693),(1851,626472017819162099410455961734),(1852,11806353092076055748637),(1853,9445872506202488266909),(1854,9076622340864584392851),(1855,1139510223473713305),(1856,1098981675319369812),(1857,66497856833787026402910341),(1858,1139511323186667673),(1859,14020088505351476314141),(1861,66497856869822970247463045),(1862,103366240968837),(1863,7121298999746791448729),(1864,11363442076524667445268),(1865,117659824562228),(1866,11806208974139200823344),(1867,11806208973589176516653),(1868,11806488200064876847136),(1869,968376734759198867),(1870,1067479014090506284),(1871,15101116612),(1872,8302034752697527656605),(1873,134705678311607),(1874,1135012670756855861),(1875,507612242114560930430376452229),(1876,9372080991117005791285),(1877,1108003719927554207),(1878,9298194946623871098933),(1879,77380661326206349078790172),(1880,1148553160413692070),(1881,9445881521099733975103),(1882,9335106465119564177492),(1883,42540427933790804667901243040780755028),(1884,1139532208202743836),(1885,12752183431),(1886,135254360342663),(1887,140754468847821),(1888,1148557009979482332),(1889,1148543805906665556),(1890,1153061708178972880),(1891,9445795929613713809566),(1892,1153061708178972897),(1893,9445881522747860590797),(1894,1053968771273293926),(1895,1053965472738410592),(1896,1053962173935091798),(1897,75566940623001156840734867),(1898,76473782318448895560229018),(1899,77077138554231572078747805),(1900,855784545118765200),(1901,5192928283521803664847668568522886),(1902,9408979025752925896892),(1903,864793393506000949),(1904,864793388674162741),(1905,1135012664851275829),(1906,77380661420837475383206071),(1907,9408979023553500029150),(1908,9445881518898898723006),(1909,1878070871991222332),(1910,33551713343930673396203569),(1911,130857723101233),(1912,8781677114163218219140),(1913,7047403917817899171973),(1914,140204712976613),(1915,5172633493308538213648956292317342),(1916,77078097838949006170071184),(1917,95668116070537),(1918,837769594772398143),(1919,9408947463717465038992),(1920,77076953924640905016508550),(1921,707149264204234897),(1922,9445872510601272975533),(1923,1053967671761666148),(1924,1703885825068828591810717000187908),(1925,783714856385847430),(1926,7932883666001468752006),(1927,1053962173263577112),(1928,1099004218328064164),(1929,1441256888481579040),(1930,968358042457497736),(1931,9445881518900173824215),(1932,869290396399902854),(1933,9408695264887715373203),(1934,9408947493956786774206),(1935,1153051260939149457),(1936,42540468498610615622445620510328037510),(1937,3813553571473073569255707299168401),(1938,1148518522240098457),(1939,1153061707842977937),(1940,127006345191574),(1941,1139539363417530501),(1942,140204578537635),(1943,9445872510600803213485),(1944,729669461565677652),(1945,9297888682611179692156),(1946,6383303118964600709204),(1947,119686534126683053747314694),(1948,54407639334887458893611060),(1949,1026922973514604573),(1950,73751411787513495148462213),(1951,1012658528587207463445446500358),(1952,628950013038324358743785152660),(1953,6346382558636177530924),(1954,6641530463815530348589),(1955,58035302341031319535329309),(1956,9335119983066211582004),(1957,3813556047655863219273580453986451),(1958,11806208974138261110801),(1959,14362091606),(1961,71333560112247742191992966),(1962,76473192175779617627676768),(1963,76473302856244059884986464),(1964,8449617691592382103648),(1965,6420174086915128082565),(1966,963869837133758550),(1967,99516876472404),(1968,8264871014483444801632),(1969,163424407381511107640194809860),(1970,91270069420166),(1971,435577381976939552254095751695084300730374),(1972,1008905833407463520),(1973,9371810785588483047585),(1974,6383321136662450339974),(1975,4138077081123561902506967917707388),(1976,968374537212338308),(1977,1418700959408341042),(1980,9298010296295671955500),(1981,15435874401),(1982,139100771754132),(1983,6678500568138974904404),(1984,896315842521931925),(1985,13288743048),(1986,9334903784443023360044),(1987,9224444023324234522794),(1988,1040457420286083208),(1989,824245053740441736),(1990,1144049558168723591),(1991,12885696576),(1992,74357387483463838990540934),(1993,9076829517443700564102),(1994,170428463505415),(1995,38388006873149807691825181),(1996,11363577188362450542621),(1997,108862725226629),(1999,25692072022793869227982877),(2000,619035913626977496358974627987),(2001,139104127500332),(2003,1139541012484030548),(2004,77380587633871624093278292),(2005,4685896367176019271718),(2006,619035913036677177452637946002),(2007,1153060607593128093),(2008,10256772556582583205911),(2009,129757741351045),(2010,9297996777242667491372),(2011,4686035998006323953693),(2012,11806479210458210877469),(2013,97024820388179792345153591),(2014,97024820388179792345178167),(2015,1720444884026679358),(2016,14647102120587623063570),(2017,1031424381300129846),(2018,6936818041063988297868),(2019,118209647943827),(2021,69218936016069475806167092),(2022,11363649259700249575429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6236866b0c0d 0x17642b685750655 0x2cbc6a48bf31c0e 0x2fa3dec6e50cd6) (w 0x117407f86130a3a 0x381c36e86df0bb6 0x304056866b165e 0x36546ba83350406)) (q (w 0x22f445d89b7022a 0x54c383830707e2 0x1ef2056c38b0dca 0x2b449283d9044a) (w 0x25cc196895b110a 0x6b40bf40ad9312 0x15b4400851d086a 0x1b7476787990a2a))) (q (q (w 0x11ac01880350ba2 0x2c246c98acb17ca 0x18d44f08d010de2 0x1c1c1f880ad13be) (w 0x325444285230dee 0xe44b9838b00ae 0x272c4c4801b12b6 0x18540f540ad8092)) (q (w 0x2a347358747046e 0xcd407887e11462 0x2b448380d51a56 0xe2c64a86f7110a) (w 0x15c01c89730e0e 0x6c4ad83f1060e 0xe602489cb1312 0xd0a056c6e71945)))) (q (q (q (w 0xf5c55f817f9ed2 0x3a520f5c6e701c6 0x8dc16f83511466 0xc3c11484f504c2) (w 0x2b646cf451d80ae 0x10cc14585f48ba3 0x288456f8ba309fe 0x21bc43387dd0f3a)) (q (w 0x174c31a86f710ca 0x277c383847713c2 0x17441ea89250a3a 0x7ac483838f1522) (w 0xfc40568973061e 0x2b2c44286e712b6 0x241c1c78a910a3a 0x25cc187805703d6))) (q (q (w 0xfc401c8941015a 0x272c4c4801b12b6 0x392c5bd40398092 0x323c65040ad8712) (w 0x7ae21a8097057a 0x6346478a7f1a51 0x14761f884351ece 0x28c45468aa11cd5)) (q (w 0x141c64c45d187e2 0x1f8443a8a230f33 0x27842e886f68f7b 0xb142c08633134e) (w 0x2a347358c3d0e8e 0x26dc1d187bd1462 0x148c37d83f11176 0x2b4071890694ff))))) (q (q (q (q (w 0xd5a056c9e30752 0x28c454689e11542 0x10d437b88011f7a 0xadc0d680f1134e) (w 0x38c29d8131025a 0xfc445e88bb136e 0xb7c5a74a918df6 0x37407285ff002e)) (q (w 0x6b444081311442 0x241c2b08f971932 0x29fc4a080ad1522 0xfc4291888500ae) (w 0x1d1a056c9e31396 0x2a343ce8e6b0c2e 0x185e18383f11462 0x39ac3a38237150d))) (q (q (w 0x29fe1f88a31151a 0x262400d80ad12b5 0x269a00dc0490072 0x30f46eb86f70a1e) (w 0x2a342e886171156 0xe8c37d83f11462 0x25c15d8a288073 0x126219843515ea)) (q (w 0x6c4e9801b185d 0x37407288228037 0x143e29589d2815b 0x185e07282330685) (w 0x7c45580af0091 0x35dc7368d648093 0x195c14d4a299a6e 0x38c6dd429b94c2)))) (q (q (q (w 0x14bc64b88e2950f 0x272a550c01b1523 0x6c5508b2f992e 0x2f9600d8c969543) (w 0x1cfa617c52f1395 0x1812651c5750cfa 0x15b471a4d018bb2 0x19a413b82ac9a57)) (q (w 0x2d7c03284a89a93 0xaa445e8ecf1f42 0xf147d44b5f8e22 0x154c6694d658e22) (w 0x334e5038e49066a 0x3e5a279c4f30f39 0x35dc6694dbb8ac2 0x35dc7364cd3947e))) (q (q (w 0x2d8e3888b629c6b 0x1ac2723c6770e7d 0x89c4304e558d02 0x19c439e4e5f842e) (w 0xf5c56c8cc49cdb 0xb5434d4e898dce 0x113c2fd89a09ea3 0xc6438249a188aa)) (q (w 0x1cec38880ee9eeb 0x3dde26182b481df 0x95a7cbc47712b1 0x391a7cecdf3150a) (w 0xb545224e478aea 0xf761ee84c5196a 0xd0c65ac2a91989 0x3ea607388629f4b)))))) (q (q (q (q (q (w 0x3a8e31a8ea311d5 0xc845c9810d16d9 0x2cc63408b3096db 0x42e27c810b0a31) (w 0x23425c9c66f0d6d 0xe9c6668a5b196a 0x117252dc3a9119e 0x2e0452780e701be)) (q (w 0xaf46b64ccd8552 0x8bc1a24d6d8576 0x10b45f24fbd8776 0xc6c6704be58e86) (w 0x2b647d4890c99c3 0x378e4868de30686 0x220c72882750565 0x2e22159c1770ada))) (q (q (w 0xa2c3914883843e 0x1bec3d18a3f1746 0x2afc36283629713 0x532728c31901fa) (w 0xdfc08081fd094e 0x3941b183610702 0xd0c36286c701c6 0x394475d8319068a)) (q (w 0x85c11387fe9f53 0xeec4684fc98442 0xefc7bc4fcf91ae 0x9c01a8d209ef3) (w 0x4145f5884a9fa3 0x89c41d4fd386c6 0x3f5e02b8d209fab 0x2fd47ecc52313b5)))) (q (q (q (w 0x3f7605b83869fb7 0x17d27efc5530e49 0x211c420861d18e6 0x174c5d5887510f6) (w 0x2342ca810a98e7 0x349c02780550e3a 0x31cc32b88d11652 0x1d0c11b8241048a)) (q (w 0x139c37a871f0632 0x2a1472f82588e3b 0x1bd418c8df316b2 0x2d6431a871c96b3) (w 0x15845a9810a8e3b 0x33147e888cf01d2 0x1c7447482290692 0x1bd47c68b590482))) (q (q (w 0x1d0c2168a5b158e 0x1c7637d831917ca 0x2a1404682db0d69 0x296e7c683611be6) (w 0x2d4e3358b6f1c21 0x109c04184e714b5 0x1dc45ac8c5b1efa 0x37cc1b283611f1a)) (q (w 0x296e37983190492 0x2a1a538c3a914e1 0x24244938a878442 0x31ce23a8aae98b7) (w 0x116a72fc2e3086d 0x3e3458180e501ba 0x1bd408284b117ee 0x1b443264fe18632))))) (q (q (q (q (w 0x11d402b8aae9fc7 0x397a7f3c60f1fcb 0x2f9272fc3a5036e 0x2c0c7c04fe99fce) (w 0x1bd408284b11fc2 0x193c59e4f818632 0x3fb61148ce09fd7 0x1b5c2ef8dc11975)) (q (w 0x40477d4fef8d92 0x3fc6536812b0262 0x2f947f2cf811fc9 0x7027f9c42d0e86) (w 0x36c79c407380e6 0x4bc1228a6c9e73 0x3fde081812e9feb 0xb2c7fcca8514da))) (q (q (w 0x3fee02b825d04c2 0x370c23884a316cd 0x348423a8ffb044e 0x15c2738aaf0ee2) (w 0x355e7048d569ffb 0x3f225a9c77116a5 0x2a1c47a4e09957e 0x2e1a7ffca711226)) (q (w 0x371c7ff4b878de2 0x38c0984fff8df6 0x1a3c046500183a6 0x10dc12387d8a007) (w 0x11d221bc1ad14da 0x15c557812d020a 0x401602b8da88fb3 0x2d4a803c56f0e6d)))) (q (q (q (w 0x36d404650098452 0x4f405f4db5950a 0x91412c4107820e 0x1a6a09eca851b6a) (w 0x402e35a86b70cc2 0x402a806cb2508e1 0x122805c24504a2 0x1c64009500f831a)) (q (w 0x8c4664fa19f42 0x25b470d89c2a023 0x404e38d8d2e9c37 0x604032814310a9) (w 0x60a80ac2a9030e 0x405e1be826f13fe 0x115622784550be9 0xdb480cc1f30479))) (q (q (w 0x337e0d88cdea037 0x24ea0c8c1911941 0x15cc5b1501d8ad2 0x3934334901ca03f) (w 0xda43888f0501de 0xe9448f501d9222 0x393433285691202 0x2402332c7390e76)) (q (w 0x408e33490218ad2 0x40962b983d90e79 0x1cf4813c56f11c1 0x40a61ea86731732) (w 0x1984815c5691e1d 0xefc39c873b1c9a 0x15a4783502d8e22 0x1ce439d8e4d0cc2))))))) (q (q (q (q (q (q (w 0x407c7a2901ca05f 0x19244aa4f458712 0x1cec39c8e4d0a8a 0x1c4418d8dcb06fe) (w 0x1cf280ec3e31dfa 0x2402818c56f0cfa 0x1ce2819c70d0e1e 0x40c4819873b2046)) (q (w 0x1992811c38915fe 0x19961c48711203e 0x1f263fc87c90479 0x4a2f1c6450bc5) (w 0x39347ae86610ad2 0xefc67087390e76 0x40de3398f04a06b 0x19e633c8b6f1665))) (q (q (w 0x2f7a81cc5310b15 0x19543904bdf8dea 0x15c449d503b8aba 0x3024563503da02a) (w 0x9244ec4c0991d6 0x30245fa903f86c2 0x4106291832117ba 0x233c46882211f49)) (q (w 0x39447e44fa591a6 0x3ce481e50439f52 0x74c70e899b14f2 0x3e9482188f31222) (w 0x2a1c7da499b8642 0x34d446b903d91ee 0x410e21683891336 0x40027e7cfcf11a5)))) (q (q (q (w 0x349c478500180ae 0x411662d86e91b9a 0x10b41c8903d1a69 0x10cc15e89a6a07b) (w 0x28845f285a70a46 0x2194546874710de 0x37443149a78df6 0x3de4624834301ca)) (q (w 0x35d2624c92b0442 0x34a421a8a23201e 0x21bc5188a2114ee 0x404419a4f7990ca) (w 0x434046500f9c8a 0x15bc815410d8086 0x2c8455f8d50a023 0xc3419a4a5d94ba))) (q (q (w 0x391a063c0c71643 0x3a0c42f4d518dca 0x33822dccd2f0b72 0x3e12704c6e71c12) (w 0x14412b4e47877e 0x3e162eb8b329d07 0x384a815ce891ef9 0x19cc6a54e138cd6)) (q (w 0x411e1e38e4a9a97 0x3a72625c3cb1895 0x1bcc1254e9d8bca 0x32763758c9c8497) (w 0x3c5a5b0c6ef16c1 0x1bb478e4f178dda 0x3b2e3b38eca9e3b 0x220a69ac42d1a69))))) (q (q (q (q (w 0x169c54848838dd2 0x42e37a810a9523 0x3cba79cc0e31e71 0x76c6574f2f8dca) (w 0x3a2e1e98e8a995f 0x2f1a764c76b1d91 0x1c4476a4bc78daa 0x41263858edc9dab)) (q (w 0x2d227d0c3c11f41 0x54c7a34b498776 0x412e02a8f829e8f 0x3522561c6e51585) (w 0xf146954d498786 0x328e1ec8ca29a57 0x2ee27dec6e91f79 0xc940834bb983ba))) (q (q (w 0x38a63b68e28820f 0x377a56bc6e515ad 0x1bcc77c4ddf8daa 0x3e0078f6c9df3) (w 0xaca7adc0051eb5 0xefc70442b387b2 0x37e61158df89edb 0x393a4e3c2a9138d)) (q (w 0x37945b54e4f8742 0x3bce0028ef296d7 0x39da70ac6f31c29 0xf047a54e778dce) (w 0xa6e1d6829a9e97 0x2db27d5c3fb1f55 0xf0480a4b6d8dea 0x40a63b89028a02b)))) (q (q (q (w 0x40ba816c7712059 0x3cbc332502f8ee2 0x40f61d4903c8ccb 0x3e727c8c6f51f21) (w 0x1b447f74f9d9bca 0x3c863768f208da3 0x403a7f7c2492015 0xf042dc500b889e)) (q (w 0xa604080288b73 0x38d2514c3a71451 0x12ec39e4e35874e 0x10b47a3500f8972) (w 0x3ef618d8fbc9e8f 0x3bfa826c77315ad 0xc845b54eff8dde 0x34f63798d3c96d7))) (q (q (w 0x40b2814c6e72051 0x1b94332502d8dce 0x40f61d3903c8ccb 0x11217ec6f305f9) (w 0x1284014404580ae 0x334e1d68cd28053 0x12271ac2e11c69 0x25c0c840498662)) (q (w 0x29720c8c4350866 0x2bfc7a383190dce 0xcc60a98389071e 0x24fc4a281050949) (w 0xf141e188f094bb 0x3541d08a22a09f 0x1c1c80d8d24a0a3 0x3946b7501b861e)))))) (q (q (q (q (q (w 0x8841ea87050686 0xe947a388d7122a 0x1af41a94705871e 0x23ca6b7c18d191e) (w 0x2b6441d4edf9dbe 0x1b9437389429e8f 0xf1418d8d44a0a7 0x34fe69f8342a0ab)) (q (w 0x38c18f8fc90685 0x35bc6504d459a8a 0x25dc6c68974a0af 0xc846d8903e9b1b) (w 0x3dd4696835ea07f 0xcc05b84a89eeb 0xd141a38ad91d76 0xdfc6e586e71eea))) (q (q (w 0x3dd638883bf0636 0x217a6edc6f31bb5 0x23b282cc18700ca 0x57a82dc9db020a) (w 0x4ec069850b003a 0x13c453a831318d2 0x1a1424c863f0b16 0x27f441987b910ae)) (q (w 0x17fc15e87a100fa 0x1efc3ca87470e92 0x220443d8a8d1442 0x29c40d781b710ea) (w 0x169c1d48dbb0ac2 0x216200ec6fb17ca 0x190480d86850f9e 0x34945d18747058a)))) (q (q (q (w 0xc3c51887dd151a 0x2e8c2788f7281a7 0x1264320863f0b16 0x57e3a387490d0a) (w 0x223c3fa87f72035 0x20dc42c87cd02be 0x6bc170878b00fa 0x200472f84350866)) (q (w 0x7d4361415f81a6 0x1ebc3e68fb1047a 0x235a0fac7a100fa 0xfac7e78a711336) (w 0x269c32b8a3f07c6 0x18d437b8a0d10ce 0x1bec46f889117ca 0x2b1c43b813c8c7f))) (q (q (w 0x8a438e83e31d76 0x235a38ec3190dd2 0xea41c883a71f4a 0x1c74474863f0712) (w 0xf430e463f91da 0x3e047f4403f807e 0x11238ec743085a 0x18fa022c7d91fa2)) (q (w 0x2d64563471d8e3a 0x23ac3798f8d0492 0xd223d7c743085a 0x212a3dcc0e50466) (w 0x1a0467984591fc2 0x3947e983e30e8e 0x401418c874301ba 0x2f745468f8d1fe6))))) (q (q (q (q (w 0x10b453888750a46 0x4f23e7c6fb0e86 0x12c407e81011eba 0x148c07181d30256) (w 0x2daa42cc31903fe 0x92470a8217184e 0x38c06e80e51076 0x1445b548778de6)) (q (w 0x29d637982491b52 0x1d0c43b86f31f1a 0x3f422c4b59885a 0x36a40258e151782) (w 0x3e3418c83491bb6 0x10b43a188770de6 0x3dce1ea8b989783 0xe9c46b8b8111a1))) (q (q (w 0x19c44704fa58722 0x29e470e8f0e9f63 0x40927e8c3210782 0xaec0fa4fd38ce6) (w 0x2a3457a8d291ade 0x21d443d80971462 0xe8c7378e631a9e 0x7d618383f10df6)) (q (w 0x1d243a382c50321 0x28c4546880515ea 0x35d453587e11426 0x1bec1d183f1060e) (w 0x1342368d209fc3 0x2fd46d08c729fd3 0x3fec23a4c7380ae 0x401602b8aaf1646)))) (q (q (q (w 0x2bd404b82bb20ad 0x1fbc44385ff086a 0x115a80dc3a31006 0x31040975025806e) (w 0x2a14536808d00a2 0x3cda620c4150826 0x29dc6eb84351c8a 0x21d44408a8d1442)) (q (w 0x417e3b88b40a0bb 0x2d3a830c1cb1b59 0x267c5115063950a 0x38962ec8e24a0cb) (w 0x1dea833c2a919fd 0x19d466c477b8cae 0xc341094cd989c6 0xcd4737849d1ad2))) (q (q (w 0x8341d18a07147e 0x2542109c2090422 0x33fc5c050698192 0x3244104b818552) (w 0x8343bd506b836a 0x196c329881ca0db 0x35dc259881aa0df 0x3032838cbab1932)) (q (w 0x303619086e90452 0x326425985331dd9 0x19b43034eed9756 0x40761df901ca0e7) (w 0x2e9283ac2030675 0x3045114ba587aa 0x139c8258b2aa0ef 0xaa47d088489657)))))))) (q (q (q (q (q (q (q (w 0xefc39f50799252 0x1afc2fd473f8e22 0x41f6196871ca0f7 0x25c483fc3191b61) (w 0x1bcc81f508191ae 0xf8c84088e513b2 0x36844f646f387d6 0x41fc29186f2a107)) (q (w 0x3dfa379c3e320fa 0xeec7288fa90436 0xaa482c4f7f9242 0x23d40e980e3188e) (w 0xc6438e9082988f 0xfc41f189d112c2 0xf8c8214fa9865a 0x244a821c32d07d6))) (q (q (w 0x4052623cefd188e 0x23cc0e982a91e72 0x326c71750159222 0x405264dcc890ff2) (w 0xa1c69a89470752 0x41f43d74e2f968a 0x1eba82cc8d5202b 0x21ec54586f70c6a)) (q (w 0x1ebe47686fb14e2 0x33146fa846b10c1 0x3f44154806719b2 0xfc482c5083919e) (w 0x1afc28485faa0b3 0x29dc4208a610676 0x2b4c106888110f6 0x17cc37b50858cae)))) (q (q (q (w 0x1e54545833b0a16 0x220443d86c114ee 0x29c42b0908794d6 0x405a844c6fb1816) (w 0x218400690178286 0xf040338cd908d6 0x42244678fd10552 0x4164469908511a2)) (q (w 0x23541f588d707c6 0x3647188ed07e2 0xe9c1d4908311a1 0x2354476800d1bde) (w 0xfac1f1842d11ae 0x36847f9400d87e2 0x2aba82cc3e30632 0x257c02b85231f2e))) (q (q (w 0x2834841c6351f2f 0x2ca2844c6fb0cae 0x4224489908b80ae 0x41661f89059211b) (w 0x423e31a8da1139d 0x423c50686571efd 0x41644b789570636 0x341f883eb07c6)) (q (w 0x311a7bfcfa90df6 0xe9c1d4904307e2 0x347d48f7f0712 0x3dfe1908c72988f) (w 0x29c42b080d5210d 0xf8c7bf4fa98df6 0x148c6418970a087 0x410c498836711ee))))) (q (q (q (q (w 0x36c42f4c8387d6 0x19c66c818708d6 0x16e438c871b12aa 0x23d40e982a90782) (w 0x258484489131f52 0xf8c641892f1dfa 0x3dfc4ab45b987e2 0xf8c2dc8c8392de)) (q (w 0x311c00683f107d6 0x386c7998bec8b73 0x209419081d30552 0x2d141d1855717fa) (w 0x16e41c48d351c5e 0xf8c216800d188e 0x3dfc4ba400d87e2 0xf8c00688e912ba))) (q (q (w 0x238a006c3f107d6 0x1d0c216801b17ca 0x364c83e88ea8b73 0x233c2b585711e1e) (w 0xfc446a8ac70f5e 0x233c2b88fd08f5f 0x37bc8428fa911a2 0x235447687af11a6)) (q (w 0x10b447188e911ae 0x341f883eb07c6 0x2d647f947af8b72 0x1ebc82185b8904b) (w 0x1bdc6c98d8896b3 0x21ec2918a8b12e2 0x34d41b3872512d2 0x25e437d86f31262)))) (q (q (q (w 0x342a783eb16b2 0x275a4b4c7af0b72 0x25a44ba852317ea 0x25a63d783eb07c6) (w 0x23d42b887e512a9 0xe9c1d48c8d1226 0xf8c18d908d0712 0x25523f2cefd07e2)) (q (w 0x15c45458959051e 0x23d443d85230ad6 0x24bc1d18fa90e4a 0x385c4b086fb0fca) (w 0x153c1f8874312d2 0x320c3d785b9001a 0xfac1f185b90f5e 0x15cc719400d87e2))) (q (q (w 0x39ec70e86711e1e 0x2342147c771078a 0x29dc19d820d165a 0x2caa3d7c3a109ce) (w 0x23ac23b8d932022 0x1f9637b8635158e 0x233c60587af10de 0xc843b888d3051e)) (q (w 0x10b447488d7205a 0x341f583e30b72 0x3dd4080814c851f 0x394456c80e51136) (w 0x1b9c1df8f7d1b96 0x42024b4cebb1d0a 0x3d22595c9690a46 0xf1473d8e1d1c66)))))) (q (q (q (q (q (w 0x2d6647987710ae6 0xa3a5abc77116ad 0xc842dc83e318e6 0xd9c5ab88f697db) (w 0x2cac5f689751262 0xfac1f185b9051e 0x1b9c80e428f801a 0x244a595cefd07e2)) (q (w 0x29dc19d820d165a 0x1bda5f6c4e70742 0x2fb44378c47a106 0x38744aa4bed81aa) (w 0x407c71986710d9a 0x23d42b983c51cf6 0x1dc4595892f17da 0xa3c46a8e171dfa))) (q (q (w 0xfc41f185b90e86 0x31cc2dc400d801a 0x238c1f5896f0642 0x341f183f112ae) (w 0xa3e80a88d2801b 0x92c020804f08ad 0x11dc27384891d3e 0x18d456388eb1a1a)) (q (w 0xa3c1d189a70dee 0x224446f88e911da 0x3682027c00d0b72 0x1f3c46489ed1882) (w 0x2972147c3210e3a 0x1d2437b85810c6a 0x21d443d8a8d1516 0x1bec53889558a46)))) (q (q (q (w 0x31ca147c28f128e 0xe847d488c91882 0x3702147c321051e 0x3f42138863188a) (w 0x376c6d08e150202 0xc6438e87cf13da 0x33f2213c743085a 0x251c49886fb12aa)) (q (w 0x416c3b04427884e 0x3ea441081ad0a46 0x109c1b38cf101aa 0x15f2147c42d051e) (w 0x146435884f70986 0x1a042c082df16ee 0x139c3a387490866 0x2a3451086f5020a))) (q (q (w 0x148c43a888113ae 0xea46dd8a71035a 0x54c14789e90df6 0xa3e027800d0b72) (w 0x109e1478825009d 0x2f7438ecc41207d 0x227c37b86350a46 0x3ce42098ff08f9f)) (q (w 0x2d141d382a91336 0x23cc3e789a70712 0x251c49c889d113e 0x13c00685b9084e) (w 0x3e3438e4427851e 0x1bdc31a852317ba 0xb941c181c08e3b 0xaf404b8c8f0707))))) (q (q (q (q (w 0x1f3e3a38433086a 0x208637d83a3210a 0x2c3402f805b15b5 0x105404684ed00a2) (w 0x23241968fdb0826 0x16e21982df03a6 0xaa47998a750fb1 0x2324486805b168a)) (q (w 0x21bc5468a211042 0x109c196871d10ca 0x16e42d38743085a 0x16e147804f001a) (w 0x15c5578511167d 0x3e3442c8a5d127e 0x7fc31a852317ba 0x34d44d344278dee))) (q (q (w 0x2a342678947113a 0x3f46ed471d90ca 0x371c7f98bc11f92 0x400448648258632) (w 0x219c51f871d104a 0x16e43a1842d084e 0x418c01b8458884f 0x41842448d211f16)) (q (w 0x3e342738057200a 0x1bdc0ff863517ba 0xaf40c8471d8e86 0x1c1c0f58746904b) (w 0x10cc41088c712f2 0x21bc5468a21099e 0x109c678871d10ca 0x16e42d3842d00b6)))) (q (q (q (w 0x16e147804f001a 0x92c65d846b0015 0x1b8436c84f71d3e 0x364c5da8d0d08ee) (w 0x4143b041eb8dea 0x74c29189d70497 0x13c147805b1212 0x296c475404f8b72)) (q (w 0xb7c6c2405b8c6a 0x28843a384330d02 0x1bdc432886f151a 0x2344383838d00b6) (w 0x10b4816902911ae 0x2c9202dc7710e86 0x18bc7878e9f0dae 0x9246c98477104e))) (q (q (w 0x2b1c4758bdd1d46 0xa3e3b886f70c6a 0x109e2dc8c0b0f5d 0x10d419986bd191d) (w 0x23441cf820d1ece 0x109c46785731f5e 0x21bc5468a2114ee 0x16c469828f10ca)) (q (w 0x224446f88e90ee2 0x13c00685b90b4e 0x41847f78f6480b7 0x3e342738057200a) (w 0x1b2c0f5428f8ee2 0x2f7414741eb976a 0x1aca147c6f70c6a 0x16043a586811f46))))))) (q (q (q (q (q (q (w 0x6b455485cd0ad2 0x1dc4219843505be 0x1984810471d89ce 0xe947b683308f5f) (w 0x20862b4860c8663 0xb7c0d68aa909ce 0xcc442cc433086a 0xdc11a43318ee2)) (q (w 0x2cb48308d2120c6 0x227c2738057200a 0xcc64378a210662 0x11243bc8771e81) (w 0x3e0443b804588ea 0x23ca43bc743085a 0xcc6198887716ae 0x1c7243bc0d51a25))) (q (q (w 0x25561d08877041a 0x352439e8e7b2041 0x1f624cdd04f2062 0x83419d80c113f2) (w 0x2cb4478471d8e3a 0x1c741cf84e716ae 0x288453b833112aa 0xa3c432886f151a)) (q (w 0x342dc8743085a 0x8d2147c05b009e 0x2c0c3ec8b2d0066 0x3e040f58ffb09ce) (w 0x148c4eb86f5020a 0x13c02d828f1182 0x13e21687430b72 0x1bdc31a80d30039)))) (q (q (q (w 0xea453889a710ea 0x1654801405b8df6 0x6b416f85c70d62 0x363a0f5c4350866) (w 0xe241d388d10442 0xa3c7dd81ea851f 0x3c3c0208571097e 0x412c4138e9f155e)) (q (w 0x1bc46c9847709ce 0x1bdc31a8ac711d6 0x3c3c2a7893683d7 0x1ac432786630e42) (w 0x331461086cb09ce 0x1a0415482f50442 0x1d1c46b88d10b02 0xe441d3828f187a))) (q (q (w 0x219c4d38a8d147e 0x1bec46981eb10ca 0x236c46f805b119e 0x1e6419a41eb9122) (w 0xc1c5a58a07147e 0x23b402d81eb2036 0x236c44885a7085a 0x1dc43f241eb91be)) (q (w 0x10cc14485f6851f 0x34c5d185d30c6a 0x2b544688707061e 0x1f74816902911ae) (w 0x2b7c4378a2110ca 0x7ac0a9828f10ce 0x109c4694331885a 0x54c147886f0662))))) (q (q (q (q (w 0xa3e2dc81eb085a 0x2964198cfb10e79 0x1eb4469442787ae 0x15cc7d788d1084e) (w 0x7ac3b8828f119e 0x169c44888df11aa 0x1bec53841eb8b72 0x1f0c0398438851f)) (q (w 0x16243c28cf909de 0x133c4378a210b0e 0x24ba039c865151a 0x109e1d48fa9211a) (w 0x228c21cc60f1ff9 0x25845f6892f1f2e 0x24ba213c743084e 0x269c51f85571ffe))) (q (q (w 0x22844a9842d10ce 0x23d46238b5712c2 0x13c0f585b9084e 0x2d3c53d4427801a) (w 0x3f9c02b8ffb1f8e 0x1e722abc2df1192 0x162c23184f118d2 0x1a1424c85d5174e)) (q (w 0x2a342d387490aae 0x19642fa44639352 0x118635c870308c2 0x215c23084630e8d) (w 0x1e8403e89fd1066 0x10d44a382e1035e 0xe9472f8f790866 0x3e5456f886f1442)))) (q (q (q (w 0x219454684cf1462 0x219c51f828f1352 0x347c501407d8dee 0x10cc21a81b7035e) (w 0x218a230c4cf1f2a 0x39406e8d2708ce 0x251a231c2210686 0xe3c4bc84630742)) (q (w 0x1f449584610712 0x2a345108a3f051e 0x219443788671462 0x1f63a1842d0dee) (w 0x16c41984970b15 0x3e542678c3d0f42 0x148c43a8a31151a 0x89c778405b851e))) (q (q (w 0x97c1308d210c4a 0x251c2738057155e 0xb840d7805b13da 0x397c219843505be) (w 0x276a231c3a50b4e 0x27b429180571b5e 0x200c51f828f08cf 0x118c8428466892f)) (q (w 0x2dfa231c497074a 0xa3c02d8875057a 0x6dc0d784670df6 0x125c2d38433086a) (w 0x27b4624894680b7 0xe3c1d483a112f2 0x1f431a846300b6 0x1d1c412843280b7)))))) (q (q (q (q (q (w 0x28847ca84cf187a 0x21944378a31151a 0x133c82b407d8df6 0x21d45188a8d1f2a) (w 0x10d404b8ad305c2 0xaf41c144638866 0xe0e04b8747191e 0x8f40e0818d06ad)) (q (w 0x1f6c3ef87cb0f8a 0x1f02172c09705ca 0x35b40e080f70f52 0xc4418982e500ee) (w 0x2eac27e85e70f36 0x221c3fa8a3f1932 0x25c2318383111e 0x18d437d8433086a))) (q (q (w 0x70603e85230dee 0x32642c0854f16ed 0x200c5468a3f187a 0x7fc0e981c11002) (w 0x24aa03ec5a700fa 0x251c6b78f67150e 0x21947bc8a31151a 0x243446389a91382)) (q (w 0x18d423341c1886a 0x28840e042e58dee 0x169c03e82e510de 0x8dc101825c80fb) (w 0x11cc22f861d155a 0x174c02b8aaf1a42 0x219c56f8865108e 0x2ca447841c18dee)))) (q (q (q (w 0x3b42188c0572002 0x15ac2b886331a36 0x2444717894500e6 0x2e9c188893511e6) (w 0x15c81e8d2108be 0x1d1c81d85810382 0x2a3456f8a3f187a 0x169c37b886510ce)) (q (w 0x1f41d183a70df6 0x15c468d893a80e7 0x244471789450ad6 0xe9c81e831111e6) (w 0x1f403986350746 0xa1c8008b4480e7 0x3ccc5b441c1921a 0x34d445582a901e2))) (q (q (w 0x24341888057128e 0x219451881c11256 0x16c03e807305ca 0x3402781eb0b72) (w 0x2014230405b884e 0x1f845098a31151a 0x1f606a8a2300e7 0x6b40e0c8211551)) (q (w 0xb96219843505be 0x1bdc4378a2110b1 0x57a188c7710c6a 0x7020afc707061e) (w 0x1dc4219843705be 0x139c02b8489008e 0x25c438890348383 0x3e54267815f0a46))))) (q (q (q (q (w 0x7044008a31151a 0x1d0c3738ffd08ee 0x122402387710b4e 0xb920e0c4e700ae) (w 0x24fa172c4e70ee2 0x21da1abc94508ee 0x281c2918357041a 0x12240e082e51006)) (q (w 0x16e418884e700ae 0x109c006804f03d6 0x288423041c180b6 0x21bc188ca31151a) (w 0x11dc491443790ca 0x15c59684891252 0x1bdc31a852309ce 0x7ac2dc81c1086e))) (q (q (w 0x16c213800d009e 0x10de2738b2c8383 0xe943828e091222 0x16e40e083890742) (w 0x16c006804f03d6 0x10d46b78f668383 0x21bc5188a8d1442 0x2a347ca84cf10ca)) (q (w 0x7fa230c8651462 0x169c230846396ae 0x3402781eb0b72 0x119e0e0805b084e) (w 0x35bc35e8c391941 0x10cc21a80970706 0x2a345108f95099e 0x118c432886f1462)))) (q (q (q (w 0x7ac2dc85a708ce 0x16c213800d009e 0x3f5467043838382 0x38c69f442791ee) (w 0x2afc56c842720aa 0x383449b44278dce 0x19c45ac893b028a 0x39ec36686cb1c66)) (q (w 0x2d547a285730e22 0xe343b8842711e6 0xe242168287073e 0x3514704902288cf) (w 0x244224bc3890dce 0x133e3b888f31fa6 0x266c11184711fad 0x23dc33982f52062))) (q (q (w 0x133c1c5838911e2 0x7ac2338771092e 0x7043a1804f001a 0x13c61c185b900b6) (w 0x51449b8e0d1c39 0x30fc36686c70d96 0x38cc39e80ef122a 0xe2c27885731f5e)) (q (w 0x119c3b88497099e 0x16c0e083830712 0x16e43a1842d03d6 0x20d202dc04f001a) (w 0x4bc113821701fe 0x250c4eb80571ff6 0x36ec14881ad0a46 0x40ba0e0c8c10df6))))))))) (q (q (q (q (q (q (q (q (w 0x7ae3738711077e 0x7ac4ba843902bd 0x26ec45f85a70e86 0x7044f483a51182) (w 0x34474804f12ba 0xb920afc05b0b72 0x250c7cc8a13100a 0xe940e089e902be)) (q (w 0x2574474800d0b72 0x3c1a0afc05b009e 0x2e6481885690e1a 0x1dc437383d5174a) (w 0x250c1d0807c83d7 0x249c0e089e903d6 0x23a400685b902be 0x1f602d804f12ba))) (q (q (w 0x40044a180390f79 0x15c557847713ce 0x23a42d3852313ae 0xe648489bb117e) (w 0xe9c1d18c5b1285 0x27a201cc8e90072 0x1f4484803916ae 0x13c02d88e912ba)) (q (w 0x12fc50d40398b72 0x6b469086b116ee 0x10d4273805705be 0x1d1c2c08681115a) (w 0x22045468a21187a 0x27341438ad310ea 0x2482027c9d10df6 0x564109405ba116)))) (q (q (q (w 0x28fc21a8d5d1932 0x21bc4338a2114ee 0x29fc43a407d8752 0x96c73786270c46) (w 0x1cc6ba82030be2 0x15c55789fb12ae 0x1f437b8635139e 0x248417a805b127a)) (q (w 0x274437d83a9009e 0x27344ca88b31362 0x3f4429404f82a6 0x11418c8ddb1c2a) (w 0x10b418c8f811b82 0x10e406940458e86 0xb945578801008e 0x1c1c022895700ae))) (q (q (w 0x1b9c74083bf12de 0x3cda022c04f0e86 0x10cc21a8e4505c2 0x109202dca2114ee) (w 0x1ce5ee8f8d20c2 0x1cc1728a1512ad 0x1bdc31a89cf00ae 0x24f4106805b10de)) (q (w 0x26c43a1842d008a 0x273402789951166 0x11421b8920808b 0x382449e4045809e) (w 0xe241d083a50e0a 0x342dc804f008a 0x3d9a022c03911c6 0x288461e819100ee))))) (q (q (q (q (w 0x2b4c43a8881151a 0x26c400685b90b4e 0x274402289cd1166 0x15c039404f8072) (w 0x16e37b8635139e 0x21bc5468a210f9d 0x17c45d5407390ca 0x281c51f8d7500fb)) (q (w 0x1bdc02d89572036 0x2484543893d00e6 0x169c3a1842d009e 0x26c4471800d0b72) (w 0x11448189cd1166 0x3601c89d10df6 0xe9c49e8a871241 0x10b44e8800d1dc6))) (q (q (w 0xe4022890311c6 0x345ab85b8801b 0xe447180451206 0x116196863e801b) (w 0x27f4027cf371e99 0xc2c105877f0f06 0x234c5358877018e 0xfcc46a8c09008a)) (q (w 0x236c44883f107ea 0x29dc51086fb11be 0x16e476828f1102 0x20dc26190390af9) (w 0xb843c585c70d62 0x6bc2c0868105be 0x1d1c2198e5f035a 0x169c02d8dbb187a)))) (q (q (q (w 0x1bec46f88910bca 0x21d4546852302a6 0x139c14788811442 0x16e00688ed0b72) (w 0x234c06a8ae314d5 0x4104658804508be 0xfc446b88d5044a 0x1bec2f283e307d6)) (q (w 0xa3c43d87950ac2 0x1a04777404591da 0x19bc02287470866 0x2884273805b11a2) (w 0xa3c43a8881151a 0x23b437d800d0b72 0x16f462b8a84808b 0xa4c19d864f0182))) (q (q (w 0x41ca02dc7d714ee 0x3894787815f88d2 0x1d14340805b0406 0x16e2c0858d0b2a) (w 0x1b8c115821908b5 0x315c2ec87191c4a 0x15ac2b881791e1e 0xc8402d85c70216)) (q (w 0x1bd44678c0d11a6 0x197c787405b89ce 0x2a1434085bd0cda 0x16042c685950e8a) (w 0x3c3c13d83868383 0x15ac2b8816f021a 0x3af40e085c70a32 0x233c02d86c70d96)))))) (q (q (q (q (q (w 0x16e27386f50642 0x141c19d820b19a5 0x28fc5d58c990cb6 0x11bc80b849e83d7) (w 0x3f442b88cd900ce 0x84e44983c10552 0x1e0c4668205179d 0xb9653b81ea8527)) (q (w 0x23432f868b1751 0x2db42b88f0f150a 0x70402d85c71c3a 0x3284443808f0122) (w 0x29dc21d81eb035a 0x1bec44985a71442 0x234c2738ac70642 0x235410988d1181a))) (q (q (w 0x233c1f188d707e2 0xfd41f9800d008a 0x236c46f88ed07d6 0x1d1202dc5b91122) (w 0x71c2c58a851caa 0x154c3fc85c7105e 0x704327865b0a9e 0x223c5d58c991aee)) (q (w 0x237c46d85a71102 0xcea048c6fb1126 0xa4c06bc0d70416 0x31c171877d0383) (w 0x139c0488a7700b6 0x30344698523158e 0x235c46a821311a2 0xf8c1f583f107ea)))) (q (q (q (w 0x236c448800d0b72 0x11446788ed11be 0x3d9c510809080b7 0x2b1c29188cf001a) (w 0x2244476805b09ce 0x16e42d3804511be 0x7ac4438c8e808b 0x1bec5108a77086a)) (q (w 0x2eac59887468123 0x84e37d8881111e 0x171c234858d1e1d 0x3264327854f0c0e) (w 0x221c7128a3f1756 0x6b464786e90452 0x2884048843511a6 0x1140c48a850426))) (q (q (w 0x2b1c37d8893001a 0x2244476805b09ce 0x1162dc88df11b6 0x126c2c686391e1d) (w 0x153c2a9855d0b8e 0x221c51f8bab1932 0x1a0421a8747035a 0x84c35884691442)) (q (w 0x179411282f51962 0x16c2738ac70df6 0x16e446f88db11da 0x3402288d10cde) (w 0xdc10c84a8808b 0x1b8c70884f91a12 0x417c8088ac70dea 0x235c46a87110642))))) (q (q (q (q (w 0x1b9444983eb07e2 0x16e43b8866b16de 0x2eca02dc045001a 0x235c37c83091b2a) (w 0x233c2b9901f20be 0x1b9446f88910b4e 0x2d4c101900911a6 0x19ac5b78b3311a2)) (q (w 0x24600685b90ee2 0x201421982df14a5 0x80c04888771426 0x19ac8048b5311a6) (w 0x11400685b90ee2 0x32d446b404580b6 0xe9c1c888cf11a2 0x23b46f78fa50752))) (q (q (w 0x409c39c405b885a 0x1b9433587710e7a 0x16e4022838900b6 0x197c3584045801a) (w 0x1d1400a8a850d02 0x16e2c0858d0b2a 0x9f41bf816f070d 0xc9c2b580150e32)) (q (w 0x223c17288868123 0x217c04885c700b6 0x3dfc4a789591d36 0x34845578469008e) (w 0x1bec2738fe900ae 0x3aec7c8416f83a6 0x2412172c94b12e2 0xb940b788f517ea)))) (q (q (q (w 0x11400685b90a46 0x5be1f883eb07c6 0x22945fa8523116d 0x1df2172c3e31142) (w 0x1e54285900b009e 0x21ec3608a2114ee 0xa3c06a8a6b1102 0xb941f9816f0ac2)) (q (w 0x1bec02283eb07e2 0x5be29189b4809f 0x24fa172c95317ea 0x2fd46d085231fca) (w 0xf8c3a1842d0642 0x148c7fd89588707 0xe0c451892f0452 0x342dc82e5009e))) (q (q (w 0xb961f883e3008a 0x1bcc4b5804f1261 0xfac02282e51296 0x3f6c4bc404f87e2) (w 0x2d32172c3e312c2 0x8945a18e0700a2 0x16540a643839d76 0x12ac50c838716ee)) (q (w 0x11e400883270552 0x29b4127869b08ea 0x2abc55b82d90c4a 0x139c02b8bf30d62) (w 0x10de17a82250cde 0x1d0c82188a31226 0xb9402783e3001a 0x16e402283eb07e2))))))) (q (q (q (q (q (q (w 0x32c40258d188873 0x89475d8b430706 0x10e44a589150cde 0xfac1f882e5009e) (w 0x13e006804507c6 0x15c6208047155d 0x417414742e59efe 0x3f0c4978e9b11ea)) (q (w 0x228437d82030452 0x11dc4af8ffb129e 0x11c1c1c52312b2 0x381a21cc057155e) (w 0x1ef453f82030c9e 0x400449f8fe103ea 0x175c4d3801d03fe 0x11d445b89990c1e))) (q (q (w 0x11400685b90b4e 0x7aa00ec5230df6 0x3e5480d81eb940e 0xc1c3de84531462) (w 0x18820fac6fb0522 0x1e7c11b86811cae 0x197c2a886b10fea 0x54542888f1116)) (q (w 0x2ddc2c6859500b6 0x3f2c4a288550122 0xda40e990011d36 0x34842348fe909ce) (w 0x11840ff405b80ae 0x15f441b90388123 0x16041708b770f16 0x3e54229cc3d0866)))) (q (q (q (w 0x6dc5188a8d1442 0x6bc43a8881035a 0x244233c28f1b76 0x7423b81f500b6) (w 0x11a423980470872 0x1bec02b8d21155e 0x34172852306d2 0x16e42d3804f008a)) (q (w 0x24e480081fe80b7 0x28fc54587bd051e 0x254c4438889151a 0xe0c048c6fb1912) (w 0xb9402b8aaf008e 0xe0e2dc8045001a 0x2ddc401854f1dd5 0x10a40c485951ece))) (q (q (w 0x215419385db12ce 0x400474d8fcb113a 0x10b423081ff03a6 0x2abc00e8fe90e86) (w 0xe0c0fa836900ae 0x11400682e50122 0x119a21cc5b90b4e 0x11a41c1843902a6)) (q (w 0x16c29180571a42 0x13c17285a70122 0x16e2dc8045001a 0x2be412f80fd1fe9) (w 0x418459c8047150a 0xb967f48057155e 0xe0e022800d0b72 0x29ac21a8c8f1ecd))))) (q (q (q (q (w 0x7ac1848803110e 0x8a47fd41eb8df6 0x25640f5892f0873 0x34450894f1296) (w 0x2abc02380910a46 0x169c1c1804500ae 0x28d40c841eb8b72 0x30f43a38dd70c2a)) (q (w 0x2e2421944678df6 0x119c44788871442 0x40044988357061e 0x169c23081ff0dee) (w 0x2a34510845286af 0x21d444081ad036e 0x54c1478dbb035e 0x11a4557852306ae))) (q (q (w 0x7d400680571a42 0x114048805b03d6 0x16e42d3804f0706 0x22dc21c889c86af) (w 0x11c0f581f506ae 0x16c0068057155e 0xe0c2d380910a46 0x16e2dc8045009e)) (q (w 0xe1c1bf816b11b9 0x8fc23c8429011a 0x3d9c16f818904b6 0x15c3a1842d0866) (w 0x4194455416b864e 0x20044018a31140e 0x3a6c57c821902d6 0x13c2d3890d03a6)))) (q (q (q (w 0x3fa446488c71382 0x34690846912da 0x258429189db08ee 0x15c557805b0706) (w 0x8e20b5c5b9008a 0x1ae435d850b0abe 0x6dc0d785d11492 0x3e647cf87e10fd2)) (q (w 0x325437b816b01aa 0x231c4d489c1009e 0x11dc4f68d2108be 0xe0c4b0852313b6) (w 0x16e40228057155e 0x10e44a3416b80b6 0x148c4ed816b0313 0x2324022800d0b72))) (q (q (w 0x3e6428e416b80b6 0x1bdc2e887e11002 0x11dc4f68189192a 0x2abc4b0852313b6) (w 0x16e42d3805705ca 0x231c4e0800d008a 0x5ac4bc87071192 0x204035405b80b6)) (q (w 0x93c21482af0552 0x11dc12d82d708f2 0x19bc11282f5086e 0xb947f4891312b2) (w 0x2abc0238d2108d2 0x1604750416b80ae 0x2a342e88c3d20f2 0xa443de86f703fe)))))) (q (q (q (q (q (w 0x24420c4c6fb192a 0x411403981ff0386 0x342f285b90b4e 0xc444404073808a) (w 0x624039828f10ea 0xda40b5801d08ee 0x1bec02d8743085a 0x34842348aaf1fd2)) (q (w 0x13c048852300ae 0x16e4022800d05ca 0x25c15c8ca0803b 0x10d45598ba314d6) (w 0x28843fb83090866 0xbd48458213125e 0x1bec450894b1226 0x34c11b8d8c80e7))) (q (q (w 0x1bdc51885d11cd6 0x148c37d8c950f7a 0x8dc3fa835082d7 0xbd4187825b0426) (w 0x6264888931044a 0x422c1148ffb1245 0x74039816b0312 0x2abc02385230122)) (q (w 0x169c273805705ca 0x3402285e50b72 0x188200ec05b009e 0x29f43cf88891f7e) (w 0x11cc73589ed0fe6 0x251c11b86810c4a 0x2adc3588aaf12c2 0x139c02b82e52116)))) (q (q (q (w 0x7474e892b05ea 0x342dc804f00b6 0xaa4424401d808a 0xb945ab88f4809f) (w 0x16a039c3f100b7 0x16e42d3807308c2 0x118c00e8045001a 0x16e2dc8045003a)) (q (w 0x1dc45ab867911e1 0x11400685b900b6 0x1604568405b803a 0x2a3452485cd0a16) (w 0x2c5c3f087e9035a 0x3fe2039c0d510ee 0x1cc49f889f00ae 0xefc39b854f0a46))) (q (q (w 0xb7c27387710e22 0x40241ed40738406 0xb3c152845f00e6 0x360c30286030d02) (w 0x139c5b786ad0d6e 0x1b94216866b0ee2 0x11400685b902a6 0x2ffa02dc05b003a)) (q (w 0x378a039c3890636 0x1ba41c48229207a 0xe9c5be407380e6 0x8b47a940919f6a) (w 0x3e82002c00500ca 0x3dba0b5cdf500ce 0x6140c0806700be 0x70e38c8c228313))))) (q (q (q (q (w 0x8020f5c6611201 0x407c3d741f5847e 0x1c4439c873b1c9a 0x99c5d142018ee2) (w 0x1bec4e04239862a 0x1bfc7ef42679912 0xa9632d8728851f 0xa92172c64b1a59)) (q (w 0x22dc54b43118aba 0x8cc1a543159332 0xe0e110834a86af 0x3cf221bc6750009) (w 0x884685443981ce 0x1186542886888a7 0x1d743ad859715f5 0x15c451d44638ed6))) (q (q (w 0x1a444ff446793fe 0x138c2b8875f0b96 0x11bc021869488df 0xc52021c76b0b26) (w 0xa3c50e4315936a 0x68c2a585a088df 0x24342b889e2892f 0x19c42ba8b1c899f)) (q (w 0x25cc1f2895a89c7 0x142e3b28fae89e3 0x147659286771b31 0x138e34484e31d9d) (w 0x15ac23386890959 0x37922a8c9ff1476 0x8841a245578632 0x290c391455f8632)))) (q (q (q (w 0x16f633686ac8b13 0xd8218bc3170271 0x1dac63245d5882e 0x3ee3b580fa8bcf) (w 0x10822fbc59d0eb9 0x19844de46218336 0x18fe3308ece8c67 0x19e618383091295)) (q (w 0x1cea34ac671200d 0x15a427b854d06ea 0x33dc5b9850d095a 0x1aee34a86ed0b26) (w 0xb6c35d86210bcd 0x2dcc2c986ed1dce 0x1bbc63584628d77 0x1b0627586b688c7))) (q (q (w 0x1a3454280a30d69 0x1b2c36285188147 0x2345bc8dbc8de7 0x414c66d89468e07) (w 0x27b437389448e0b 0x13dc2cc85188e3b 0x1e563b28acc8f0b 0x10641bf82d50ec5)) (q (w 0x61404c818085ab 0x1bce2c986f28f33 0x1e6e1d4839111ed 0x1e861d2839f11e5) (w 0x1ea63d08f431221 0x2320a0c59d0281 0x208a2ceca4500be 0x366a3d6c0e701be)))))))) (q (q (q (q (q (q (w 0x28cc45547af8422 0x200452847bd886a 0x1fbc51887a3147e 0xa4a3e0c701074e) (w 0x3b023e1c3350186 0x8346ba47c58e16 0x1f0e46687c28f9f 0x291a3ebc21904b1)) (q (w 0x3ee23eccb151496 0x1f6e1f28c291482 0x1f7e04182f31aa9 0x21e23f2c68910f1) (w 0xca47ee47e98ad6 0x1fe63338d008fe7 0x1ce2410c6630015 0x20961ec8ca31d6e))) (q (q (w 0x28fc2e28a670d81 0x240c0da84351006 0x1fc18084ed0aa2 0xf8c20c841b1556) (w 0x14b42c98b711afa 0x27222a8c50d0e2e 0xe9c2a8882f8a52 0x14b44e589d11242)) (q (w 0x3ee2a780fa8aa3 0x20ce4018a3f0e4a 0x20cc21a81ad0bcd 0xf943e08c051392) (w 0x15444b78701061e 0x255c4e88921074e 0x1546297852d1396 0x28ea419c7171dc9)))) (q (q (q (w 0x119e0eb84670fd2 0x2dc412b835d0de5 0xd1407486c7004e 0xf7c0858f5f0686) (w 0x33dc180883308ce 0x378437785931e02 0x10b408a882f0632 0x14b42ab8c2f0a5a)) (q (w 0x1f622abc5510dde 0x10c43c40fb81f6 0x10e2c98cf71b4a 0x107c555807f08cd) (w 0x302c4818043083a 0x1bbc08a8cf701f6 0x10e419896f0b26 0x30ba07dc66d0d6d))) (q (q (w 0x27442ab893d0086 0x14b441785510a5a 0x14bc3b589ca8087 0x3532021c52d0086) (w 0x301220ec3ed05c2 0x358220fc30f07ca 0x394a233c7c30416 0x45e3de8435022e)) (q (w 0x45c08c811b12a1 0x77478c801a822f 0x155e11482608aa3 0x1f0e15c828b1405) (w 0x28841b68ab30866 0x2834432886f0fba 0x1c8a3f4c7010dee 0xdb455984330f86))))) (q (q (q (q (w 0x219c3ee8a21147e 0x1f0e380886510de 0x350a419c7150a99 0x66408848578e26) (w 0x1ca43808d7290b3 0x87c22d485f8e4a 0x195c5eb48698466 0x22260158d5690ef)) (q (w 0x224e1768d3304ad 0x3a44fc6ef1779 0x15a451d400f8482 0xa841c048a38b1e) (w 0x12ac33f42a1870e 0x1c4439d44a18942 0x19ec3338012914b 0x22b63758eb08ccf))) (q (q (w 0xff41b682c10e8d 0xdcc169827e8583 0xff613e837e86e7 0x31aa460c70b1541) (w 0x231e37783611886 0x29dc420907b0665 0x195c569888110f6 0x1ba418c8a3c9193)) (q (w 0x24d62c78ee6919b 0x24de0dc83a50875 0xf046c5826f1c81 0x8341c983329297) (w 0x6543a4494f8612 0x382a0cac3ff06de 0xffe36386cd0806 0x238a2eac6ef0ba9)))) (q (q (q (w 0x1f41994045808a 0x10ca03ec7e110ea 0x28fc61e87471dda 0x21bc4338a8d1442) (w 0x1b8a4aac6fb10ca 0x13ac35a49678e32 0x1bf4328872092db 0x269e69c87269337)) (q (w 0x5424dec3bd11f1 0xc7459a41518336 0xce657b833893cf 0x36e24fcc3fb12a1) (w 0x2844ffc08309d6 0x1d740d183808143 0xe1a50acb790e06 0x2c0214bc381052e))) (q (q (w 0x178250cc203041a 0x19c0c2837b027e 0x1c043ce45e18782 0x28ce3838cee9437) (w 0x397451386bf1085 0x289e1cf8a6e9087 0x41a251ac23715e9 0x1c4c34b40f381e6)) (q (w 0x47c05a8d228d2f 0x1e36570878c823f 0x2eba51dc21f0c09 0x2e8c3a380af03de) (w 0x7c1fd8a9d1a4a 0x2c43ea4a418582 0xdbc3a3864103e2 0x1f56160801f1746)))))) (q (q (q (q (w 0x6140c4806511f9 0x36dc2c14185828a 0x290e0ed844c8b07 0x113422281db15e1) (w 0x13e407f851a948b 0x29266ef8da08a37 0x292e18487070f39 0x130601884c108e1)) (q (w 0x145441385990035 0xa3c40c482789ee 0x972528cd770622 0x31c2374a5380ae) (w 0x29660618b2088df 0x1aba52dc1030251 0x1ebc6af4a5d8d0e 0x299e51f86fb1ace))) (q (q (w 0x2a53ac7af1ac1 0x278253dc65f0cda 0x1c647664a7f8a56 0x14b402d4aa98e36) (w 0xf044a58182959b 0x2b560a2907895a3 0x1c8a135c84f04d5 0x23aa2e0c36f0b82)) (q (w 0x2b8e4e7884f8a5a 0x27bc29185e713b1 0x74c08a8af780b6 0x369c80c4afb8722) (w 0xdb455982bb012e 0x1fdc74a843506a2 0xf941878a210fea 0x32846b48e349603)))) (q (q (q (w 0x4640c685b11406 0x3a5421a82bb012e 0xe4439187250966 0xc3c1a883530e02) (w 0x18f43e44b2187ca 0xdb429b82bf03e6 0x2c8440087dd06de 0x12cc1f2830f06a2)) (q (w 0x2c0444087230e4a 0x206a3e4c7010722 0x14dc31e85b102ae 0x20041b7836d086a) (w 0x1f243f78a310f46 0x220439287230966 0xe441f2830f1602 0x2c0443741578e02))) (q (w 0x242a595c7010722 0x27844758a7115f6 0x2c04295852d1102 0x230c1c8870102ae) (w 0x461c9bf134a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995364242830393397),(1,14942159955973048942596),(2,71333560148281487013421189),(5,128657491853445),(6,125352848924696),(7,824253850504642696),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,435807185773713844138603446325),(13,139653010686105),(14,9297731017035896815640),(18,129659803073003585993244677),(20,340316931007193313763440874919893052563589),(28,1026890539733622808),(31,1612345848116297735),(33,1148556454987833369),(34,83571407069208),(36,3568541194861193425228125765881074310231269382),(39,69520134489333801914761318),(45,572003886282801176),(46,1144042962843959422),(48,66498484090639526938181777),(54,465521978473571079637641101456),(57,76170776059743046537289756),(62,1020100980378085062910801256498),(69,9224218816401005355167),(70,95668115996806),(72,1135009372222005309),(78,9445764393419662459025),(80,1153061158019801225),(81,77380661335236643044597894),(82,84122707067013),(84,140753462198417),(86,9371761230047717007486),(99,1387155418501259283),(105,1022576860345961826778983391287),(107,11363577188362316259333),(108,1703885825068828578298268649308164),(117,98966516727957),(119,77380587606836832188710956),(121,26296424243129542303260697),(123,10256777031044749778962),(124,1744450650320982405170890815881220),(125,1153047412648550576),(131,7748456757111532191891),(133,122060220588179),(134,968374536876777616),(135,819742003801809042),(136,963857191877664914),(137,7896026206651068596369),(139,2398355985748178935833),(143,100066363891861),(158,100616321089670),(160,77078245363381793302241437),(167,139105066270805),(168,472949921383442106664977842316),(171,2535553765614793221825510685204486),(175,15369609380),(176,32946327948270095409659908),(180,121506639339669),(181,66498963701488990584733843),(183,14361993295),(191,8264988121267560398944),(194,4462672387366987873208996813914236),(196,36557583440134051293880069368828706940),(200,435577382321772702863963788039392172638214),(202,945881095376892745279219318815),(217,7646782886665987351421507783270406),(224,65969186582495076837594343561932980230),(225,8670816494189718904986),(243,1008911880453062808),(245,9335119974269178839068),(250,8338730058269066559651),(252,5071181815188910778404036479852698),(253,1053968771944571045),(255,25234210844),(256,9335151503313787641884),(265,130571663156617975836426300),(284,94905362591999278646140963),(285,1324087980348203042),(286,1324114368627269666),(293,118209782218905),(295,1035927981531652258),(305,6936768500367971164203),(307,210023633379407),(309,33551602663442039735410722),(327,1711436583985127484),(328,4612235504314862706717),(329,8052879221495280024446808461721604),(331,75564874330933331781591194),(333,4612140932570844381229),(335,19647332235249081842450464),(336,75564874330933331513000077),(337,105563317510208),(338,14020088496555383291949),(340,102815948365981),(345,76472712330718781350584469),(352,945881095376892745279219318831),(362,631424986976067841270991962287),(370,131403183644839),(372,58337570675921678262050950),(381,95118293147793),(382,8523265057397478064262),(392,14020088492707092594733),(394,529870376669163829950157144080),(395,85232590962505042110939163),(405,5071211541165355067697820354396340),(408,77380587638362029581074456),(411,11363649242107861958661),(412,2109620692288900978903601092263956),(417,103366241058964),(422,127008962699430),(426,11437774034004821295126),(427,73752924452054386326274181),(429,94568201232428),(431,104465886920854),(435,837725059920863261),(441,860291444220715170),(446,855787295844155546),(449,9002857884217955950740),(460,777463219196379063835288641562),(494,5192881236963685159697925245632685),(508,119686534117683002794442758),(510,75566534551416262752616611),(511,9039773894212406599853),(526,11806479192865353621549),(527,11437373174605591011353),(529,1825580282690812405835944039596036),(530,1040432129840840838),(531,9334899277543049216028),(535,517249968874847473924858459855352206852102),(536,86321931649169),(539,61964385046268110909448325),(540,73751411787513495148535941),(552,21878194247),(553,1098977826491834515),(554,1603340847951945795),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(560,7674566197474703278214),(561,9408965501206054174854),(562,1459212463857246212),(563,65969186582489334403057685925934080006),(567,34714098371528315478912651073175307223134724210692),(568,125358017388676),(570,15436792007),(572,126456052408487),(578,125908041646213),(587,123160269340827),(589,269902968788186869195566759980),(590,1711436585059000380),(591,923326993851793540),(592,1135037413527871660),(594,127008492937366),(595,986377388634980484),(596,1058434982672908420),(598,9408893443614365548630),(600,968374537145229460),(602,419244659132234346855631746457575073382406),(608,15302434957),(611,9445881518899032973502),(612,77380587633871627247648941),(613,32039854998555396720312336),(615,9298154421375527026716),(617,77380661308244733168189574),(618,89070240825423),(619,1004400035360940166),(620,1144045712361414830),(622,15052948535398095282194),(625,5192928284428424350687431318806624),(626,1153052360249286801),(631,33551602663466231138893870),(632,8264979114614571147327),(633,15237560097920403259411),(634,125906229444761),(640,881506399244266231986502672420),(645,1148557007965757597),(647,17046683745),(649,1153060608801595600),(651,122060220711062),(653,1108003719121936531),(654,77380587633871626979549389),(669,6678505067339951702150),(675,38388006882157006946795552),(680,9371729704300569567366),(683,125906229526664),(687,1098981675453817005),(701,138553499295900),(703,15369535661),(705,314474552637028746872188534829),(708,37783433354935644885319712),(709,12913153249393756520478),(718,39216972425023949057494210953050562694),(720,1008928926708973726),(721,1144037465621479582),(722,1144036915530088606),(729,5755676919062046441500),(732,123153825669144),(734,1153052361860186317),(736,309521886043619291002078380058),(737,1148524020133920928),(744,1022576860345975360118189383733),(746,1148520721599053990),(752,621512398205347041073496752262),(753,1067479570826682530),(755,140202833797280),(757,9445881521098727104687),(763,77380661420849020523757727),(764,881506399096678750456002289700),(766,28253675621),(767,11806488200064943972400),(771,129757741613220),(774,1153043015273152688),(777,1108007568553484435),(779,1031427680908812421),(784,7084410014100092207265),(790,130857387475110),(792,130857387614374),(793,139104127500388),(799,9335119977568653639776),(818,77380587539285586490171453),(819,1067479020399337619),(828,102266795630643),(834,1648378493627318318),(842,9445872513900345041101),(843,9445881518899972260015),(844,25390246427773483714920452),(845,1144045712696983726),(861,5192928284428645734134863525052598),(864,140753327489169),(865,1896082519909613618),(872,69823841719803698333499526),(889,1148552610255134870),(897,633902378359595158536289648774),(898,134698496720948),(910,1103508360865300532),(926,1153060608667254972),(927,9335151509363249078453),(928,1139534413736288409),(943,1153061708313116862),(944,10738671766),(957,314474552747727231760134938660),(958,119688341966159519812812806),(959,14499438098204019703812),(960,97318390186118),(961,14647012050793696116740),(962,1148553159608295574),(963,14610172612439680614406),(964,15089733908562725355524),(965,15089787958356128956422),(966,9445602248438907453503),(967,93394131665626430660116500),(968,59380540940324),(969,14351918195407746891782),(970,9408979025752925634733),(971,3547417),(972,8117414155484147122321),(973,837755300987019325),(974,1860053722890649650),(975,3481959),(976,810733699196231725),(977,3416379),(978,8707732492637753811089),(979,1076457628526428294),(980,810742501396193341),(981,1144037465621479585),(982,9371761230047985442942),(983,119989614136321549866778630),(984,16980598910),(985,3186971),(986,9445881505704087896241),(988,9003042531802677977221),(989,234973840395912376422046390803157348393671558875545618),(990,19647332235249081842401302),(991,3547421),(992,93998594453823910320685101),(993,62642404795702910430149475287049568262),(994,140204712960220),(995,108312365498509),(996,6287856492972325566014228819009542),(997,3252519),(999,11363649245956488470573),(1000,8449410519962276364451),(1001,105015240040582),(1002,34896852981155190941511212437272016878963886563334),(1003,125905893900451),(1004,563000534916046868),(1005,4612122903329330618397),(1006,3383611),(1007,6936813536363775402117),(1009,257522057164172485525500239908),(1010,1148549311250399316),(1012,20771296997876383748600649995941707782),(1013,2576128491667288936085706539925510),(1014,131403183644834),(1016,1148553160413692079),(1017,9224227823599723126931),(1018,3547447),(1019,3547451),(1020,1099007517064011940),(1022,3144083010451462239192467322085426),(1023,774708206148550700),(1028,468410099401359392),(1029,3252551),(1030,9224371956933029175443),(1031,3252549),(1032,3800484175735572308004),(1033,3252585),(1034,8671001142324062691491),(1035,8781690615065086386346),(1036,14610298737421724516418),(1037,2150173130585465956269840052797468),(1038,15053020595190753755202),(1039,2251609940124814520603068091187230),(1040,1067472972145860741),(1041,1144003375592931454),(1042,77380587633871623086645332),(1043,9076784490794282647705),(1046,141304223744096),(1047,14361985049),(1049,9408839397670125191322),(1050,1026909785281298532),(1052,3514721),(1053,729668911339962396),(1055,77380661420819881385189510),(1056,3449189),(1057,37782916828106973583417380),(1059,3383655),(1060,1035916984536039526),(1061,963859390498111574),(1063,126454038577237),(1065,89070240825428),(1066,810737003167514676),(1067,77078097897524392185446578),(1068,963858841145106578),(1069,864780198695960640),(1070,9445881512850846253229),(1071,114856365416451480232886332),(1072,729666712316706840),(1073,1134996176338190460),(1076,8449559144797226287238),(1077,75564763632451740893315206),(1078,3121463),(1080,36890519250726862565056394988616843398),(1081,9408875411621857665158),(1083,940942028866989159237881798692),(1084,128657491853396),(1086,14056905430107817787460),(1089,129757741490339),(1090,1835222),(1092,8486389583099551039621),(1097,77380661420849017570754696),(1099,8043699253277296517204),(1101,8080516166485946712196),(1103,140203236540599),(1105,77380661434348274533531793),(1106,9445872510600199241915),(1107,125906699329699),(1109,1396149973036736534),(1110,140203236540582),(1111,9408938480160462266546),(1112,9408708775686597656730),(1114,1112493574183149722),(1116,986391685037916307),(1120,139105067073728),(1121,8486065279939270631479),(1123,1148518522240155782),(1124,314474552636898127638983712804),(1126,125906363785364),(1134,792721505616273548),(1136,1139548708125474840),(1150,986391134744920196),(1152,1053962173263609884),(1165,1148520721598988442),(1167,1053962173263740972),(1178,9408979023553500029147),(1179,11806353092075317469213),(1181,1053962173263806516),(1189,58337570657900681810362502),(1191,1387164214527172653),(1192,2287666511357753344020),(1194,933445177628094913627862581308),(1203,74357940975877835846017202),(1204,9334908288042853114009),(1206,140753461706897),(1215,869298094389772316),(1217,1053962173263904832),(1225,65893984296366659362726035),(1227,869299194305028256),(1229,1711436585059000412),(1231,720660062145798165),(1232,1603406818917769252),(1233,9408902456312050704557),(1235,309521886043781438182393348146),(1237,71333523232275341860118673),(1239,93697912953314442981335090),(1241,1391671665398423588),(1244,9408852908468738728096),(1246,7084401007450525270044),(1249,1135035763589218428),(1251,628940037776913478527738871934),(1267,9002857884217620324500),(1273,1153051260737855664),(1274,14362091604),(1275,56523776100114064710279313),(1276,38385608647795939584688148),(1277,127005875372168),(1278,14462598659850004201478),(1279,1153061158020055185),(1280,584365431650461100515561529484),(1281,23575861470594266571079686),(1282,140753462198445),(1283,3416373),(1284,3088693),(1285,3121256),(1286,563017030879215676),(1287,563009334029066299),(1288,1711436585125773371),(1289,3449141),(1290,5192928283521803543248829630513286),(1291,140203505017030),(1292,612545078954991653),(1293,15237573608719084118066),(1294,2150158270771006118228631549427716),(1295,468407350152544276),(1296,3547457),(1297,1387141674270367764),(1298,3481957),(1299,11363649248705133256724),(1300,34714232175998011382568290275386300969195655241734),(1301,1697892797807722528),(1302,1697892797807820832),(1303,1153051262348337297),(1304,3383607),(1305,1720444884026351671),(1306,1396207697866973237),(1307,13171470721769148268582),(1308,75566940623001157109244051),(1309,9003074083391570092195),(1310,1099004215307944084),(1311,3416445),(1312,285875021662148324810427388638745753214757267080126470),(1313,9445602263833278357649),(1314,77378373745328265163382918),(1315,1387177408666705940),(1316,127006345191600),(1317,15237582615918338859061),(1318,11141324945),(1319,125909249466541),(1320,980563363678953434772801028141),(1321,11141415065),(1322,3375208),(1323,12953370788),(1324,1387141674135920659),(1325,7932820615056929751176),(1326,1153051262751400112),(1327,11363649245956354228269),(1328,11363757354887399489581),(1329,123709823656089),(1330,2531432),(1331,38091802690414730931755909915376074712606157455366),(1332,1153027620230914201),(1333,4612235504314728464413),(1334,1013405584475758726),(1335,11363649245956354187284),(1337,140204713009360),(1338,65969186582499912540895320075426480134),(1339,3547445),(1340,8670825501389309190301),(1341,130307497607301),(1342,3449143),(1343,126458870415445),(1344,10293580449398241935364),(1345,115460939186890867376906362),(1346,11879563398),(1347,99517413433497),(1348,1108016365720871078),(1349,3449209),(1350,3383679),(1351,135255702692038),(1352,1245281),(1353,38385793097221178323738662),(1354,37782916774043986845630496),(1355,2150158270771006118235229424582662),(1356,14093884496543291498551),(1357,140753461969089),(1358,1396185707433091094),(1359,134702322122836),(1360,17047486656),(1361,140753462198465),(1362,1013416029299327112),(1363,56221692169610204904169533),(1364,1130529963998928998),(1365,95668115996756),(1366,1603338098971279396),(1367,15101116552),(1368,25233776741),(1369,792376530320781445275872280607),(1370,4685765761137155276832),(1371,1031421083302281352),(1372,9445872513899338145965),(1373,11878793260),(1374,869294245496012936),(1375,1098981675319369875),(1376,1139516820744978580),(1377,139103724937397),(1378,129757473153200),(1379,14362542165),(1380,140204712976574),(1381,125357614235780),(1382,69824693149756),(1383,15301640289),(1384,544751954856225219438200324230),(1385,14020097521898190503981),(1386,569514080187864706471386988588),(1387,1153060608197271733),(1388,134153036538019),(1389,8412526042313049309316),(1390,12080390196),(1391,3416421),(1392,106114751643782),(1393,15436284006),(1394,139103590695093),(1395,106115154436232),(1396,106115154436246),(1397,9076622340864248823952),(1398,130857387704535),(1399,9224227823600461521050),(1400,869299743993495686),(1401,9408979017505716347073),(1402,1396149973036736550),(1403,569520426052045766827329421336),(1404,729663413110751364),(1406,1387138925356941332),(1407,837764099160416317),(1408,8782585446581245311371742926004230),(1409,135252212474006),(1410,117660629770304),(1411,792729752691826824),(1412,127008023019673),(1413,102816619552918),(1414,7674638256168789745804),(1415,77380587606836832525197396),(1416,7010609527556194648214),(1417,16040452232),(1418,1711436584052023349),(1419,19647258416743740181053460),(1420,11437481259347111985199),(1421,9076838541684244783250),(1422,9445881522748867313884),(1423,9224218816401341014189),(1424,63144820938417278664254574895078760454),(1425,127005875273864),(1426,9445872513900344877253),(1427,1148518522240098454),(1428,12148121736),(1429,933444572316526791981420437510),(1431,15033630816),(1435,1099008066954502340),(1436,125906363637896),(1437,619026846056096037842839535750),(1438,1603340847884836900),(1440,1153060609606852828),(1441,15369347208),(1442,1135006073687121981),(1443,11745411208),(1444,8707705475438841536675),(1446,74355948493304302486552710),(1447,11812495496),(1448,1148524020670529670),(1450,837768498280669245),(1451,139103321694361),(1453,11806208973589176360985),(1454,1031430429688086701),(1455,42041379166252701736802048373454774368),(1456,140200283398294),(1457,9445872510600199233693),(1458,140203236540591),(1459,9445877009802719969488),(1461,1107988324952621200),(1464,9445881521098324631742),(1466,1720497661725851710),(1468,1148522920890466438),(1469,9298167914030587977789),(1472,8449451058406706356308),(1473,14020097521897922068509),(1474,94905178138069340432818202),(1475,130857387671767),(1477,1135028616763637789),(1478,1040453574143393942),(1479,968378385771675798),(1480,105015173046408),(1481,1153047412648313005),(1482,139102986444973),(1483,1711436584052031539),(1485,725165861937872960),(1486,140754602819759),(1487,141304223498324),(1488,8486533697737938059366),(1489,94905362591999278646181930),(1490,1153060607593193645),(1493,1711437685778645052),(1494,9445872513898734166197),(1496,74357571982443518782259332),(1497,1387144423317872676),(1499,1098981675319402643),(1500,1153045214564393105),(1501,77380661420840771300737158),(1503,10469777436),(1505,1099008067222937796),(1506,134156191047876),(1507,127008962437299),(1508,1098984424501321892),(1509,1153027620230865041),(1510,76473560880942321618288692),(1511,11363757328498919055396),(1512,11363577188362316185625),(1513,468407350286786596),(1514,1711436585126092860),(1515,940942028867007175288410308644),(1516,126458199326805),(1517,15436791910),(1518,16577388646),(1519,968374537145335961),(1520,11363577188362316300313),(1521,1099004218327728261),(1522,123153825833025),(1523,128655344099495),(1524,71334187369106840803901597),(1525,135252682399907),(1527,6494001601654664929431),(1528,140753327751361),(1529,138004548853924),(1530,968378386040152217),(1531,968389381894627481),(1532,11806208975238779346969),(1533,11806488200064876650521),(1534,1135012669683114037),(1535,125906699329714),(1536,140753327726768),(1537,869292046472691846),(1539,11363757329598632009764),(1541,83566440718357),(1543,19647258416744840498020384),(1544,1139541012483932224),(1545,1130507972357013670),(1546,869294244891959449),(1547,1711436585125814331),(1548,1153061707843240112),(1549,1387141124380139545),(1550,1396146124611698710),(1551,1387144423317872660),(1552,9002853380617992962196),(1554,9372081002112122069045),(1555,11141415057),(1556,1711436584387567645),(1557,995381289220677764),(1558,1153060605781328045),(1560,1153060609405452493),(1561,140203236540614),(1562,13960249497),(1563,11812520089),(1565,66497856833785376866992273),(1566,1720444885033271358),(1567,1139541013557887020),(1569,1360017),(1570,16443564207),(1573,139101174407331),(1574,139103993372805),(1575,139104126533676),(1576,14093884482798926389303),(1577,1031415034176110676),(1578,11812503705),(1580,38388006873147058308923428),(1582,87971199090833),(1583,140203236565190),(1584,1099008066820260045),(1585,968374535937269896),(1587,38388006913679454955257901),(1589,1148522920622030982),(1590,9445602263833748177030),(1591,56825896815999337094086801),(1592,7121294495598011400220),(1594,869299743725060230),(1595,14832738502),(1596,1108007019066613958),(1597,1720506462113882234),(1598,1720444882952659003),(1599,9076798001593969991833),(1600,846776247359053957),(1602,1153044114986107073),(1603,1107989974220161199),(1605,117659287593004),(1607,1720444884831445023),(1608,123159664394325),(1609,15034138709),(1611,15033630805),(1612,1711437685778513980),(1613,519972560624343503476501620839113801875486),(1614,1153061708111863998),(1615,1144019321196298385),(1616,1947304454500553425822304321011718),(1618,1148547662855282864),(1619,11812274215),(1620,77378373722802569438535814),(1621,10738671764),(1622,837755300986986549),(1623,869278850789572753),(1625,141304223498319),(1627,11806208974139200626713),(1628,10883876259756947587076),(1630,1139514621720625180),(1631,999917328065290393),(1632,1098981675453816980),(1633,1139514621720789020),(1635,11806353092076257058845),(1636,11806353092076257107997),(1637,94905178138070439944429594),(1638,8449451058406706356358),(1639,14093884498192558989367),(1640,76471679358095995268432018),(1642,1139541008322428956),(1643,869298635421351964),(1646,1703885830812074789711195846787076),(1647,119686534126683053747281926),(1648,139100771754148),(1649,564532698138107373520033136656),(1650,1099008066954502308),(1651,8264956585624875040796),(1652,28683330126454147512456834814838543505086860197911),(1653,139103724937412),(1654,1157550457016320096),(1656,1135012671696379957),(1657,130857387352227),(1658,477897147109416773485173669941),(1659,1153061708850094302),(1661,127008962420909),(1662,1711436583582261277),(1663,815240603533221972),(1664,1099008067222937764),(1665,1720506457818873950),(1666,1153061708313116735),(1667,1153052362329874629),(1670,127008022913171),(1671,69217681669002059599462444),(1672,134155788370125),(1674,1153027619627049120),(1675,7121294495048188510236),(1677,129208119943341),(1678,1107986125795147926),(1680,15101100168),(1682,1396185707433091110),(1684,11437553318590417379350),(1685,9335038892430503157900),(1686,128654404575399),(1687,9224227824150619857043),(1688,1062970472097415308),(1690,1135009372758876221),(1691,11806353092076122857503),(1692,1715938534814793778),(1693,125906699329684),(1694,8523427186984063516806),(1696,1062975420973555876),(1698,9334899277543318429740),(1699,125359158239364),(1701,130306759041148),(1702,11806479192865823391789),(1703,38388006945207401595723808),(1704,9335178527111715979421),(1705,465521676315952699018382164108),(1708,11141292165),(1709,21103644591356310488466182758950109190),(1710,63144577091456966753701091441725644806),(1713,940942028867007175288410374204),(1714,9445872510597984395348),(1716,1711436583984922653),(1717,1711436584387829820),(1718,38387896057571878182969366),(1719,115463853326514027334213663),(1720,1098977826827436093),(1722,1387141674270367780),(1723,1711436585058664493),(1724,114362498449553),(1725,1153061709118496927),(1726,1148555359906701527),(1727,9445602263833278390425),(1728,9445872513899338367164),(1729,140754468774076),(1731,125358017388681),(1733,869290396399935622),(1735,923341289315139741),(1736,135255702692006),(1737,15772475607),(1739,1139540463466594500),(1742,87971199107205),(1743,604182445953955005702612222048),(1744,127006345191602),(1745,13208337187768711389231),(1748,8523220004908194398342),(1749,87421443276936),(1750,824246703410585736),(1752,968378385771675801),(1753,7010587004609114628248),(1754,95668518764678),(1759,1148555360443310255),(1760,1098977826827346053),(1761,130307430326404),(1762,8744783626015865897092),(1763,14020097521898190544941),(1764,1098977825887821971),(1766,1098981125563588761),(1767,1144013822228578430),(1768,1153035867575066800),(1769,125905893654661),(1770,15369371781),(1771,14093884496543895527471),(1772,982944340424173133789904551940),(1773,127005875388566),(1774,96768634192005),(1776,140200014921903),(1779,950359038251647110),(1780,633902378359595186578265948374),(1781,56825417187140972093513861),(1782,1720444885033402462),(1784,140753461706861),(1785,1107986125593821343),(1787,135255904018595),(1788,1099004215374815365),(1789,122060220711091),(1790,135252481073327),(1791,64986884071755370049175686),(1792,77380587633871627247984828),(1793,1107991623756079270),(1794,127008962560183),(1795,135805525598372),(1796,9334899280843463925804),(1799,1099008066954502349),(1800,139103590695076),(1801,130307497607292),(1804,9445872513900345123004),(1806,8080529691580627828893),(1807,56826413396900891879309452),(1808,12215058486),(1809,12214607926),(1810,134156191047844),(1811,140750441906336),(1812,1148524020469334150),(1813,75566534564927061634728111),(1814,140753461944496),(1816,8707709976289488380037),(1817,1153060608600146108),(1818,517249968732870609721648218416342255255558),(1819,1062975417147891845),(1820,9445881512852255801520),(1821,604182445695624027477013200992),(1822,486445391383273517),(1823,1148553157863170223),(1825,129757741736100),(1827,1139514622123343916),(1828,15385147558008749203476),(1829,103366241132692),(1830,9445872513900344877244),(1831,2398315446753187569689),(1836,8264983616569360810080),(1837,995401079154278453),(1840,4612235516962468044860),(1841,38388006945207401595723824),(1842,1950094376739184676),(1843,17114783968),(1844,125907034874022),(1845,11437553318590417379366),(1846,1153060607593390268),(1847,14020097521898660306997),(1848,9445872513900546457788),(1849,7748747065010334141907482415120414),(1850,4612235514763310235693),(1851,76473634730982207393046662),(1852,11806353092076055748637),(1854,9076622340864584392851),(1855,1139510223473713305),(1856,1098981675319369812),(1857,792724804889419921),(1859,14020088505351476314141),(1860,1139510222064361496),(1861,8117382639083049926789),(1862,103366240968837),(1863,7121298999746791448729),(1864,11363442076524667445268),(1865,117659824562228),(1866,11806208974139200823344),(1867,11806208973589176516653),(1868,11806488200064876847136),(1869,968376734759198867),(1874,1135012670756855861),(1875,507612242114560930430376452229),(1876,9372080991117005791285),(1877,1108003719927554207),(1878,9298194946623871098933),(1879,77380661326206349078790172),(1881,9445881521099733975103),(1882,9335106465119564177492),(1884,1139532208202743836),(1887,140754468847821),(1889,1148543805906665556),(1890,1153061708178972880),(1891,9445795929613713809566),(1892,140203572125921),(1893,1148557008570163405),(1894,1053968771273293926),(1895,1053965472738410592),(1896,1053962173935091798),(1897,75566940623001156840734867),(1898,9334908288042517373082),(1899,77077138554231572078747805),(1900,855784545118765200),(1901,5192928283521803664847668568522886),(1902,9408979025752925896892),(1903,7084387492801674715164),(1904,864793388674162741),(1905,1135012664851275829),(1908,9445881518898898723006),(1913,860278798561755269),(1914,140204712976613),(1915,5172633493308538213648956292317342),(1916,9408879909723054481552),(1917,95668116070537),(1919,1148518522240049296),(1921,707149264204234897),(1922,9445872510601272975533),(1923,1053967671761666148),(1924,1703885825068828591810717000187908),(1925,783714856385847430),(1926,7932883666001468752006),(1927,1053962173263577112),(1928,1099004218328064164),(1929,1441256888481579040),(1930,968358042457497736),(1931,1153061708313092311),(1932,869290396399902854),(1933,9408695264887715373203),(1934,1148548761561784510),(1935,1153051260939149457),(1936,5192928283520659867635906774245510),(1937,3813553571473073569255707299168401),(1938,1148518522240098457),(1939,1153061707842977937),(1940,127006345191574),(1941,1139539363417530501),(1942,140204578537635),(1943,1153060608197222573),(1944,729669461565677652),(1945,9297888682611179692156),(1946,6383303118964600709204),(1947,119686534126683053747314694),(1949,1026922973514604573),(1951,1012658528587207463445446500358),(1955,73751411787501398708486172),(1957,463042169349179571497212215443),(1959,14362091606),(1960,1144045712696983723),(1962,76473192175779617627676768),(1963,76473302856244059884986464),(1964,8449617691592382103648),(1965,783712657094131845),(1966,963869837133758550),(1967,99516876472404),(1968,8264871014483444801632),(1969,163424407381511107640194809860),(1971,435577381976939552254095751695084300730374),(1972,1008905833407463520),(1973,9371810785588483047585),(1976,968374537212338308),(1977,9335178535359395307693),(1979,66800715545551981398753420),(1981,15435874401),(1985,13288743048),(1986,139103724937389),(1987,9224444023324234522794),(1988,1040457420286083208),(1991,12885696576),(1993,9076829517443700564102),(1996,11363577188362450542621),(1997,108862725226629),(1998,9076622340864584482952),(2000,8043699253277296402579),(2001,139104127500332),(2003,1139541012484030548),(2005,572008833682432038),(2006,619035913036677177452637946002),(2009,129757741351045),(2011,4686035998006323953693),(2012,11806479210458210877469),(2014,125906632220845),(2016,14647102120587623063570),(2018,6936818041063988297868),(2022,11363649259700249575429),(2023,6973553838894898053144),(2026,6678464537692285845532),(2028,138552827412565),(2033,9224484556820459643050),(2037,1603411766384828452),(2038,139103590375605),(2043,968361891486441608),(2048,123707206115481),(2054,77380587633871626777960580),(2055,1153060606855192764),(2057,8080529691580627656851),(2060,1324114368627302439),(2066,887299847174111366),(2069,1139513522209923096),(2073,1139548708125507612),(2075,1153060609203855533),(2083,106115020202132),(2084,1148557009576755388),(2085,1622161),(2086,139103590424757),(2087,1139514622123278364),(2088,11363577191111229612061),(2099,6899897530218219479124),(2101,4685765761137155219481),(2102,314474552747727231760135004205),(2103,123315045777652445849600045),(2104,517250301749798462151743692890155155562524),(2106,1387199398966370324),(2107,1387190602873364533),(2111,968378385771700377),(2117,12148121753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bfa4d2c52d15ed 0x26fe07e83251e06 0xc8c1208e831dfd 0x25a620b896894e3) (w 0x2bde0dc83a10875 0x2afc6e082171091 0x212257dc319068a 0x38c4df8217044e)) (q (w 0x1ba45d08d70965b 0x273c296803900b6 0x2cc64f7898d0632 0x2332599c05b139d) (w 0x3459888eb01ba 0x273a466c9ef131a 0x23364668b318a5a 0x1446e4800f1091))) (q (q (w 0x3bfc6e082210102 0x14b447588cd0632 0x2bec4754b35939e 0xf7a57dc9cf0a5a) (w 0x2f6257dcafb166a 0x233457d841720fe 0x2bee4e7852d11d6 0x2bec0718b2d0691)) (q (w 0x14b447588cd0632 0x2a143594afb939e 0x228c76686610d12 0x118c276808103ba) (w 0x2bec3b3870b0d2a 0x23347bd89e1118a 0x118e4e7852d11d6 0x1a561d386571ac5)))) (q (q (q (w 0x118c5ed81050de5 0x23344e7852d11d6 0x4ba231cf7b13c2 0x31d40ed810500a6) (w 0x118c46283191b62 0x49a231c9cf109e 0x37402b8ae91e32 0x118c5ed46f381fa)) (q (w 0x213e3bb89e088c7 0x1d6a451c2ef0889 0x3dec42748cd8dda 0x29fc0ef8e26909f) (w 0x14b447589cf109e 0x1c34766484f939e 0x1cf42b78afb8e1e 0x2b4a596c66b0e72))) (q (q (w 0x1c041fd80d310ea 0x2d443da844a966b 0x13b63bb85cd09da 0x15f23daccfd139d) (w 0x298c63b85cd0a7e 0x213c1e583c909ce 0x1ddc59888eb03be 0x143423a8f7b13c2)) (q (w 0x13b62c984ec967f 0x1d1c1348137103d 0x6541608399187a 0x1c043ee8a8d1746) (w 0x4dc43a87b4826f 0x276427689ef07f6 0x3dec4f081df167e 0xe244628b3111d6))))) (q (q (q (q (w 0xf1c49483c91216 0x27b4231895f061e 0x213c1d989770796 0x2bec7008ecc8733) (w 0x1682276c56f0ad2 0x1c1c54c47b58346 0xe243b88b2c903f 0xcb438e89ed1666)) (q (w 0xe644c689cf0a5a 0x213c3e289ee909f 0x257c4bb88c313da 0x27841cc898d08c6) (w 0x8a43024a999ef6 0xb242db8e3895f7 0x19341b9827f0ebe 0x1cd42ec86891476))) (q (q (w 0x15a42768ecd07aa 0x1ec476587671532 0x1c744f6884f13de 0x2634231895f1186) (w 0x3dec4f0832d0732 0x1aec5ec437392ee 0xe44f7814f0ece 0x27844e7852d06e6)) (q (w 0x230c38e89ed1ef6 0x2634231895f12ee 0x2b9201cc32d0732 0x1d9458e43738bb2) (w 0x7745bc8b7088c7 0x231429189a513b2 0x1dac01c871711d6 0x273c296801d13de)))) (q (q (q (w 0x278438f8399131a 0xe644c683a91ef6 0x3dec80089e0803b 0x76571801d1216) (w 0xcb438e81530401 0xe400e89ed077e 0xe947b9892889db 0xe644c684ed1216)) (q (w 0x27b4388832d0e3a 0x1e522dbc039003a 0x27bc196871d077e 0x26342db89cf17ca) (w 0x27b401c87110732 0x39fc48545b7803a 0xc6c2db8929074a 0x23ac01c801d13da))) (q (q (w 0xe644c689cf0a5a 0x1aee072834a8b6f 0x3b343248abf1f59 0x229472687390ad2) (w 0x1c7418d84ed0ece 0x27b438883bf065a 0x27bc4758039003a 0x273c29685b700b6)) (q (w 0x273c53f8399131a 0xe620b8bf4803b 0x1d7470e8bf50f69 0x1bbc3b283c51daa) (w 0xe6620b87170642 0x252c13781650561 0x2aa469744ed9b16 0x1940338af11092)))))) (q (q (q (q (q (w 0x9043eb45b780be 0x1ed60258dd28e3b 0x2f2c78c8e3f1dfd 0xbfc3b685c30dde) (w 0x219403e86f68b87 0x34e1fd80d280fb 0x3b6a3ebc3d11afd 0x2852424c6ed16a2)) (q (w 0x213e38b86cd0d8a 0x3b52461c30315e1 0x23ae578808d027e 0x28ee22388c30899) (w 0x7546c58af11145 0xcca53fc3b71476 0x13a54cc309072e 0x2bc2027c0db01c2))) (q (q (w 0xbde226844705ee 0x20620b1c1631295 0xa4c5284aa98f5e 0x2cc637a8c7e965b) (w 0x16da59fc1d11955 0x13222dbc2a9118a 0x1c1c3ea44c9879e 0x318c5748f188fab)) (q (w 0x219a5a5c057020a 0x287437b85551c92 0xcec18582110be2 0x194432a8a59066a) (w 0xb6c34d45558192 0x2b8c08a8b3296a7 0x2cce00e89450716 0x29b44ec86911af9)))) (q (q (q (w 0x278446289a50a46 0x273c5accae31ef6 0x744a2838b0e16 0x172a599cb3313de) (w 0x24d4348869f14da 0x25da49ac5690b1e 0x1c445ac4b339666 0x45402d89ef1666)) (q (w 0xe7c5acc9cf15c6 0x2de25b4c01d128a 0x19456a4b6d9772 0x13c0c3818100ce) (w 0x3dec4f081d30ae6 0x2b5649483c315c6 0x2b5448583a116b1 0x744a28b3316d2))) (q (q (w 0x164c5b68b7095ab 0x16c4f7852313b2 0x3dec4f088c5139e 0x10b47568ae3022a) (w 0x1dac56a801d128a 0x273c02d89ef0e2e 0x2b8c08a8f7b13c2 0x251456a842d1d5a)) (q (w 0x834464405b803a 0x3ab44d289ce9193 0x744a28ad5085a 0x3dec4f08ae303a6) (w 0x242c53589ce934b 0x744a28309134a 0x27b402d89770e02 0x16dc0c3405b95aa))))) (q (q (q (q (w 0x16c4c681df009e 0x13e7bd89e115c6 0x111a2dbc0c71659 0x230e1dc8a451186) (w 0x1014494839312ed 0x11342238ae105e2 0x77c00e8945118a 0x26341c48f7b13c2)) (q (w 0x25da4d2cae300b6 0xe5c494890b009e 0x251400083ad075e 0x13e1c4805b003a) (w 0x16c4c687751349 0x273a485cf7b13c2 0x13e48589ed009e 0x242e2918b4b13b1))) (q (q (w 0x27845718a631319 0x744a280011ef6 0x24a64e789ed00b6 0x278457181df1955) (w 0x25de02d898d1ef6 0x3c4081878d12a1 0x148c4ec8057025e 0x2b8c0ef8945118a)) (q (w 0x26344948775009e 0x273c7bd89e100b6 0x764bb80c1003a 0x263457188c51215) (w 0x744af89cf00b6 0x13e00a8284803b 0x22f202dc52d10a5 0x11c020852b155e)))) (q (q (q (w 0x21c042807f1556 0x11e1838a1e8083 0x1d8a03fc0cd066d 0x10d2042c75d0d46) (w 0x197c3564087831a 0x297c10689b2850b 0xecc4584337860e 0x197c7c3478d8636)) (q (w 0x22f64fd801c9163 0x11d234dc60f0d35 0x175c00e44758c1e 0x17762ee801c8baf) (w 0x720fdc60f03f5 0x1a3400e46238c46 0x18a6314801c8d1b 0x72317c62f0039))) (q (q (w 0x18b400e462b8c56 0x93e307824e8c5b 0x21ca23cc60f08f1 0x1bc400e48738c1e) (w 0x1bae375801c8de3 0x72313c6270039 0x177c00e42498492 0x1a1e343801c8bbf)) (q (w 0x72349c6930039 0x11dc00e468f8d1e 0x90e121801c88ef 0x72312c6250039) (w 0x93400e4247848e 0x2316579801c849b 0x721a6c34d0039 0x2d9400e490b9832))))))) (q (q (q (q (q (q (w 0x205e40b801c9253 0x724a2cc450039 0x33cc00e495f942e 0x2636652801c92ef) (w 0x724d2cce50039 0x343400e49b39c1e 0x276662f801c939f 0x724f0cd7b0039)) (q (w 0x33ac00e49ed9646 0x27ee564801c93df 0x7250bcd910039 0x36a400e4a639b26) (w 0x2abe576801c9557 0x2d9a564cbbb0039 0x33ec00e4ad58c1e 0x17ae2f5801c95c7))) (q (q (w 0x72576cb1b0039 0x2a0c00e46318c62 0x2bce5c6801c9507 0x7258dcd1b0039) (w 0x34f400e44a5894a 0xbf617e801c9647 0x72584cb090039 0x30cc00e4b2d9dea)) (q (w 0x2d66764801c9667 0x725b2cec50039 0x327400e4b37966e 0x2da6794801c96cf) (w 0x72212c4250039 0x268c00e4b6d9e4e 0x2dbe5e3801c9347 0x72544ca890039)))) (q (q (q (w 0x3e2400e4b719df2 0x2b0e561801c96e7 0x725bbcf850039 0x368400e4b7d9c0a) (w 0x2e266ed801c96ff 0x178a368c6d10039 0x37dc00e45e38c1e 0x2e1e5c3801c971b)) (q (w 0x72547ca8f0039 0x28c00e451d8a3a 0x222630788888147 0x72456c8ad0039) (w 0x227c00e485790ae 0x2926524801c913f 0x723f8c7f10039 0x183c050401d94ba))) (q (q (w 0x29763078f508143 0x2d4a4ffc60f13fd 0x103c3af460f8c1e 0x16c4304b538d22) (w 0x2e861e5844c9733 0x18ba5d3c3af1445 0x35e25d4cbdd0492 0x15cc57f4baf89d6)) (q (w 0x182c39e8665045e 0x179431983890ee2 0x1b9c429800d159a 0x6c22e8457094e) (w 0x10b402d88610e86 0x804553460b8082 0x2b3437283890742 0x1d0c00d8853001a))))) (q (q (q (q (w 0x2154216805b10c2 0x25fc4a642018c16 0x3e601d80f88c17 0xdec1bc80290119) (w 0x3a9c15a8a0104de 0x19409f81671806 0x1041e084b90986 0x3dc40828d9c8053)) (q (w 0x111c7558ae082cf 0x10437086d5089a 0xdee2b0872886f3 0x232319c04115c1) (w 0x104439408d8082 0x21ce0208af08ccb 0x2cea435c04110d5 0x104536497f8082))) (q (q (w 0x135e02084d69403 0x1e023d3c0410f4d 0x1045a647818082 0x2a9e0208b5094db) (w 0x31aa570c04116f1 0x1043e94af18082 0x2cee0208c748fa7 0x127a00cc0410031)) (q (w 0x104174449f8082 0x116e020845a85d3 0x2be2254c0410951 0x1042534af98082) (w 0x1176020845c894f 0x300a22bc04108ad 0x10447e4b4d8082 0x226e020889a91fb)))) (q (q (q (w 0x2a125a8c04118d9 0x1042694a858082 0x2de60208d8a89a7 0x2b22555c0411555) (w 0x1046544ac98082 0x2ee60208dfe976b 0x38a25ddc0411bcd 0x1045914bbd8082)) (q (w 0xbf602082fc9647 0x20fa5e0c0411e41 0x104212483f8082 0x2f1e0208f0c884b) (w 0x21c25ecc0411e31 0x10473b48718082 0x2fb60208f9297b7 0x333229dc0410a75))) (q (q (w 0x1043684c038082 0x4f6020813c8da3 0x1182602c0411b69 0x1040c444618082) (w 0x28e02080a28313 0x1c0a2cec0410b39 0x10467a47038082 0x29160208a449813)) (q (w 0x231a606c0412049 0x10478548c78082 0x252e020894a9833 0x21a20c2c0410309) (w 0x10450a48698082 0x178602085e0942b 0x2b422a8c0410aa1 0x1043794ad18082)))))) (q (q (q (q (q (w 0x13b602084ec8de7 0x21222e1c0410b85 0x10442748498082 0x23ae02088ea909f) (w 0x29fa51dc0411475 0x10417b4a7f8082 0x58e020816285ef 0x24d25a5c0411695)) (q (w 0x10446149358082 0x23404584428083 0xaa47d6408b90e6 0x7d2461c01104e6) (w 0x2d320fac32704f2 0x9e617b8a450392 0x253a611c3af1705 0x31ec1b04c2f94ee))) (q (q (w 0x12604380489867 0x3bfc60c80811e45 0x232043c9bf1bc2 0xb9c7ad8c398202) (w 0xc8c00b87df1c62 0x20b2043c9bf010e 0xb9e4e589e317ca 0xd7a3efc3271cb1)) (q (w 0x10fc3198c418202 0xb9c3b98988887f 0x3d5439d42e793c6 0x311e3728e00988b) (w 0x170a537c3ab14dd 0x3c409745c3881a 0xf8c028838912a2 0x2f645e08849177a)))) (q (q (q (w 0x256c44286ed1b7e 0x241c06a870b0b86 0x2f064e582ff0fae 0xe241ca8a4512e5) (w 0x2f6416b8c369893 0x315e17f844d088a 0x25cc6928237186d 0x1f845188c570772)) (q (w 0x2f044f289cb1f32 0xbfc3eb89071892 0x2d2e5a588849893 0x2cea62bcb3b0895) (w 0x291262dca4900a2 0x10245ec4c5f8772 0x22f2632cb51088a 0xbfc59d805113fe))) (q (q (w 0x2340918ae698d3 0x2f2c534844b1db2 0x2f04624895b18d2 0xb9c4f188e705fe) (w 0x2f0643983808247 0x1122624cd2d0709 0x43e08781a50332 0x48c634c52d1395)) (q (w 0xb3457884208247 0x1abc05481a915c2 0x5a054c75b0eb2 0x3a6c1bb827d1bd6) (w 0x73c3ad8de90c9a 0x311213eca150d12 0x285633483d90cfa 0x19847678f171109))))) (q (q (q (q (w 0x289459e86710d1a 0x2794106894f0fce 0x311632789cb17ca 0x311662286731249) (w 0x285476787310309 0x278c1e286690cfa 0x5143cc884e830b 0x12ac31f4a159d9e)) (q (w 0x1cc639883c5142a 0x19c43988f571149 0x277c6228973078a 0x27944f182e70cd6) (w 0x304091898917ca 0x1cc64e580d5120e 0x22142848aad14c5 0x8344a787e7144a))) (q (q (w 0x2c742ba856d1d9e 0x25cc4c48be513ca 0x241c4608739078a 0x9fa50ac9cb01aa) (w 0x1abc10c864d05da 0x1ce41e28e1109c6 0x15d42b68ecf0bb2 0x28544ef8c45963a)) (q (w 0x26245f289e51182 0x24944e580d5120e 0x31ae34680a8942b 0x1f3c4b9839912b5) (w 0xe66106839f1766 0x1f9c51285091559 0x277c1068c6b0732 0x249450a86c50dca)))) (q (q (q (w 0x279429688e71182 0x354483898917ca 0xb4c21043999396 0x1d6c32681a9010e) (w 0x21e3448cf704fa 0x3b3a13ec223002d 0x1b142b68575010e 0x1ce439e86c90d9a)) (q (w 0x241c398839907b2 0xb9c46080c101aa 0x279429688e713c6 0x272c091898917ca) (w 0x3a6c13e8b5e810f 0xf0c154856d0aea 0x256c01c897284fb 0x4b201cc3070612))) (q (q (w 0x3fc1ed87570fe6 0x5c62282810c26 0x239c11582250432 0x1a4434489cb0a5a) (w 0x3b3a140c9e50152 0x117459286130a7e 0x38447d986070bb6 0x239c02b8b1d0502)) (q (w 0x2a434489cb0a5a 0x138c2bc428193ca 0x1864239882718ee 0xa044ef86350ba6) (w 0x2a43f08681108e 0x2c744428039066a 0x31ac29688e7065a 0x2f944f283891cce)))))))) (q (q (q (q (q (q (q (w 0xa0646089cb1312 0x2b2c243846b1d9d 0x1a2430c8473104e 0x211c02b80a90d02) (w 0x239c01c83350fc2 0x277c2e986350a5a 0x26245f289e518d6 0x1b9444283999396)) (q (w 0x23041c48e670502 0x272c4c48be513ca 0x25cc13e89248503 0xe841c5839f120e) (w 0x1b9429189d50732 0xa0439c873d0d8a 0x262429688e71182 0x3d840c2427d9396))) (q (q (w 0x241c4b989250552 0x23041d0838b073e 0x272c4c4852d11ce 0xb9c091808704fa) (w 0x2cf4346418593c6 0x18fc4ef8f17041a 0x19cc492866b0ce2 0xe419a87e7144a)) (q (w 0x2f944f2852d11ce 0x614442864f1396 0x48c4c4808704fa 0x10d2043c9e305ce) (w 0x31aa091c3e9035e 0x6163b2870b0dd6 0x12d41f38da30865 0x211c5108a770246)))) (q (q (q (w 0x174c37b886510de 0x18d45328a2684fb 0xc241ca83328503 0xe565ec812e85cf) (w 0x1c342ee86870c99 0x2a9c2fb808c8733 0xd0c18f8f6887d3 0x278c1e586e7068e)) (q (w 0x367a1a3c0871282 0x21c4a086e701ca 0xd1c64b84b593c6 0x25041e58c4b1396) (w 0x34a1a3c9e3010e 0x2fec40088050bfa 0x24a421040d38e0e 0x2b92271c9fb13c2))) (q (q (w 0x2edc0bf45f78bb6 0x250437383d71d12 0x5fa2fec9e3010e 0x1b9c56c8abf096a) (w 0x5fe043894113c6 0x224c271824f04b9 0x5c025801b0eca 0x1b5436d8319063a)) (q (w 0x5fc1df83470dbe 0x2cbc4f186e71b92 0x1d6225ac0871282 0x122c2cf8b4f0d4e) (w 0x40344498c93180a 0x27943b289cb029e 0x26242fb81150b72 0x12d46e08017068e))))) (q (q (q (q (w 0x250459786e71b92 0x15c73389e3010e 0x262408a85b913ca 0x4a25acb2f068e) (w 0x7ec33886e309f6 0x29c3b28a730d6e 0x34740288251024e 0x6c38586ef1dfe)) (q (w 0xd1c37380fd1712 0xcf47b4833f13c6 0x12d41148b2f02fe 0x18b20fdc0871282) (w 0xb5c5ce825f08fe 0x1a344f08421150a 0xb5e3b2870b13f6 0x7a419ec4752095))) (q (q (w 0x4b40988dab01fe 0x4542fe82d700ae 0xefc25a8f69067e 0x21c4a089e302fe) (w 0xd1c59781fb0036 0x5fe3468758810f 0x26920f4c3190f71 0x3941ab41fb8cd6)) (q (w 0xd1e23b851a85af 0x18ca1abc22d0d75 0x12d6632847f8392 0x138e18e831f002d) (w 0xdea2dcc3971421 0x4fc568437b875e 0xa661748b4d0532 0x25042fec0191395)))) (q (q (q (w 0x21cc0ea842d19ce 0x18fe48382a9010e 0xddc00b822313ed 0x17c31f817d1e96) (w 0x101420183b70552 0x18fe483887303aa 0x35a440e906f1d0d 0x63408c878b1ece)) (q (w 0x10d420e8d77012e 0x272a35dc3ad0866 0x267445d85b78b6e 0x1b8e04383ad136e) (w 0x1cc6375868d0eb5 0xc1c5e7820b0dc5 0x281c51f8087124a 0x12cc27746e38fde))) (q (q (w 0x35dc64c8bab0a66 0xeb437d8c3d0e8e 0x1ee62eb88ac89df 0x1fce17f8c37165d) (w 0x224e1d68657066d 0x21ec35d87f31311 0x22ec6038a13100a 0x2bd411b89b7133a)) (q (w 0x249418386e306a6 0x8dc52b46bb810e 0x16da460caf50fe7 0x22ec4018a07147e) (w 0x21c1d689b7133a 0x10cc16f82588b6f 0x82c46089890b6e 0x2bd411b86bb0406)))))) (q (q (q (q (q (w 0x21c49283ad0dc6 0x1aee2ed845c8b6f 0xfb471a8f3f0875 0x207440d898907de) (w 0x1cc425785050eda 0x1ae437f89e50bf6 0x1c8c633829b0df2 0x26dc4ce88bb1aee)) (q (w 0x21ec40287e7144a 0xc1c53088931426 0xeb41f18657041a 0x24942db89df010e) (w 0xfbe54188848537 0x1b8e25e84b90915 0x23743ef817b1c39 0x122c0468c1908da))) (q (q (w 0x21434886a50206 0x14fc78e84c70f0a 0x1c5c37686e30aee 0x15ec21684f10036) (w 0xf8c043871f0002 0x3b5c27840859396 0x5ee27b89890036 0xbfc59f8b4f1ec1)) (q (w 0x1e3a0bdc05702f6 0x3e6406a85778ac2 0xd3c043817b120e 0x1f7e38988cc8dc7) (w 0x13c4275827b0119 0x1db454289890d62 0x1d8c3ad864d0b3e 0xf8c37686890e26)))) (q (q (q (w 0x241c74d80169127 0xbfc4b98291169e 0x279400d83fb0df6 0x3b3c32f85d91126) (w 0x117c23684690dc6 0x230602b834f010e 0x3fc30987ab025d 0x86411586c5002e)) (q (w 0x17643038bc31126 0x122c2708ecf0cbe 0x1a8c3ae45d980ae 0x1bb478e85990e2a) (w 0x284c43d8c9913ca 0x1b8c48385051f32 0x230424585d902f6 0x221464b8057010a))) (q (q (w 0xd3c04383ad1396 0xa6c49285b707c6 0x310c59d8a48810b 0x210a0bdc24905fe) (w 0xeb432b820d0c6a 0xa6c5f689de8537 0x2cbc492808708ea 0x16de042895b0dde)) (q (w 0x3d843808a6b120d 0x2d8409689cb12e6 0x21c02b80391606 0x256c2db81050dde) (w 0x227a01ccb2f010a 0x1bbc12483650dbe 0x16de01c808512b6 0x4042ecc0570849))))) (q (q (q (q (w 0x2144ad80390b6e 0x15c17e4039965e 0x18d42e9906c8b6f 0x2d2c00d46a3875a) (w 0x214597803912b6 0xb942558ef68073 0x14413040859a5a 0x1a94348808d1ed2)) (q (w 0x246c24b875d0ec6 0x41fc07e8101010a 0x1bbc20b8b610baa 0x1be4380801b12e6) (w 0xe44a08319010e 0x306409342e59696 0x7a41148e3a824f 0x29c63144978dd2))) (q (q (w 0x11cc22f8483110a 0x174c028861d0bea 0x21ec42388410c6a 0x277c32b872310ea) (w 0x92477f8241092e 0x24941d38319046e 0x25040438b4b1312 0x3e72172c2e50072)) (q (w 0x2bc407e80511ed2 0xc64172836506c2 0x6c01c89410dde 0x15844e542e59696) (w 0xfba24bc08706cb 0x2a3437d8e750c6a 0x1ba44ef8ad310ea 0x25044f286c90d96)))) (q (q (q (w 0x249404383b10072 0x1b8e17f8c5487df 0x250400d87ab8452 0x80c37148438072) (w 0x277c32b8b3d0dc7 0x21ec420801b1086 0x24941d884970e4a 0x224e04389e50df6)) (q (w 0xc6c4b983fb026d 0xec401c8941060a 0x2b2a09bc925010e 0x370402b84771086) (w 0x1c9443a8893026e 0xb944ad850d092e 0xe44a089e50df6 0xfbc49280870762))) (q (q (w 0x38c59f4137910a 0x250400d8137120e 0x34bc7b441378072 0x262438b8407182a) (w 0xec45bd8973120e 0x21c38f83890736 0x4dc01c8941124a 0x125e3198ac887df)) (q (w 0x1adc119809b00d1 0x11a427086071a62 0x1ca404340698cda 0x13c418787c08137) (w 0x30541de898912e6 0xd0c04d8561120e 0xb944ad8087124a 0x28fc01c894107de))))))) (q (q (q (q (q (q (w 0x1ae42fd43bd8fde 0x2b7c04387230a0a 0x80c39487ef147e 0xfbc04389cb077a) (w 0x29121dec7ef147e 0x76c55344f18766 0x241a282cbbd088a 0x2a141aa436586ca)) (q (w 0x15c0968dab01e2 0xd5604387230d7a 0xd1c05d8085070d 0x98412f83e31ed2) (w 0x36ac0d68a85086a 0x1c5c18d812d0262 0x1bac3e4897300ae 0x288454586f70c6a))) (q (q (w 0x26241aa888110f6 0x21c4db899d1176 0xfbc09b82e512b6 0x2161de80391282) (w 0x2a9c05dca690119 0xbfc12f8b6d048e 0xd5631a80570eda 0x30da1dec1db18b9)) (q (w 0xc3c50d47c1848e 0xecc4e5897309fe 0x2cf42fa82030686 0x2f6431987c10ba6) (w 0x21c02b81311b56 0x256c43d884110ea 0x4dc042835505ca 0xd921aac0391282)))) (q (q (q (w 0x26c02b81311736 0x21c042842d06aa 0x1aa44f0408587de 0x18141308889150a) (w 0xc74271804b0c12 0x8a41a486df0db6 0x250409b82e50dd2 0x195c04242e58072)) (q (w 0x249404382e513be 0x2a2c5588242810b 0x26c02b887b04ba 0x37400b83ef1ed2) (w 0x38c483856101ca 0xe44a080851396 0x26e04389250cae 0x389400a88af1921))) (q (q (w 0x272c27181371a22 0x277c2ed8f590dd2 0x39406e80170136 0xe601c8941010a) (w 0x2400880e90685 0xc7410b8348810b 0x177c12188ac8137 0xb9631a8e74826f)) (q (w 0xd5610b824314ad 0x2cba1b2c6fb1419 0x2f7470140398072 0x138e18c834887df) (w 0x2832172c6fb05c9 0x21bc35e8a770aaa 0xea431a86f7143e 0xc9473e44ff8192))))) (q (q (q (q (w 0x256c37582491087 0x219c37b8b210c6a 0x281c518880510f6 0x6c54c87e11426) (w 0x89400b894113be 0x80c10a82210446 0xe44db899d1176 0x25cc63488e7085a)) (q (w 0xb641274893810e 0x233617a8c549183 0x237663488e70072 0x1c945038507148d) (w 0x1f240ab88810fde 0x23720abc7011602 0x3f45b048939126 0x1bac1a388849237))) (q (q (w 0x246c4ad8bd30c6a 0x80c10a8223002e 0x6c1d188930072 0x21c2168c6911ce) (w 0x1241a9401791ba 0x21944378a311442 0xc1c37b8bd3143e 0x5e00b89de8037)) (q (w 0xf044d58ae11e35 0x3542bb90508093 0x22161128c548aef 0xbd463488e7002e) (w 0x422c4a040178072 0x31a44738039002e 0x1e644bf8180802f 0x5f42a787fc8f33)))) (q (q (q (w 0xc241cb8701030e 0x1f745468a408ffb 0x1f6462c88751462 0xc241cb8701162a) (w 0xab41018a988fb3 0x193c3fd82d31426 0x6842e0836f011a 0x1f642a781810266)) (q (w 0x2a9c59d89e512b6 0x267445d87fd00be 0xf8c01c83cd050e 0xc2404383970e02) (w 0xdb413185b88fb3 0x1f8450987dd10f6 0x3047b08a47042a 0x1c041cb83090fb2))) (q (q (w 0x25041f1863f12e6 0x21c5cd8a871d1e 0x26241e6815305e2 0x17f2131c039002e) (w 0xe400b898905e2 0x98c59745fd810e 0x277c02b8b4284c7 0x18fe01c86f70c6a)) (q (w 0x241c1d78f991395 0x205a3ecc08704c6 0x281c433863f0d1e 0x2f64220826f0fb2) (w 0xed41788b2f148a 0x17f400b89890072 0x41d415a444192b6 0xd94437864f14ee)))))) (q (q (q (q (q (w 0x2d0c4ef86350dee 0xe400b898905e2 0x21c1318907075e 0x18fc3b689e48c7f) (w 0x27c04c88e70192 0x2dfc131890703b6 0xbc420084450642 0x5c4c48039076a)) (q (w 0x6640cb8b108c7f 0x29b43678b1e8fb3 0x18fc3ec81e5011a 0x17f422084010642) (w 0x262401c83b504c6 0x2046024441802e 0x2f2436383ff0116 0x11044a082210636))) (q (q (w 0x262401c83b505e2 0x422c64b4017802e 0x272a01cc9cb0072 0xe44a0830914d6) (w 0x21c00b89730e02 0xfa200bc263120e 0xf1c22240398e2a 0x2646a9408785e2)) (q (w 0x1b047f58b6c8117 0xfa662d88bc84c7 0x2f641228bef15d1 0x11063b6850487ff) (w 0x11120abc3a302ad 0x7145bc8b4d0806 0xba2282c3b505ee 0x2d3470f4295852a)))) (q (q (q (w 0x7161da81c516f2 0xba61da82e90555 0x2d922fec3911d29 0xed413c463f89c2) (w 0x1f66554849a84f3 0x133626684d10c31 0x179a268c52d1361 0x139c3b58b9d1402)) (q (w 0x27045ab88fe8bcf 0x26c456683a30742 0x2b143008c548c33 0x271430c898105fe) (w 0x348424484750bce 0x134446f805709ce 0x186629589b08bcf 0x224e2f387fd802e))) (q (q (w 0x237a45dc2ff186d 0xeac52f44d189a2 0x23764238a54917b 0x224c4dd8635099a) (w 0x174c2f389ba9127 0xcd22f3c7fd1126 0x370a0acc15b02b2 0x198449a86710016)) (q (w 0x237c02b8b591a42 0x1d9c2f386eb0a5a 0x18ba0adc9b1138a 0x32449c6f108ee) (w 0x239e4c0815b022a 0x3044b5839313f1 0x4c4020891d01e2 0x1d04483c953154a))))) (q (q (q (q (w 0x239c17e877503be 0x56c2f384d100ae 0x1d042db890682b7 0x1dd42f3805703be) (w 0x1dcc17f8a4485fb 0x56c3fe47418772 0x4c00584d482b7 0x257c2564775802a)) (q (w 0x15a429189b508ee 0x14b446f8a0109a6 0x175c76589291362 0x26c2256c15b0bce) (w 0x239e4e284d3959a 0x2ddc48e839f095a 0x239a256c5e702b6 0x24741cf84ad0ece))) (q (q (w 0x1ff42f3815b16ee 0x19dc4d944ad9302 0x14ac00b46778dca 0x1ff64d885690ecf) (w 0x14b446f82fd0ecd 0x1ff43ba88c5138a 0x56c33b84ad1362 0x26e44e2415b8bce)) (q (w 0x148c17e81df136a 0x56c295801709a2 0x2a820adc9b1095a 0x144a17ec7650ee2) (w 0x130c6a044ad8d0e 0x7660ec801689a3 0x5a289c76f002d 0x1ddc00b46778ee2)))) (q (q (q (w 0x15ce2b980168ecf 0x5a0ebc1d7002d 0x1dac00b41d383a6 0x137e26f80168ed7) (w 0x5a2b7c56f002d 0x164c00b45718ae2 0x163e2c780168b27 0x5a2c8c591002d)) (q (w 0x165400b45978b2e 0x16ee2dd80168b2b 0x5a273c4e7002d 0x16fc00b44e989d2) (w 0x77e0ef80168b7f 0x5a2b4c569002d 0x163400b456b8ad6 0x7360e680168b1b))) (q (q (w 0x5a0e5c1cb002d 0x78400b41c7838e 0x7760ee801683c3 0x5a2e7c5cf002d) (w 0x172400b45c58b8a 0x172e2e580168b93 0x5a2e3c5c7002d 0x169c2bd40178b9a)) (q (w 0x16862d385a08af7 0x79a2d1c5a70b45 0x169c2bc41e78b4e 0x7962d381e48af3) (w 0xbf22d3c5a70ef1 0x20c2a842fd8ee6 0x17363b68b528aa3 0x16f23b7c39f0f9d))))))))) (q (q (q (q (q (q (q (q (w 0x20423045bd89c2 0x48e1c7812288c3 0x3d8a051c0810145 0x63c6b7438f807a) (w 0x1dc62168c08831f 0xb020cac7070329 0xeb446442c18e0e 0x1de637d8e748eef)) (q (w 0x1fa22e0c7010b81 0x77c2e747cf8722 0x1ff634786b48fd3 0x1dd2464c08d0c66) (w 0x17242a4870d201e 0x15261e58bad0b9e 0x15bc2b48a630ee9 0x237c18a81df0a92))) (q (q (w 0x18644d8852d0a46 0x123403d807900ea 0x56c49c84950926 0x15a43ba45498ee6) (w 0x241e39d8e4d11cf 0x1c3c3ba856f1cd9 0xc5423b8b329237 0x1e403a86dd0a46)) (q (w 0x1254249848d00f6 0x1dd4295858e924b 0x1a3405486710eb2 0x271438585490eca) (w 0x12dc00549359362 0x24d24a0c489090e 0x26c449286e710ae 0x11ac3ba4857938a)))) (q (q (q (w 0x14544af84870b32 0x134291831508ee 0x215c18f831d09aa 0x1ec03c8075124a) (w 0x271424a8493091a 0x1364d8852d11be 0x1dd62ef82431125 0xc5410f83471819)) (q (w 0x237c2eb8e1113de 0x1d4296800d0a46 0x124c246807b00f2 0x26c42a48981092a) (w 0x148c4d8404d809a 0x1343788549936a 0x1340ad8938809b 0x56e29688de809b))) (q (q (w 0x241a42bc4e70d6d 0x24e41e586e71c32 0x18643b9804d0bce 0x24962b7873c920f) (w 0xf2c483870d1235 0x1dcc02685e71272 0x15bc47349078c32 0x139c2e248e78c32)) (q (w 0x24d630c8cb31237 0xe241c688a512d5 0x24d42c989c509a6 0x24e43738ba5123a) (w 0x26042a4804d0bce 0x229630c8cb3120e 0x24d6376859319ed 0x1ce41c484d3138a))))) (q (q (q (q (w 0x2294473870d0cc2 0x179c49c86e71966 0x260430c8549009a 0x29c2e2404d920e) (w 0x13a455340a78b92 0x239e1148e24914b 0x18b2266c5d30999 0x1352483c6b504a6)) (q (w 0x13324a9c31f063a 0x39426a44cd8c6a 0x256e295876689ab 0x300c47f495f9362) (w 0xea449c891d12d6 0x341d183a70722 0x1344e089c509a6 0x257c4c089b10a5a))) (q (q (w 0x24764d8852b0ed6 0x12244afc52b09d1 0x1294081808d1df6 0x1222252c4771362) (w 0x16540468efb09d2 0x2abc16c84a50c32 0xd3623b834d0bae 0x1522252c2291b91)) (q (w 0xd364d8815b069a 0x152623b84e70901 0xc524b9c4770901 0x1d4291852b0a92) (w 0x124c246807b00f2 0x17124c4c9b1092a 0x164c2e2499d89ae 0x1adc2ca87a6936b)))) (q (q (q (w 0x12fc2e285cf0d5a 0x26242448d87097a 0x14ac18a847709ce 0x1ec03c80750a46) (w 0x26c424a8493091a 0xd2218ac34d123a 0x32fc0ad434d823e 0x139c00b47a79362)) (q (w 0x2474365834d1313 0x145c18a85e71272 0x17221a6c7a71bf6 0xe242a7834b023e) (w 0x381c32787230e42 0x28fc3cf84cd19c6 0x1bec13388871116 0x145436286ed138a))) (q (q (w 0x1e403a87a7069a 0x1254249848d00f6 0x24e448e804d1382 0x37ec28b83150bce) (w 0x13341148ce2823f 0x1e403a888b0f3e 0x1254249848d00f6 0xd3618a85e71272)) (q (w 0x1bb428a84f91775 0x1341a68267138a 0x47c18a85e71272 0x12c458184d4823f) (w 0x24e437a8319020a 0x5a1a6c3150bce 0x56a26ac4e903c2 0xd364d8810b069a)))))) (q (q (q (q (q (w 0x4bc22581030c65 0x26c40ad805703be 0xde45ff415b923a 0x23fc67181d90792) (w 0x28fc3cf8cfd099a 0x25ac13388871116 0x56c5538873138a 0x1ec03c807509aa)) (q (w 0x270424a8493091a 0x24e448e89b1009a 0x1ca0adc3150bce 0x2704269800d0752) (w 0xc542f38939009a 0xde64d8852d11be 0x11a423d857d0b89 0xc742ed88af0c12))) (q (q (w 0x984165824f0a76 0x134374822909ea 0x15c1a6811f123a 0x24e44d8852d11be) (w 0xde44e283150bce 0x237208fc15b1302 0x56e18a84cd0c6a 0x1d40ad811f19c5)) (q (w 0x124c246807b00f2 0xf2447f411f892a 0x25ac4a98cfd17fe 0x8a43198bc91baa) (w 0x1ba44d8804d1382 0x124c03c84cd19c6 0x125403a807b091a 0x1d618a85e71272)))) (q (q (q (w 0x1e7c03a83791301 0x99c443888b147e 0x47c2ca8593138a 0x18644d8816f009a) (w 0x1d62c98514809b 0x16740a084f7158d 0x9d40bb804f1e5a 0xab415a8be904da)) (q (w 0x86c02288ef07a6 0x39c06f88610552 0x13e17a80e30a5a 0x37cc5788055001d) (w 0xc74377824117d6 0x25c15d8ca0801f 0x14ac1a885891566 0x23541f2830f0bfa))) (q (q (w 0x28c43ee8a21001e 0x224439188751102 0xe44296804511de 0x235c0a9804d0e02) (w 0x39c06f88610552 0x13c32780e30a5a 0x23b4159850a801f 0x2184477821b001e)) (q (w 0x37c073852d008a 0xa8a007c0e306b6 0xad2027c00f01c6 0x102c5a640798f02) (w 0x1ee5da8447089a 0x2d4206fc05f10e5 0x2c100411f896a 0x5064c18013002a))))) (q (q (q (q (w 0x233a0adc6d71c21 0x28240b7c90317c2 0x173a133cc0b03fe 0x1dcc4924275835a) (w 0xb2e17e873c8567 0x19ac36b8d97097a 0x546068602862b 0x1c3436b86e50026)) (q (w 0x56e335815b0e1e 0x365a1a6c2491511 0x19ac36b82ff13e6 0x56e0ad83150e56) (w 0x240a18ac4df0b9d 0x33e60588cf019e 0x19ac36b86e518c1 0x1ec4386870f0282))) (q (q (w 0x11ee026878686f3 0x1e4a246c04d1031 0x1344fe4493809a 0x12d6026878a892b) (w 0x206a266c04d1039 0x13424d44d3809a 0x145e0268a968937 0xfe229dc04d0ef9)) (q (w 0x1343dd43f9809a 0x16760268ce88afb 0x3572217c04d085d 0x13465045e7809a) (w 0x18660268f368c07 0x3d9a0d9c04d0365 0x134514472b809a 0x1e1e0268a028efb)))) (q (q (q (w 0x6423c5c04d1c69 0x13466f4191809a 0x1e7e0268d5a8f27 0x28723d3c04d20e1) (w 0x13483747bb809a 0x1f0e02687c29033 0x132a3e7c04d0f9d 0x13452844cb809a)) (q (w 0x11be026846e9037 0x299a40ec04d1641 0x1345954861809a 0x1f2602687c89117) (w 0x9f22aac04d0aa9 0x13427f427d809a 0x6e026801a89ff 0x1f620abc04d02ad))) (q (q (w 0x56c1bc404d809a 0xde63c1847a82b7 0x1e0421985971a09 0x12323ecc76b05be) (w 0xd0a46ec465101e 0x1bac0bf48df8796 0xa16343828482ff 0x1d9c0f081cd1191)) (q (w 0x122463b8d869193 0x11dc46489730b9e 0x139c46448ff89ce 0x14c59d8db0923b) (w 0x4140ef812f02ce 0x24961d18acc82cf 0x2482126c24d12ad 0xe8c1d3893d15c6))))))) (q (q (q (q (q (q (w 0x254e2b488789273 0x25ae2b4856f0281 0x1e6638d81450f31 0x25c15e8c8f0f0d) (w 0x28844c0c433086a 0x18ec24d49b18df6 0x169c27349b78966 0x1d0c17a86b10d5e)) (q (w 0x1a04337842d0e3e 0x18c412489569373 0x26c437b83f10c6a 0x14a45468a8b1392) (w 0x326443a888110f6 0x27341d186811166 0x163443c49bb801a 0x1ac45c38a630cea))) (q (q (w 0x14bc29484e71392 0x2734340863505ea 0x2c424e0c9b9001a 0x16c2f08143016a) (w 0x23c718887910d6 0xf041548a790a62 0x25bc17a84d30a76 0x218453a890312ae)) (q (w 0x15541f183f107d6 0x2a3453b89b114b2 0x1954432886f10ce 0xd9437b864f0ca2) (w 0x344dd854f1382 0x26541d189b9139a 0x3cd202dc2871166 0xaa40c081870286)))) (q (q (q (w 0x10dc4108004830f 0x5ac4298e8b032e 0xc6c67f8799030e 0x240c4b782a9000b) (w 0x3b8c1d48391127a 0x5ae1c4871f130a 0x1615483c10009 0x61a1a6cbdd0699)) (q (w 0x78443944379e62 0x17861da82f7088a 0x20861d7855b18b1 0x289443d8bd50bf5) (w 0x21866ba87e71426 0x106c3b181a3052d 0x19b443c42978f02 0x2a1435a49b18cbe))) (q (q (w 0x26ee2cb87571373 0x10c47181dd002d 0x139c542808d1726 0x1adc3a886b09383) (w 0x271602a825a8ea3 0x214c578832514d9 0x29c4130804b00a2 0x164c3ae49cb8dde)) (q (w 0x283c4b749d58dda 0x1d7c5538ae1130a 0x277e3b5869f09d2 0x1f3a4f1c2d30119) (w 0x28842fe8435012e 0xc3c37b83e510de 0x1acc33a88788f9f 0x17342c785bf10ba))))) (q (q (q (q (w 0x1d9c0e6808d0d22 0x198c43c485d85f2 0x9c47f149e58cea 0x137c43c87130d2e) (w 0x17342c789e50d66 0x9c617c87670d22 0x165c3b3885d002d 0x139c5538271011a)) (q (w 0x21763b3801684e3 0x33dc43c49ef83c2 0x27de27486b293e7 0x5a4fccd651205) (w 0x198435749fd89d2 0x13a404688790d16 0x139c2444a0189be 0x2a9c3ef88789407))) (q (q (w 0x38ac47547df9e2e 0x38cc39c85790d9a 0x2ea475c3b90cc2 0x2ee29788e310e6) (w 0x21046038b3d0499 0x220443d820d14ee 0x193c32f8729139a 0x9ec2ad82dd0d5e)) (q (w 0x248448182ef0d16 0xed41db80bb127a 0x2ee43983890766 0x2ec1be81970891) (w 0x2ee324808d10e6 0x27244e98c5112ad 0x2cf453189e102f6 0x21d443d8a8d1082)))) (q (q (q (w 0x2ec4b787010e46 0x2ee323864f011a 0x27241f1858313a5 0x65e53188170bd6) (w 0x1dec4e987df13e9 0x2ec0cb85d30c6a 0x80c33f86470c92 0x17944e88c550d5e)) (q (w 0x2ee27584e1050e 0x3a020cbc20d180d 0x9364e88a9f0796 0x15aa16ec76513a1) (w 0x2a440eb42ef8a5e 0xe2402f817d0b07 0x3cd23efc3a71242 0x25fc0d2817d017e))) (q (q (w 0xe1413787df011a 0xe0c36586c70552 0xc6c1c483a71242 0xe444b783a3127a) (w 0x8b43c082aa8fbf 0x6840a1816d10a6 0xaa400287df06ee 0xe8c490896f127a)) (q (w 0x5b61c483a70722 0x2092116ca9f0705 0xb4c15847df85fa 0x21e421087d30cd2) (w 0x15d40a8817d0632 0x3a2c03284390ada 0x10b44f3845310a6 0x5440738bcc82a3)))))) (q (q (q (q (q (w 0xe4449e89d1153e 0xe24216896f1dc2 0x54638887de81cf 0x10e608a85831a55) (w 0x21e433e85750595 0x544372800d0872 0x274c1c4842d1dc6 0x33fc725415180be)) (q (w 0x70c0468151127a 0x105419084170826 0x54607382a90712 0x5b61c4816d0459) (w 0x2b8402f81cf02f9 0x5b408a800d13a6 0xe2418d8b8119fe 0x21e20b6c0e70552))) (q (q (w 0x6242b6822d8aea 0x1b343ef42cb8386 0x8b40c144138e22 0x142c7b5422d9a56) (w 0xe14137842d02e6 0x203221cc7110826 0x214c04688970352 0x1940bb805f00ce)) (q (w 0xb2c1378439045a 0x1c4420981c3070a 0x5b449e83a31dc6 0x10b407382a902a2) (w 0xe240a18d2f0712 0x3934330895281cf 0x5465cf87390e76 0x2a3451089810e8d)))) (q (q (q (w 0x261445988751102 0x62c18b416d8df6 0x18f43d9837106da 0x16c42b284d31052) (w 0x62e259888f0fee 0x323c31d82bd0a2d 0x10cc04b818b0e8e 0x1bec4598995086a)) (q (w 0x16a4269418b8966 0x2a3461e87470c76 0x1c94259818b1002 0x26144ca816d1756) (w 0xfc408b418b8df6 0xb2e3388fa6845b 0x14bc58b82df10ad 0x3410681b50192))) (q (q (w 0xf6c3888b41139a 0x10b439e8389127a 0x171218bc28702a6 0x200426f8a8d16ea) (w 0x21e408a8bfb1522 0xfac0ad870d001a 0xefc54f896f0e6e 0x104e4e882cb0e7a)) (q (w 0x24f221cc15b1681 0x10e4006841320d6 0x1c444b7870f0df2 0x137c13a441393a2) (w 0x24f4106852f156a 0x240c1ec83d71242 0x21e4165873d0826 0x1c44386870f12de))))) (q (q (q (q (w 0x274421c800d139a 0x9d627382748827 0x2484106852f156a 0x27341e283d912de) (w 0x24821ecc439001a 0x41ac18b896f0786 0x2a7c49e83d91206 0x10e4006873d0e6e)) (q (w 0x171218bc41313a2 0x272427383d98b1a 0xb2c209c5290a5e 0x274421c800d062e) (w 0x274427f8902862f 0x265420985690ad6 0x163a229c52f1166 0x1a340bf8f1713ea))) (q (q (w 0x45454844ff8e2a 0x139c17a8b928a17 0x114c4e6850b1242 0xc5a229c9d309fe) (w 0x62c48189d10ada 0x10b422983eb20d6 0x27da229c38b0a62 0x28847dc87d913ca)) (q (w 0x15b61d486f710de 0x1ce4726866910f1 0x2b222c1c9d1153e 0x1c5c2b68635052e) (w 0x279403c4297939a 0x9bc046806300f3 0x68c1bf827710f2 0x1c5c18d83810a96)))) (q (q (q (w 0x15b63ab82210776 0x5a405b80050299 0x27443888582816f 0xeec725414d8776) (w 0x2de0d1854b016e 0x266c2da86550995 0x156c51f88390e42 0x240c2988887111a)) (q (w 0x6b44e685a3187a 0xbdc5ae85e10a0a 0xc6c1dd89950df6 0x6a45a683e30b02) (w 0x1e344e98873011e 0x14fc58742f7816e 0x132e4e88a9f029a 0x14160e681e10119))) (q (q (w 0xbde26582f7010d 0x14bc265cbff0019 0x160e4c2831b0776 0x274a2d1c52f0019) (w 0xe0438b85838b06 0x19a618d83bb0352 0x1aca33eccff18dd 0x193c26d878d8f02)) (q (w 0x28fc41c87290b6a 0x6e42ad8803100e 0x19f44818fb90752 0x2bbc13983e315c2) (w 0x160c38b856d070a 0x26142c0831b0776 0x136e05b82f70cd2 0x2a7c0a6853f01dd)))))))) (q (q (q (q (q (q (w 0xeec1b4828713a2 0x15ec0b9838281df 0x136c1dd831b0e3e 0x2afc429414d81de) (w 0x53400281e706ae 0xc6c1c2827309b6 0x3bc2c187170776 0x27d20a6c2f7016e)) (q (w 0x306448182970b32 0x534374852f11c6 0x25fc13783e30eaa 0x1c5c2b6838515de) (w 0xc6c1dd858309b6 0x3bc17b8985016e 0x163c61e89d2829b 0x15b414b41738b02))) (q (q (w 0x2a340b98c3d13a6 0x9bc1f184351002 0x1ba41c28aef12fe 0xc6c1dd86c50d8e) (w 0xea40d680b70b02 0x5342dd80051206 0x79e07782f7130a 0x163c4bf84e510f1)) (q (w 0x2dc0e187170ada 0xa5e0a6831b0776 0x160414b854713a5 0x1448183a9035a) (w 0xbdc4c2814d0b76 0x157c4ab40ef81de 0xe0438b89d307e2 0xeec0f380ef07c6)))) (q (q (q (w 0xbdc4c280b70636 0x173c2628f7681df 0x165443c878109be 0x238c29489c90b1a) (w 0xc6c1dd81c31d02 0x2dc0a6822101de 0x9bc0d48c0481df 0x3bc363838515de)) (q (w 0x2dc18d83bb0442 0x1e417788e2816f 0x106c1dd8221150e 0x1e6570805f000a) (w 0x3be4e88a9f0f29 0x95c0b484790709 0x13a402885cb0686 0x6b40da81b911c6))) (q (q (w 0x2744e6414d8636 0x201454586f70c6a 0xea4110814d086a 0x1e044c280791206) (w 0x106c5708407082e 0x3bc05b817f07c6 0x238a03cc3bb0e2e 0x1b141dd8e810a52)) (q (w 0x1e43ae86ed1392 0x2eaa03cc0b70e2e 0x193c33989d10752 0x27417a8856813b) (w 0x240c1d48fb702da 0x30844ab906707e2 0xeec14382210abe 0x2de03c89d3085a))))) (q (q (q (q (w 0x214a077c3a917f1 0x39c3278e310552 0x142a78c990e42 0x572073c6fb0776) (w 0xa840998e4b0182 0x3bc15a83e300b2 0x240c1d481b5013a 0xeec11082f501ce)) (q (w 0x28843df8a3f0636 0x18d437b886f10ce 0x1b1c37489cd001a 0x16603c89d3016e) (w 0x2764e88a9f206d 0x14481405980b2 0xf8c5bf8956816f 0x215c32785891a9e))) (q (q (w 0x1bec1d481b50a5e 0x363c177887881cf 0xbd40738903000a 0x3418d83bb0442) (w 0x1e44e98ae31636 0x1782002c09d00b2 0x9e447182f90a5e 0x2612002c005130a)) (q (w 0x238c0068e81078e 0x13dc2a686c70a5e 0x314461e89c90b02 0x170443a8133151a) (w 0x54c1ce8c290af6 0x1661fd830f0e3e 0x1644818a871521 0x5aa02cc00512de)))) (q (q (q (w 0x2eac11b854f14ae 0x28c451f8d250e42 0x884380886510ce 0x31e203cc00512de) (w 0x272404ec6f108ee 0x1bdc29484130c6a 0x1e64f289cd00f2 0x344c281df1a29)) (q (w 0x279402c807911c6 0x1e61c887ce80b3 0x1e44c289ef04e1 0x163c0bf863513be) (w 0x1c54002896f1166 0x422c54840e793ca 0x273402c89d301ce 0x1ee1e9807a80b3))) (q (q (w 0x26141c883eb0315 0x25bc143890300f6 0x1024045407b800a 0x2d4404380851676) (w 0xbd411083c7023e 0x341f580ee810b 0x22045108085130a 0x1ec0a9839d1756)) (q (w 0x3aca03dc00512de 0x1c5429780ef0b1e 0x2144e588e2810b 0x279411082f50dde) (w 0x1c0439188811442 0x1644ab807b13a6 0x25bc1ce89e50a62 0xf1c41f4085800a)))))) (q (q (q (q (q (w 0x33fc73081368117 0x21448183d31c96 0x1c5404589850722 0x25bc380807b13a6) (w 0x279429889cd000a 0x26d202cc05912ae 0x2f8c429407b9522 0x1ba436f831f063a)) (q (w 0x1663378058810b 0x16602c867313a1 0x21e400282f507b9 0x1ce439e870d0e1e) (w 0x22e1ea80590dce 0x238a073c2f51801 0x16407341339dfe 0x5360cd89e281cf))) (q (q (w 0xb404c817100d5 0x88482382b51a2a 0x532016c2f9078e 0x5a615a82ad0132) (w 0xb607380590059 0x215a073c68d1409 0x5c64e5816b9522 0xfac0b6418b85ea)) (q (w 0x238a0b6c9850722 0xd4c21a908b0232 0x62c4ab830f07ca 0x164143816d13a6) (w 0x220451088751462 0xb44c283910e46 0x25bc04589d10e02 0x35a2002c221000a)))) (q (q (q (w 0x18d424d402d873a 0x1c9437b863d0966 0x28fc545836d005a 0x200440188050fba) (w 0x1661f2830f0e02 0x1432782f50d6d 0x14bc84588e2800b 0x232002c00509ce)) (q (w 0xbd412c408b8d22 0x269208cc2210492 0x21e20c5c6e9045e 0x18fc05487150e26) (w 0x104431941e78d1a 0x111c0e68632845f 0x7845a84271888a 0x2fec4b742799676))) (q (q (w 0xa5e1eb83bf1206 0x25ba150c6351415 0xf5c1df890316b6 0xb2c159887885df) (w 0xbde0a8870d0e1e 0x5a1abc2ff0c19 0x139c0ef85cf190a 0x15bc53988788707)) (q (w 0x5c2e7853f13a2 0x261400689d309ce 0x1ca21cec1150706 0xe9c32b83d59416) (w 0x24842e7854f073a 0x139c4e68635000a 0x2321cec383130a 0x10260e581dd173a))))) (q (q (q (q (w 0x261400689d3073a 0xe0e08a84e70706 0x8dc1018a3704c5 0x97c130808d0d02) (w 0x15c5428b9d0d6a 0x98e4e686350ba6 0x3d7c1cec0dd1b55 0xc64792449b80ae)) (q (w 0x11cc6e286ac898b 0x211c30d861d0d02 0x93c37b800910ca 0x126c12e8237098a) (w 0x273431a85d300ae 0x2742131c2630112 0x136e1c483cb0ef6 0x3d7c58986f3049d))) (q (q (w 0x22ec62a8b4f0d6a 0x344c2805705fe 0x98e08a826313a6 0x80c4b7839b0ef5) (w 0xbfc1268c5509e2 0x14490800d130a 0x4544e686350ba6 0xe2434880ba89cb)) (q (w 0x2d3c220871f049e 0x248417f88bb049a 0x98c1c189cd000a 0x2ee27289d300ae) (w 0x93c3c886911be1 0x31545a7825f0406 0x1b14054444180ae 0x38c18e8f2d0692)))) (q (w 0x24dc12e8903049e 0x1aac17686a70936 0x288422082df150a 0x2ec4c286f710de) (w 0x248402b84e513a6 0xe0c4e68635000a 0x5dc26309c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995364242830393397),(1,14942159955973048942596),(2,140749636477012),(5,128657491853445),(6,125352848924696),(7,6678428501743675908140),(9,128657491853459),(10,128657491853475),(11,1153043564357484640),(12,53199119357137852752724021),(13,257511477845738724308579426310),(14,1153051262750949478),(18,129659803073003585993244677),(20,547231461933678811951114969221),(22,1711436583984914461),(28,77380661402819776862339216),(31,1612345848116297735),(32,9445872482560437911705),(33,1148556454987833369),(34,83571407069208),(35,468407350286786580),(36,631420753558776215540413472915),(38,18112881600839644942529369742768226310),(39,7084364962158684577836),(44,436943330524956808793286353093967424618525),(45,52290727734338415986483253),(46,1144042962843959422),(48,66498484090639526938181777),(52,77379702055026656267305116),(54,465521978473571079637641101456),(57,76170776059743046537289756),(58,9408947481311798935648),(60,4612154428526722211846),(61,9445881504604979069080),(62,124524045456307010006327346),(63,11363649242107861999621),(66,1031423832483987540),(67,1153027620231094445),(69,140203772854416),(70,11678236816),(72,1135009372222005309),(77,134152566628500),(78,121510733471846),(80,1153061152315482215),(81,1153061703480647782),(82,84122707067013),(83,1153043565162668128),(84,77380661420849021799203008),(86,9371761230047717007486),(91,8117409665079933829148),(93,77379664990388526988976212),(99,1387155418501259283),(103,85772107948053),(105,314467297753778837210207068185),(107,11363577188362316259333),(108,1703885825068828578298268649308164),(111,7121303502796663005325),(115,1153061708178497638),(117,98966516727957),(119,11806479192865823236121),(121,26296424243129542303260697),(123,10256777031044749778962),(124,212945636025510547506212257796),(125,1153047412648550576),(131,7748456757111532191891),(133,122060220588179),(134,968374536876777616),(135,633883637721706630220229042322),(136,963857191877664914),(137,7896026206651068596369),(139,2398355985748178935833),(140,100617462063206),(143,1153027620096893081),(145,1441187618846138397),(147,6420174086915128197256),(153,9408663734189879361560),(155,17114095718),(158,12282265758),(160,9335106463470297022591),(166,105014837387408),(167,139105066270805),(168,9335178535356911583316),(171,309515839865008225913460400134),(172,11363613213310843101213),(173,16980599013),(175,15369609380),(176,32946327948270095409659908),(177,7121285480700766822549),(179,968380035038912608),(180,71333670860272776936456353),(181,140753327489176),(182,115157268440043611149000748),(183,93093044179057576098807836),(184,77380661357763988238401620),(185,115460644007411004958474302),(189,12953509990),(191,1153061709118423142),(194,1148557009039655014),(195,544750443698950702801200775252),(196,4462595634781988683334969405374588),(197,1062975418288939110),(199,14094708658021261910047),(200,53171067177946840272970477710533132294),(202,115464000900465517767573535),(203,11363757354887533731885),(217,933445176594915115363383812102),(224,65969186582495076837594343561932980230),(225,8670816494189718904986),(226,58337570657902331346264204),(227,88521357631584),(229,88521357598816),(230,106113677910112),(233,88521223381088),(235,88521223315552),(236,106113677893728),(238,88520954880096),(239,106113677860960),(240,106113677795424),(242,5940563246247708852321),(243,77380661402829122643476564),(244,9003042532902390931589),(245,9335119974269178839068),(250,1017916331868324003),(252,5071181815188910778404036479852698),(253,1139544861512597606),(255,25234210844),(256,9334782164709875376193),(265,130571663156617975836426300),(278,4685765761687045447705),(279,140200686117041),(284,94905362591999278646140963),(285,1324087980348203042),(286,1324114368627269666),(289,11208515686),(291,11745419366),(292,12282290278),(293,118209782218905),(294,869294244153491540),(295,819750800901554279),(305,77379665107482117300609108),(307,5756068731129646432277),(309,33551602663442039735410722),(312,1153027620231151712),(314,140752253091873),(316,9445602265483351351392),(318,141574580498242929293890299990562004140038),(320,3800484178484217094164),(322,1153050712592744550),(327,1711436583985127484),(328,4612235504314862706717),(329,8052879221495280024446808461721604),(330,7121285482900595450013),(331,792358096674418482450130280473),(332,8117436689976502100125),(333,563006585048571949),(335,19647332235249081842450464),(336,25569321061),(337,105563317510208),(338,14020088496555383291949),(340,102815948365981),(345,9335115463521987952736),(352,115464000900465517767573551),(357,139104127500372),(362,631424986976067841270991962287),(363,73752924452054386326315141),(366,141304357945428),(370,4686036001307274739757),(371,1387141124380196893),(372,58337570657905630082474124),(375,792358096674418458809355132953),(379,9335151485721600852052),(381,95118293147793),(382,2105597),(392,14020088492707092594733),(394,1153042464644530272),(395,9445723827484622487617),(405,5071211541165355067697820354396340),(408,77380587638362029581074456),(411,32644797613770723289374765),(412,2109620692288900978903601092263956),(414,14362484839),(417,103366241058964),(419,1108003716101988454),(422,130857253134438),(426,106115020120166),(427,1153043015273152705),(429,94568201232428),(431,104465886920854),(434,572025879401398332),(435,837725059920863261),(441,139103993372853),(444,163421989087109479419942584324),(445,14020088505352013127709),(446,855787295844155546),(455,19949268479188367631859716),(458,869290395863007368),(460,1139540463868788838),(462,815238953997328520),(478,106113140949137),(490,563009334029287484),(492,9445723878068265287776),(494,5192881236963685159697925245632685),(500,869295345208860774),(503,869297544701984870),(508,14610105065593773359110),(510,75566534551416262752616611),(511,7121267467951726141593),(516,9445881498004284973152),(521,1153042465583431705),(526,11806479192865353621549),(527,11437373174605591011353),(529,1825580282690812405835944039596036),(530,100615918256230),(531,9334899277543049216028),(535,63140865341164277717481730080164151302),(536,86321931649169),(539,4462595634781804166356285877592148),(540,140754468774108),(543,9482495749231985606809),(552,21878194247),(553,633891491902084372493800669209),(554,1603340847951945795),(555,108312768168068),(556,109412279795844),(557,116009349562500),(558,124805442584708),(560,114359947894924),(561,1148557009576886492),(562,1459212463857246212),(563,65969186582489334403057685925934080006),(567,4237560836368202573108849644834255883902959620),(568,125358017388676),(570,14362927207),(571,14430036070),(572,100067035111527),(573,1783450743219552262),(575,106114751668377),(578,125908041646213),(582,1783483732595408962),(585,1751925545827958790),(586,1765436344710070278),(587,77380661420819880445460582),(590,1711436585059000380),(591,112710814679172),(592,1135037413527871660),(594,1099004215307739283),(595,120407396073604),(596,129203489095812),(598,1153060608600047718),(600,968374537145229460),(602,1841997538375368710),(608,15302434957),(610,1148518522441425049),(611,9445881518899032973502),(612,77380587633871627247689901),(613,6936791021112403697688),(614,1837526928123854914),(615,9298154421375527026716),(616,125908914118820),(617,262472305979671137239836409884),(618,1153043563350728800),(619,122607426191521),(620,1144045712361414830),(621,32071459221898867052972580125194690596),(622,15052948535398095282194),(623,14027432032),(625,1098978926540390548),(626,77379664985869532453986388),(627,1712224),(628,14026940512),(630,584366036150313937223810293917),(631,63478344428853673239700496770534850605),(632,9445602263283858276505),(633,15237560097920403259411),(634,125906229444761),(639,1153061707037065300),(640,881506399244266231986502672420),(642,106114550341728),(645,794649),(647,17046683745),(649,141304358510688),(651,262470491963644309505084358662),(653,1108003719121936531),(654,77380587633871626845134950),(669,14610393299268996825094),(676,118210654158944),(680,139648782508177),(682,51177813408821173941998197388181970950),(683,125906229526664),(692,139103053766752),(693,121510732996704),(695,139103053652064),(696,121509793472608),(697,139103053258848),(699,309510702004061840584061919261),(700,995415378107793505),(701,138553297436769),(702,28683330126454147471867255597749883952221590355986),(703,15369535661),(708,37783433354935644885319712),(709,12913153249393756520478),(710,122610245099616),(711,140202699612256),(712,122610244640864),(713,140202699579488),(714,122609976205408),(715,140202699120736),(718,3501383072076922298811920849334702630886408215),(720,1004422578033639521),(721,125352849186881),(722,1144036915530088606),(723,1157564759123951713),(729,5755676919062046441500),(731,106115154255974),(732,1711436585125765173),(733,122610378874976),(734,140753462141133),(735,122609573568608),(736,37782916638933249178353690),(737,140200686051481),(738,1153043565163184224),(739,999920077515260000),(740,1153043565162791008),(741,9445732885816805687392),(742,140202632290479),(743,1153042464845856864),(744,1022576860345975360118189383733),(746,1148520721599053990),(747,15369789542),(748,100615918395494),(750,15772442726),(751,15235047526),(753,1067478471247413351),(755,7708078258234492957876059268947974),(757,9445881521096176820326),(763,139103590326435),(764,881506399096678750456002289700),(766,11806479192865622122544),(767,11806488200064943972400),(769,237698391407338813264566026246),(771,129757741613220),(773,846776789799190556),(774,1153043015273152688),(775,1144045712696664167),(777,1108007568553484435),(779,1031427680908812421),(780,14610114065644726231046),(784,7084410014100092207265),(785,124807925784678),(786,131404995551334),(787,135803042062438),(788,1108016365385072742),(789,1108016365384810598),(790,130855172620390),(791,1108009766435995750),(792,130856313471078),(793,12953460894),(818,1148524020670603367),(819,1067479020399337619),(827,17249050720),(828,102266795630643),(834,1648378493627318318),(835,16040943718),(838,17114718310),(839,16040452198),(841,140203773485158),(842,940942028866989159238418833453),(843,9445881518899972260015),(844,25390246427773483714920452),(845,1144045712696524903),(849,4686036001307274682413),(861,125909316288644),(864,140753327489169),(865,1896082519909613618),(872,8375637058863494217830),(881,12953264165),(885,17114783846),(888,16577650790),(897,77380661420849018376011920),(898,134698496720948),(910,125906363744419),(917,53171067103669531147628411159362863110),(920,1153061709118160998),(926,1153060608667254972),(927,9335151509363249078453),(928,139101174456473),(936,1148547661311762608),(943,1153061708313116862),(944,10738671766),(947,17248559200),(949,17249067104),(951,11363649248705267540013),(952,7121222423156741546037),(954,14429741158),(955,4686036000205548462125),(956,4686036001857030553645),(957,314474552747727231760134938660),(958,4237577169921632248848063414657918930960883718),(959,14499438098204019703812),(960,11879686302),(961,14647012050793696116740),(962,1148553159608295574),(963,1807988108997664309254),(964,15089733908562725355524),(965,63140865323836139518937934852383817734),(966,9445804952206936744094),(967,93394131665626430660116500),(968,59380540940324),(969,14610114065644726198278),(971,3547417),(972,66499000599488435621961876),(973,837755300987019325),(974,1860053722890649650),(975,2576128490155725788161253572739078),(976,810733699196231725),(977,3416379),(978,8707732492637753811089),(979,63140905975317195086882768413532725276),(980,810742501396193341),(981,125907034874009),(982,9371761230047985442942),(983,119989614136321549866778630),(984,16980598910),(986,125905893793925),(988,140203101831270),(989,262470491963644302907209203716),(990,19647332235249081842401302),(991,3547421),(992,96768768548966),(993,7646777925233833330148119180083206),(994,140204712960220),(995,108312365498509),(996,767560607052231791949409345542),(997,3252519),(1000,8449410519962276364451),(1001,12819243169),(1002,4259869748675034944385513616801067344997818374),(1003,9445872482559699689625),(1005,4612122903329330618397),(1006,3383611),(1009,257522057164172485525500239908),(1010,1148549311250399316),(1012,9445723872019474489440),(1013,2576128491667288936085706539925510),(1014,131403183644834),(1016,1148553160077729894),(1017,12953354279),(1018,3547447),(1019,3547451),(1020,1099007517064011940),(1022,1153035865628729446),(1023,774708206148550700),(1028,468410099401359392),(1029,3252551),(1031,3252549),(1032,3800484175735572308004),(1033,3252585),(1034,8671001142324062691491),(1036,15053106174029839482925),(1037,119697676230340994650308653),(1038,7708108024709140407901392850051078),(1039,1720444882952609847),(1040,38388006895661207953637405),(1041,1144003375592931454),(1043,9076784490794282647705),(1046,141304223744096),(1047,14361985049),(1049,9408839397670125191322),(1050,1026909785281298532),(1052,3514721),(1053,729668911339962396),(1056,3449189),(1057,1107986124788408467),(1059,3383655),(1060,77380661420831976348565648),(1061,963859390498111574),(1063,9445881518347062304912),(1065,89070240825428),(1066,810737003167514676),(1067,140753327489120),(1068,963858841145106578),(1069,864780198695960640),(1070,999913479438860384),(1071,114856365416451480232886332),(1072,309517654545023244365528997924),(1073,1134996176338190460),(1076,1031440325292630162),(1077,9224214310602019152016),(1078,3121463),(1080,4503237213223493965460985716383892),(1081,106115691405456),(1083,940942028866989159237881798692),(1084,128657491853396),(1086,14056905430107817787460),(1089,129757741490339),(1090,125905893957785),(1092,7268836910344570970215),(1093,113945870644100127183527942),(1097,124259243704422),(1101,986391133604241540),(1103,140202900643942),(1105,1153027620231151791),(1106,1148532816898154592),(1107,125906699329699),(1109,1396149973036736534),(1110,140202900504678),(1111,9408938480160462266546),(1112,1126030764498788522),(1114,1112493574183149722),(1116,986391685037916307),(1117,12953370777),(1118,11363649242107862163485),(1120,1076460377708183655),(1121,75565907353110007013286051),(1122,9408979017505581834342),(1123,140200014921894),(1124,936854836170506336),(1126,11611177113),(1134,32039855012065095621033988),(1135,1139516820744863892),(1136,1139548708125474840),(1139,134156191047861),(1141,42540427933788083883830838073893191777),(1150,120409074065540),(1151,9445759904664783732832),(1152,1053962173263609884),(1155,9445804936813102571622),(1157,1153061706299474022),(1165,140752388325472),(1166,106113677443168),(1167,1053962173263740972),(1170,572025877857574965),(1172,140202900578406),(1178,1153061708111732832),(1179,11806353092075317469213),(1180,8449171791793126645821),(1181,1053962173263806516),(1184,1053962172860792965),(1186,16443105382),(1189,7121285480700766822554),(1191,1387164214527172653),(1192,2287666511357753344020),(1194,933445177628094913627862581308),(1197,17248559189),(1199,14026940501),(1203,74357940975877835846017202),(1204,9408978991114215661721),(1205,9335106465118758625376),(1206,140753461706897),(1209,118211460235366),(1211,130854165962854),(1217,1053962173263904832),(1220,140752387833952),(1222,1148547660305006694),(1225,65893984296366659362726035),(1227,869299194305028256),(1230,77379369959574740334288992),(1231,720660062145798165),(1232,1603406818917769252),(1233,9408902456309097799782),(1234,1099008066819752038),(1235,309521886043781438182393348146),(1237,71333523232275341860118673),(1239,93697912953314442981335090),(1240,130307497607252),(1241,1099008066820087910),(1243,33551713334925124348428332),(1244,140753461969054),(1245,9445881506253776609376),(1246,7084401007450525270044),(1247,9408663722645611774099),(1248,42540468503557238103022610477524615233),(1249,1135035763589218428),(1250,96768164659345),(1251,628940037776913478527738871934),(1253,9408663733091710476372),(1255,118209782112358),(1258,9445881521097653338208),(1260,140203102093414),(1264,1153061709117907046),(1266,130306759041108),(1270,100616320909414),(1273,77380661402821427807748180),(1274,14362091604),(1276,9445872510597983797276),(1277,140204712640614),(1278,1153043561136136288),(1279,1153061154395922535),(1280,633901772715927091270763937876),(1281,13288669280),(1282,140753462198445),(1283,3416373),(1285,3121256),(1286,563017030879215676),(1289,3449141),(1291,135255702159462),(1292,612545078954991653),(1295,468407350152544276),(1296,3547457),(1297,1387141674270367764),(1298,3481957),(1301,1697892797807722528),(1302,1697892797807820832),(1303,1153051262348337297),(1304,3383607),(1305,1720444884026351671),(1306,1396207697866973237),(1308,75566940623001157109244051),(1309,1153027620096925856),(1310,1099004215307944084),(1311,3416445),(1313,9445602263833278357649),(1315,1387177408666705940),(1317,15237582615918338859061),(1318,11141324945),(1319,125909249466541),(1321,11141415065),(1324,1387141674135920659),(1325,7932820615056929751176),(1326,1144045712696500327),(1327,11363649245956354228269),(1328,11363757354887399489581),(1329,15772344422),(1332,1153027620230914201),(1334,9076653868811560362128),(1335,11363649242107526488084),(1336,9408663733091710558361),(1337,140204713009360),(1338,65969186582499912540895320075426480134),(1339,3547445),(1340,8670825501389309190301),(1341,130307497607301),(1342,3449143),(1343,140750441898141),(1344,10293580449398241935364),(1345,115460754669907780031168614),(1346,1450142),(1347,99517413433497),(1348,1108016365586137190),(1349,3449209),(1350,3383679),(1351,135255702421606),(1352,1245281),(1353,38385793097221178323738662),(1354,37782916774043986845630496),(1356,1387177408666705956),(1357,140753461969089),(1358,1396185707433091094),(1359,134702322122836),(1361,140753462198465),(1363,140200686117008),(1365,824242854381551718),(1367,130857052069990),(1368,25233776741),(1369,792376530320781445275872280607),(1371,1031421083302281352),(1372,9445872513899338145965),(1373,11878793260),(1374,869294245496012936),(1375,1098981675319369875),(1376,1139516820744978580),(1377,139103590326374),(1379,14362542165),(1380,9445881521095035961446),(1382,69824693149756),(1383,15301640289),(1384,66498041364285305107202188),(1385,14020097521898190503981),(1386,9445877009802719789159),(1387,1153060608197271733),(1388,134153036538019),(1389,8412526042313049309316),(1390,12080390196),(1391,3416421),(1392,140200551866512),(1395,106115154436232),(1396,106115154436246),(1397,9076622340864248823952),(1398,9076829499850306502758),(1400,140200551833744),(1401,999917328870326374),(1402,1396149973036736550),(1403,11806353092075653038109),(1404,89070240858244),(1405,1099008066820260021),(1406,1387138925356941332),(1407,837764099160416317),(1409,135252212474006),(1410,117660629770304),(1411,792729752691826824),(1412,118210654576742),(1413,102816619552918),(1414,7674638256168789745804),(1417,16040452232),(1418,1711436584052023349),(1419,19647258416743740181053460),(1420,11437481259347111985199),(1422,9445881522748867313884),(1425,1031424930250670182),(1427,1148518522240098454),(1428,12148121736),(1430,140204712960102),(1432,999917328870596761),(1434,314474552673940234574508777517),(1435,1099008066820014182),(1436,125906363637896),(1437,106115691372688),(1438,1603340847884836900),(1440,1153060609606852828),(1441,15369347208),(1442,1135006073687121981),(1443,11745411208),(1444,8707705475438841536675),(1446,106114751766686),(1447,11812495496),(1448,1153027620096893088),(1450,837768498280669245),(1456,140200283398294),(1457,9445872510600199233693),(1458,1153061708178784358),(1459,1153061708111528038),(1460,104465886789734),(1461,1107988324952621200),(1463,125906363768934),(1464,9408663734190483832934),(1465,1031424929780793446),(1467,139103590260838),(1468,106114550341789),(1470,125907370434662),(1471,104465887019110),(1472,8449451058406706356308),(1473,14020097521897922068509),(1474,94905178138069340432818202),(1475,130856783634534),(1476,100617260548198),(1477,1135028616763637789),(1478,135255903461478),(1479,968378385771675798),(1480,105015173046408),(1481,1153047412648313005),(1482,139102986444973),(1483,1711436584052031539),(1484,89070643593348),(1486,140754602819759),(1488,9445872482560035389600),(1489,94905362591999278646181930),(1491,11363757329598631878676),(1492,124258102992998),(1493,1711437685778645052),(1494,9445872513898734166197),(1495,13289160849),(1496,74357571982443518782259332),(1497,1387144423317872676),(1500,7932969247040450445456),(1502,140200686092448),(1503,10469777436),(1504,75564985015906321535549584),(1506,134156191047876),(1507,968369588134944916),(1508,1098984424501321892),(1509,1153027620230865041),(1512,11363577188362316185625),(1513,468407350286786596),(1515,940942028867007175288410308644),(1516,106114550341785),(1517,9335160489621851488409),(1518,16577388646),(1519,968374537145335961),(1521,1099004218327728261),(1523,128655344099495),(1524,71334187369106840803901597),(1526,1108011415703576729),(1528,140753327751361),(1529,138004548853924),(1530,968378386040152217),(1531,968389381894627481),(1534,1135012669683114037),(1535,125906699329714),(1538,11678285982),(1539,11363757329598632009764),(1541,83566440718357),(1542,108312969625746),(1543,19647258416744840498020384),(1544,1139541012483932224),(1545,1130507972357013670),(1547,1711436585125814331),(1548,95668317429913),(1549,1387141124380139545),(1550,1396146124611698710),(1551,1387144423317872660),(1553,14020097521897922011165),(1554,9372081002112122069045),(1555,11141415057),(1557,995381289220677764),(1558,1153060605781328045),(1559,1950114167948484653),(1560,1153060609405452493),(1561,945860547770304753549825794170),(1562,13960249497),(1564,824254399589310608),(1565,66497856833785376866992273),(1566,1720444885033271358),(1567,1139541013557887020),(1568,855784545655709849),(1571,9445872513899741094076),(1572,619040748739955635969471078554),(1573,139101174407331),(1574,139103993372805),(1575,139104126533676),(1577,1031415034176110676),(1578,11812503705),(1579,9445602261084499345552),(1583,9445872482560438042777),(1585,968374535937269896),(1589,77380661420849021664624742),(1592,7121294495598011400220),(1595,14832738502),(1596,1108007019066613958),(1598,1720444882952659003),(1600,846776247359053957),(1603,1107989974220161199),(1605,117659287593004),(1607,1720444884831445023),(1612,1711437685778513980),(1613,519972560624343503476501620839113801875486),(1615,1144019321196298385),(1619,11812274215),(1621,10738671764),(1622,837755300986986549),(1623,869278850789572753),(1627,11806208974139200626713),(1628,10883876259756947587076),(1630,1139514621720625180),(1632,1098981675453816980),(1633,1139514621720789020),(1635,11806353092076257058845),(1636,11806353092076257107997),(1637,94905178138070439944429594),(1639,14093884498192558989367),(1640,76471679358095995268432018),(1642,1139541008322428956),(1643,869298635421351964),(1646,1703885830812074789711195846787076),(1648,139100771754148),(1654,1157550457016320096),(1656,1135012671696379957),(1659,1153061708850094302),(1664,1099008067222937764),(1665,1720506457818873950),(1667,1153052362329874629),(1671,69217681669002059599462444),(1672,134155788370125),(1674,1153027619627049120),(1675,7121294495048188510236),(1682,1396185707433091110),(1684,11437553318590417379350),(1685,9335038892430503157900),(1687,9224227824150619857043),(1690,1135009372758876221),(1691,11806353092076122857503),(1692,1715938534814793778),(1693,125906699329684),(1698,9334899277543318429740),(1699,125359158239364),(1701,130306759041148),(1702,11806479192865823391789),(1703,38388006945207401595723808),(1704,9335178527111715979421),(1708,11141292165),(1714,9445872510597984395348),(1716,1711436583984922653),(1717,1711436584387829820),(1718,38387896057571878182969366),(1722,1387141674270367780),(1723,1711436585058664493),(1728,9445872513899338367164),(1729,140754468774076),(1731,125358017388681),(1742,87971199107205),(1749,87421443276936),(1750,824246703410585736),(1752,968378385771675801),(1753,7010587004609114628248),(1760,1098977826827346053),(1761,130307430326404),(1763,14020097521898190544941),(1764,1098977825887821971),(1766,1098981125563588761),(1767,1144013822228578430),(1768,1153035867575066800),(1771,14093884496543895527471),(1772,982944340424173133789904551940),(1774,96768634192005),(1782,1720444885033402462),(1785,1107986125593821343),(1788,1099004215374815365),(1789,122060220711091),(1790,135252481073327),(1795,135805525598372),(1796,9334899280843463925804),(1800,139103590695076),(1801,130307497607292),(1806,8080529691580627828893),(1808,12215058486),(1809,12214607926),(1810,134156191047844),(1811,140750441906336),(1814,140753461944496),(1816,8707709976289488380037),(1817,1153060608600146108),(1819,1062975417147891845),(1822,486445391383273517),(1825,129757741736100),(1827,1139514622123343916),(1828,15385147558008749203476),(1830,9445872513900344877244),(1831,2398315446753187569689),(1837,995401079154278453),(1841,38388006945207401595723824),(1842,1950094376739184676),(1844,125907034874022),(1845,11437553318590417379366),(1847,14020097521898660306997),(1848,9445872513900546457788),(1849,7748747065010334141907482415120414),(1852,11806353092076055748637),(1856,1098981675319369812),(1859,14020088505351476314141),(1862,103366240968837),(1864,11363442076524667445268),(1865,117659824562228),(1866,11806208974139200823344),(1867,11806208973589176516653),(1868,11806488200064876847136),(1869,968376734759198867),(1874,1135012670756855861),(1875,507612242114560930430376452229),(1876,9372080991117005791285),(1879,77380661326206349078790172),(1882,9335106465119564177492),(1884,1139532208202743836),(1887,140754468847821),(1889,1148543805906665556),(1891,9445795929613713809566),(1896,1053962173935091798),(1897,75566940623001156840734867),(1900,855784545118765200),(1902,9408979025752925896892),(1903,7084387492801674715164),(1904,864793388674162741),(1905,1135012664851275829),(1908,9445881518898898723006),(1913,860278798561755269),(1919,1148518522240049296),(1921,707149264204234897),(1922,9445872510601272975533),(1923,1053967671761666148),(1924,1703885825068828591810717000187908),(1927,1053962173263577112),(1928,1099004218328064164),(1929,1441256888481579040),(1930,968358042457497736),(1931,1153061708313092311),(1934,1148548761561784510),(1935,1153051260939149457),(1941,1139539363417530501),(1943,1153060608197222573),(1944,729669461565677652),(1945,9297888682611179692156),(1949,1026922973514604573),(1955,73751411787501398708486172),(1957,463042169349179571497212215443),(1959,14362091606),(1966,963869837133758550),(1967,99516876472404),(1976,968374537212338308),(1985,13288743048),(1991,12885696576),(1996,11363577188362450542621),(1997,108862725226629),(1998,9076622340864584482952),(2000,8043699253277296402579),(2001,139104127500332),(2005,572008833682432038),(2009,129757741351045),(2014,125906632220845),(2016,14647102120587623063570),(2018,6936818041063988297868),(2022,11363649259700249575429),(2023,6973553838894898053144),(2026,6678464537692285845532),(2028,138552827412565),(2038,139103590375605),(2043,968361891486441608),(2054,77380587633871626777960580),(2057,8080529691580627656851),(2060,1324114368627302439),(2069,1139513522209923096),(2073,1139548708125507612),(2075,1153060609203855533),(2083,106115020202132),(2084,1148557009576755388),(2085,1622161),(2086,139103590424757),(2087,1139514622123278364),(2088,11363577191111229612061),(2107,1387190602873364533),(2117,12148121753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc642728eff13a5 0x2ee13184eb0176 0x98e05d8a9109cd 0x5421c1c0bb1521) (w 0xc5c14b896b0e1a 0x28fc6e389d1153e 0x1bdc43788671442 0x18d40028921085a)) (q (w 0xa5e05d88e3139a 0x136c0e682030279 0xbfc59d82710896 0x24841c18297130a) (w 0x273431a85d3000a 0xc044ff438393a6 0xf2c3bc89d08883 0x190c30782710712))) (q (q (w 0xa5c42b86b5130a 0x18d4002892109ce 0x2ec54889d3139a 0x2ac40de8a2a8937) (w 0xbfc4c283f1052e 0xe0c4ab849b05be 0x238c4e689d30882 0x27e44b742978176)) (q (w 0x172a1c1c38d074a 0x6d427385971d72 0xe0c40481ad037a 0xbfc4c280430dce) (w 0x1449082df150a 0x2ec47189cd0c6a 0x163c2e241bd852e 0x215c0a882cb0e6a)))) (q (q (q (w 0x1ec437381bd09ce 0x2ec47180050086 0x2ec54882970e86 0x186c10187f28177) (w 0x1ad432786810f22 0x219442382630d6e 0x273431a85d30dee 0x2ee05d8985037a)) (q (w 0x7340dec595002d 0x15a42b7887884c7 0xe0e2b789f2852f 0x5fc39c853f0595) (w 0x28021c6c70b2092 0x27842c789bb150a 0x126e38589fb02fe 0x1a1c5ee82490c55))) (q (q (w 0x34c4b589570bba 0x2614481896f062e 0xe241e583d7077e 0x274424d89d3139a) (w 0x25ac18b40d38176 0xbdc0a889850e1a 0x142c24d89d301a6 0x34e54f89d10176)) (q (w 0x21e44c283cb0565 0x1c34387800d0596 0x126c4e942b38f62 0x5441e58985001a) (w 0x2a7c4e880bb0566 0xb2c635415181a6 0xf2c29389c90b32 0x2ec375817f071a))))) (q (q (q (q (w 0x5460a88a9f13a2 0xace006824d1309 0x34c471815113a6 0x54415987b082a3) (w 0x34e4e880d311c6 0xe6c4818a7f12dd 0x24a456441518762 0x38b433f86450c8e)) (q (w 0x2cd44e9868d131a 0xfa4278895712de 0x14490815105fe 0x34c38f80bb139a) (w 0x14bc47f882e8567 0xace05d82b311c6 0x31dc3a285810b89 0x12244838d870d02))) (q (q (w 0x14a44e4847712e6 0x21d4546852f09ce 0x27340068dc70df6 0x370c0728daa85ef) (w 0x139c35a848b150a 0x12fc33f438d80ae 0xe344fa8b0914c6 0x1c7c02188e303ce)) (q (w 0xbdc4e9868d0dd6 0x248406982b3130a 0x2cda05dc0bb000a 0x34e34689d91a0e) (w 0x1c544f085eb092d 0x3444069865f10f2 0x34e05d85d70dd2 0x104c4e485411505)))) (q (q (q (w 0x2eac43a8a8d0a52 0x79e37d85d71272 0x25bc5d5886d1a49 0x9245e4815112ae) (w 0x79c4c28e69046e 0x26c432780051242 0x27443748229134a 0x26120f3c0bb1586)) (q (w 0x79c4e9804301a6 0x34e05d8ac3000a 0x4c20f3c58f02fd 0x90c42942b383a6) (w 0x8a45f18a531b92 0x34c47185d70dd2 0x9044ab40d38176 0x372416f88531cc6))) (q (q (w 0x1ba427a8c551b82 0x255a1c6c229010a 0x6640cd8d4f171e 0x240c00b81b503c6) (w 0x139c4e4856b0a7e 0x238c54885290826 0x1d0c22089b1071a 0x34c3278229010a)) (q (w 0x248433589d1074e 0x78e05d8985000a 0x1ba40ad83bf0e71 0x14bc6e488e2871b) (w 0x38944298ad509ce 0x34c37482291f66 0x78c05d88830e86 0x1abc16c84d883c7)))))) (q (q (q (q (q (w 0x98c4e443e98c0a 0x2a44294813d09ce 0x315469288e312ae 0x28c45e4896f046e) (w 0xfa43278bab10ea 0x1d0c1148e6905fe 0x1449081510dd2 0x2ec0f18ad713a2)) (q (w 0xc0c04f855682a3 0x372411f885283c7 0x8a437487b517b2 0x17342df8b9c847f) (w 0x8fc54881cd011a 0x274c0f18e6905fe 0x30120f1c0bb02a2 0xbfc225840f0822))) (q (q (w 0x274c0f1823f8452 0x10a0f1c0bb02a2 0x200417743038e3e 0xe344b7841f1462) (w 0x2744335815b0e72 0x2ec37480050606 0x78c4c2815113a6 0xc0e335838c85df)) (q (w 0x301427381cb002d 0x26c40fa85270b1e 0x370442988830bb6 0x37240a889d30636) (w 0xe3605d86e90452 0x38c042c0850691 0x8a4740838d07be 0x238c37480050e3e)))) (q (q (q (w 0xe360f180bb05de 0x3724303888910a5 0x19ac37482290bee 0xbbc471838d13a2) (w 0x34e1a780d30176 0x1bb42b485930705 0x10840d2878485df 0x2a42bc8691098e)) (q (w 0xc0c177822909a2 0x56c3e2873907ae 0x78c05d86e90cd6 0x34c4e486ed069e) (w 0x238a0d2c15113a6 0x176c44d82d70a5e 0x108418d8375115e 0x1a44419875d0342))) (q (q (w 0x1c5478b84f70b32 0xd3c0f180bb0dd2 0x274c06989c90dda 0x6940a9857b02a2) (w 0x1a43f280a88343 0x143ed896f0e2e 0x272437681e3130a 0x27440a889d301a6)) (q (w 0x26c40d281530af6 0x212034c0bb0342 0x238c07186e90452 0x1a448180bb0a5e) (w 0x26c4434860480d3 0x1ba436e84f709f2 0x21e425e8ec6810b 0x1a444e041a19362))))) (q (q (q (q (w 0x17140cc81a11e2e 0x21428c84e7002e 0x2ec376859319ee 0x34c4e481a500d2) (w 0x5444e981e3130a 0x1c544d88afa80d3 0x274c05d86e90dae 0x28bc099408582a2)) (q (w 0xc64002871f0086 0x1a44ab815113a6 0x34e05d81e3130a 0x134457884c710f1) (w 0x2a43448229145e 0x21403489570dde 0x34c4e887c503c6 0x21605d815113a6))) (q (q (w 0x10c09e84c511c5 0x5444e980050452 0x1a44ab81e3130a 0x1605d80850cd6) (w 0x272a034c1d70119 0x1dfc102892105ea 0x80c4598995092a 0x10ec16f8c54810b)) (q (w 0x274c4ab8085036e 0xe2c1f583e507ce 0x2ecc00f82030246 0x24f460f80c51816) (w 0x18d413e4085800a 0x163c4d840bb8716 0xb7c2738857002e 0x1449e80bb139a)))) (q (q (q (w 0x1e1a05dc9951166 0x221c6eb86191bb2 0x274c383836f0f46 0x6b404b81550176) (w 0x2146648433086a 0x2ecc60f801f018a 0xe2c18488b3132a 0x216002893d0246)) (q (w 0x5c2e7853f1361 0x6b40dc84e710ae 0xb42b1878a8177 0xf6c6c189d1162a) (w 0x10d41f38787050e 0x22cc4ca82df0176 0x1449e838b085a 0xb64b7812302a6))) (q (q (w 0x5c4e985971509 0x139c1f581ad0176 0xe2c57b84330876 0x255a069c005127a) (w 0xf94337822502e2 0x3a6421a892113a6 0xb7c01680bb05c6 0x1bdc31a89cd01a6)) (q (w 0x284c503887b10ce 0x24f44b7838b010a 0x36ac542402d800a 0x304605805718aa) (w 0x281c5d98c1f0406 0x24f44b7802d1006 0x6f44e4402d800a 0x2a4429484e7038e))))))) (q (q (q (q (q (q (w 0x267c60f408591c6 0x200c5188a071156 0x255c1f28e951002 0xe2c60c80571b5a) (w 0xb7c002893d010a 0x6a042ca8505da 0x272c4ab80bb87ca 0x21bc53b8bb30406)) (q (w 0xe2c45989950dee 0x814784836a81a7 0x4ce00f83090512 0x19bc58a85b110ad) (w 0x10cc09989211d5e 0x1e8c51f8801183e 0xa7c3f78a31140e 0x272c11b895715ea))) (q (q (w 0x22cc4ca820304b6 0x15c002893d0716 0x28d44ab413391c6 0x3cc410c8a7104b6) (w 0x201421a81ad0262 0x2ecc3f08a131462 0x1449e838b0266 0x4ce47180571206)) (q (w 0x8ac4298f31137d 0xf944ab89cb1672 0x238c02b89030266 0x91407e81268267) (w 0x1ed412f88531e62 0x16bc0c841279672 0x8dc0788fab1ada 0x3040d6825b0252)))) (q (q (q (w 0x307c21984350406 0x17443f088011766 0x1c1c09389570036 0x15c09989d307d6) (w 0xe2c459899511c6 0x240c0428005127a 0x26c42b58412824f 0x49c08a8a9110ae)) (q (w 0x5aa042c903010a 0xbd408a845313ca 0x21bc53b894f1242 0x1449e896f0dee) (w 0x3406989d2824f 0x248417a812711c6 0x1bdc4378a77129e 0x1449e896f139a))) (q (q (w 0x25bc04289cd0c6a 0x139c256402d805a 0x274c18b8297010b 0x1e1a069c71f0936) (w 0x16e404b82b90516 0x10cc74c8ba31566 0x221c51087f7147e 0x1c041c58309111e)) (q (w 0xbdc490412787d6 0x1d1c340805b069a 0xfac0ab8957024e 0x1449e88b3132a) (w 0x16e06989d10e02 0x92436f80a316e1 0x279402140a3913e 0x1b5c4718c6b09fe))))) (q (q (q (q (w 0x1bac216889f0146 0x16c4e9815712ae 0x22cc4ca80d313a2 0x27d202dc005127a) (w 0x1c2c05482cb1e2e 0x22cc4ca815713a2 0x16c002893d085a 0x2a42054c68d0dd6)) (q (w 0x16c05489570146 0x90c23688528147 0x175c44983471612 0x272400686f10153) (w 0x274c293852f1522 0x2dca02dc05b0146 0x1e0a051cb2301fa 0xae40f88793003e))) (q (q (w 0x10d45d98c1f14b2 0x288453b836d0866 0xc24432886f0fba 0x30bc43740d38716) (w 0x25bc016805a824f 0x24845c0896e80b7 0xea41d383911206 0x38406d88228267)) (q (w 0x5ae06381c082a3 0x40c097852b0395 0x274c02b8557150a 0x68637484a482e3) (w 0x8601180210675 0x36c78181070119 0xbb4127410781fa 0x12c3da81e904ba)))) (q (q (q (w 0x69611486e90012 0x5c40dec52313b9 0xc741a4417193a6 0x78e845892c8383) (w 0x2a120f4c247168d 0x294c12f8dcf073a 0x154404641f180ae 0x90c0568dab0262)) (q (w 0x27ac31a81e903e2 0x78a056c05702e2 0x154457541f18cae 0x122a13ecc63020a) (w 0x38c159428b89ce 0x2b60568a0a8567 0x2b439483b103c5 0x14ac159890f0ac2))) (q (q (w 0x27ac0f889d300ae 0x138c44440ad82e2 0x2401b80e508ee 0xa2c273900d0912) (w 0x53c37380570cee 0x27740b880ad13e2 0xde4e9852b0a46 0x172056c7671a29)) (q (w 0x14b447741718ad2 0x1ca201bc9d3006e 0x14b44e941e38cae 0x2ee2159c8ef03e3) (w 0xb2e37a8b3b190e 0xbbe4f8800113a5 0x15d417742f79a56 0x1eb44a482f700ba)))))) (q (q (q (q (q (w 0x26441da817d15a2 0x3a9c02e42ef8552 0xddc0a181451046 0x10145a683b505de) (w 0x21cc02f840316f2 0x274a17bc2a91322 0xc0e509887b06f6 0x258c47780571555)) (q (w 0xcec18380c10192 0xebc3c883030666 0x1e3c2f786f68607 0x1584724833b10ce) (w 0x27aa18bc3af01aa 0x9845a182030bce 0xbd44d688cb00ae 0x28fc4378a77125a))) (q (q (w 0xd2615986f710ce 0xc0a1bac6250d61 0x274a1bbc20d0cae 0x15c4f689630aee) (w 0x7c431a85f311de 0x27c41d782870692 0x7c64f883030406 0x13418680c5143d)) (q (w 0x1bdc4338a3f1ad2 0x19441d783498be2 0x28fc2f343838caa 0xe36437886714ee) (w 0xe0c18bc31713a5 0x232c1bb892d03e2 0xc5a0f8c9f1135a 0x232c32886550692)))) (q (q (q (w 0xc5e1bb83af135a 0xdec06284af0d31 0x28fc50f85f50e52 0x219c35e86b915be) (w 0xd261d786f7141a 0x80c1788c550565 0xddc49683170606 0xc0c0f889908607)) (q (w 0x74c2e741f18e3e 0x143c27382b30607 0xc0e2738302862f 0xc5c4e9852b0ae5) (w 0x404c02e431785fa 0xab403282771046 0xdde1548be9056a 0xaa40a180291045))) (q (q (w 0x13b421682ee8053 0x17214ac3b5052a 0xa52014c1450052 0xa41da837d053a) (w 0xdda14ac42d05ee 0xa543d2887305e2 0x5dc1774295876a 0x5de014894b085a)) (q (w 0x5dc43880df02f9 0x130c02e85410a7e 0xed4014894b052a 0x71411188228053) (w 0x271c4a581650286 0x23206fc0290552 0xad413784bb0156 0x208c0198ea7004e))))) (q (q (q (q (w 0x19c0c18143027e 0x23f45e040278552 0x514568805f00ca 0x58c013805d0e36) (w 0xed4014829901be 0x19411182e8804f 0x12ac13b8fa11046 0x9e15480270946)) (q (w 0x2812014c31f1da5 0x9c48740678cde 0xe5c1d78ea912f6 0x9241f740278e3e) (w 0x58e3b3827881bf 0xbfc0b187670889 0x734319844482c7 0x5963b98b5104f2))) (q (q (w 0x6a0bbc2fd206d 0x39ac3a389550c2a 0x2a3451886fb07e2 0x77c225418390ca) (w 0x1cc5a241c58ece 0x10e213cc1fb11da 0x93447142958ee6 0x233c81588d6849b)) (q (w 0x2d3c4604299884e 0x234c3a08932853b 0xbfc3b987d685d3 0xbbe46b896511ee) (w 0x2f8a17bc7731b05 0x345c4b243778456 0xdec1d989bc86f7 0xdf6154843686f7)))) (q (q (q (w 0x19bc1cbc4e70d59 0xf5e0c8881e873b 0x225447887a90e55 0xbf4797800c87bf) (w 0x23dc16083d687cf 0x3d41ef83e71dbe 0x149c47c83f11a52 0x28c4183832d112a)) (q (w 0x28844328a8d0fba 0x96207ac1ff10de 0xe2411b83330406 0xbfc177844d1a4a) (w 0x3d421681df0e82 0xc1c08a852705fa 0x21bc53b88651462 0xa343ea40f583fe))) (q (q (w 0x2a6452385b91746 0x23ec47b8cad07f6 0x240a177c307112a 0x23ec1028d7708de) (w 0x7c4338a3f112a 0x29dc18383350666 0x21ca1ebc1ff10de 0xbc41da8443077a)) (q (w 0x30425983d711e2 0xc1c19a8c991756 0x29dc4338a3f05de 0x21943ee8a8d10de) (w 0x329a1ebc1df03fe 0xf8c4398af500a2 0xeb447882f1132e 0x28c40ef83d70712)))))))) (q (q (q (q (q (q (q (w 0x29dc4338a3f05de 0x21943ee8a8d10de 0x2ff40c142ef83fe 0x3d448682ef11f2) (w 0x225447d852703fe 0x63c04b860281eb 0x17fc2d987470d06 0x225447d83f112aa)) (q (w 0x21945468a310df6 0x60e0ff886f1442 0x23e447b837b1475 0x207c2c3859c831f) (w 0x63c1fd830f153a 0x60c47c81df0ece 0x149c64c8bab0966 0x3d4479811511f6))) (q (q (w 0x2a343ee8a310df6 0x7fc4338a3f10ca 0x63c1cd88f08307 0x77c21687671a2a) (w 0x60c07a88f30a4e 0x4547de800c831f 0x23e43cd83a711e2 0x3d44798183031e)) (q (w 0x39446f4183921a 0x2afc625883b1faa 0x60c0c7c6e70796 0x2aca177c0f511e6) (w 0x23dc3958707061e 0x2b646708389197a 0xfc43738895042e 0xd0c1c4819085e3)))) (q (q (q (w 0x207c51980e5058a 0x372447b82011a4a 0x1b9c08a889519c2 0x8a4006420187e2) (w 0x2a3451082f10402 0x21944378a310fba 0x60c17788f903fe 0x149c08a80f511e6)) (q (w 0x3d429488ce81eb 0x60e27485ce81eb 0x21ca100c4e70b9d 0x1b9400642c589d2) (w 0xbc64d7825a85df 0x2a221ebc0f11839 0x8dc34086150de2 0x106c0e78f4a87bf))) (q (q (w 0x36c6978ae10832 0x2ea1f3c7170782 0xe0c1a440bb8716 0xb8c170847a8693) (w 0xfbe0ee89fc8707 0x2bc457082db0c41 0x1b143ac875d080b 0x107e14383da8827)) (q (w 0x1d6405384050b91 0x1ce2202c6ed13aa 0x17941c4839f189e 0x14b40068acd05de) (w 0x53c0ad800c884f 0x5ac40d414f8a5a 0x219c53b816b947e 0x8241a4443790de))))) (q (q (q (q (w 0x21bc53b85e70422 0x72c04643498dee 0x14462b444183ba 0x962221c25707fe) (w 0x30e4095443f887e 0x120a1decbd9077a 0x212c01a89c912be 0x3f4082808d08ea)) (q (w 0x16dc02b812f1b5a 0x9141de8bd90482 0x2f643b04453887e 0x13a224ac43f048a) (w 0x214c01a84830a4e 0x143423a82410a46 0x23407e85b708a6 0xef424a81210202))) (q (q (w 0x274a090c43f048a 0x11fc1ff443f8a46 0xd745e5808c87ff 0x10f4620435d8202) (w 0xffc5a884430c66 0x4841ae443d8242 0x315a1aec43d048a 0xffc090805104a6)) (q (w 0xffc1ae812f087a 0x94e57483948243 0x2cea1aec1df0261 0x77c0e2876713fa) (w 0x102e2058c4087ff 0x4840fb8b4f0c66 0x48401983bc83ef 0x3f409743bd95ce)))) (q (q (q (w 0x2f640fb83bd10a6 0x9141ca41f795ce 0x3f46068486872b 0x16dc08284750482) (w 0x2cea090c121072a 0x1d9c2d2853f0306 0x77c2e183ff038a 0x14ac090840b0c66)) (q (w 0x414129412183ee 0xa0a090c0570242 0xd7c36284151c4a 0x2a1417a81011be6) (w 0x8643e8871d0592 0x3772080c3230482 0xc8c77f41838096 0x1c1c1f58cca83ef))) (q (q (w 0x1440fb884a84a7 0x2b344e441f78096 0x94c0aa8c1e8507 0x288443287dd1d32) (w 0x10920aac86f14ee 0xe2414142539b5a 0xc64090898717fe 0x261c4ee8115001a)) (q (w 0xb040c842c98242 0x2a3451081b30e92 0x1c1c432886f0fba 0x320c8c30907d6) (w 0x4844c381150bca 0xbf479741b393ba 0xe2c49189db12e2 0xa0c4c3839f0746)))))) (q (q (q (q (q (w 0xb2449f81b313ae 0x6ce090898713ba 0x15c051847517d9 0x121a164c1b30dde) (w 0x6cc36f889f08ea 0x11d4124439580ae 0xe5477f88c7175e 0x233449143958366)) (q (w 0x11c21dec395181a 0x12dc3a843ff800e 0xd8c17983ff097e 0xef419280fd1dfe) (w 0xb240d986ef1246 0x9443a843bd872a 0x12fc37780fd06c6 0x6cc19283ff096e))) (q (q (w 0x2c9c09e83950592 0xd8e0d9832501fa 0xe541b18c0d0279 0xd8e0d98eff0102) (w 0x25c410686350fc5 0xd8c18c8321127e 0x4844c382490ba6 0xe5422f82c913ae)) (q (w 0x303412e4363877a 0x1bbc1b1884303ee 0x176212ec3950366 0x9040d986ef1be6) (w 0x24fa1b1c25d0646 0x3e741018f5d0fc6 0x25c41b185d30c6a 0xc8c12081f70baa)))) (q (q (q (w 0xe5422f825d0022 0x4844c382c913ae 0x2920d9c1b30dde 0xc9425840a5820a) (w 0x2c0c09080a510b6 0x772052c6f5020a 0x15c6318aeb0a56 0x1bd40828325130a)) (q (w 0x31520fbc1b30242 0x67409e42418fa6 0x9046d886e10a32 0x29401986f5020a) (w 0x7dc42d804b18c6 0x6cc37a81051606 0xddc56740a58242 0x36c436686df1ee2))) (q (q (w 0x11cc5fb41f78366 0x1bdc43288470c3a 0x1b840fb85d30c6a 0x2da41af82371b62) (w 0x3b620fbc1b3020a 0x14646ce859503ba 0x36c437081f71ee2 0x7de0d986f5020a)) (q (w 0x3bcc0ee835915d5 0x7dc37a81051b3a 0x77409742418366 0x2bac3b0425d80a2) (w 0x4141208f7104ba 0x6ca120c1b30dea 0x3bcc7b8424b8496 0x7dc0d9810506b2))))) (q (q (q (q (w 0x1d4c295802c8593 0x1bd4082827d16c2 0x9f651686f6805b 0x7dc3e9803304c1) (w 0xb2412584b1024a 0xb430942618366 0x9040528b0308b2 0x414258812503ee)) (q (w 0x2f7c124824b0dea 0xb613081b30592 0xb45fb851b08b5 0x1bd40828b0304c2) (w 0x2b344a4402d8366 0x1af41b840a5927a 0x149c016410586d6 0x6ce02b8a02824b))) (q (q (w 0x7de37086d314d9 0x1b7c1af87f11871 0x9245ee8eff15e2 0x163c2b485ca8497) (w 0xb26293825c84c3 0x4f20cfc19f0a99 0x6640038011046a 0x1e1af844b10b2)) (q (w 0x11820cccdb31169 0x1414225432389d6 0x14d439343598ece 0x1fec3ee86c310ea) (w 0x14dc29e89a686bf 0x259a1afc35f06de 0x148c01643638bba 0x1cc21b8c35b06d7)))) (q (q (q (w 0x1dac4ea43958ed6 0xffe10f8d0e877b 0x5821b8c3711241 0x1404185830d0042) (w 0x309a0b0c3330bf2 0x9244218b6b15da 0xd6c490440b97ba 0xb1c15e8432882b)) (q (w 0xb1e3b5890a857b 0x2c72212c2fd1ac9 0x10f637287650ae6 0x172a221c5271245) (w 0x114e3b685cd0a0a 0x18ca230c76710ad 0x9c2238c1c5098a 0x103423842718ece))) (q (q (w 0x120e0ad8d8088e3 0x121e0ef83b31779 0x1aba189c31309e5 0xbfc5e58a690116) (w 0x1232045c76d0cca 0x10e224ac6fd0dfe 0x175c304449785fa 0x12962b98edc8937)) (q (w 0x2bfc4908d4506b5 0x3a541c484bb96aa 0x244c2fe892b06d2 0x1a7c3ac44bf86e2) (w 0x1b147d1858f04c2 0x12940e982618e7a 0x98482444a58ae6 0xf6c181835a84c3))))))) (q (q (q (q (q (q (w 0x1cf439b86e71242 0x1d943858369085a 0x10b42028c8a898b 0x13147d1858f1242) (w 0x32202c7650e16 0x10e449084c58a5a 0x1016202892d0cee 0x3e8c34484e70d65)) (q (w 0x2bfc566892d0eca 0x15bc2b9891f1242 0xb7c1b484050ad2 0x14ac4904405897e) (w 0x2622202c405097f 0x24b449185930ed6 0x2484566852b0a46 0xda40488435035a))) (q (q (w 0xdc448983e5080a 0x14dc259857c8123 0x1c940c980b300b2 0xe443e4836f0e46) (w 0x200c51f87dd0e02 0xc3c4008a3106a6 0x10f41ed405987ca 0x24841ad852b09ea)) (q (w 0x28cc49687651b06 0x18d430a8c4f124e 0x2a341b4842d0dee 0xd4411b88051516) (w 0x226448c80591256 0xc3c04888011462 0x2ce1b8891307ca 0x9aa0c9c7d3002d)))) (q (q (q (w 0xb045d1864103e6 0x110a0f9c30f1466 0x6147d1858f1e2e 0x1c2c3b2868d02fe) (w 0x1f7421681f3125a 0x20045188351151a 0x16449583e5061e 0x24641b889130122)) (q (w 0x12ea059c0b31132 0x24ac059838906d2 0x24444c891900b2 0x1292048c3711226) (w 0x77442740b3878a 0x248a0c2d04904c2 0x15bc291891f126a 0x391c70441dd8ad2))) (q (q (w 0x24448a81f39222 0x772130c92106b6 0xbf4213892d0a56 0x245424b89210e22) (w 0x24448a81f30122 0x11a0eec92106b6 0x3e8c06a8b650c6a 0x6142b488f10f52)) (q (w 0x244c25f84e70166 0x24448a871106e2 0x24b43b2892706b6 0x248429681dd001a) (w 0x30fa059c261065a 0x1a345b289231e2e 0x11c31a852314e6 0x413c29580d509ce))))) (q (q (q (q (w 0x24448a80b30712 0x344968765124e 0x984490852d03ba 0x2c62059c3711226) (w 0xfbc570418587da 0x163c0f9c9d503bb 0x148c49689230ed6 0x245438d835b159a)) (q (w 0x2482130c9210122 0x1ba41ff834b001e 0x2d1445c88f10636 0x24448a83890752) (w 0x12fc13080b31256 0x9863b58934801f 0x220c74d82d70ffd 0x2d14478831b0dd2))) (q (q (w 0x24b456683890752 0x24448a865f04c2 0x24842918923097e 0x30d2135c0b31256) (w 0x139c135891f08d2 0x3e20a84bf001e 0x9ae49185231241 0x1c5c3b5859303e5)) (q (w 0xd6c2958acd125a 0xea404889151242 0x9ac059892b11e2 0x1b42b8806083e7) (w 0xdfc32587ed123e 0x74c0278e1d0ec6 0x164c16a835b03e6 0xe245a2831b0a56)))) (q (q (q (w 0x1c5c29189230dda 0x2484296800d125a 0x245421680b3001e 0x10c457040618122) (w 0x13c006892d00c2 0x2d14490852d06b6 0x2cc0488915085a 0x171a007c1f3001e)) (q (w 0x248a027c5cf0ea6 0x248448f852304c2 0x13a4027856b0ae2 0x245457084bf03ae) (w 0x248a027c1f30122 0x245438b8523077a 0x12fc490804f0122 0x3c5668920809f))) (q (q (w 0x802007c04f125a 0x2aec357404f923a 0x152c0d185a080c3 0x5c2c6835680db) (w 0x248c3b384e70b9e 0x14b446881df0a46 0x3c48b89210a56 0x10623f8040801f)) (q (w 0xff2048c4e706ad 0x311a059c719064e 0x120c6a88eb50e1a 0x1f5c54841a382b6) (w 0x8020ebc77305fe 0x1dcc0eb857303b2 0x71c03441d7930a 0x31ac31986ae80d3)))))) (q (q (q (q (q (w 0x71e4f086eb0d1a 0x24c20f9c2c30475 0x29ba135c94705d2 0x306c79d42c18192) (w 0x111c117844c8587 0xb561e7800e845f 0x1fb413f82d10c55 0x3e0c288812e85af)) (q (w 0x28604080a10b4a 0x2340d9859508e9 0x1a2425680170142 0x15bc16789830882) (w 0x1cdc35b86ad0ad2 0x1b940ad867709ce 0x6f60de89d28143 0xa0e0de85270505))) (q (q (w 0x8bc5ec840f1145 0xb3e166875a845f 0x3a0eec1dd0eb9 0xed400742e99e0a) (w 0xbe617c800e8697 0x1d8a1adc52d11a5 0x24f21b8c71715c2 0xfec5d143b58a5a)) (q (w 0x156415243bd861e 0x24f2152c41d0efa 0x102400b43cf8a46 0x294295876b09ce) (w 0xf6e1da88d3127a 0x164a1fec441002d 0xf6c49e80a50a56 0xf6e49f8933074e)))) (q (q (q (w 0x1e2a1ffcfc10705 0x10d4647865b0a66 0xd9461e85ff1932 0x2a341d383f10df6) (w 0x28fc4378a2110ca 0x1dac2e2440590ce 0x11d40d9440989ce 0xf3e1e783da882b)) (q (w 0x35a440c8e870999 0xe9c6bb872b096a 0x30ca1edcd4d05c6 0xd345ee824916de) (w 0x10f65b78b7e8863 0x110e4e185731201 0x110e221856f099d 0x3a252cb4f049d))) (q (q (w 0x14b44e44225844a 0x177c22e44bb91ca 0x12fe527800e88bb 0x1162263c52d11d1) (w 0x133600a800b0026 0x3a10ec21d001d 0xc1c410418b8316 0x1ce43628a16899f)) (q (w 0x136e27387e889a3 0x138e2c083fb0e99 0x136c272c53f002d 0x110a276c4e71192) (w 0x139c1fe44f18ad6 0x13ce291893e87fb 0x1f7457a82bf0209 0x3a082c3f71462))))) (q (q (q (q (w 0x19dc5a043f78cde 0x5541c5819089eb 0xc0427486b082ab 0x375c1f989548323) (w 0xe2e4328a8d0df6 0x16ac3cf863b1bd9 0x1564219843b037e 0x19843388140837f)) (q (w 0x1dac2c9817e89ff 0x15a42b78f0e8a17 0x8341cf81608a37 0x2b7c4378a770c6a) (w 0x3c4229acab110ce 0x207229bc6e90452 0x1fec3ee8a7d10ea 0x2acc15c87868a8f))) (q (q (w 0x3a5404b854706da 0xe443808059086a 0x102202cc30f07ca 0x11447782b98b1e) (w 0x19843388f0f0e6a 0x27522a8c8e30a56 0x146a2acc5930326 0x19dc563807b04c2)) (q (w 0x1f4c2e5407b91c6 0x1adc54285970eba 0x19dc3858b1d0d8a 0x154446c455b89ce) (w 0x13a434f875f154e 0x1984787858f0cee 0x19dc2e245518ce2 0x1984787858f0aa2)))) (q (q (q (w 0x1ea2a8c55b0ce2 0x1cec36287590d3e 0x1984787858f0aa2 0x1c2c33b855b0ce2) (w 0x15462738a7280f7 0x215a03dc07b0a36 0x236433b855b85fe 0x198403d88ef008a)) (q (w 0xf2c198451b8a36 0x31244e24331975a 0x152c046842b03f2 0x232422485cb0352) (w 0x3c3c17f8163128a 0x11446c8b951c66 0x1cec366807b11de 0x146c39e867111c2))) (q (q (w 0x1e6446741f98cee 0x253c45e80c111ae 0x83446a830715fa 0x2cf44228a7702ca) (w 0x38cc787864f03f2 0x3c24188e9041a 0x236419888d3172a 0x1b3403d88ef008a)) (q (w 0x1cf433888e10e76 0x59627386770a36 0x5ec2e584e311a9 0x193c3408b3d1192) (w 0x1c1c27384610d6a 0x289402288d905fe 0x253c3f087e7151a 0x8340b283b911ae))))))))) (q (q (q (q (q (q (q (q (w 0x2e54007843911d2 0x236428d833111a6 0x19dc03d88ef008a 0x59602288d880f7) (w 0x24f20fcc46b2019 0xc0c47c4331800a 0x2b4007446b8002 0x4c2241c1df015b)) (q (w 0x234a097c12f016a 0x2dc00743b5876a 0x1c7c0138c24816f 0x114411d861e804f) (w 0x253211dc80b0f96 0xaac0074451805a 0x8be3b4822e8557 0x3a020c04118bd))) (q (q (w 0x56c55c426f84de 0x146e07f812a89c7 0xa4c2a9855d0919 0xa34058872701b2) (w 0x1c041b6836f04d2 0xccc102820b066a 0x3663b8800e8163 0x1b42134c3ad086d)) (q (w 0x2d24007428d8dbe 0xf1e1e3800e8527 0x3a1e9c3d3001d 0xf3400743c18782) (w 0x886110800e879b 0x3a17ac2f5001d 0x8c400742f385e6 0x86e10d800e8463)))) (q (q (q (w 0x3a10ac215001d 0xeec00742238446 0xf0e1e1800e8777 0x3a153c2a7001d) (w 0x19d4007454b8ce6 0x157e331800e8aa7 0x3a1f0c28707c1 0xab400742b5856a)) (q (w 0x8d61438234855b 0x3a2b6c67b001d 0xac4007406380c6 0xabe157800e8563) (w 0x3a13fc28704fd 0x194007427384e6 0x15d6143867e80cb 0x1ba13bc277001d))) (q (q (w 0x9b4007406f850e 0x17e02f800e84db 0x3a2bbc28715b5 0x2adc007457b957a) (w 0x160e594800e8afb 0x3a2c3c86b001d 0x2fa400745ab9686 0x16c661d800e8b5f)) (q (w 0x3a2d9ca79001d 0xa1c3f645b78f02 0x6600c800e8b73 0x3a2dfc28715fd) (w 0x2e5400745c39356 0x17564cb800e8ba3 0x3a2ecc993001d 0x205400745e1985a))))) (q (q (q (q (w 0x17be6a5800e8bcf 0x3a2f9d047001d 0xbec00742a98552 0x17de1438ea485f7) (w 0x3a2fccfa1001d 0x2ddc00745fd9f7a 0x1886797800e8c3f 0x3a31ed08b001d)) (q (w 0x2a1c007463f9c62 0x70e0e1800e8c83 0x3a0c4c189001d 0x1fe4007457f8afe) (w 0x191e7e2800e8c8b 0x3a021c2870085 0x199c007464b9726 0x1996143885e8cc7))) (q (q (w 0x3a250c2870941 0x268c0074667940a 0x1326264800e8cd3 0x3a043c087001d) (w 0x230c00740498092 0x19ce640800e8cdf 0x3a0b4c169001d 0x39c007439d873a)) (q (w 0x46608c800e81cf 0x3a0bbc177001d 0xf9c0074187830e 0x19d64f2800e87cf) (w 0x3a33dc78d001d 0xa1c13c406780ce 0xdf61be800e84f3 0x1a1eec3dd001d)))) (q (q (q (w 0x23340074007850e 0xa1e14382d68cfb 0x3a0c1c183001d 0x138c00742d7910a) (w 0x132638684c8801f 0x138e009800b1731 0x462263c4c71399 0xd46a341198c6a)) (q (w 0x138e00a84e28cff 0x12520f9c1f30c35 0x17d43948a0d095e 0x1bdc4338adf0ba6) (w 0x48445446838c6a 0x97a355c8911142 0x164c23a44a5894a 0x14e02983ef0912))) (q (q (w 0xfbe046859707f9 0x23b4356c52d13a1 0x21d45468a328d87 0x119e1d384668da3) (w 0x1b4e43981e11475 0xc1c33c8c710c15 0x38742714679885a 0x5822d9c5b30782)) (q (w 0x3ea36eca7715be 0xebc5df40fb89be 0x36448146e183be 0x1b861d783ad0dc2) (w 0x104379c52d119d 0xac41118c2a8083 0x113464f814d02d2 0x174416a85e1045e)))))) (q (q (q (q (q (w 0x21bc53b894f0a96 0x4840c788f303fe 0x63e17f88f70ee6 0x104117c9090de6) (w 0xee417b80418ee6 0x1bf6826804085ef 0xbfc04583e904b1 0x5bc199820319aa)) (q (w 0x17940ff886f14ee 0x3c1c983090dca 0x23cc17b88f70082 0x4840b7400f8dfa) (w 0xc240ff886f14ee 0xbf400740418726 0x1bcc29581de801f 0x9a4007890d01b2))) (q (q (w 0x243447d889503fe 0x140c393408b801e 0x174c32b85f50f3a 0x28fc56f88650c6a) (w 0x8fc48443e990ce 0x77c28981ff07d2 0x3c48687010736 0x23dc23888f5061e)) (q (w 0x1bcc04588f3090e 0x2a9c0f080ac847f 0xfa629189048737 0x112428285cd0b26) (w 0x8fc66b82f90736 0x14ac289808b11e6 0x185c41d423f921e 0xe6e37488a7157e)))) (q (q (q (w 0x11c604585f311e5 0x9b45ec852b0159 0x37441d821b055a 0x195c33982f908e2) (w 0x22c479839b1212 0x1bcc327800f121a 0x193c441883a8437 0x24341e386571212)) (q (w 0x86c04588f3001e 0x9b46e486f284db 0x1ba4327833f1c6e 0x86c1e386571212) (w 0x22c479800f121a 0x1ba418f8a3c84db 0x86c1e386571212 0x22c479800f121a))) (q (q (w 0x69441d433f84da 0xcfc37986e90136 0xf1c32b890904da 0x23cc007890d0436) (w 0x14ac241409b8116 0x86e379808b11e6 0x139c22682630c65 0x108a136c1df0ece)) (q (w 0x1f745468313032a 0x83c103835f0b82 0x1dec1fd830f10ea 0x9b41c4837b1756) (w 0x148c482816711ea 0x23cc21688fb112a 0x174c10d86f30116 0x1bec04d86350a56))))) (q (q (q (q (w 0x59e007890d047e 0x7fa0cac76709b5 0xe245d5887b1516 0x1bcc0b389090736) (w 0x8fc04588f30136 0xa4a007c00f121a 0x19cc06e883b05ea 0x23cc32782210686)) (q (w 0xe241d183a70f36 0x3c47c852d119e 0x1c5c3b581dc8117 0x243c376852b0b26) (w 0x148c482808b159a 0x3c47c852d119e 0xb8c5108e968137 0x7fc3e1886f00b2))) (q (q (w 0xb447a83e5061e 0x148c045809b11ee 0x14b446788fb112a 0x1022045c00f11f2) (w 0x1ca4487854f0b26 0x7fc4338a3f159a 0x26e00788f90116 0x23cc04d83a70c79)) (q (w 0x3c47c852d119e 0xcd204dc52b07d2 0x1ca439186bd0a0e 0x21bc4338a77147e) (w 0x22c04d83a303fe 0x23d2045c00f11f2 0x26e29688cf06d6 0x80c2b48e250885)))) (q (q (q (w 0x21bc53b8d750dca 0x22c486809b03fe 0x243c3b2814f1682 0x23e4045890d159a) (w 0xbd442b4167801e 0x242452f854b03bb 0x21bc53b830702ce 0x243c3b2809b03fe)) (q (w 0x243400788f9159a 0x9841f4409b8116 0x1cdc2b4856f1202 0x2b344878765029e) (w 0x23cc373800f11f2 0x26e045890d0136 0x19c448085690571 0x243c045890d0cc2))) (q (q (w 0x26c00788f9159a 0x59e1df82988137 0x213a04dc52b0135 0xbf42a582f50d82) (w 0x59c04d87a10712 0x14b4177890f06d2 0x22c486800f11f2 0xda40b387a102ee)) (q (w 0x23e4045890d0a5a 0x3d1a0bbc09b001e 0x1b9c103cdc90ce6 0x5dc2df8edf0442) (w 0x22c486809b0712 0x3c47c852d119e 0x3b7c1108206801f 0x14b4467842d0b7e))))))) (q (q (q (q (q (q (w 0x393429f81ea8117 0x1d940bf90490e72 0x22c566890f0137 0x26a045c00f029e) (w 0x2e2204dc00f0e16 0xc646608cd1016a 0x23e43b9811f001e 0x40cc39c40b58116)) (q (w 0x132417c854b07ba 0x23ca08fc7730ba2 0x47c47b80b50082 0x406205ac08b11f2) (w 0x35c06382651972 0x29dc69283bd0472 0x21944378a310fba 0x23ec44a839303fe))) (q (q (w 0x24720bbc3fb001e 0x111404f819b03ca 0x63c17f825f1742 0x8dc82689090ee6) (w 0x7fc4328a311a4a 0x2d447a817711e6 0x23dc04d890f023e 0x22e007808b11f2)) (q (w 0xfe4047884907d1 0x2194518889506a6 0x26e00785eb03fe 0x2d604586e5045d) (w 0x47e02b82f304ad 0x22b20c7c2491dfe 0x23d41f28351046e 0x253c5d98203031e)))) (q (q (q (w 0x21944378a3114ee 0x1314467890f03fe 0xc2405a88f90a5a 0x1b9c37288f31212) (w 0x3c04586c90d9a 0x1c241b6408b91ee 0x1dc08282bf0272 0xc241f28351047a)) (q (w 0x92a03bc7dd1462 0x1dc47a8249023e 0x1ebc00187b70f9a 0x2ecc06382030412) (w 0x21944378a771f9a 0x1314467890f03fe 0x225447c841f0a5a 0xcb41c4800f11f6))) (q (q (w 0xe2f288f70612 0xc16a812703fd 0xe2001c08b11ee 0x1474078832b195e) (w 0x17ac46287830136 0x81406086eb0ed2 0xcd406380d7121e 0x29dc0bb833302de)) (q (w 0x7fc020886f11ea 0x3c47d889505aa 0xc24196808b0712 0x2424372815b11ee) (w 0x107c30f40398006 0xcb400189090072 0x233a001c08b001e 0x7a201cc52d06d6))))) (q (q (q (q (w 0x2784210800f00ae 0x3c01c87650e62 0x14b4467814f0796 0x23cc6618acd121e) (w 0xe04583890006 0xe600182f711f1 0x243c17e854b038d 0x3c2f2876f098a)) (q (w 0x7fc4378a770e22 0xc1b4816711e6 0x2692020c0390a5a 0xe7c199820319aa) (w 0x10448486e50c3e 0x14b40b388f3060e 0xc1b4800f0072 0xe60ff886f14ee))) (q (q (w 0x13144678969121d 0xe447a80030a5a 0x1de06f88f88083 0xe447a80030082) (w 0x229c5ed4041801e 0xefc020852d119e 0xe447a8bdd0006 0xbf42134041801e)) (q (w 0x10447980030e22 0x243c20b89fa8083 0xe447a800f0082 0xe447a80770006) (w 0x2ff2001c00f0006 0x137c33d40398dc2 0x1c5448085970aa6 0x1a343988b670ebe)))) (q (q (q (w 0x117431440418ed6 0x2d9c38a890080ef 0x3c0bd408b8e62 0x1d1c1f183588137) (w 0x2d637d86810d1e 0x394082c04b0261 0x20ec06e851a823f 0x36208fc355023e)) (q (w 0x47c47981ff086e 0x1d9c0ef844d0712 0x241429688cf0a56 0x225404d88f501ea) (w 0xc486800f11f6 0x257c553409b85fe 0x1db471686b50116 0xbfc04d890f0d1a))) (q (q (w 0x2934125408b801e 0x1cc566409b8492 0x13a44dd4073898a 0x5fc4f087310e06) (w 0x7fc44588f70e2e 0x26c29588f50ed6 0x2254039890f0dd6 0x233c0078003121a)) (q (w 0x1ce04588f90a5a 0x13a460b8ae111ed 0x39c34686b50c9e 0x1dac51f82f50082) (w 0x14ac4338437121e 0x23cc01c81ff159a 0x23e429688cf00e6 0x3c47d88950116)))))) (q (q (q (q (q (w 0x2be2001c003121a 0x3e02b8775068e 0x240a01cc2f905ad 0xfac06940038006) (w 0x2692020c1550e0e 0x119c23d407387ee 0xad2069c6030117 0x2342ec85b700c6)) (q (w 0xe04137814b028e 0x1e1a031c32906fe 0x14cc4db40e78362 0x2eac37d8747187a) (w 0x159c1d38d7681eb 0x119446e880f1056 0xe9c0f1411f895e 0x1d9c3698270824f))) (q (q (w 0x51e3768ee88273 0x9020a5c1d90005 0x53e1598963087e 0xacc0a7812512c5) (w 0xeac0eb8002829f 0xbb4220876082ab 0x30344ee885701fe 0x38945e285230432)) (q (w 0x15a42b789d300ba 0x143c17e84f50cd6 0x3a0b3c15b0dca 0x41444e9400f8de2) (w 0xc0a780371292 0x12f40b8416f862e 0x110454287fc82e3 0x5c42e285cf033a)))) (q (q (q (w 0x15c273828b095a 0x281c43386f70c6a 0x20b40b389eb02de 0x3c43b0416f8a1e) (w 0x297c3f08a311156 0x112c1c482d507c6 0x26440ef82ff089a 0x59c4f5882d02de)) (q (w 0x53c01b8949060e 0x28fc05841678a1e 0x4a4142867e8163 0x2a142ca81a708ea) (w 0x12f429f860d00ba 0x139c14580170b9e 0x5be28780570366 0x1ad430082d904b5))) (q (q (w 0x15c273828b10ae 0x5de10c8b0682e3 0x2a140f8817113d5 0x74c0e584410006) (w 0x59c4f8850f02de 0x2c220b7c0371292 0xbd4178417188da 0x288c53082030182)) (q (w 0x21bc5188a770666 0x6f20c7c30710ca 0x63c37b863508ee 0x74c01380570366) (w 0x59c4f881f10006 0x143c0a780371292 0x15c22f828a831f 0x35482885610f1e))))) (q (q (q (q (w 0xdc4a4814f004e 0x1d9c4c8816713e2 0x2ca0dec50f02de 0x10a402e80ab02ea) (w 0x16340fa8a85011a 0x20742e3897b0b2a 0x28c4402887b0a9e 0x176c3f08a130f1e)) (q (w 0x3040a88a230432 0x27741a789ad1196 0xc0e984e70a46 0xa2c234845f037a) (w 0x63c4f589d300ae 0x5bc3b38991029e 0x59c4f880270a1e 0x11ba059c0371292))) (q (q (w 0x281c51f80d70622 0xbec31c89af0fde 0x864046805d04b6 0x208c0bb856b03da) (w 0x144407f8a850b8e 0x11b405981290206 0x139c14581d308d2 0x277400180570366)) (q (w 0x232c4e98523037a 0x143c0a78307135a 0x25240b389f1004e 0x9e0c789eb006e) (w 0xaca01bc39f02a9 0xf340014027804e 0x2ce1d0800280bb 0x35e17c82d50899)))) (q (q (q (w 0x3fe028812f0225 0x29ba081c1d30005 0x15c129411381aa 0x220453b8197129a) (w 0x17dc0e986a315a6 0x13144ad85a7131e 0x53e17e85e5004e 0x1bec148836b1299)) (q (w 0xc4ad898f02a3 0x9c26282fd029e 0x14ac235414f8bca 0x2b4c4408a770226) (w 0x1794262898f0bee 0x3c413894082ab 0x15c53186f108ee 0x14ac2b9830282cf))) (q (q (w 0x9c0a781550006 0x174c22f8338829f 0x59c183848b0c6a 0x139c4c3845100ae) (w 0x3541d5852b0a46 0x179401384c5029e 0x13b41ab414f841a 0x5be0f3802682ab)) (q (w 0x10d407781af07b5 0x28c451f8801083a 0xb1a0c7c3a90fde 0x7e46c3419789ce) (w 0xd920d7c4810912 0x145a0dec79f0cb6 0x23742fa41b7836e 0x1c8c2b1820f0d72)))))))) (q (q (q (q (q (q (w 0x2b7c32b812710ee 0x71e51f8d691aee 0x3e3a0e5c68b1831 0x74408a8a7b001a) (w 0x72c32684ab03a6 0x306413d86db0dbe 0xf3c14d8ace83af 0x27a471e894683b3)) (q (w 0x12ac2af8a7b03b2 0x88c32341d98c9e 0x74418d81d883c7 0x72c36d86df0c9a) (w 0x1d9460c827b03a6 0x75c0138ae10d2e 0x75e60c81cf0daa 0x7661e0806503c5))) (q (q (w 0x1b5436f82470c55 0x30640e581d703c7 0x75e1e789468397 0x2d8a0f2c56d10f1) (w 0x72c3668f2b05fa 0x1b7c36683768397 0x78e34781e283cf 0x7a618d829b03ad)) (q (w 0x8340f4881112c1 0xc8418d81d70bee 0x7440f381e3159e 0x7640e58c1903a6) (w 0x88c15541cb9832 0x1dcc5b141d38b6e 0x72c070810483b3 0x72e0a984f0820b)))) (q (q (q (w 0x78e4998e5b131d 0xc9c082852b10a5 0x164c6fd41e78652 0x214c22c85231096) (w 0xc9c194810503ce 0x110c0ec814083d3 0x12a4253815310c6 0x1d9c18141d9893e)) (q (w 0x2154429842d0002 0x1b340f381d90636 0xc9c08281e9004e 0x249442d41eb8652) (w 0x7a401381d903d6 0x41442a81e710a6 0x1b3418d83270652 0x148c03a884a820b))) (q (q (w 0x261203ac45b08b2 0x5aa0ecc9870a46 0x51c306416b940e 0x10ec21a82df07c6) (w 0x10242738017035a 0x14ac2c988030ed6 0x236c4768ac702d6 0x17dc56680271122)) (q (w 0x14c34883ee828f 0x1dac27381970d6a 0x30c416784d680a7 0x19c42b786b3062a) (w 0x15bc76841e78cee 0x16c4c241e98ad2 0x1b1434f8b1c83d7 0x7b6385875d0ebe))))) (q (q (q (q (w 0x3b440f8c52310f1 0x212a0fac5930b1e 0x4c29180750dda 0x15a414b80150016) (w 0x15440fa840903f3 0x104c23141f58ce2 0x15a4053c5c9014e 0x7d438586770b1e)) (q (w 0x1c2c33b80a683ff 0x4c03a40a783ea 0x7fc43c800b002a 0x7c40f440758aa2) (w 0x7fc05380750dda 0xb3c35940758aa2 0x148c76841e98d22 0x154443c80750b26))) (q (q (w 0xcf4046407583fe 0x7a40ce85930d1a 0x30c418a80a703ce 0x7d403a856f09be) (w 0x156c03ac70b0cee 0x15440fc40a78cee 0x7b20f3c0a70ce2 0x1d433b8453114a)) (q (w 0x136c03d41e983ce 0x164c2c78ed10a52 0x29c33881e703d2 0x1d633b855100ea) (w 0x2c00984590365 0x4c5cc8671002a 0x215c33880150016 0x1cda053c67705fe)))) (q (q (q (w 0x11320f3c6cd0db6 0x19842ad41e983be 0x212053c0a70cee 0x13144e640858cee) (w 0x14b403d41ed9316 0x2f1a0a7c14f03e3 0x53c49941f58882 0x53e01381ed098a)) (q (w 0x24f400680c90501 0x2b520fcc14f130a 0x29c33b81410ce2 0x7fe2738075004e) (w 0xf141408115019d 0x26140f5893d001a 0x9c0f68677029e 0x33e33b81dd00ea))) (q (q (w 0x7fc330867703b9 0x1cf42b9800303f2 0x7fc33081ed019e 0x1d401380a70cee) (w 0x2a142ca83fc819f 0x105433b885705da 0x19dc002852d00f6 0x29c00284c51822)) (q (w 0x33c33b8075004e 0x10e41b9896a819f 0x19dc0538075004e 0x2840f8414f819e) (w 0x4ba050c66b130a 0xbb4727807b0882 0x86412a84a905be 0x389462688570406)))))) (q (q (q (q (w 0xe240a780a1014a 0x15cc4b587390006 0x10e4372866b02b6 0x9c0538677019e) (w 0xc52042c08500ea 0x19dc17684df133a 0x29c042814112d6 0x137c35b8075004e)) (q (w 0x29c33b80850282 0x29c27f8075004e 0x12ea042c075004e 0x97a050c1150a52) (w 0x6cc02b86b50c4a 0x19dc48d40a589ce 0x29e04285690b1a 0x15a421c800d03b1))) (q (q (w 0x1d40138677010a 0x29c0504075814e 0x2142b484db00ea 0x32449e40758cee) (w 0xdc51140a78196 0x1ea064c93d12ae 0x139c1ec80750142 0x1d604285690cee)) (q (w 0x21643786dd10cd 0x96a065c3050595 0xe8c11640cf950a 0xbe45f382aa8283) (w 0xecc09c414f8af6 0x7c651f8e6e8273 0x3c7a0fcc767009d 0x1d9c47f41ff89d6)))) (w 0xf1c17c82aa840f 0x41f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995364242830393397),(1,1277980),(2,17181352020),(3,348487031065834414156223734792736061194285),(5,128657491853445),(6,125352848924696),(7,118207768723558),(9,128657491853459),(10,128657491853475),(11,1153043564357484640),(12,53198639584143957704482860),(13,257511477845738724308579426310),(14,1153051262750949478),(16,1387146622408237061),(18,129659803073003585993244677),(19,2080894),(20,75566940623001156840759443),(22,12282175574),(27,1139456889307177005),(28,125907034644524),(31,1612345848116297735),(32,113945944268946835436380166),(33,1148556447807021081),(34,83571407069208),(35,468407350286786580),(36,631420753558776210592141303852),(38,18112881600839644942529369742768226310),(39,1153042463838748768),(41,140199544954976),(44,37781367125941306433830918),(45,140749971292225),(46,106115556016156),(47,86321394720812),(48,1153052362328768556),(49,619041353276656928125789298732),(50,86321126219820),(51,140753462140972),(52,95668317429856),(54,122609909063777),(55,918820095353978925),(57,1099004214166470700),(58,2072672),(59,9076870049837863698534),(60,4612154428526722211846),(61,139098422247448),(62,124524045456307010006327346),(63,11363649242107861999621),(66,933438225419107345879416471558),(67,1153027620231094316),(69,419248646572830308363473398784606215471110),(70,11678236816),(72,1153043015273029728),(77,140200014717030),(78,121510733471846),(80,1753113),(81,1031424930250555494),(82,1153018271898583136),(83,98957992861717),(84,9076829526787535716436),(86,869294244623024172),(88,312065130980814628342494330058952328862162805944680454),(89,85766269542453),(90,945858430452988419929801539680),(91,8117409665073960812572),(93,31434506572964503266697222),(99,1387155418501259283),(100,93096622982581837350936596),(101,968380035038838835),(103,91270472253576),(105,28135300445874185686460734323897903348879397617670),(107,1153060605781082156),(108,7121163857117447626796),(111,106115422937190),(115,160947016145688346252779061254),(117,98966516727957),(119,11806479192865823236121),(121,26296424243129542303260697),(122,63478344428853673166035119865262997548),(123,10256777031044749778962),(124,212945636025510547506212257796),(125,1153047412446986336),(127,963870386554085521),(128,125906363637913),(129,88520954478620),(130,102816350970009),(131,7748456765357869441171),(133,122060220588179),(134,968374536876777616),(135,633883637721706630220229042322),(136,963857191877664914),(137,11363649259700249534493),(139,2398355985748178935833),(140,824258244658372652),(143,63140216286731240627808574636669763588),(144,12953510041),(145,1441187618846138397),(146,12282175585),(147,14020088501504192290861),(151,87971199082632),(153,8449424006016643113021),(155,17114095718),(156,106115422920800),(158,12282265758),(160,4686035980413466746905),(163,623979813847366200863259729944),(165,106113677393948),(166,105014837387408),(167,4746561748936031561914460931162156),(168,475415221184222276536383217693),(170,77379406853071682436644960),(171,309515839865008225913460400134),(172,11363613213310843101213),(173,16980599013),(175,15369609380),(176,7221300421399992395793164795150342),(177,106115490046048),(178,105563317854232),(179,118210386141286),(180,71333670860272776332451884),(181,1032479774832113869522515369990),(182,115157268440043611149000748),(183,9445858986051112845408),(184,1031442522436575334),(185,115460644007411004958474302),(187,1031421083436474504),(189,12953509990),(191,1153061709118423142),(193,96767291990060),(194,11437481260996379426863),(195,544750443698892154356173013036),(196,4462595634781988611275725697155116),(197,1062975418288357420),(199,51676273875043498235111130035552231430),(200,130857722585184),(201,9445732879218595209312),(202,120959232319584),(203,140199544537184),(204,611599810320227596148336279704),(207,75566055071195379098968215),(208,125906229338259),(209,9445872502351714295892),(210,1031423830738903143),(215,77380587633871626778050758),(217,13288808544),(219,17614096549201299611998955276435955718),(222,1416267478904535576317321633069001112943722502),(223,34896919883391285866109335122432760623071890898950),(224,1098977825887903892),(225,8670816494189718749228),(226,869299193499557984),(227,69288544839011252981568580685968810013),(229,1053963819376672864),(230,106113677910112),(233,6936741470522259316780),(235,1135012671293653037),(236,14362869824),(238,140753326833708),(239,106113677860960),(240,106113677795424),(241,1135028615018610752),(242,8744810659159843962924),(243,1153060608667254963),(244,9445602263833278357600),(245,140750374781012),(246,125357211508836),(248,15385156583353167126581),(249,7261830580099695241469032453816354),(250,968369587665141856),(251,950363987261989008),(252,120959231901792),(253,1139544861512597606),(255,140753327628433),(256,140752253616224),(259,1026938925493305440),(263,7121258457453936345132),(265,130571663156617975836426300),(266,11074297900),(270,125905155678252),(272,12148056108),(273,11074052140),(274,15369281580),(280,125905155432492),(282,8412526036265064235053),(285,8053003010967138916671564668059682),(289,11208515686),(291,11745419366),(294,869294242207006744),(295,819750800901554279),(302,84122707042400),(305,9445701354021337686112),(307,5756068731129646432277),(308,113945870567539482871308294),(309,6641386348077497352216),(311,102816082649132),(312,106115624304736),(313,102815814148140),(314,140752253091873),(315,129205167022124),(316,40546098949320983705534541481076031512),(318,468410099535675424),(319,837765199679471661),(321,1144031959606370364),(322,1153050712592744550),(323,74357276672384560769318957),(325,13154451552),(326,1022416631484268646),(327,1711436583985127484),(328,4612235504314862706717),(330,139103590645953),(333,563006585048571949),(334,8818363419133578641511),(335,19647332235249081842450464),(336,25569321061),(337,105563317510208),(338,517282369375199249126591926659286647021574),(339,130304812818476),(340,102815277228076),(342,8707709976289287110700),(343,8707655929794820931628),(344,8707709976289286914092),(346,8707709976288884260908),(350,1441212908016468015),(352,11363649242107526488089),(353,11364221272378262659097),(354,941358437811839072),(356,84122707042391),(357,968380035039117456),(362,139101174472748),(366,141304357945428),(370,4686036001307274739757),(371,1387141124380196893),(372,9445872510601272975404),(377,11879456812),(378,1450028),(380,12953460780),(382,2105597),(392,14020088492707092594733),(401,10738606220),(405,5071211541165355067697820354396340),(408,17180557364),(411,32644797613770723289374765),(417,103366241058964),(419,1108003716101988454),(420,7707625165833253955718643559145478),(421,106115557187628),(422,130857253134438),(427,1153043015273152705),(428,869299193499730016),(429,98966247743540),(430,869278850655256672),(433,74357940975869038209417318),(434,572025879401398332),(435,837725059920863261),(437,12282175573),(440,9408947493956987871376),(442,8707800060926620917862),(443,134155788370053),(444,163421989087109479419942584324),(446,544750443698892154356508557356),(449,14610114067294798987270),(453,113945944534659763609763887),(454,933444572279579254039859404806),(455,19949268479188367631859716),(458,1148555356684468320),(459,140753462198368),(460,1139540463868788838),(462,1153052361859268652),(474,12080840756),(477,103916399665196),(480,103916399468588),(481,139100906020908),(483,106115557138476),(487,864790092890669101),(489,103915996815404),(490,563009334029287484),(491,1396198901304172582),(492,9445723878068265287776),(494,5192881236963685159697925245632556),(495,1031442519617773607),(496,9298010295745849294893),(499,9408681737044121247788),(507,15906676780),(510,1153043562075725920),(511,1744448172930152388262226250842118),(514,7646782895129427319415744634396678),(517,1031427131287216230),(522,117658012672096),(530,1139544858693967956),(535,63140865341164277717481730080164151302),(536,14094343897242603044966),(542,125906833563750),(544,95668317397088),(554,1603340847951945795),(555,108312768168068),(556,109412279795844),(557,116009349562500),(558,124804368728166),(560,129755325530208),(563,8052879221495280078494403848773638),(570,14362927207),(571,14430036070),(572,100067035111527),(575,106114751668377),(577,869294244153262124),(578,125908041646213),(582,1783483732595408962),(585,1751925545827958790),(586,1783494180170465346),(587,16980418780),(589,1099004216314462310),(590,1711436585059000380),(591,112710814679172),(592,1135037413527871533),(594,819751900882731111),(595,120407396073604),(596,129203489095812),(598,1153060608600047718),(600,968374537145229460),(602,1841997538375368710),(605,14362542166),(607,125909249466412),(608,15302434957),(610,125352849088577),(611,15302066276),(613,6936791021112403697688),(614,128657491853511),(615,38388006895662307666591773),(616,633901773896640341615721103462),(617,262472305979671137239836409884),(618,1153043563350728800),(620,1144045712361414830),(621,1153042463839166560),(622,15052948535398095282194),(623,14027432032),(625,128657491853464),(626,9445728381667422503008),(627,1712224),(628,14026940512),(631,63478344428853673239700496770534850605),(633,117659824463924),(640,881506399244266231986502672420),(642,106114550341728),(645,1148555358362189920),(649,141304358510688),(653,968361891083747475),(666,31133566475717696962273286),(667,125909249663157),(669,14610393299268996825094),(675,792376832662921319723829747718),(676,118210654158944),(677,16980484140),(681,15906480172),(682,51177813408821173941998197388181970950),(683,125906229526664),(684,77380661420831977355223136),(687,15906725932),(693,121510732996704),(696,121509793472608),(698,9298226494919463764013),(699,8412526042310633357357),(700,995415378107793505),(702,1031421082832273452),(703,15369535532),(705,12147818540),(707,9224214310600945303596),(708,37783433354935644885319712),(709,12913153249393756520478),(710,122610245099616),(711,140202699612256),(712,122610244640864),(713,140202699579488),(714,122609976205408),(715,140202699120736),(718,3501383072076922298811920849334702630886408215),(720,1004422578033639521),(721,125352849186881),(722,1144036915530088606),(723,1157564759123951713),(725,15369044012),(727,71334187369106840199864364),(728,66497856761725583470239788),(729,505136966904773387210894540844),(731,11879563308),(732,131403116462125),(733,122610378874976),(734,140753462141133),(737,71333523232270393587933228),(738,1153043565163184224),(739,999920077515260000),(740,1153043565162791008),(741,9445732885816805687392),(743,1153042464845856864),(744,139102986444844),(746,869299194304921644),(747,15369789542),(750,15772442726),(751,15235047526),(752,1153060605781327916),(753,1067478471247413351),(755,8671001142324062609452),(759,130306758639660),(763,1135012663307706413),(764,8043699253276222578732),(766,125906632220716),(767,11806488200064943972400),(771,129757741613220),(773,846776789799190556),(774,1153043015273152688),(775,1144045712696664167),(777,1108007568553484435),(780,14610114065644726231046),(784,1153060608197222444),(785,124807925784678),(786,131404995551334),(787,135803042062438),(788,1108016365385072742),(790,130855172620390),(791,1108009766435995750),(792,130856313471078),(793,12953460894),(798,12147957804),(799,8707709976288414441516),(800,99516339658796),(802,1099007517063938092),(805,1153047412648312876),(817,1067479020399124524),(818,114856365416425639494778925),(819,140753462198316),(820,9408902456309097218092),(823,75565907353110007013204012),(826,130306758311980),(828,869294787197820956),(830,11007107116),(831,125359158239381),(833,980563363679057031310474756156),(834,1648378493627318318),(835,16040943718),(838,17114718310),(839,16040452198),(841,140203773485158),(842,940942028866989159238418833453),(844,25390246427773483714920452),(845,1144045712696524903),(849,4686036001307274682413),(853,35187996164103),(854,16912449561),(861,125909316288644),(864,140753327489169),(865,16912679036),(872,1715941284398981175),(881,12953264165),(885,17114783846),(888,16577650790),(897,77380661420849018376011920),(898,134698496720948),(910,125906363744419),(927,9335151509363249078453),(928,139101174456473),(943,1153061708313116862),(944,10738671766),(947,17248559200),(949,17249067104),(954,14429741158),(955,4686036000205548462125),(962,1148553159608295574),(963,1807988108997664309254),(964,15089733908562725355524),(967,93394131665626430660116500),(969,14610114065644726198278),(971,3547417),(974,1860053722890649650),(979,63140905975317195086882768413532725276),(981,125907034874009),(983,119989614136321549866778630),(986,125905893793925),(988,140203101831270),(989,262470491963644302907209203716),(990,19647332235249081842401302),(991,3547421),(992,96768768548966),(995,108312365498509),(997,3252519),(1000,8449410519962276364451),(1001,12819243169),(1005,4612122903329330618397),(1006,3383611),(1010,1148549311250399316),(1013,2576128491667288936085706539925510),(1018,3547447),(1028,468410099401359392),(1033,3252585),(1036,15053106174029839482925),(1038,7708108024709140407901392850051078),(1050,1026909785281298532),(1052,3514721),(1056,3449189),(1059,3383655),(1061,963859390498111574),(1065,89070240825428),(1066,810737003167514676),(1067,140753327489120),(1069,864780198695960640),(1070,999913479438860384),(1072,309517654545023244365528997924),(1073,1134996176338190460),(1081,106115691405456),(1084,128657491853396),(1086,14056905430107817787460),(1089,129757741490339),(1107,125906699329699),(1109,1396149973036736534),(1112,1126030764498788522),(1117,12953370777),(1120,1076460377708183655),(1139,134156191047861),(1141,42540427933788083883830838073893191777),(1150,120409074065540),(1165,140752388325472),(1166,106113677443168),(1172,140202900578406),(1179,11806353092075317469213),(1181,1053962173263806516),(1192,2287666511357753344020),(1205,9335106465118758625376),(1206,140753461706897),(1209,118211460235366),(1211,130854165962854),(1217,1053962173263904832),(1220,140752387833952),(1232,1603406818917769252),(1234,1099008066819752038),(1239,93697912953314442981335090),(1241,1099008066820087910),(1243,33551713334925124348428332),(1244,140753461969054),(1245,9445881506253776609376),(1249,1135035763589218428),(1250,96768164659345),(1255,118209782112358),(1264,1153061709117907046),(1274,14362091604),(1277,140204712640614),(1278,1153043561136136288),(1283,3416373),(1286,563017030879215676),(1289,3449141),(1292,612545078954991653),(1295,468407350152544276),(1296,3547457),(1297,1387141674270367764),(1298,3481957),(1304,3383607),(1308,75566940623001157109244051),(1311,3416445),(1313,9445602263833278357649),(1317,15237582615918338859061),(1321,11141415065),(1324,1387141674135920659),(1325,7932820615056929751176),(1326,1144045712696500327),(1327,11363649245956354228269),(1328,11363757354887399489581),(1329,15772344422),(1332,1153027620230914201),(1338,65969186582499912540895320075426480134),(1339,3547445),(1341,130307497607301),(1344,10293580449398241935364),(1346,1450142),(1349,3449209),(1350,3383679),(1351,135255702421606),(1352,1245281),(1353,38385793097221178323738662),(1354,37782916774043986845630496),(1357,140753461969089),(1361,140753462198465),(1367,130857052069990),(1368,25233776741),(1373,11878793260),(1376,1139516820744978580),(1379,14362542165),(1382,69824693149756),(1383,15301640289),(1385,14020097521898190503981),(1390,12080390196),(1391,3416421),(1392,140200551866512),(1396,106115154436246),(1401,999917328870326374),(1402,1396149973036736550),(1403,11806353092075653038109),(1406,1387138925356941332),(1410,117660629770304),(1413,102816619552918),(1414,7674638256168789745804),(1417,16040452232),(1419,19647258416743740181053460),(1430,140204712960102),(1432,999917328870596761),(1435,1099008066820014182),(1438,1603340847884836900),(1447,11812495496),(1448,1153027620096893088),(1470,125907370434662),(1473,14020097521897922068509),(1474,94905178138069340432818202),(1475,130856783634534),(1477,1135028616763637789),(1478,135255903461478),(1480,105015173046408),(1483,1711436584052031539),(1491,11363757329598631878676),(1492,124258102992998),(1493,1711437685778645052),(1495,13289160849),(1496,74357571982443518782259332),(1497,1387144423317872676),(1512,11363577188362316185625),(1513,468407350286786596),(1515,940942028867007175288410308644),(1516,106114550341785),(1518,16577388646),(1528,140753327751361),(1529,138004548853924),(1530,968378386040152217),(1535,125906699329714),(1538,11678285982),(1539,11363757329598632009764),(1541,83566440718357),(1542,108312969625746),(1543,19647258416744840498020384),(1545,1130507972357013670),(1547,1711436585125814331),(1550,1396146124611698710),(1551,1387144423317872660),(1553,14020097521897922011165),(1566,1720444885033271358),(1577,1031415034176110676),(1578,11812503705),(1595,14832738502),(1596,1108007019066613958),(1598,1720444882952659003),(1612,1711437685778513980),(1613,519972560624343503476501620839113801875486),(1621,10738671764),(1627,11806208974139200626713),(1635,11806353092076257058845),(1639,14093884498192558989367),(1646,1703885830812074789711195846787076),(1654,1157550457016320096),(1656,1135012671696379957),(1664,1099008067222937764),(1665,1720506457818873950),(1672,134155788370125),(1682,1396185707433091110),(1690,1135009372758876221),(1691,11806353092076122857503),(1692,1715938534814793778),(1693,125906699329684),(1708,11141292165),(1716,1711436583984922653),(1717,1711436584387829820),(1722,1387141674270367780),(1723,1711436585058664493),(1729,140754468774076),(1731,125358017388681),(1763,14020097521898190544941),(1766,1098981125563588761),(1768,1153035867575066800),(1771,14093884496543895527471),(1772,982944340424173133789904551940),(1788,1099004215374815365),(1790,135252481073327),(1795,135805525598372),(1800,139103590695076),(1801,130307497607292),(1808,12215058486),(1809,12214607926),(1810,134156191047844),(1811,140750441906336),(1814,140753461944496),(1825,129757741736100),(1828,15385147558008749203476),(1830,9445872513900344877244),(1842,1950094376739184676),(1844,125907034874022),(1847,14020097521898660306997),(1848,9445872513900546457788),(1849,7748747065010334141907482415120414),(1852,11806353092076055748637),(1856,1098981675319369812),(1862,103366240968837),(1864,11363442076524667445268),(1865,117659824562228),(1866,11806208974139200823344),(1867,11806208973589176516653),(1869,968376734759198867),(1887,140754468847821),(1889,1148543805906665556),(1891,9445795929613713809566),(1896,1053962173935091798),(1904,864793388674162741),(1905,1135012664851275829),(1919,1148518522240049296),(1923,1053967671761666148),(1929,1441256888481579040),(1930,968358042457497736),(1934,1148548761561784510),(1945,9297888682611179692156),(1959,14362091606),(1967,99516876472404),(1996,11363577188362450542621),(1997,108862725226629),(2009,129757741351045),(2023,6973553838894898053144),(2028,138552827412565),(2038,139103590375605),(2043,968361891486441608),(2085,1622161),(2107,1387190602873364533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a210dc5231399 0x14ac3b3852d09b6 0x273426281ed0002 0x8be2958074845b) (w 0x8b64e6822d13d2 0x3c5211cc6db1825 0x15c113883501ba 0x4b451883d6847b)) (q (w 0x15dc60380330fc2 0x8dc101823d1286 0xbfc45d8c55169e 0x8f602b812112ba) (w 0x7a617f876703d1 0x27244ab847716f9 0x9062c98026847f 0x61e4b783c1030d))) (q (q (w 0xe3c299861b1935 0x1d1c64c874507ea 0x9c37d838b0282 0x774358876b0d02) (w 0x14b4294899505ea 0x139c1048211041a 0x17b432886550c9e 0x28fc4328a8d108e)) (q (w 0x21bc53b8a5910ce 0x9261d185f10dee 0x30c01f8a750d05 0x287c4238a77147e) (w 0x1af4432886f10ce 0x18d42e98a0d0dee 0xaf4342403f8746 0x17ec197811c8187)))) (q (q (q (w 0xc1c185869901f2 0x334010802481f3 0x24c012c0f90422 0x14ec3c9843b012a) (w 0x30c3a383f307ea 0x2964296848f0932 0x124401240cd90a2 0x25404987450d0a)) (q (w 0x9c1fa853b0b16 0x2a34420852f032e 0x1c8c43a887b10fe 0x20c401f852d0d7a) (w 0x29dc52c879710a2 0x1e4c21d82df086a 0x1f2012c3a31442 0x1c8a03ec6fb0f3a))) (q (q (w 0x14bc1ca40959a72 0x1f401380950df2 0x1fc104878909ba 0xfc29680250666) (w 0x10d41f18a7714b2 0x961d18a210f26 0x1ae419985e91419 0x10c17a407f8d7e)) (q (w 0x1f204ac71f032e 0xfcc0128539019a 0x21fc01f87470e8a 0x1e5c5108875151a) (w 0x296453a887b1082 0x1c8c4408a7700fe 0x1264012407d8746 0x9c03e82bd0d0a))))) (q (q (q (q (w 0x29d403f809510a2 0x22045108a7714b2 0x14a445983a30e46 0x2562012c52d007e) (w 0x25c41f18417022e 0x1c04013850b072a 0x14a401286f90df6 0x96297803f0746)) (q (w 0x1d1416f8197004d 0x18d406185330876 0x214424a848d0236 0xcec1998161172e) (w 0x2b7c51f8a5914ea 0x219c5468a2114ee 0x19541d1886510de 0x9445982490ca2))) (q (q (w 0x61a01fc52d0a5e 0x1a3c27180690ae2 0x10ec16f86b10d0e 0x30408d80030a62) (w 0xcec5d98555091a 0x288453b8a5914ea 0x195c32783a3022a 0x92427386510caa)) (q (w 0x14b429780251166 0x1f601f86f70c6a 0x65c3588d03004d 0x14cc64d407f89ce) (w 0x84c64c807f07ea 0x25417a80270df6 0x18d403e8881111e 0x1944273803f0dee)))) (q (q (q (w 0x9432786570caa 0x961d1852f0a52 0x96012852d1329 0x197201fc08b0f0d) (w 0x9a03ec48f0932 0x7ac020807f8ed6 0x2654459842d12de 0x62c26085488117)) (q (w 0xad4156827714ba 0x139c17a82210d62 0xeec198876b0142 0x1dac01384cb127a) (w 0x24f41dd831b0662 0xea42a780b6812b 0x2e1a05bc7230e42 0x1bdc05086350b1a))) (q (q (w 0x3405b887b1516 0x1a741fb8675139a 0x1bec49e80950c9e 0x1dac013807513a2) (w 0x5b460b40958662 0x16aa05bc42d0c9e 0x30e022800d00ae 0x24f435884d9097d)) (q (w 0x1e1c60f84e7056e 0x10d416f80970236 0x288453b8cb70866 0x22cc2f280f5111e) (w 0x1d0c2d383eb132a 0x1c1c1c8816d0e4a 0x30c21681eb12de 0x1e1c21940cd8e3e)))))) (q (q (q (q (q (w 0xe2c0dd81b11442 0x46437b827d10de 0x2654459805912ae 0x24f44b7839107d6) (w 0x3344e680c3004a 0x7ac17e89d0819b 0x340207cc42d06d2 0x8a4002896b0e5e)) (q (w 0xefc39f8e811522 0x1b9407c896f085a 0x814540411793a2 0x35d405780d101ee) (w 0x3242c283f10f7a 0x20e401685b512ae 0x200c4038527140e 0xc02281b915ee))) (q (q (w 0xdc2a783c50a5e 0xbf417487370e72 0x25bc38889951166 0x1d449e89d101f2) (w 0x19ac4e886e5022e 0x2a4403a40c993a2 0x3408bc11501ef 0x24f2064c9d10192)) (q (w 0x274407c896f1fda 0x46e17e86208233 0x1b7c52e860f070d 0x1b943888e1103f6) (w 0x183c0b38282823b 0x8ac2dc88fd070e 0x12ac2a2811d0432 0x1abc02284b90af2)))) (q (q (q (w 0x109429784970d6e 0xe7c03a866b05fa 0x10b437281190236 0x3e44b787110e86) (w 0x274208cc2df13a2 0x4640068117822e 0xf7c3a540c98192 0x27244ab83f11526)) (q (w 0x202429385ad005a 0xe940dc80c9127a 0x46c49b8801151a 0x274407c896f008a) (w 0xc297800d0232 0x2744297800d1fda 0x168a064c0f912de 0x27441e282fd0346))) (q (q (w 0x1d407c896f0192 0xf041be40c993a2 0x7cc20540f98006 0x26dc35f830b0f96) (w 0x22cc6b481590c32 0xe2c506834f0bca 0x29dc4328847132a 0x1bec4338a3f0e4a)) (q (w 0x10cc1f5896f1012 0x32437b886f1442 0x28fc392854f01f2 0x20240d686fb10ce) (w 0x288421983eb12de 0x3e606486f710de 0x1bec39281bf0f4d 0x102c5fa84148233))))) (q (q (q (q (w 0x265445981191ad6 0x219c51f8865151a 0x10cc1f5896f07c6 0x3e437b886f1442) (w 0x32437d8a0d008a 0x46e6b481b68233 0x22cc07c86530232 0x12cc4ca838b008a)) (q (w 0x28344338a3f0e4a 0x10cc1fa88090df6 0x32437b886f1442 0x194c08d800281f3) (w 0x24f437485fd1b9a 0xfac1fa896f01f2 0x11445984331012 0x21bc51089950716))) (q (q (w 0x219c51f87250966 0x32437d8a0d0dee 0xc0fb810681f3 0x35a46b581911616) (w 0xf8c0de868101fa 0x30f43a2885312de 0x1fac38e87b518fa 0x22cc32982e3005a)) (q (w 0x2a3432789950716 0x28fc39284b310ca 0x1bec50686f710ce 0x3e406182df0192) (w 0x169c04a40c3808a 0x25bc00d84050662 0x255c03c83f10dee 0x2654459842d0186)))) (q (q (q (w 0x30e064871f0e86 0x214c44186a918a9 0x24f411481a10662 0x1ed435489a481f3) (w 0x1ba411480f9034a 0xde207cc93d0662 0x7c0c682bb03de 0x22ac57a8097015e)) (q (w 0x17fc21a8a231aea 0xfc45108a770fea 0x61430a84ee803f 0xfc43a3830715ea) (w 0x63c26940978df6 0x18ec29980970b52 0x1d1c61e84b301ea 0x22044478e6f0e4a))) (q (q (w 0x7e37d83f1003e 0x223c29384150861 0x1d8204bc02d0a1a 0x6b43da885301fa) (w 0x404219843505be 0x7c4ab80971442 0x22cc4ca85e501f2 0x6ca04bc0c90df6)) (q (w 0xf8c21e84750a4e 0x255c016850d012e 0x3244ca88b3003e 0x11406180f90bca) (w 0xe8c099893c812f 0x2bc2948096815f 0x43428c40c38192 0x30c4e486f509ee))))))) (q (q (q (q (q (q (w 0x22404088790b22 0x8a42d3813d02be 0x1c7c3a1833111ce 0x24f4374842d0192) (w 0x1a7455780a08103 0x171a061c5d7134a 0x2a3400181730ad6 0x162443a81ad036a)) (q (w 0x2bc04b86fb0e46 0x230435841078192 0x42423e8a8504b6 0x2842c68bb10a2a) (w 0x381c721885309ce 0x193c4418fb30c0e 0x139c0af8879020e 0x2044ab83f10186))) (q (q (w 0x8a42d380af012e 0x1c7c3a1833111ce 0x24f4374842d0192 0xfc420280f48103) (w 0x28fc3928865151a 0x30e37d86f710ce 0xcc42d380950199 0x10b4064871f0e86)) (q (w 0x3bc0d880d2820f 0x2194546827d01ea 0x1c944378a771442 0x1bec37b8867147e) (w 0x1f40da85648213 0x119c414884d1012 0xfd429d8493007e 0x12cc4378a770212)))) (q (q (q (w 0x1bdc4338a3f0e4a 0x16ba01fc6fb141a 0x1f619085b30782 0x4ec11f823b0f6d) (w 0x57429489b70616 0xc0538d69143e 0x24c1f1822500fa 0x10ec13e82df05c6)) (q (w 0x1c9401f80710376 0x29dc3df8a3f14b2 0x193c4ab88471442 0x21bc433808b0082) (w 0x1bdc50680c310ca 0xcb408a85e50df6 0x32405780970102 0x297201fc8b3132a))) (q (q (w 0x1ac43e382af04ee 0xfdc11282f50afe 0x35dc25987ba8083 0x392452c8e6f1ad2) (w 0x82c1028a07147e 0xb8c21d8b171006 0x14a411f84e70082 0xcb43a18153014e)) (q (w 0x23c45989950102 0x32405780970376 0x4fc2ca81aa8083 0xbb4542810d00d2) (w 0x1d1434086b100d3 0x1c943d3864f0a66 0x2a3451f84e71cde 0x10ec40088030142))))) (q (q (q (q (w 0x265404086fb05c6 0x2bc04b81bb011e 0x1f2038c0030192 0x1c41fb822505ea) (w 0xfac4b780410006 0x2bc04b811507c6 0x1232020c9570192 0x14cc25980f508ce)) (q (w 0x1d1c61e87250c76 0x200c5468a07147e 0x10421a85891002 0x1bec4ca88b30376) (w 0x32405780970bca 0x14cc24640418102 0x28fc61e84670e4a 0x20044018a8d140e))) (q (q (w 0x1c6329865b0df6 0xb7c53b84e70425 0x10cc07781b101a6 0x2bc04b8081086a) (w 0x22e45989950192 0x22c401807103e1 0x2bc04b89951166 0x1a2038c0810192)) (q (w 0xc34086b10322 0x2846b4874509ce 0x1c9432788190a66 0x284c546887b1cde) (w 0x25bc25a84670fc2 0xf8c1f583f50a76 0x25c04086fb00e2 0x22cc4ca80c9015e)))) (q (q (q (w 0x35a43408e7280d3 0x139c5468a3f0d62 0x6d421d88011006 0x1e1c00188370a52) (w 0xf8c1fa807d096a 0xfdc06681150df6 0x10403482f5044a 0x179401f801f12ae)) (q (w 0x32405780970102 0x10ca038c8b3132a 0x288403ec43501ce 0x28fc39280f5111e) (w 0x200c03e408b8df6 0x10403480710116 0x179401f801f12ae 0x32405780970102))) (q (q (w 0x161a00fc8b3132a 0x33411285c317e6 0xb7c17080030c9e 0x28fc21980ef1cde) (w 0x375c44788871442 0x5042948957047e 0x25c04086fb07e6 0x7a01fc0c9015e)) (q (w 0x32405780970a5e 0x1604667401f807e 0x13e44e7851512ae 0x1dd4244802b10a6) (w 0x284378897308ee 0xb9443a8a8d09ce 0xcc42d383a71b8e 0x7c00689cd004a)))))) (q (q (q (q (q (w 0x10b4064871f0e86 0x41c05b896e807f 0xcc42d3803f012a 0x7c4e6800d004a) (w 0x10b43a180c90e3e 0x9c297876a801b 0x27340128331001a 0x3044a8401f822e)) (q (w 0x59c4fa402581e2 0x9c21682f5032e 0xeec4b7403f801a 0x1a609b88528083) (w 0xfe00f803f11c5 0x152c1e183e300c5 0xd241d089d10036 0x28fc38b83e70006))) (q (q (w 0x1bdc05d886712de 0x3401389951166 0xf9c0598bd28037 0x2ec00d896f0406) (w 0x3401389951166 0xd0c73c80408037 0x190406e876b0006 0x6c49e83310442)) (q (w 0x9c37b886f1442 0xb2477f401b801a 0x255c016832501fa 0x18d400680270036) (w 0x214c111867c8037 0x2342cf83708083 0x85433e40638dda 0x238c01f801b0082)))) (q (q (q (w 0xcca00dc9cd003e 0x238a00fc33b19ba 0x14a429384750366 0x1d4021403f8a1a) (w 0x3401388e31522 0xb401f809a8083 0xfe00680270082 0x1dac4e8829b0661)) (q (w 0x2734006802700ea 0x8c08f40418036 0x2f5c0938d6b038e 0x2b7c1d386570d2a) (w 0xfc00d4023947e 0x2b84542896c807f 0x1d944fd805b13c2 0x34013868d0e16))) (q (q (w 0x15c4fa828a80b7 0x834430845f02ce 0x274432b83a7085a 0x16c02188e3139a) (w 0x255c00d800d004e 0xa34557403f807e 0xcc43b589f5068e 0x10c471803f127a)) (q (w 0x9c375868d00b6 0xb7201fc01b001a 0x14d443383310046 0xfc31a80411562) (w 0x3401389951166 0x7aa00dc9cd0036 0x94435840238ed6 0x19b44d28b37096e))))) (q (q (q (q (w 0x7ac43c874f0f72 0x1b1c38987170e2a 0x6c0068027085a 0x9c2868ec2807f) (w 0x4a2020c01b001a 0xca41b180bd0172 0x238c220896f00ae 0x274402189f502ae)) (q (w 0x24a402089951166 0x2e34429834d12ae 0x3401386eb0d26 0x16e00d85d706ee) (w 0x1c64d2864503c9 0x198c4d9866910f1 0x1c4118821d10a6 0x6c596805a80e3))) (q (q (w 0x1a202dc00d004e 0x21e451c85d706ee 0x344401f86eb00b6 0x34013801b0bae) (w 0x87451c8c0c80b7 0xfdc0398071166e 0x3401386eb00b6 0x16e00d803f0bae)) (q (w 0x16c0f585270ed5 0x9c21680411392 0x27d43b54041801a 0x34013868d155e) (w 0x104198801b0bae 0x139c4dd817e8083 0x26ba02dc76b072a 0x200c5188a0720ee)))) (q (q (q (w 0x16a034c3071002 0x34013803f13ea 0x1bac02188e30152 0x104372800d004e) (w 0x1dac1ce403f8036 0x9c761868d0a4e 0xfe01f801b001a 0x34013842d0045)) (q (w 0x1061e080028047 0x139c029855908e9 0x10c471876b0366 0x9c0118717007e) (w 0x772011c075001a 0x9c011876b07ee 0x494011c01b001a 0xe0a021c0231522))) (q (q (w 0x11e415740539bb2 0x15c3e3857d00b7 0x1e1c1fb857f011e 0x314068820300a6) (w 0x35d416f83ed04ce 0x2bdc6638d371446 0xc1c00d8a2114ee 0x255c49e80030742)) (q (w 0x265401f80230086 0x1a421d40539166 0x27440478099085e 0xab415783c300d6) (w 0x3ecc11b8479053e 0xfdc17a857d02be 0x22041d0801b044a 0x24f400181b900ae)))))))) (q (q (q (q (q (q (q (w 0x14c54888b3132a 0x8c0218957007e 0x18c352875c80d3 0x2a14180841b0b3e) (w 0x18e376871705da 0x1c678e88b110f1 0x384c3b286c10e05 0x167c663842f13a2)) (q (w 0xb8c30988050b32 0x35d460788531426 0x3154101822b0432 0x2724376806900c6) (w 0x14c44085271522 0x22cc00181b90742 0x1c5c011801b132a 0x24f4183800d004e))) (q (q (w 0x314a029c04312ae 0x14c00d8e9b0456 0x1f6372842480d3 0x14bc471806913e9) (w 0x1e143f240698046 0x30741f180f100e2 0xa92038c6ed15ea 0x28c451f88011ad6)) (q (w 0x12c42940818fde 0x1c411b825b0fa2 0x1c423c825880e3 0x18e031871712ae) (w 0x204031815f0035 0x27d447181051d36 0x9c4ca88b30a5e 0x3b8c011803f001a)))) (q (q (q (w 0x10c4ab89d1085a 0x24f4029807d00d2 0x18fc429403f8036 0xbd415483c10092) (w 0x9c034803f07ee 0x36029801b001a 0xfe29780f911c5 0x8c00d800d065a)) (q (w 0x8c01f801a801b 0xa24732401b865a 0x3a5c40e836d1102 0x1c041f2830f0a8e) (w 0x1f7450380b0807f 0x20401f88011006 0x274429787db00b2 0x6c49e8ee105fa))) (q (q (w 0x25bc0f5830f07ca 0x8c0218957001a 0x3621688b3132a 0x3074450401b8a56) (w 0x3fda011c03b007a 0x374201dc6330392 0x3143dd403d89be 0x1940e9403f81a2)) (q (w 0xe8c361404390c6 0x17e409f80428093 0x128c25582770386 0xe8c1cf82a90712) (w 0xe840018049020a 0x270a021c42d19e2 0x5f405581450972 0x1442d881cf05e6))))) (q (q (q (q (w 0x14e1548f3300be 0x234032826f03a5 0xaa40a1813f10c6 0x62400d81ca80c7) (w 0x414021805300c6 0x33c415480491e66 0xe8c1cf8389085a 0x1d2021c3a10006)) (q (w 0x10e02180498036 0x34296801b00f5 0x18e296800c80a7 0x263a034c58f004d) (w 0x344c2407180ea 0x206566800c80fb 0x3eca045c4c50019 0x19841cc408f8456))) (q (q (w 0x25617a864a8127 0x1f204bc7d302d1 0xbfc230409b849a 0x2a61148c54814f) (w 0x83a055c3270cdd 0x10c5e940af8442 0x2ce25183dc8163 0x1d205bc3ad02d5)) (q (w 0x9e403940b991d6 0x2ee38b802680e7 0x9a05ec6ef004d 0x1c4c01340c38dda) (w 0x32638a8026818b 0x9a066c6eb004d 0x1d5c01340d18eda 0x39e346802681a7)))) (q (q (q (w 0x9a077c689004d 0x103401340f58d22 0x3f6203802681f3 0x9a082c599004d) (w 0x10440134107881e 0x43620d80268213 0x9a08bc419004d 0x165c01341198a26)) (q (w 0x4763af80268237 0x9a08fc75b004d 0x1d6401341278eba 0x4ce3a185a4804f) (w 0x10aa09bc7430d35 0x50c001413b8e86 0x4fe09f8002827b 0xa0a0c1450005))) (q (q (w 0x36c00140e381c6 0x50e1e4800281b7 0xa0a2c3d10005 0x7440014157876e) (w 0x5760ea800282b3 0xa0afc1790005 0x384001416182ea 0x196032800281c3)) (q (w 0xa02fc05f0005 0x15c400141698ad6 0x5b61e9800282d7 0xa0b9c1810005) (w 0x54c075400382fa 0x1ae0a9806a81d7 0x3b2037c15300dd 0x54c07440ed82a6)))))) (q (q (q (q (q (w 0x5d60a983e081d3 0x47a0a9c1530af1 0xf4245417981ea 0x139c0468a8500aa) (w 0x38406d885a80ab 0x5fe08d808c82fb 0x43404685b71389 0xe141c082d308f2)) (q (w 0x4f40e141818176 0x2ac0a08384830b 0x234a055c04104e6 0x56422641418a5e) (w 0x3b420c4c2ff030f 0x11220c5c0750a4e 0x43c28f81a9033a 0x2ebc17f800f011a))) (q (q (w 0x1bc4557868f1752 0x116422b849f0316 0x1dcc22d84a908ba 0x62e3388bf0821f) (w 0x63e005818d89c2 0x1dcc256818b0015 0xb4413f82f88317 0x198404980b90d5e)) (q (w 0x1384005870d0d0e 0x62e3b9818b09d6 0x646386866109a1 0x1dcc087818b031e) (w 0x62e0c68014821f 0x62a0c7c7730e1a 0x520cbc7730d0e 0x7f436280931c9a)))) (q (q (q (w 0x1dcc0cb862d0c52 0x520c7c18f0bbe 0x7f431280931d7e 0x65c0c8818a832f) (w 0x4a0c5c773031e 0x1dcc0c8818d831a 0xbe20c7c18b021e 0x7fc00e80b9050e)) (q (w 0x133438686610126 0x189431386231d7e 0x760c58773031e 0x1c343308e71151d) (w 0x1b24362862e8173 0x7405c818c831f 0x763b9818b021e 0x360c316869f035d))) (q (q (w 0x743b9870f0e72 0x1d45348a90803b 0x66c22640b98ee6 0x2e617f87730172) (w 0x91c05c904b0119 0x361c244401d803a 0x1dcc71340b98902 0x18a434780f717b2)) (q (w 0x3d3a00ec01d0d92 0x62e03a810f8a4e 0x62a00ec01d0de2 0x54a00ec01d08ee) (w 0x1bc423b8c7918ee 0x62c03a801d028a 0x6363b98bf082a7 0x19c40a982950171))))) (q (q (q (q (w 0x11dc08740b9831a 0x2e603a80b9031b 0x3b4008823518a9 0x90c0c740eb81d6) (w 0x63e38784a70e6e 0x1a7c0c7852b10f1 0x54c34380b909c2 0x2fa0c7c77300ea)) (q (w 0x1c3c27d854d034e 0x3ac0c780130292 0x741e5814505aa 0x1a9c2708687052a) (w 0x79c34784eb011a 0x54c3b980b90d3e 0x3ae0d3819e817f 0x1b1403a851f021d))) (q (q (w 0x1dcc39b86cb01d6 0x2fc005870f0d3e 0x13ac04684e10d0e 0x5260a9868f0172) (w 0x2c0a4859b021d 0x13843438075017e 0x2e434784eb011a 0x2bca05cc075031a)) (q (w 0x62a05fc18b0b36 0x2fe05f814989ee 0x54c05f814901d5 0x18c408740bf8e1e) (w 0x25b40468075048e 0x2e43b980bf0c66 0x149c378884a817f 0xcac0058013002a)))) (q (q (q (w 0x1d439686610e66 0x1774143809281d7 0x133400980768127 0x2f744bb80930016) (w 0x2c0758aa28017 0xf2c05c8ebf017e 0x1dcc00e83b905aa 0x7626686288017)) (q (w 0x33436b80c9018a 0x2f407c812680ef 0x148c59889868127 0x2fe07a811c8173) (w 0x3e422583590b76 0x33400e40eb8ece 0x7603f807702de 0x15c655867f0515))) (q (q (w 0x139c3b38a9a8293 0x424083808c82a7 0x52c0a1844c82df 0x8a42ba82208317) (w 0x2b628280ac831b 0x63e07184e51715 0x64634f869d002d 0x63c0c881a70255)) (q (w 0x1d42c18051011a 0x110434f869d0986 0x4ae0c6825880a3 0x130c03a805105b2) (w 0x602028c6a10c86 0x93c46b8fcf063a 0x224446d80e700b2 0xa8c361852d0116))))))) (q (q (q (q (q (q (w 0x138c2a280051c42 0x63409582d9015a 0xcb4261807500a2 0xfdc35086430d3a) (w 0x39c150872880a3 0xa8c361808b0752 0x138c0b48005098e 0x1a74261864f0a9e)) (q (w 0x12095c0750c86 0x260c29f85410172 0x4ac321869d0986 0x183205cc3f700a2) (w 0x11040c0c0170a7e 0x1a8434e808b01ea 0x2e41fb812b0d3e 0x2e41e381628173))) (q (q (w 0x63462a405180a2 0x130c350864300ea 0x129c10f81c08173 0x39a2074c6e901d2) (w 0x3ac07a80e7049e 0x130c02885750d42 0x39a2075c64300ea 0x1b4446a412b85b2)) (q (w 0x23b446b810b1932 0xe24075852d158e 0x1ba4340854f068a 0x14fc00280510aea) (w 0x1a7432180b909c6 0x4409c80750986 0x1442ba8229063e 0x42e03a84c30c86)))) (q (q (q (w 0x42c074800901d5 0x15d405c84e302d2 0x190c03a84c300a2 0x126c01585568013) (w 0x3a411986e9026e 0x1a8427181690216 0x130c02885750172 0x4ac004864300ea)) (q (w 0x1d426180510aea 0x14b40b240098c86 0x66c0c68c048057 0x2b1c0c080c3024e) (w 0x138c2a1853f0d3e 0x3d426186430d42 0x1a7400280090056 0x49a004c0750172))) (q (q (w 0x60406181ad1e26 0x1ca44408a21158e 0x1a74327854f0752 0xfda028c69f0d42) (w 0x2e60458081074a 0x1412074c00902a5 0x2fe3b385bb017e 0x9e12080c3004d)) (q (w 0x5400984570901 0x2fa009ca7b099a 0x47205fc505020e 0x1fc4dc811b0326) (w 0x139c03f86b509ce 0x41e291807c81d7 0x1a84273807f0c19 0x2fc00b410b81d6))))) (q (q (q (q (w 0x1d400484e703c6 0x1fc075810b0a7e 0x3402886c2817f 0x150c0b483fd017e) (w 0x3ac07a810b0a7e 0x112028c07500fe 0x3a446940bf80c6 0xac29688ed0002)) (q (w 0x602880bf00ea 0x2e9c19a80cb12ad 0x28444084d514ee 0x238c1d78c0b1756) (w 0x4198807d13a2 0x14fc028864f00ea 0xea4040400182d2 0x78c00489b8817f))) (q (q (w 0x5a40288075017e 0x5c0ef83fd0112 0x32e000853f09ce 0x1d44c781df1311) (w 0x1440b480b90a7e 0x7b2000c0cb0002 0x27437b86350152 0x148c43d89871516)) (q (w 0x78c01586fb0e42 0x1d9c354807d131e 0x1d40b480b90002 0x6028864f0a9e) (w 0x298a009c65f0025 0x7b44c189870c6a 0x148c27380130116 0x1d9c048409d80fa)))) (q (q (q (w 0x1bdc00084c3013a 0x1bec390887b1516 0x246028864f0a9e 0x139c000876706ad) (w 0x274045898e813b 0x14400080911c26 0x29c4c7400180ea 0x179403a80010116)) (q (w 0x1acc166811c813b 0x276c12083fd01ea 0x1d4296852311da 0x404e807f09ce) (w 0x14fc09980d2813b 0x32e00080170d66 0x22ea069c001014d 0x3c460e80e9846e))) (q (q (w 0x2bf40608057025a 0x21bc53b812112c2 0x3ae37b88651462 0xc8412281991bf9) (w 0x4ae29788ec8217 0x218a096c7c117b1 0x4ce5298d590432 0x1fbc0708a071d21)) (q (w 0x8dc1218c1d10c6 0x4bc06080f10266 0xe40ef835d0ec2 0x3c602b80a312c2) (w 0x116a099c171001d 0x58e36584f906ee 0x112a0b8c26f06fd 0x47a0c0c0f90232)))))) (q (q (q (q (q (w 0x21520c6c0e701a2 0x1f20c7c329064e 0x90409341918a5a 0x65e07183428327) (w 0x6320ccc52b13a1 0x334073816f00ee 0x6360ef885c80ef 0xac4156802f00d5)) (q (w 0x10409f8380805f 0x66e07184c680d7 0x5c605d811702e1 0x1ae05d810d00d5) (w 0x32aa0cec63d098d 0x340cd852b0206 0x89c10b88348337 0x66e0cd84c6833f))) (q (q (w 0x131c01685230019 0x11044fe808c8347 0x9c09382db021a 0x275c061824119da) (w 0x3405d852b0a46 0x43621681ed098e 0x48c1a9813507fd 0xc3c2918b851d2a)) (q (w 0x1c0429683a507ca 0x257401684c68247 0x1f744408a210246 0xe9433288751462) (w 0x27a408689750ac2 0x6740cd800d0092 0x360068523117e 0x1da016c115098d)))) (q (q (q (w 0x39c35a8e2d09d2 0x47c061806c8093 0x275a036c0bb023a 0xb44748527047a) (w 0x23a431e800d1316 0x32c2e7410d805a 0x43411e84828197 0x344c5802d11d2)) (q (w 0xb410d89d6805b 0x43617f818a805b 0x27342968e8d11d1 0xf2c18f831d106a) (w 0xb44f4800d1316 0x67c06e84c6823f 0xcb43828ac1068a 0x27a4006898b0796))) (q (q (w 0x290a006c11f005a 0x8b44a1402d8c66 0xa7435740dd801a 0x48e5678074823f) (w 0x2c32055c3270155 0x1fc4c4413589d2 0x40c29189d70482 0x1220cdc9cd159e)) (q (w 0x131a024c2ff0232 0xff206ec0dd0336 0x3d41fe419b8236 0x275c37c8241004e) (w 0x27a406e85230522 0x250c03188e90246 0x2442e24027801a 0x33b401389cc833b))))) (q (q (q (q (w 0x141403485c8804f 0x157c2a980f51e0e 0x27a405381530122 0x9c4c581190246) (w 0x15408d85ca833f 0x190c07a85750a0a 0x29c0a984e70122 0x9c4c58119033e)) (q (w 0x9e09189e912ba 0x90408840558346 0xd8411c83250126 0x734282824515d2) (w 0x3e408c8121017a 0x46c05d8092817b 0x2d4417c863302ea 0x262c08c80bd0302))) (q (q (w 0x48c006802700aa 0xa444e6402781ba 0x27a401380dd0df6 0x257400689430246) (w 0x24e0a4819480ab 0x21ec5d5864f014d 0x7b401340bd9426 0x1754085850481f3)) (q (w 0x42e09084010696 0x3741d780bd0585 0x27a4013800d1286 0x3e409088e90246) (w 0xb2c003402780aa 0x54c1ac82d90106 0x100408582ff0ece 0x3e409080270642)))) (q (q (q (w 0x1da003c00d00aa 0x36068896d1c5a 0x9e05d811702f1 0x2aa003cacf000d) (w 0x1ec47640558176 0x1ee044819a80ef 0x24416f82751529 0x39c1cb86b50c9e)) (q (w 0x1a42e2408389ce 0x14602885ef00d3 0x2262b1865507a9 0x1eec01f830d143d) (w 0x8241088d69093a 0x224433838d147e 0x38c655403f8dee 0x39c33340898206))) (q (q (w 0x154c03489828157 0x139c0ee80910abe 0xebc01f406980fe 0x1a60348070807f) (w 0xf4077857510ad 0x1ec14589b9150a 0x1a438f805709ce 0x26e201ec07f00e2)) (q (w 0x1a627380e700f6 0xf405dc19111b1 0x8840b68196807b 0x1ebc2ae8494817b) (w 0x115428083d5141a 0x29dc063886715be 0x2c206ec6f710de 0x148c4ac8999009a))))))))) (q (q (q (q (q (q (q (q (w 0x127414780dd0caa 0x28c40218023018e 0x28fc4378a7710ca 0x4d2011c6f710ce) (w 0x13617a810300be 0x10403581710119 0x23409f800280bf 0x63c01380e100ca)) (q (w 0x24c4020805f0daa 0x8c44e892f00f2 0xe05e804d0206 0x18d405580910401) (w 0x215a001c1030006 0x8e17a83d50c9e 0x158401186350105 0x215a001c0030752))) (q (q (w 0x8e17a84e700a2 0x1f41b580031fb1 0x13608384ba8007 0x215a001c07f0006) (w 0xbd4028c4e7033a 0xe001807f0482 0xf4001807f0045 0x11d40734003800e)) (q (w 0x139c03d81b31372 0x1fc034402380fe 0x14417683fc80bf 0x196011824100fe) (w 0x19403f809d1235 0x1f400380230482 0x2a52026c04d0047 0x171416f81ad0a9e)))) (q (q (q (w 0x1fc2738051002e 0x14b403b83a70cae 0xc011804d0482 0x1d401e807d000e) (w 0x8e02c88d68007 0x32a01ec0f502a5 0x424319811909d2 0xc120816f03c2)) (q (w 0x1660f080fe809b 0x5bc0f0811913f9 0x24c2026c04d0006 0xf41ac406586ce) (w 0xe026800305fe 0x1da026c0c30325 0x25844ed80f300b2 0x7d4012825c80b3))) (q (q (w 0x1a60738aae804b 0xc035c52b00f9 0x20e194818480f3 0x212046cb910949) (w 0x112a042c6f70a56 0x24617f80d1011a 0x15da014c0c30051 0x12a204ec0571f36)) (q (w 0x15d42d080c50052 0xf2c11383410942 0x211c30e8473013a 0x178c31a8b3d107a) (w 0x1abc716811d0c9e 0x724101844501ea 0x2342528b4f046e 0x34445d809118aa))))) (q (q (q (q (w 0x15c09085d305fe 0xa6003800300f2 0xb6084802d02dd 0xb4222847f088d) (w 0xc0148a90805b 0x11340ae816e8053 0x2a440014091888a 0x2ae29289da813b)) (q (w 0x32058c12112ad 0xe240c440c785fe 0x31e07380c68197 0x4b2014c0790052) (w 0x3766558bd905d6 0x374072800f1391 0x17417c8186801f 0x39c17c800c81c3))) (q (q (w 0x17840ed816e801b 0xa403c877301ae 0x2760018199013a 0x27c0578649029d) (w 0x3f40b780970132 0xbe41e38087089a 0xbe404840878442 0xa403c80d100ba)) (q (w 0x3431a803e8123 0xb641538060812f 0x22ec62a800d094a 0x10b4068802d00ae) (w 0x1e4014812105f2 0x224446d8096801b 0x1c048800d11a6 0x14bc04e802900f2)))) (q (q (q (w 0x34404340038006 0xe014800300f2 0x49a006c0d10059 0xa606180c9020a) (w 0x22c4c7822f00f9 0x514305402d8006 0xdc075406192c2 0x1bdc4378a7714be)) (q (w 0x1c31a820d0a56 0xdbc29e859c806f 0x292c51887dd1156 0x1f8432c83e30e0e) (w 0x297c19b81c512f2 0x62406582ff02ae 0xdc03a87671352 0xb4090867900c2))) (q (q (w 0xc04580070ba6 0xde0b38986805b 0x186001808b0a4e 0xb4030800b0331) (w 0x1d9c17f80a480f3 0xb403c8075131e 0x592016c0030116 0xb454840798a5e)) (q (w 0x1dc03a86ac810f 0x1f2016c02d010e 0x8343bb833b0a12 0xc569888114ee) (w 0x7a043c007075a 0x1ddc19d80210a12 0x21044d0888114ee 0xeb40018ad310f6)))))) (q (q (q (q (q (w 0x1aac0038657041a 0x301c08a8087085a 0xeb4569888114ee 0x7e0038003041a) (w 0x8340b28bd100f9 0xc569888114ee 0x19e2010c007075a 0x29dc3518a6102f6)) (q (w 0xc1d68ad31102 0xb400f8021000e 0x251c56e8074803f 0x7c56e4021803e) (w 0x1d9c0aa8194805b 0x1c31a84e703ae 0xe9c0f48932810f 0xc04383650712))) (q (q (w 0xed400386570e3e 0x7e0168021003e 0x214003863500c1 0xeac003820d1152) (w 0x86001808b003e 0x3742bb803318a9 0x18d4016c05705fe 0x22dc0424061800e)) (q (w 0x3042938e230962 0x1bdc4378a770676 0x29dc52f8305060e 0x83403086f710de) (w 0x7c01083ab000e 0x29dc16088e28043 0x2c31a86f710de 0x14ac01080790256)))) (q (q (q (w 0x86001801f000e 0x388c092817b00f1 0x220453b8c070d46 0x1c10680031846) (w 0x3492010c01f0042 0x2194518826b01d2 0x251c00586350dee 0x454003808b1266)) (q (w 0x24ba005c0210006 0x22c499800b0242 0x841da80210006 0xf3c172802c8017) (w 0x50400380030762 0x2e00f80210016 0x21cc201802500b1 0x25840ba81c507c6))) (q (q (w 0x4840f482ff00ea 0x22c038801f0756 0x1f2010c00b0006 0x2b4c4408a770226) (w 0x9600180070756 0x2d40e282c50d69 0x1d9c0f482ff02ea 0x21d45468025005b)) (q (w 0x8438f86a315a6 0xeac003800b0006 0x2cf40fc4021803e 0x1c053864f0002) (w 0xb043f38a25041a 0x22c0388077000e 0x8400f800b0006 0x19406f88d480b3))))) (q (q (q (q (w 0x9410682e70582 0x2b4c4408a77180e 0xeac01080590d46 0x7c0038003041a) (w 0x2a2c04386f68043 0x251c1d88ad310f6 0xed4003800300ea 0x2e00f800b0042)) (q (w 0x272200fc0e311c5 0x3d7c0ac85270a36 0x50c00f834311c6 0x14bc005806b0a56) (w 0x2c295809a803f 0x1dcc4e840218a5e 0x2cf40074025800a 0x238c62a85270406))) (q (q (w 0x210432b82ff000e 0xec40018b8310f6 0x84297807d000e 0x3e005801f0a56) (w 0x1c403b80d30329 0x14b4001800f0116 0x172c0d4813a803f 0x5ec22580090d1e)) (q (w 0x139c48e8153014e 0x2609c82ff0ece 0x1c4005801f0049 0x7e00780030116) (w 0xa2c569845f10f9 0xc04480570762 0x1c00f8657001e 0x1c31a85d30016)))) (q (q (q (w 0x22c23b8b048043 0xc00781b300fa 0x8600181650042 0x1a043a2858100a1) (w 0x21d454686fb02a6 0xbfc0c583b115a6 0x1c00f80030ece 0x14b4007800b0042)) (q (w 0x432010c07d003f 0x7c19840258ece 0x843b3800b065a 0x534017400b801e) (w 0x3842f080d703b6 0x17443b987410166 0x2a4417c82d50a96 0x2c29589d100fa))) (q (q (w 0x133c0ac812e801f 0x60c50c8b4f10a6 0xc045800700ae 0x7e03e800b05f2) (w 0x2c400f863d1279 0x2c295807d001e 0x7e0ef8092801f 0x154c2af858d09c5)) (q (w 0x8617a81dd00a2 0xc017c19102c9 0x166005863c80a3 0x164499815100e1) (w 0x144001808b00fa 0x1da02cc01f00a3 0x2472030c0590a5a 0x234c06c803f0c6a))))))) (q (q (q (q (q (q (w 0x2c00388db1122 0x14b402c806100a2 0x2b416d815280b3 0x2c02c83c704e2) (w 0x1d9c002405980a2 0x238a002c05900a2 0x18d400f82070142 0x1c002893d007e)) (q (w 0x27444ca88b300a2 0x94002c05900ea 0x2c05e802a800f 0x1e0018007000a) (w 0x17417c87670899 0x1400fc14b0016 0xc0458071004b 0x64081802a807f))) (q (q (w 0x24cc002800b1576 0xfc003808b004a 0x7c03e40038006 0x14ac001c003000a) (w 0x238c0078002800b 0x14bc0014005800a 0x162f28003800a 0xa003c4690005)) (q (w 0x1ba4001400b8dca 0x661148002801f 0xa00fc66b0005 0x1431b402587ee) (w 0xfe3038002800b 0xa028c6050005 0x11b400140598cda 0x18610c800280bb)))) (q (q (q (w 0xa032c6090005 0x3444001406b97fe 0x1e669d800280e3 0xa042cdf90005) (w 0x229c0014087890a 0x2462f380028117 0xa049ce130005 0x15fc00140979c22)) (q (w 0x26e2de80028133 0xa04ac0950005 0x2694001408f811e 0x27e2eb8002813b) (w 0xa052c7b50005 0x68400140a38146 0x2be1428002815b 0xa059c34d0005))) (q (q (w 0x694001406780ce 0x2f60ad8002816b 0xa039c0730005 0x40400140a98152) (w 0x32e24b80028193 0xa06bc5370005 0x89400140398072 0x3760bb800281b3)) (q (w 0xa06fc0fb0005 0x3c400140e19c4a 0x4e009800281c7 0xa072c1330005) (w 0x1aec00140e982c6 0xe3d5800281d7 0x2ca04ec0190139 0x39454840b381ce))))) (q (q (q (q (w 0x3c04e40ef821e 0x3c6003803e813b 0x22c18f808508ad 0x1ae007806b00f2) (w 0x13a03cc0ef014d 0x3bc03c87670002 0xbd41ba825a809f 0x9402b84e70366)) (q (w 0x75c296804501b2 0x202022c07d1266 0x3940ec40438086 0x13c0228043005e) (w 0x1e6063804581de 0x14b446980e509e5 0x3a428a408580fa 0x33404f824108ee))) (q (q (w 0x15603e8055158e 0x14b4045c14711b1 0x17c042807d00aa 0x236c448802280ab) (w 0x8e03e852d11b2 0x18c2928069130d 0x388436180230116 0x15402f807d013e)) (q (w 0x3bc0228079010a 0x11669a80808047 0x156073807f00cd 0x139c17c80250d6d) (w 0x5ac49d40678ece 0x3bc033406982d2 0x234a03cc0bf1266 0x21d4546852d005a)))) (q (q (q (w 0x3bc03c83b11932 0x2fc499893d0ac2 0x152016c023128e 0xb407780c703ae) (w 0x1f4148894c805b 0x10c01186fb009e 0xf640554079805a 0x139c42b80010126)) (q (w 0x38c03b876705fe 0x3bc03c898f13a2 0x1f203cc02d0086 0x204c24640498092) (w 0x35a41888005089e 0x354023878f1aee 0x3e64509887b0ac2 0x160248055075e))) (q (q (w 0x14b44ac80e511a9 0x3bc00289570a46 0x1402f86c2800b 0x1e4016802301de) (w 0x26c057801c800b 0x27c073807f09ce 0x8e0a1806a803b 0x8c03e80890055)) (q (w 0x6404f806501de 0xcc2016c005001e 0x11e196807d0ece 0x148c00480370055) (w 0x3bc01680bf008e 0x1cc040402b800a 0x194011898f0a5a 0x27440078019013e)))))) (q (q (q (q (q (w 0x2405c898e8047 0x3bc04e802b0046 0x1d4077801d000a 0x13c017400581de) (w 0x2405980048013 0x7602b80a28013 0x8e4a380bf1265 0x16002801d0011)) (q (w 0x2606c855301e1 0x7636b86c700e1 0x2d3c42980db0261 0x56402b82ff014a) (w 0x173a015ca910a56 0x29c27387670002 0x133a015c02b0296 0x14ac49e80b10dc6))) (q (q (w 0x5d401384a4805b 0x48400682ff01a2 0xb40618027800a 0xb601580570072) (w 0xb402b803b0151 0x27d2016c1991522 0xde37d8e930522 0x5d4589806d070d)) (q (w 0x23425286d50d9e 0x344013800d08f2 0xb401b88bb05fe 0xac548803900ae) (w 0x2a440908e23000a 0x2742001ca910006 0xc01689db0a42 0xf6406f80128007)))) (q (q (q (w 0x73423a86331d8e 0x1d9c27385cf0902 0x215a006c0050006 0x98c00980278c66) (w 0x3400380a107b2 0x238c00184e70ece 0x1e015854f0ac2 0x7343198d030d69)) (q (w 0x1d9c2e285cf0b02 0x326443a8a8d01a6 0xac03384e70762 0x1e00386fb0006) (w 0x31428a801d0999 0x5bc014804d0db2 0x46412080c309aa 0xc8c0bf400d8006))) (q (q (w 0x141402c806f0b96 0xac01e80a7010e 0xc27380670232 0x98c00080268027) (w 0x29c0008012803b 0x1400684750006 0x1d9c00e4007800e 0x36001819509ce)) (q (w 0x31dc0c6853f1715 0xc015819509ce 0x14001c00d08ea 0x14b44764007800e) (w 0xc00389d1000e 0x1e07b8003800a 0x15c17f811f1175 0x14001801f0ee6))))) (q (q (q (q (w 0xe0038121000e 0x142003c03301d9 0x13408e86d70d42 0xc017400d8482) (w 0x7600180ba8027 0x148c25d807f0041 0x6c1ad8077028e 0x4c03e806300a6)) (q (w 0x3200ec003003a 0x442b87d30032 0x1fc27380170b8a 0x1f45488ac70482) (w 0xc00e800f0026 0x4e001807c801b 0x16c12d40178a56 0x1406c804b0062))) (q (q (w 0x15c06e401d801a 0x1400684ab026e 0x2040f185c68043 0x24409483890a22) (w 0x37400a84750882 0x8402b80090366 0x139c04a86b100fe 0x26400b801d08ae)) (q (w 0x34001802505ea 0x26009822f000a 0x264064818308ad 0x26004800d05ea) (w 0x34025805d0515 0x1fbc4d780ce803b 0x2dc081805714b6 0x22a44be815103b2)))) (q (q (q (w 0x4c006894d060e 0x90423a40218006 0x1fc27381b30b8a 0x84013c00d000a) (w 0x2400e885b00c2 0x263c00980030a56 0xc00481d703c6 0x2a1400088568043)) (q (w 0x3403f807b004e 0x6c013c0430003 0xc00481d70042 0x25f413486f68013) (w 0x8600180131152 0xa6009836b0019 0x8bc00940098012 0x216c03080968057))) (q (q (w 0xc00f808f01d6 0x2600480750036 0x3b41568161055d 0x26412c803508f2) (w 0x1401280d905ea 0x1d14308879c804b 0x8464c858109fa 0x139c00085c70df6)) (q (w 0x3b4546887b0206 0x288c00e87e11426 0x2406080250bee 0xc1c00b898f03c6) (w 0x4c0028933129a 0x341b58003001a 0x94004401d8026 0x9601381d68043)))))))) (q (q (q (w 0xc00e801b0042 0xd401f401d8052 0x1ce40af80ed000e 0x2f400f80cb05fa) (w 0x1e004801d0016 0x764081817d0a35 0x34499801102a2 0x1c00080130006)) (q (w 0x6001898f002e 0x40c06d806902e5 0x8c020813d0106 0xc0068043008a) (w 0x1fc27380948013 0x400d80070012 0xc000801b004a 0x2b400640018056))) (q (w 0x3405a80048007 0x1e054800c800b 0x542c883fd0019 0x115c00b82ed150a) (w 0x19400380d70d52 0x38400280eb00a2 0x400780030032 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h60 h64 h84 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,Z859,Z1580,Z2586⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2806⟩,⟨⟨Z525,Z3970,Z525,Z525⟩,(R u120 (R u84 Z1227 84) 120),(R u44 Z2121 44),(R u57 Z3112 57)⟩,⟨⟨Z701,Z4068,Z701,Z701⟩,Z1496,Z2382,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z901 84),Z1600,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3905,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1110,(R u101 Z1891 101),(R u120 Z2889 120)⟩,⟨⟨Z574,(R Z4008 u106 106),Z574,Z574⟩,(R u121 Z1274 121),(R u44 Z2224 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4091,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1512,Z2430,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z945 84),Z1642,(R u37 Z2716 37)⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,(R u7 Z1145 7),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z629,Z4027,Z629,Z629⟩,Z1332,(R u101 Z2307 101),Z3210⟩,⟨⟨Z780,Z4128,Z780,Z780⟩,Z1534,Z2471,Z3469⟩⟩,⟨⟨⟨Z288,Z3837,Z288,Z288⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z1729,(R u120 Z2781 120)⟩,⟨⟨Z477,Z3950,Z477,Z477⟩,Z1184,(R u120 (R u100 Z2049 100) 120),(R u121 Z2944 121)⟩,⟨⟨Z678,Z4048,Z678,Z678⟩,(R Z1389 u92 92),Z2348,Z3262⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,Z1551,(R u121 Z2532 121),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1584,(R Z2591 u116 116)⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1077,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2834 120)⟩,⟨⟨Z532,Z3974,Z532,Z532⟩,(R u57 Z1242 57),(R u44 Z2132 44),(R u57 Z3124 57)⟩,⟨⟨Z705,Z4072,Z705,Z705⟩,Z1500,Z2401,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z905 84),Z1604,(R Z2641 u116 116)⟩,⟨⟨(R u71 Z370 71),Z3909,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,(R u101 Z1899 101),(R u120 Z2900 120)⟩,⟨⟨(R Z594 u108 108),Z4012,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u121 Z1280 121),(R u60 (R u44 Z2233 44) 60),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4099,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1516,(R u44 Z2436 44),Z3422⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,(R u84 Z952 84),Z1656,(R u101 Z2736 101)⟩,⟨⟨Z452,Z3936,Z452,Z452⟩,(R u71 Z1158 71),Z1957,(R u121 Z2932 121)⟩,⟨⟨Z638,Z4033,Z638,Z638⟩,(R Z1338 u92 92),(R u101 Z2316 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z790,(R Z4132 u106 106),Z790,Z790⟩,Z1538,(R Z2484 u108 108),Z3500⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3860,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1032,(R u100 Z1750 100),Z2788⟩,⟨⟨(R Z488 u106 106),Z3954,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1210,(R u100 Z2055 100),(R u121 Z2981 121)⟩,⟨⟨Z685,Z4052,Z685,Z685⟩,Z1447,Z2358,Z3294⟩,⟨⟨Z808,Z4156,Z808,Z808⟩,Z1556,Z2545,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1589,Z2595⟩,⟨⟨(R u7 Z336 7),Z3895,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1089,(R u37 Z1876 37),(R u120 Z2841 120)⟩,⟨⟨Z541,Z3999,Z541,Z541⟩,(R u57 Z1250 57),Z2214,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z714 7),Z4078,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1504,Z2412,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,Z1614,(R Z2645 u116 116)⟩,⟨⟨(R u1 Z392 1),Z3920,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1126,(R u37 Z1911 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4018,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1305,Z2276,Z3201⟩,⟨⟨Z764,(R Z4114 u106 106),Z764,Z764⟩,Z1520,(R u44 Z2448 44),Z3439⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3821,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z997 84),(R u37 (R u1 Z1672 1) 37),Z2758⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,(R u71 Z1167 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R Z651 u69 69),Z4037,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1363 u28 28) u59 59),Z2332,Z3246⟩,⟨⟨Z796,(R Z4138 u106 106),Z796,Z796⟩,Z1542,Z2488,Z3519⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1053,(R Z1763 u106 106),(R u120 Z2793 120)⟩,⟨⟨Z493,Z3961,Z493,Z493⟩,(R u84 Z1219 84),(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨Z689,Z4057,Z689,Z689⟩,Z1471,Z2370,(R u120 Z3304 120)⟩,⟨⟨(R u1 Z817 1),Z4167,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1560,Z2554,Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,(R u84 Z894 84),Z1594,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z362 71),Z3901,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R u37 Z1885 37),Z2850⟩,⟨⟨(R u44 Z553 44),Z4003,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u121 Z1265 121),(R Z2219 u108 108),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z736 71),Z4087,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1508,Z2420,Z3341⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z935,(R (R Z1631 u28 28) u64 64),Z2700⟩,⟨⟨(R u65 Z422 65),Z3924,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1132 7),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨(R Z621 u5 5),Z4023,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1313 u58 58),(R u37 Z2287 37),Z3206⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,Z1530,Z2464,Z3446⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),(R u101 (R u65 Z1698 65) 101),Z2772⟩,⟨⟨Z462,Z3945,Z462,Z462⟩,(R u71 Z1174 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z665,Z4042,Z665,Z665⟩,Z1378,Z2343,Z3258⟩,⟨⟨Z800,Z4142,Z800,Z800⟩,Z1546,(R u121 Z2519 121),Z3545⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,Z1817,Z2797⟩,⟨⟨Z519,Z3965,Z519,Z519⟩,(R u120 Z1223 120),(R u121 Z2106 121),Z3105⟩,⟨⟨Z697,Z4063,Z697,Z697⟩,Z1490,(R Z2377 u106 106),(R Z3313 u124 124)⟩,⟨(R u65 Z843 65),Z1565,(R Z2565 u58 58),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,Z1581,(R Z2588 u116 116)⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R (R u100 Z1866 100) u108 108),Z2824⟩,⟨⟨Z526,(R Z3971 u106 106),Z526,Z526⟩,(R u120 Z1228 120),Z2122,(R u57 Z3116 57)⟩,⟨⟨Z702,Z4069,Z702,Z702⟩,Z1497,Z2388,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z902 84),Z1601,Z2636⟩,⟨⟨(R u71 Z367 71),Z3906,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1112,(R u101 Z1892 101),(R u120 Z2893 120)⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,(R u121 Z1276 121),(R u60 (R u44 Z2226 44) 60),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4092,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1513,Z2432,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z947 84),(R Z1653 u92 92),(R u101 Z2729 101)⟩,⟨⟨Z443,Z3929,Z443,Z443⟩,(R u7 Z1146 7),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z631,Z4028,Z631,Z631⟩,(R Z1335 u92 92),(R u101 Z2310 101),Z3211⟩,⟨⟨Z785,Z4129,Z785,Z785⟩,Z1535,Z2475,Z3472⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,Z1023,Z1732,(R u120 Z2783 120)⟩,⟨⟨Z478,(R Z3951 u106 106),Z478,Z478⟩,Z1196,(R u120 Z2051 120),(R u121 Z2945 121)⟩,⟨⟨Z679,Z4049,Z679,Z679⟩,(R Z1390 u92 92),Z2349,Z3263⟩,⟨⟨Z805,Z4151,Z805,Z805⟩,Z1553,Z2537,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,Z1585,Z2592⟩,⟨⟨(R u71 Z331 71),Z3884,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2836 120)⟩,⟨⟨Z535,Z3975,Z535,Z535⟩,(R u57 Z1244 57),(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z707 7),Z4073,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1501,Z2404,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z906 84),Z1605,(R Z2642 u116 116)⟩,⟨⟨Z386,Z3910,Z386,Z386⟩,Z1123,(R u101 Z1901 101),(R u120 Z2901 120)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4015,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1282,(R u60 (R u44 Z2235 44) 60),Z3188⟩,⟨⟨Z754,Z4100,Z754,Z754⟩,Z1517,Z2439,Z3424⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3795,(R u84 Z181 84),(R u84 Z181 84)⟩,Z958,(R Z1657 u92 92),(R u101 Z2742 101)⟩,⟨⟨Z453,Z3937,Z453,Z453⟩,(R u71 Z1161 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121)⟩,⟨⟨Z644,Z4034,Z644,Z644⟩,Z1339,(R u101 Z2317 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z791,(R Z4133 u106 106),Z791,Z791⟩,Z1539,Z2485,Z3501⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),(R u100 Z1751 100),(R u120 Z2790 120)⟩,⟨⟨(R Z489 u106 106),Z3955,(R Z489 u106 106),(R Z489 u106 106)⟩,(R u84 Z1213 84),(R u120 (R u100 Z2056 100) 120),(R u121 Z3036 121)⟩,⟨⟨Z686,Z4054,Z686,Z686⟩,Z1468,Z2359,(R u120 Z3298 120)⟩,⟨⟨Z810,Z4157,Z810,Z810⟩,Z1557,Z2547,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u20 20),Z1590,Z2598⟩,⟨⟨(R u7 Z337 7),Z3896,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1102,(R u37 Z1879 37),Z2843⟩,⟨⟨Z545,Z4000,Z545,Z545⟩,(R u57 Z1251 57),Z2216,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z716 7),Z4083,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1505,Z2414,Z3336⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,Z910,(R (R Z1628 u28 28) u64 64),Z2646⟩,⟨⟨(R u1 Z398 1),(R Z3921 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R u37 Z1913 37),(R u120 Z2909 120)⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3202⟩,⟨⟨Z768,(R Z4115 u106 106),Z768,Z768⟩,Z1527,(R u44 Z2453 44),Z3441⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3822,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u84 Z1002 84),(R u37 (R u1 Z1677 1) 37),Z2762⟩,⟨⟨Z458,Z3942,Z458,Z458⟩,(R u71 Z1169 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z652,Z4039,Z652,Z652⟩,(R (R Z1364 u28 28) u59 59),Z2335,Z3247⟩,⟨⟨Z797,(R Z4139 u106 106),Z797,Z797⟩,Z1543,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3868,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,Z1765,(R u120 Z2794 120)⟩,⟨⟨Z503,Z3962,Z503,Z503⟩,(R u84 Z1220 84),(R u57 Z2074 57),(R u121 Z3040 121)⟩,⟨⟨Z691,Z4058,Z691,Z691⟩,Z1475,Z2371,(R u120 Z3305 120)⟩,⟨(R u1 Z823 1),Z1562,Z2557,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,Z895,Z1595,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z363 71),Z3902,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1107,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R u44 Z559 44),Z4004,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u121 Z1268 121),(R Z2220 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z739 71),Z4088,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1509,Z2421,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z938 u20 20),(R (R Z1632 u28 28) u64 64),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z3925,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R Z625 u5 5),Z4024,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3207⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,Z1531,Z2465,Z3449⟩⟩,⟨⟨⟨Z284,Z3830,Z284,Z284⟩,(R (R u84 Z1019 84) u116 116),(R u101 (R u65 Z1703 65) 101),Z2773⟩,⟨⟨Z467,Z3946,Z467,Z467⟩,(R u71 Z1175 71),Z2011,(R u121 Z2941 121)⟩,⟨⟨Z668,Z4043,Z668,Z668⟩,Z1381,Z2345,Z3259⟩,⟨⟨Z801,Z4145,Z801,Z801⟩,Z1547,(R u121 Z2523 121),Z3547⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1064,(R u100 Z1845 100),Z2798⟩,⟨⟨Z520,Z3966,Z520,Z520⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z698,Z4064,Z698,Z698⟩,Z1493,(R Z2378 u106 106),Z3317⟩,⟨(R u65 Z847 65),Z1566,(R Z2566 u58 58),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z1582,(R Z2589 u116 116)⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R (R u100 Z1867 100) u116 116),(R Z2829 u56 56)⟩,⟨⟨Z529,Z3972,Z529,Z529⟩,Z1235,(R u44 Z2128 44),(R u57 Z3117 57)⟩,⟨⟨Z703,(R Z4070 u106 106),Z703,Z703⟩,Z1498,Z2392,Z3324⟩⟩,⟨⟨⟨Z61,Z3710,Z61,Z61⟩,(R u84 Z903 84),Z1602,Z2639⟩,⟨⟨(R u71 Z368 71),Z3907,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1113,(R u101 Z1895 101),(R u120 Z2894 120)⟩,⟨⟨Z583,Z4010,Z583,Z583⟩,(R u121 Z1277 121),(R u44 Z2227 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4093,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1514,Z2434,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z948 84),(R Z1654 u92 92),(R u101 Z2732 101)⟩,⟨⟨Z446,Z3930,Z446,Z446⟩,(R u7 Z1148 7),(R u101 Z1940 101),(R u121 Z2930 121)⟩,⟨⟨Z635,Z4029,Z635,Z635⟩,(R Z1336 u92 92),(R u101 Z2311 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z787,Z4130,Z787,Z787⟩,Z1536,(R Z2482 u108 108),Z3473⟩⟩,⟨⟨⟨Z290,Z3858,Z290,Z290⟩,Z1025,(R Z1734 u36 36),Z2784⟩,⟨⟨Z480,Z3952,Z480,Z480⟩,(R (R Z1205 u20 20) u56 56),(R u120 Z2053 120),(R u121 Z2977 121)⟩,⟨⟨Z680,Z4050,Z680,Z680⟩,(R Z1391 u92 92),Z2351,(R u120 Z3292 120)⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,Z1554,Z2541,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,Z1586,(R Z2593 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3885,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,(R u37 Z1873 37),(R u120 Z2837 120)⟩,⟨⟨Z538,Z3978,Z538,Z538⟩,(R u57 Z1245 57),Z2170,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z710 7),Z4074,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1502,Z2409,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,Z907,Z1606,(R Z2643 u116 116)⟩,⟨⟨Z387,Z3914,Z387,Z387⟩,Z1124,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4016,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1288,(R u60 (R u44 Z2239 44) 60),Z3193⟩,⟨⟨Z758,Z4101,Z758,Z758⟩,Z1518,(R u44 Z2440 44),Z3425⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3810,(R u100 Z182 100),(R u100 Z182 100)⟩,Z961,(R Z1658 u92 92),Z2748⟩,⟨⟨Z454,Z3938,Z454,Z454⟩,(R u71 Z1163 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121)⟩,⟨⟨(R Z647 u69 69),Z4035,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1340 u92 92),Z2325,(R Z3237 u59 59)⟩,⟨⟨Z794,(R Z4134 u106 106),Z794,Z794⟩,Z1540,(R Z2486 u108 108),Z3505⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u100 Z1754 100),(R u120 Z2791 120)⟩,⟨⟨(R Z491 u106 106),Z3958,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u120 (R u84 Z1215 84) 120),(R u120 Z2057 120),(R u121 Z3037 121)⟩,⟨⟨Z687,Z4055,Z687,Z687⟩,Z1469,Z2365,(R u120 Z3299 120)⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,Z1558,Z2548,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z891 84),Z1591,Z2601⟩,⟨⟨(R u7 Z340 7),Z3897,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1103,(R u37 Z1880 37),Z2845⟩,⟨⟨Z546,Z4001,Z546,Z546⟩,(R u57 Z1253 57),(R Z2217 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z720 7),(R Z4085 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1506,Z2415,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,Z915,(R (R Z1629 u28 28) u64 64),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z415 65),(R Z3922 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1128,Z1931,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z605,Z4020,Z605,Z605⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2281 37),Z3204⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,Z1528,(R Z2459 u64 64),Z3443⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3823,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z1008 84),(R u37 (R u1 Z1678 1) 37),Z2770⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R u71 Z1171 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z653,Z4040,Z653,Z653⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3256⟩,⟨⟨Z798,Z4140,Z798,Z798⟩,Z1544,(R u57 Z2493 57),Z3524⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,(R Z1787 u36 36),(R u120 Z2795 120)⟩,⟨⟨Z512,Z3963,Z512,Z512⟩,(R u120 (R u84 Z1221 84) 120),Z2086,(R u121 Z3041 121)⟩,⟨⟨Z695,Z4059,Z695,Z695⟩,Z1476,Z2375,Z3306⟩,⟨(R u1 Z827 1),Z1563,(R Z2562 u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,Z897,Z1597,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z364 71),Z3903,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,(R u101 Z1889 101),(R u120 Z2887 120)⟩,⟨⟨(R Z567 u28 28),Z4006,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1270 121),(R Z2221 u108 108),Z3155⟩,⟨⟨(R u71 Z740 71),Z4089,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1510,Z2424,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z940 u20 20),Z1634,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z428 65),Z3926,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1139 7),(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z626,(R Z4025 u106 106),Z626,Z626⟩,Z1319,(R u37 Z2294 37),Z3208⟩,⟨⟨Z777,Z4121,Z777,Z777⟩,Z1532,Z2469,Z3452⟩⟩,⟨⟨⟨Z285,Z3833,Z285,Z285⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),(R u101 (R u65 Z1704 65) 101),(R Z2776 u56 56)⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1177,(R (R Z2034 u36 36) u56 56),(R u121 Z2942 121)⟩,⟨⟨Z673,Z4044,Z673,Z673⟩,Z1384,Z2346,Z3260⟩,⟨⟨Z802,Z4146,Z802,Z802⟩,Z1549,(R u121 Z2525 121),Z3548⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3877,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R u100 Z1848 100),Z2799⟩,⟨⟨Z522,Z3967,Z522,Z522⟩,(R u84 Z1225 84),(R u44 Z2118 44),(R u57 Z3110 57)⟩,⟨⟨Z699,Z4065,Z699,Z699⟩,Z1494,(R Z2380 u106 106),Z3318⟩,⟨(R u65 Z849 65),Z1568,Z2577,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,Z1583,(R Z2590 u116 116)⟩,⟨⟨(R u71 Z328 71),Z3882,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2833 120)⟩,⟨⟨Z531,Z3973,Z531,Z531⟩,(R u57 Z1239 57),(R u44 Z2130 44),(R u57 Z3118 57)⟩,⟨⟨Z704,Z4071,Z704,Z704⟩,Z1499,Z2394,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z904 84),Z1603,Z2640⟩,⟨⟨(R u71 Z369 71),Z3908,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1120,(R u101 Z1898 101),(R u120 Z2895 120)⟩,⟨⟨(R Z593 u92 92),Z4011,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1279 121),(R u60 (R u44 Z2229 44) 60),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z749 71),Z4094,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1515,Z2435,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z950 84),(R Z1655 u92 92),(R u101 Z2734 101)⟩,⟨⟨Z450,Z3935,Z450,Z450⟩,(R u7 Z1149 7),(R u101 Z1941 101),(R u121 Z2931 121)⟩,⟨⟨Z637,Z4032,Z637,Z637⟩,(R Z1337 u92 92),(R u101 Z2313 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z788,Z4131,Z788,Z788⟩,Z1537,(R Z2483 u108 108),Z3488⟩⟩,⟨⟨⟨Z293,Z3859,Z293,Z293⟩,Z1028,(R Z1736 u36 36),Z2786⟩,⟨⟨Z483,Z3953,Z483,Z483⟩,(R u84 Z1209 84),(R u120 (R u100 Z2054 100) 120),(R u121 Z2979 121)⟩,⟨⟨Z682,Z4051,Z682,Z682⟩,(R Z1392 u92 92),Z2354,Z3293⟩,⟨⟨Z807,Z4153,Z807,Z807⟩,Z1555,Z2542,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z1588,Z2594⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1088,(R u37 Z1875 37),(R u120 Z2839 120)⟩,⟨⟨Z540,Z3979,Z540,Z540⟩,(R u57 Z1248 57),Z2183,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z713 7),Z4077,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1503,Z2411,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,Z1608,(R Z2644 u116 116)⟩,⟨⟨(R u1 Z389 1),Z3919,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,(R u37 Z1910 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4017,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1296,(R u60 (R u44 Z2242 44) 60),Z3198⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,Z1519,(R u44 Z2442 44),Z3427⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3820,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z969,(R u37 (R u1 Z1666 1) 37),Z2753⟩,⟨⟨Z456,Z3939,Z456,Z456⟩,(R u71 Z1165 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121)⟩,⟨⟨(R Z649 u69 69),Z4036,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1341,Z2329,Z3239⟩,⟨⟨Z795,(R Z4135 u106 106),Z795,Z795⟩,Z1541,(R Z2487 u108 108),Z3506⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3864,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1051,Z1757,(R u120 Z2792 120)⟩,⟨⟨(R Z492 u106 106),Z3959,(R Z492 u106 106),(R Z492 u106 106)⟩,(R u120 Z1217 120),Z2064,(R u121 Z3038 121)⟩,⟨⟨Z688,(R Z4056 u106 106),Z688,Z688⟩,Z1470,Z2369,Z3300⟩,⟨⟨(R u1 Z814 1),Z4161,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1559,Z2553,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z892 84),Z1592,Z2607⟩,⟨⟨(R u7 Z342 7),Z3898,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1104,(R u37 Z1882 37),Z2847⟩,⟨⟨(R u44 Z550 44),Z4002,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u57 Z1254 57),(R Z2218 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z733 71),(R Z4086 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1507,Z2418,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R Z1630 u64 64),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨⟨(R u65 Z418 65),Z3923,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,(R u101 Z1932 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z609,Z4021,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3205⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,Z1529,Z2463,Z3445⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3824,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u65 Z1692 65) 101),Z2771⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R u71 Z1172 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z656,(R Z4041 u106 106),Z656,Z656⟩,(R (R Z1366 u28 28) u59 59),Z2341,Z3257⟩,⟨⟨Z799,Z4141,Z799,Z799⟩,Z1545,(R u121 Z2516 121),Z3534⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u100 Z1799 100),Z2796⟩,⟨⟨Z515,Z3964,Z515,Z515⟩,Z1222,(R u121 Z2102 121),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z696,Z4060,Z696,Z696⟩,Z1487,(R Z2376 u106 106),(R u120 Z3310 120)⟩,⟨(R u65 Z840 65),Z1564,(R Z2563 u58 58),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,Z1598,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z365 71),Z3904,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨⟨Z573,Z4007,Z573,Z573⟩,(R u121 Z1271 121),Z2222,Z3158⟩,⟨⟨(R u71 Z742 71),Z4090,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1511,Z2427,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z944 84),Z1641,(R u37 Z2712 37)⟩,⟨⟨Z436,Z3927,Z436,Z436⟩,(R u7 Z1141 7),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z628,Z4026,Z628,Z628⟩,Z1331,(R u101 Z2304 101),Z3209⟩,⟨⟨Z778,Z4122,Z778,Z778⟩,Z1533,Z2470,Z3458⟩⟩,⟨⟨⟨Z287,Z3835,Z287,Z287⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),Z1712,(R u120 Z2780 120)⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,Z1182,(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨⟨Z677,Z4045,Z677,Z677⟩,(R Z1388 u92 92),Z2347,Z3261⟩,⟨⟨Z803,Z4147,Z803,Z803⟩,Z1550,(R u121 Z2529 121),Z3550⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1070 u69 69),(R u100 Z1851 100),Z2804⟩,⟨⟨Z523,Z3969,Z523,Z523⟩,(R u120 (R u84 Z1226 84) 120),(R u44 Z2119 44),(R u57 Z3111 57)⟩,⟨⟨Z700,Z4066,Z700,Z700⟩,Z1495,(R Z2381 u106 106),Z3319⟩,⟨(R u65 Z851 65),Z1569,Z2584,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
