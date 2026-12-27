import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 139652204838996) (lf 24741763391523) (lf 24741763391523)) (lf 175926223028256) (lf 1859683)) (node (node (lf 1433759) (lf 3506497) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 121510599237843) (lf 679987)) (node (node (lf 12819112095) (lf 105564391079976) (lf 12819112095) (lf 12819112095)) (lf 94905178124557991190806554) (lf 6241869909) (lf 25502367852))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 1884262) (lf 125905424130181) (lf 125905424130181)) (lf 55531042054213) (lf 59930162520133)) (node (node (lf 11879456905) (lf 3162443) (lf 11879456905) (lf 11879456905)) (lf 1053944579064422562) (lf 7315628109) (lf 7449960547)) (node (node (lf 972865490711134344) (lf 3473785) (lf 972865490711134344) (lf 972865490711134344)) (lf 106114751733905) (lf 9076798002144061571270) (lf 8121147479)) (node (node (lf 35736342732825) (lf 123156845821996) (lf 35736342732825) (lf 35736342732825)) (lf 12953559213) (lf 123709890863261) (lf 140204578824415))) (node (node (node (lf 9740205143287027277828) (lf 3424553) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 125907840311429) (lf 61029808365639)) (node (node (lf 46730922074131) (lf 3408215) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125925) (lf 1513254010118275088) (lf 7315693645)) (node (node (lf 981886983952629915) (lf 3473791) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282388643) (lf 123709622493385) (lf 16577781943)) (node (node (lf 123705863954585) (lf 139650191573046) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148511) (lf 12913288357932669026334) (lf 3162371))) (node (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 57729796874309) (lf 8781695141208057757862)) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (lf 4228243499) (lf 14430150867) (lf 1648386740300103726)) (node (node (lf 990895282853224602) (lf 94568469331996) (lf 990895282853224602) (lf 990895282853224602)) (lf 11437512784544503578646) (lf 6241869851) (lf 1040507)) (node (node (lf 8265006124671490523280) (lf 136352327729216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117039) (lf 1585320401457250336) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1753174) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421873) (lf 7181492323)) (node (node (lf 2214731785) (lf 3227973) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 181426532859980) (lf 128108608430249)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (lf 35737416605737) (lf 120960776315090) (lf 2023635)) (node (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 7010609527555859234970) (lf 53332555767837) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3326241) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 2080894) (lf 15369281669) (lf 15369281669)) (lf 55531042021381) (lf 13134550210374361710628)) (node (node (lf 14027202705) (lf 3293515) (lf 14027202705) (lf 14027202705)) (lf 59926672416811) (lf 15906513101) (lf 109412288176133265261609002)) (node (node (lf 32437539397651) (lf 3219847) (lf 32437539397651) (lf 32437539397651)) (lf 864788446778294416) (lf 9076798002144061472918) (lf 8523800631)) (node (node (lf 53330676293661) (lf 136350985551916) (lf 53330676293661) (lf 53330676293661)) (lf 864795044787617948) (lf 995415378645057692) (lf 9445881521099734106302))) (node (node (node (lf 110510650499205) (lf 3260715) (lf 110510650499205) (lf 110510650499205)) (lf 127005338443943) (lf 1026937276964839556) (lf 108203214755541699262988326)) (node (node (lf 46730922074117) (lf 3539287) (lf 46730922074117) (lf 46730922074117)) (lf 103915460010125) (lf 123709085556881) (lf 13429720636300764741676)) (node (node (lf 18143888187405) (lf 92369177608216) (lf 18143888187405) (lf 18143888187405)) (lf 12685041829) (lf 119311307448473) (lf 206716307161192)) (node (node (lf 123705863938201) (lf 117660227125306) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672815) (lf 140202833862871) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 3359035) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929636) (lf 12101532530700077023240) (lf 1908841)) (node (node (lf 87421443301523) (lf 3195235) (lf 87421443301523) (lf 87421443301523)) (lf 7449600047) (lf 14430134419) (lf 140203773452463)) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (lf 105015642742935) (lf 14967087323) (lf 8523833451)) (node (node (lf 6644097059) (lf 123158724870216) (lf 6644097059) (lf 6644097059)) (lf 140200551866551) (lf 141302345490653) (lf 3211535)))) (node (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (node (lf 11342749859) (lf 126458870415456) (lf 11342749859) (lf 11342749859)) (lf 1153027620231151792) (lf 15504023779)) (node (node (lf 5436088337) (lf 3227975) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318609451) (lf 15705260236) (lf 136904835670185)) (node (node (lf 1261025489527685128) (lf 3359091) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11215841098488869093392) (lf 1761367) (lf 2056371)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 9224218816401005428890) (lf 6241820701) (lf 14093884496544902529086))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 117111747322053) (lf 128108474179749)) (node (node (lf 1812127763) (lf 3227987) (lf 1812127763) (lf 1812127763)) (lf 11068262641749675245580) (lf 13758931085) (lf 16040943843)) (node (node (lf 87421711769747) (lf 3441021) (lf 87421711769747) (lf 87421711769747)) (lf 3691405331) (lf 136903762043093) (lf 17114800375)) (node (node (lf 53330676293649) (lf 109963377180726) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244511) (lf 53332690034719) (lf 9408965512754617893054))) (node (node (node (lf 92919001391241) (lf 3391789) (lf 92919001391241) (lf 92919001391241)) (lf 819750800968704162) (lf 179227241021511) (lf 131407277777095)) (node (node (lf 10182981046450943836164) (lf 3277149) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8707709976289488486540) (lf 123159329734800) (lf 130307833233580)) (node (node (lf 10478164982626875768844) (lf 105563317338136) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12617924772) (lf 136904298930329) (lf 141303956299993)) (node (node (lf 106113677861009) (lf 139650460008506) (lf 106113677861009) (lf 106113677861009)) (lf 96114251522628260181950494) (lf 1008928926708973726) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 3211583) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824421) (lf 128107668906183) (lf 66527500755017)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (lf 12819243183) (lf 51132995625029) (lf 974947)) (node (node (lf 4228112411) (lf 125354795368476) (lf 4228112411) (lf 4228112411)) (lf 1107986125593821334) (lf 16846151899) (lf 8255135803)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 141302345474209) (lf 3326223)))) (node (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (node (lf 11611218085) (lf 126459138850916) (lf 11611218085) (lf 11611218085)) (lf 1153027620096835744) (lf 15504007331)) (node (node (lf 10805715085) (lf 3424585) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 7315529805) (lf 1117020815994978472)) (node (node (lf 87971199107208) (lf 3375481) (lf 87971199107208) (lf 87971199107208)) (lf 106114751783081) (lf 12618104419007622332438) (lf 1126035161941164210)) (node (node (lf 35736342749209) (lf 105564659515436) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 123709890977949) (lf 141304358985967))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 117111478853765) (lf 1062975421309026468)) (node (node (lf 14161207443) (lf 3473749) (lf 14161207443) (lf 14161207443)) (lf 11068532859376786243596) (lf 1712209) (lf 1941613)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 1532083) (lf 123709622509721) (lf 17114783975)) (node (node (lf 88521357631641) (lf 125356540198966) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956087) (lf 69825364451415) (lf 141303956119745))) (node (node (node (lf 756688309946753156) (lf 3178801) (lf 756688309946753156) (lf 756688309946753156)) (lf 1384489) (lf 15436677319) (lf 131407143526567)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 3288719403) (lf 5704933395) (lf 69826438324327)) (node (node (lf 103914654638221) (lf 1245208) (lf 103914654638221) (lf 103914654638221)) (lf 30239992635415) (lf 9150562459341049888920) (lf 140754200477912)) (node (node (lf 7084274890716363292816) (lf 123158187999296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 53332690051153) (lf 3522821))) (node (node (node (lf 385041) (lf 3375425) (lf 385041) (lf 385041)) (lf 1044931881915957412) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 118209782210711) (lf 3408231) (lf 118209782210711) (lf 118209782210711)) (lf 16040452267) (lf 1531274456545771540) (lf 1007699)) (node (node (lf 6375858207) (lf 139648446742556) (lf 6375858207) (lf 6375858207)) (lf 11585104751532957909034) (lf 1810525) (lf 16846250171)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 8302034753247350751392) (lf 3522835))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 123159664394326) (lf 55528088969251) (lf 55528088969251)) (lf 1441187619047604256) (lf 6913040483)) (node (node (lf 11678236816) (lf 3522881) (lf 11678236816) (lf 11678236816)) (lf 32438747504683) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 3359083) (lf 18143619768341) (lf 18143619768341)) (lf 26941189365801) (lf 119311307530437) (lf 13651140118577370775602)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 138001528627387) (lf 6241869853) (lf 25502367836))) (node (node (node (lf 78582687194285503361908741) (lf 3522847) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611185285) (lf 136354877866086) (lf 11611185285) (lf 11611185285)) (lf 46734143692805) (lf 59930162274341)) (node (node (lf 14026940553) (lf 3195211) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 7315496973) (lf 8255299691)) (node (node (lf 118757994471560) (lf 3506553) (lf 118757994471560) (lf 118757994471560)) (lf 864788446912544936) (lf 8191327264458147414166) (lf 8121147447)) (node (node (lf 53328528777241) (lf 125355869110316) (lf 53328528777241) (lf 53328528777241)) (lf 12953559197) (lf 121510330736797) (lf 140204578824383))) (node (node (node (lf 9740205152083120300036) (lf 3457321) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100616656707747) (lf 125908377182341) (lf 61029808136231)) (node (node (lf 46731190509587) (lf 3424599) (lf 46731190509587) (lf 46731190509587)) (lf 103915728511141) (lf 1513262256791060496) (lf 7315693613)) (node (node (lf 981886983952621714) (lf 3506559) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388627) (lf 136904298930389) (lf 16577650871)) (node (node (lf 123708011454623) (lf 105565599039546) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705591) (lf 12913288357932668993566) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 3473719) (lf 24740957921293) (lf 24740957921293)) (lf 26940786647049) (lf 44535120437257) (lf 9076843046387410583718)) (node (node (lf 10256632915856673923090) (lf 3473761) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 7449468971) (lf 14698586323) (lf 1648386740300070958)) (node (node (lf 990895282651873420) (lf 100066027552796) (lf 990895282651873420) (lf 990895282651873420)) (lf 11437512780695877238806) (lf 6376087579) (lf 1007723)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 140200686117023) (lf 1585320401323032608) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 55528088969221) (lf 136353804124246) (lf 55528088969221) (lf 55528088969221)) (lf 141300197744829) (lf 6913024035)) (node (node (lf 3288473609) (lf 3293509) (lf 3288473609) (lf 3288473609)) (lf 32438747488291) (lf 1794253) (lf 136904835899593)) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 26941055115281) (lf 118761551708356) (lf 2023603)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029098) (lf 6510321741) (lf 69826975096895))) (node (node (node (lf 13221601413) (lf 3359011) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 139654620758136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11953868503918762827780) (lf 13134568224772871192612)) (node (node (lf 7674638256168252833928) (lf 3342667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403964965) (lf 14027432077) (lf 16040960235)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 1466419) (lf 9076798001593970114710) (lf 7986798679)) (node (node (lf 35736342700049) (lf 139649520484396) (lf 35736342700049) (lf 35736342700049)) (lf 1564735) (lf 1826911) (lf 9445881521099733975230))) (node (node (node (lf 92919001325701) (lf 3309867) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 1630279) (lf 108203214782563847118569510)) (node (node (lf 46731190509573) (lf 3359067) (lf 46731190509573) (lf 46731190509573)) (lf 130304812884133) (lf 123709085524113) (lf 130307900350637)) (node (node (lf 51129505521685) (lf 94568200896536) (lf 51129505521685) (lf 51129505521685)) (lf 12617924772) (lf 136903762026649) (lf 25233924214)) (node (node (lf 106113677893777) (lf 123157785346106) (lf 106113677893777) (lf 106113677893777)) (lf 69823216672799) (lf 140202833862815) (lf 3260675))) (node (node (node (lf 9887797121270329483268) (lf 3391803) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940888539839889416) (lf 12101532530700077006856) (lf 66527500755045)) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (lf 91277957943850287122169894) (lf 14698569875) (lf 131407344877742)) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (lf 855784546461073558) (lf 14832853203) (lf 8523833435)) (node (node (lf 3422904355) (lf 125357748158536) (lf 3422904355) (lf 3422904355)) (lf 140200551866543) (lf 123710025212065) (lf 3244303)))) (node (node (node (node (lf 1409359877) (lf 3522841) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130211) (lf 1835104) (lf 125905424130211) (lf 125905424130211)) (lf 1153027620231151776) (lf 15772459235)) (node (node (lf 5436219409) (lf 3260743) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318601250) (lf 1679437) (lf 1117020816129425576)) (node (node (lf 1261025489527668744) (lf 3391859) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11215908654132681342992) (lf 52232641372183) (lf 1859795)) (node (node (lf 18144022470681) (lf 139649252048936) (lf 18144022470681) (lf 18144022470681)) (lf 9224227823600260169882) (lf 6241755165) (lf 14093884496544902398014))) (node (node (node (lf 22541666164741) (lf 3162407) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 125907840344261) (lf 1062977070778040516)) (node (node (lf 5570224147) (lf 3375445) (lf 5570224147) (lf 5570224147)) (lf 11068532859376786292772) (lf 15906611405) (lf 16846282987)) (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 3959840803) (lf 119311441764505) (lf 16712130791)) (node (node (lf 87045020344130017658339344) (lf 116560447045686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956091) (lf 69825498701911) (lf 141304358969569))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 110511187435657) (lf 110511187435657)) (lf 1035923583082487970) (lf 179227241136199) (lf 131407277777063)) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (lf 8707709974640019669132) (lf 1728595) (lf 130307833036972)) (node (node (lf 103914654638235) (lf 109961363914776) (lf 103914654638235) (lf 103914654638235)) (lf 1540260) (lf 136903761928345) (lf 141303956185305)) (node (node (lf 123705863905425) (lf 109964048269376) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405495) (lf 1144037465621479582) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 3277119) (lf 95118293049477) (lf 95118293049477)) (lf 92919941079177) (lf 119311039013061) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (lf 16040468655) (lf 46734814781461) (lf 974931)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (lf 1107989974220062870) (lf 14967070875) (lf 17114816747)) (node (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 7084410014100092207262) (lf 141302345441441) (lf 3457297)))) (node (node (node (node (lf 4630618117) (lf 3326235) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 1867876) (lf 95119098552453) (lf 95119098552453)) (lf 1613893) (lf 15772442787)) (node (node (lf 11879456909) (lf 3457353) (lf 11879456909) (lf 11879456909)) (lf 129205167022243) (lf 6241755205) (lf 7449976939)) (node (node (lf 972865490711134344) (lf 3408249) (lf 972865490711134344) (lf 972865490711134344)) (lf 106114751766697) (lf 12618104422856248573974) (lf 2023543)) (node (node (lf 53328528793625) (lf 109962706092076) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 121510733455517) (lf 141304358887647))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 125907571875973) (lf 1062977070777794724)) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (lf 97318390292645) (lf 53331750395977) (lf 7315742821)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 1466531) (lf 136903762043081) (lf 17114783959)) (node (node (lf 106113677910173) (lf 126456051843126) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956079) (lf 52232909938719) (lf 141304291852480))) (node (node (node (lf 900803498022609028) (lf 3309873) (lf 900803498022609028) (lf 900803498022609028)) (lf 26940786663461) (lf 15436792007) (lf 131407143297191)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (lf 3288719399) (lf 6107619411) (lf 69826438324271)) (node (node (lf 121508719763613) (lf 136349643374616) (lf 121508719763613) (lf 121508719763613)) (lf 34638307581975) (lf 9150593986187843141784) (lf 136905708339416)) (node (node (lf 8265006124671624773784) (lf 125357211287616) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691372719) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 148437157003280) (lf 3408193) (lf 148437157003280) (lf 148437157003280)) (lf 1044928033423917192) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 819742003801809042) (lf 3424615) (lf 819742003801809042) (lf 819742003801809042)) (lf 12819226791) (lf 1531270608053633044) (lf 1007667)) (node (node (lf 86441664369572614550798358) (lf 94569274638376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11585104751532957909018) (lf 53332555817045) (lf 16846119099)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (lf 35738356162593) (lf 9445746397716005191840) (lf 3195157))))) (node (node (node (node (node (lf 141839281831940) (lf 3277079) (lf 141839281831940) (lf 141839281831940)) (node (lf 55528357404707) (lf 125358687682646) (lf 55528357404707) (lf 55528357404707)) (lf 1441187619047604256) (lf 7181475939)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 745549) (lf 136904835915977)) (node (node (lf 13745439023113) (lf 3309933) (lf 13745439023113) (lf 13745439023113)) (lf 35737416622125) (lf 121510599237829) (lf 2056439)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 53332555767885) (lf 208915397443676))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 139653412798566) (lf 15369347237) (lf 15369347237)) (lf 55530236715013) (lf 13134568226422340206660)) (node (node (lf 11879587985) (lf 3244363) (lf 11879587985) (lf 11879587985)) (lf 26941055131685) (lf 14027432133) (lf 7449960491)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 797232803100295312) (lf 9076798002144061571222) (lf 8523800679)) (node (node (lf 35736342732817) (lf 126455380754476) (lf 35736342732817) (lf 35736342732817)) (lf 106115557073053) (lf 1008927827197329612) (lf 140204310257855))) (node (node (node (lf 84122371432581) (lf 3522857) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 954875284611965060) (lf 108203214782563847118798918)) (node (node (lf 15944596496389) (lf 3473751) (lf 15944596496389) (lf 15944596496389)) (lf 97318390243469) (lf 123709085556937) (lf 59930162339885)) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (lf 12550824099) (lf 123709622493337) (lf 2039929)) (node (node (lf 88521223381137) (lf 109963645616186) (lf 88521223381137) (lf 88521223381137)) (lf 69823216705583) (lf 12913288357382577635358) (lf 3195139))) (node (node (node (lf 24740957888517) (lf 3506487) (lf 24740957888517) (lf 24740957888517)) (lf 57727649128457) (lf 12101532530700077023300) (lf 9076870068535266164902)) (node (node (lf 10256777031044749778962) (lf 3490145) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4228243495) (lf 14295916691) (lf 140203773485287)) (node (node (lf 990895282853224588) (lf 102265050841116) (lf 990895282853224588) (lf 990895282853224588)) (lf 11437512784544503480342) (lf 6107586587) (lf 1007707)) (node (node (lf 2617548835) (lf 116561655005256) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 123710025212121) (lf 3326221)))) (node (node (node (node (lf 10872832132) (lf 3424537) (lf 10872832132) (lf 10872832132)) (node (lf 55528357404677) (lf 139652339056726) (lf 55528357404677) (lf 55528357404677)) (lf 141300197728417) (lf 7181459491)) (node (node (lf 5435957257) (lf 3342661) (lf 5435957257) (lf 5435957257)) (lf 58827831861283) (lf 1925325) (lf 136904835899561)) (node (node (lf 1261025489527685140) (lf 3342703) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35737416605713) (lf 120960574963908) (lf 2056419)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 9224227824150620029082) (lf 6510321693) (lf 69826438225983))) (node (node (node (lf 13221798021) (lf 3391779) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 11953940561512800755716) (lf 13134568226422339960868)) (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (lf 59926672416805) (lf 14832738501) (lf 16846266603)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959873587) (lf 123709622509781) (lf 7986798647)) (node (node (lf 53328528744465) (lf 102266795671606) (lf 53328528744465) (lf 53328528744465)) (lf 35738356244535) (lf 53332690034775) (lf 9445881521099197104318))) (node (node (node (lf 110511187370117) (lf 3326251) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 56630687899719) (lf 108203214782563297027211302)) (node (node (lf 10182728842672787832836) (lf 3391835) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6936768500368374268044) (lf 123159329734856) (lf 130307497500845)) (node (node (lf 10478164982626875818004) (lf 100065759117336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1540274) (lf 136904298930377) (lf 206716307161192)) (node (node (lf 123705863938193) (lf 125356808634426) (lf 123705863938193) (lf 123705863938193)) (lf 96114251527134608856825886) (lf 140202699612319) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 3522875) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929608) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 11879702699) (lf 981902380739747986) (lf 139654017663150)) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (lf 1107989974220161190) (lf 16846135515) (lf 8523833403)) (node (node (lf 6644129827) (lf 126457259802696) (lf 6644129827) (lf 6644129827)) (lf 140200551866527) (lf 123710025179297) (lf 3260687)))) (node (node (node (node (lf 2483101701) (lf 3195163) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 136354475212896) (lf 11611185315) (lf 11611185315)) (lf 9445602264933595480224) (lf 15369789603)) (node (node (lf 82209907429036952849055752) (lf 3342663) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816082665643) (lf 5436448837) (lf 1049465172316979368)) (node (node (lf 119307817394327) (lf 3539315) (lf 119307817394327) (lf 119307817394327)) (lf 97318524526761) (lf 12618104422856248672326) (lf 1859763)) (node (node (lf 35736342749213) (lf 100067101294636) (lf 35736342749213) (lf 35736342749213)) (lf 12953559227) (lf 105180088500219139439820828) (lf 14093884496544365527102))) (node (node (node (lf 40133852209157) (lf 3211559) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 112713432342661) (lf 1062977070778040484)) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786292748) (lf 15906480269) (lf 16040943787)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 3959840787) (lf 123709622509769) (lf 16712130775)) (node (node (lf 87046200935750735069642768) (lf 117659958689846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211759) (lf 53332690001951) (lf 141304358969537))) (node (node (node (lf 110512261177481) (lf 3522861) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981531660455) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 3244383) (lf 30238247673875) (lf 30238247673875)) (lf 8707709976289488437388) (lf 5839167571) (lf 130307430383788)) (node (node (lf 103914386186381) (lf 117657945423896) (lf 103914386186381) (lf 103914386186381)) (lf 1499191) (lf 9150593986187843240136) (lf 1153058410315186392)) (node (node (lf 123708011454617) (lf 116561118134336) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 1144036915530088606) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 3309887) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 100615985488019) (lf 3539301) (lf 100615985488019) (lf 100615985488019)) (lf 11745452199) (lf 51132995510293) (lf 974899)) (node (node (lf 4228112407) (lf 1277980) (lf 4228112407) (lf 4228112407)) (lf 9076653868811560468630) (lf 14698569883) (lf 17114816731)) (node (node (lf 12013838499) (lf 117661971955796) (lf 12013838499) (lf 12013838499)) (lf 9371810785588751483038) (lf 141302345375905) (lf 3490065)))) (node (node (node (node (lf 2483200005) (lf 3391773) (lf 2483200005) (lf 2483200005)) (node (lf 11342749829) (lf 136354743648356) (lf 11342749829) (lf 11342749829)) (lf 46734412161093) (lf 1053968771944571042)) (node (node (lf 14026940557) (lf 3490121) (lf 14026940557) (lf 14026940557)) (lf 837765199746654370) (lf 7315497029) (lf 7315742819)) (node (node (lf 118757994471574) (lf 3424633) (lf 118757994471574) (lf 118757994471574)) (lf 97318390276241) (lf 122610110881943) (lf 8523817079)) (node (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (lf 12685107357) (lf 123709890928845) (lf 141304358887615))) (node (node (node (lf 40134926016521) (lf 3375401) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 125908377247941) (lf 1892455)) (node (node (lf 945853788618670227) (lf 3539285) (lf 945853788618670227) (lf 945853788618670227)) (lf 130304007577771) (lf 53331750395921) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (lf 1466515) (lf 119311441666201) (lf 17114783927)) (node (node (lf 123705863954589) (lf 1490998) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956063) (lf 69825364418591) (lf 141304291655872))) (node (node (node (lf 900812294115631236) (lf 3359031) (lf 900812294115631236) (lf 900812294115631236)) (lf 22542605918217) (lf 1646665) (lf 9076870068535266394310)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 4228259887) (lf 5839151123) (lf 69826438291503)) (node (node (lf 846764701413228684) (lf 139648178307096) (lf 846764701413228684) (lf 846764701413228684)) (lf 11437260579116744491030) (lf 9150593986187708924056) (lf 140754200363224)) (node (node (lf 8265006124671624773776) (lf 126456722931776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372703) (lf 1585320401457348688) (lf 3383707))) (node (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (lf 1044931881915957384) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 963857191877664914) (lf 3457383) (lf 963857191877664914) (lf 963857191877664914)) (lf 16040452263) (lf 12544200348022960848916) (lf 811091)) (node (node (lf 10805829787) (lf 100066832859176) (lf 10805829787) (lf 10805829787)) (lf 11585104751532957843482) (lf 6510321755) (lf 8255283293)) (node (node (lf 8338730055520019054755) (lf 1736788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3277077))))) (node (node (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (node (lf 24741763391493) (lf 126458199326806) (lf 24741763391493) (lf 24741763391493)) (lf 175926222913568) (lf 6778806307)) (node (node (lf 2214731789) (lf 3178821) (lf 2214731789) (lf 2214731789)) (lf 58826892337187) (lf 876635) (lf 136904835915945)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 35737416622121) (lf 990910679573217476) (lf 2023651)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 6510321749) (lf 25502253148))) (node (node (node (lf 13221568645) (lf 3211553) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 2031736) (lf 125905692565637) (lf 125905692565637)) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 14027071633) (lf 3260747) (lf 14027071633) (lf 14027071633)) (lf 26941055131661) (lf 14832771277) (lf 7181459499)) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (lf 864788446912544912) (lf 9076770979996205891734) (lf 8523800663)) (node (node (lf 53328528777233) (lf 1409068) (lf 53328528777233) (lf 53328528777233)) (lf 12684992669) (lf 1008927827197264028) (lf 9445881521099734106334))) (node (node (node (lf 92918464454789) (lf 3195179) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 1026932878649892996) (lf 108203214782563847118798886)) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (lf 130304812916909) (lf 114912724066449) (lf 7315497005)) (node (node (lf 51129505521691) (lf 85772107743256) (lf 51129505521691) (lf 51129505521691)) (lf 12550824083) (lf 136903762026697) (lf 206716307161192)) (node (node (lf 106113677893785) (lf 116560715481146) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 42334217805837) (lf 3522871) (lf 42334217805837) (lf 42334217805837)) (lf 10920688686960707141640) (lf 12101532526851584983048) (lf 9076870067985174806694)) (node (node (lf 10256777044239291965458) (lf 3514795) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7449468967) (lf 14698602707) (lf 140203773485231)) (node (node (lf 2214846491) (lf 105563585773596) (lf 2214846491) (lf 2214846491)) (lf 93696104730988573316399126) (lf 104576584825608357357961242) (lf 1007675)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 123710025212113) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 125359358771296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 869299194305052832) (lf 13060772241828668530722)) (node (node (lf 3288604689) (lf 3211591) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 1925339) (lf 128108474212521)) (node (node (lf 1261021641035644936) (lf 3482023) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35737416572945) (lf 120960776315076) (lf 2056403)) (node (node (lf 14966841503) (lf 1376296) (lf 14966841503) (lf 14966841503)) (lf 9224227824150619963546) (lf 6241820749) (lf 14093884496544902529118))) (node (node (node (lf 882795696314450053) (lf 3178789) (lf 882795696314450053) (lf 882795696314450053)) (lf 25841275035683) (lf 11953940565911115702276) (lf 125909316706469)) (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (lf 59926672416781) (lf 15906480325) (lf 15906726059)) (node (node (lf 10404369013426501148690) (lf 3416479) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691405347) (lf 119311441764553) (lf 7986667575)) (node (node (lf 53330676293657) (lf 105565330604086) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244527) (lf 69825498701915) (lf 9445881518900173848766))) (node (node (node (lf 110512261111941) (lf 3375405) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 179226167279687) (lf 131407277777123)) (node (node (lf 10182981044251920580612) (lf 3490139) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8707709976289488486564) (lf 114912656949392) (lf 130307833233612)) (node (node (lf 10478164982626875817996) (lf 102264782405656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1458340) (lf 123709622395033) (lf 25233924200)) (node (node (lf 123708011454621) (lf 1523770) (lf 123708011454621) (lf 123708011454621)) (lf 96114251527134608588390430) (lf 140202699579551) (lf 3326211))) (node (node (node (lf 95118293082253) (lf 3162431) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331913224) (lf 110514274869385) (lf 57731273498665)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (lf 11879702695) (lf 1744981) (lf 1007735)) (node (node (lf 2080595991) (lf 123155772080156) (lf 2080595991) (lf 2080595991)) (lf 1107989974220161174) (lf 14832853147) (lf 8255266875)) (node (node (lf 87650737709102135901454371) (lf 1638472) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551833775) (lf 141302345474265) (lf 3293455)))) (node (node (node (node (lf 1409392645) (lf 3244315) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 139653010145376) (lf 15369281699) (lf 15369281699)) (lf 1153027620231053472) (lf 15772475619)) (node (node (lf 9731940489) (lf 3375433) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 6241787981) (lf 1117020816129196200)) (node (node (lf 119307280507017) (lf 3252619) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783085) (lf 12618104422856248672278) (lf 1728691)) (node (node (lf 53328528793629) (lf 102266124582956) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187757) (lf 123709890978005) (lf 14093884494345342271550))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 125908377215173) (lf 1044961022799544484)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (lf 11068532857727317475340) (lf 8707854109071898083468) (lf 9224444023324234498218)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 1499315) (lf 136904298930391) (lf 16712130743)) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356211743) (lf 69825498701855) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3359023) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981531652258) (lf 14362935495) (lf 131407143526599)) (node (node (lf 47830433718291) (lf 3277151) (lf 47830433718291) (lf 47830433718291)) (lf 1433647) (lf 6107603027) (lf 1957999)) (node (node (lf 121508719730843) (lf 125354526933016) (lf 121508719730843) (lf 121508719730843)) (lf 34638307680295) (lf 8265118743802991411352) (lf 140754200477928)) (node (node (lf 123708011454609) (lf 117660629778496) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405471) (lf 1843297) (lf 3482023))) (node (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (lf 792726454291169416) (lf 119310502109321) (lf 66527500738633)) (node (node (lf 118209782145171) (lf 3359079) (lf 118209782145171) (lf 118209782145171)) (lf 12819226795) (lf 1531274456545771588) (lf 1007715)) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 16846119067) (lf 17114816699)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 9371806279240076607646) (lf 9445746397716005191888) (lf 3358995)))) (node (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 15369314469) (lf 139653278580836) (lf 15369314469) (lf 15369314469)) (lf 55530505183301) (lf 1876069)) (node (node (lf 10805715081) (lf 3539273) (lf 10805715081) (lf 10805715081)) (lf 1053937981860438178) (lf 5167947789) (lf 7315742763)) (node (node (lf 118757524684936) (lf 3449251) (lf 118757524684936) (lf 118757524684936)) (lf 106114751766673) (lf 119311441649815) (lf 8121147495)) (node (node (lf 18143888220177) (lf 117659287601196) (lf 18143888220177) (lf 18143888220177)) (lf 103916399599773) (lf 123709890928797) (lf 141304358756543))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (lf 10847144907794660253730) (lf 117111747289221) (lf 61029942616103)) (node (node (lf 15944596496403) (lf 3359063) (lf 15944596496403) (lf 15944596496403)) (lf 95119232770189) (lf 53331750363153) (lf 7315742765)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550856883) (lf 136903762043033) (lf 16577781975)) (node (node (lf 106113677910169) (lf 136351656640566) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148527) (lf 12913153249393756520478) (lf 141303889002688))) (node (node (node (lf 900812294652502148) (lf 3408183) (lf 900812294652502148) (lf 900812294652502148)) (lf 57727649128487) (lf 44535120453701) (lf 9076870068535266394278)) (node (node (lf 47832446984211) (lf 3408225) (lf 47832446984211) (lf 47832446984211)) (lf 7449485359) (lf 12470404365078758055954) (lf 1648378493627318318)) (node (node (lf 990879889489084556) (lf 92369446043676) (lf 990879889489084556) (lf 990879889489084556)) (lf 11437512784544503578662) (lf 6376104027) (lf 2056315)) (node (node (lf 8265006124671624741008) (lf 1572928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117047) (lf 1585320401457348640) (lf 3227913))) (node (node (node (lf 1433745) (lf 3473729) (lf 1433745) (lf 1433745)) (lf 1044931881915941000) (lf 8560262138234951729288) (lf 136904835916005)) (node (node (lf 963870386419851410) (lf 3506535) (lf 963870386419851410) (lf 963870386419851410)) (lf 16040583343) (lf 1531274456545656852) (lf 811059)) (node (node (lf 10805829783) (lf 102265856147496) (lf 10805829783) (lf 10805829783)) (lf 11585104749883086422042) (lf 53332555816989) (lf 208915397443676)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 175926223028272) (lf 9445746397715736690848) (lf 3326229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2882516c2110019 0x141a517ca1b0cd6 0x16b42ef4a31886e 0x1c041b04a338afe) (w 0x16d41db8a358a2e 0x37428c4a3781c2 0x3251dc72f1473 0x20a51ec211043a)) (q (w 0x124251fc1cd037a 0xb42520c7730eea 0x246a1c2c39f070a 0x29164968a43925e) (w 0x29263c08a478e92 0x16a2525c7670f01 0x245c45245a9891e 0x293600284890f8e))) (q (q (w 0x1fc1f94a4f884e 0x24bc45a43f380fa 0x294e3ed888294a3 0x1f1a52ac90f11e1) (w 0x1f2600287c78f92 0x1ec3e289290fd1 0x4a40938a57800a 0x29660a8814d00ca)) (q (w 0x247452dc91f10f9 0x1d3452fc40114bb 0x298e0fb861c94c3 0x2996003800b0455) (w 0x21e4533c93b10b9 0x8e41fe835f14d3 0x23da535c72d0612 0x191c47588f79276)))) (q (q (q (w 0x180c10482390c4e 0x299c48c4a6d8e5a 0x29c62a5875894df 0x21ec539c92f1259) (w 0x100453bc78314eb 0x29ee53a840094f3 0x124253cc1af14f1 0xa8253ec5970b3a)) (q (w 0xa8616a82d103e6 0xde43c082a907fd 0x1f54434892d10fa 0x2492168c7dd0fa6) (w 0x75c04147dd8fb6 0x16342ef4a7f8386 0x6fc0e880829503 0x1ec3e887f09507))) (q (q (w 0x1fc603782d48fa3 0x1cb432386ff06c5 0x2a1e4888702950b 0x1112544c1d30105) (w 0x16443c14a8b895e 0x18dc5458634951b 0x2a3e00686151517 0x24aa548c4e50a11)) (q (w 0x1c0c3c189111276 0x2a4e497880a9223 0x247254ac4e10a41 0x1d2c48c891b05a2) (w 0x16842cc849085a3 0x2a6649d8878952f 0x1c6254dc2390c8d 0x247c4614a9d89c6))))) (q (q (q (q (w 0x1bb2550c93f153f 0x198c332861705fe 0x2a8e19b824b06da 0x24fc430c91f10c1) (w 0x2a9e2708524954b 0x1e3a554c3430019 0x8a40064aab8b56 0x177a557c217155b)) (q (w 0x2dc07d4ab18b66 0xcec0064ab3830a 0x246255bc33d156b 0x1a0c32f4ab991ee) (w 0x247c48e4abb8c22 0x2afe19b836e957b 0x177a560c93b1271 0x25a4561c5890352))) (q (q (w 0x219e3ed8866958b 0x23ea563c4430a19 0x2a6449c48fb923e 0xd3254cc7911273) (w 0x13842934ac9867a 0x10f452087189597 0x24b449788de959b 0x1d6a568c5df159f)) (q (w 0x18c42854ad38a96 0x239c4724ad58ea6 0x2b5e53a840691cb 0x2b66399867f0ead) (w 0x142256dc7310ead 0x140c31b4add8b3e 0x1c2c1a74adf8e26 0xdc40c580fc95c3)))) (q (q (q (w 0x123c2d34ae386da 0x2b9e49488a295cb 0x2ba603d84890fd2 0x217642e893b1011) (w 0x1d62575c3c30f25 0xd32576c7350a62 0x62409f4aef8e16 0x2bce30d871895e3)) (q (w 0x18da57aca671079 0x2b0446e4af78e2a 0x2bee346875c95f3 0x2bf6399867f0ea9) (w 0x20e257fc7370eb1 0x14f450548399212 0x24244244b018aa6 0x247c47748499032))) (q (q (w 0x2c0e27280bc91df 0x2c162a9854913fd 0x1d72583c21f13d5 0xce41a54b098aa6) (w 0x2c36528891a9617 0x1d6a423c929108d 0xc6c4ef4b0f8d16 0x24bc4284b11934e)) (q (w 0x2056494881490a3 0x1f743a44b139002 0x1cec29247dd9106 0x2c560f9822a9107) (w 0x142a58bc4d509f5 0x1f544704b198e26 0x1122470c5e30fab 0x1126240847f094a)))))) (q (q (q (q (q (w 0xd2a58dc4e30a11 0x153c5094b1d8676 0x2c861ec838c963f 0x23b2591c2110695) (w 0xc640414b25925e 0x2c9e52188ec8633 0x24cc429c90f10a5 0x207e3ed881e9653)) (q (w 0x20a595c3db06d5 0x2cbe1788b2d8302 0xdaa598c8e71269 0xdca599c2430682) (w 0x91c59583db0e16 0x23c448788b886e7 0xf5e1eb80829657 0x2cd61ef873d0f51))) (q (q (w 0x2cde301866b0c51 0x24ca59cc4370c6d 0x2ca43c04b3b921e 0x17d40ee4b298572) (w 0x1ccc39a845a8beb 0x2cfe37c8782967b 0x101a5a0c7670f05 0x139428547dd8fba)) (q (w 0x1d8436187809687 0x2d1e52e8406968b 0x2d2622a873f0a4d 0x28a25a5c7770725) (w 0x1f5c4904b4d8f52 0x2d464788749169f 0x9ea449c9091125 0xfc41b74b538496)))) (q (q (q (w 0x24bc40e4b558e7a 0x2d5e10a8350903b 0x20a5acc6110c65 0xd140064b5b85ee) (w 0x1cdc3ad4b5d868e 0x2d86123808296bf 0x9fa5b1c3d306dd 0x20a5b2c27d03e2)) (q (w 0xd2a5b3c3e107c6 0x2dae55b8b69947a 0xdaa584c6911611 0xdba5b6c24707ca) (w 0xc540414b6f87d2 0x2d6e0c08b5a862b 0x1e4a5b8c38d0722 0xf541eb4b738b66))) (q (q (w 0xf5e387852487ab 0x1eaa554c3411551 0x20a5bac5c90e76 0xe025bbc3eb07da) (w 0x2d1c3a54b798d4e 0xd325bec72316f7 0x1cf41b74b7f956e 0x2e0e10f834e9703)) (q (w 0xe325c2c3e50715 0x228c2444b878736 0x2e2e30a86349713 0xdba5c6c1351605) (w 0x10dc3194b8f8e86 0x2e1614a8b849723 0x20c09983e70719 0x1bec3c143e7970a))))) (q (q (q (q (w 0x1ca41e18360970b 0x17d60bf85f49727 0x24c445bc91f116d 0x2e5e33e874e972b) (w 0x2e6637a86fb0f25 0x1e525cdc76d06f1 0x11923cac7970dde 0x145a3cbc467011a)) (q (w 0x15cc2e94b9d89aa 0x1f40f04b9f8312 0x247c49841db83b6 0x2e863b0878083c3) (w 0x2e8e22d868908ad 0x189a5d2c9290f89 0x11542934ba78c06 0x22842444ba981e6))) (q (q (w 0x249c44347c38f86 0x11fa450c42d1142 0x1c625d5c04d0872 0x299c4954bad8d66) (w 0x2ec61dc83fe975f 0x1d2a5d9c0ef0105 0x110c31b4bb58e3a 0x1a0431b4bb78442)) (q (w 0x20a5dcc611086e 0x88413d4bbb814a 0x1e025dfc68d177b 0x24244394bc1948a) (w 0x1ec1e88bc38fda 0x2f1e1ca8b0a978b 0x2f2619f83d30719 0x1e0245fc93b117d)))) (q (q (q (w 0x9aa5e5c1af15ae 0x9a25e6c2390cea 0x1e025e7c66f0472 0x2f4e3138bd18dee) (w 0xeb43c08a7507fd 0x1a0c13c4bd58ece 0x1cb411c835e97af 0x1154340866297b3)) (q (w 0xdc25edc6110e7e 0x7045444bdd81e6 0x12bc01384449513 0x88413d86350c6e) (w 0xa641694bdf976e 0x1e1437b862685a7 0x2f8e52d880c97c3 0x20425f2c43b0c6d))) (q (q (w 0x4345f3c92311ce 0x2f9c0874be98e9e 0x50a5f5c03f0e9e 0xefc1af4bed830a) (w 0x1d416a4bef846a 0x12243e688a697e3 0x9ba453c8d10f9b 0x90c1b648d1840e)) (q (w 0x2fd6338874c97e7 0x1d40b24bf78e3e 0x2fee341863497f3 0x44a5fec5510eb1) (w 0x1a2c3aa4bff807e 0x300e0d18bfe9803 0xdb2602c53f0eb1 0x3cc1b74c078756))))))) (q (q (q (q (q (q (w 0x302e21084fe9813 0x13ea606c421162d 0x302a607c6290dfa 0x2dc5f64c118b12) (w 0x304e0d7810c97db 0x1a4460ac5530eb5 0x30660798526982f 0x20fa60dc6030c49)) (q (w 0x2a4c45a4c1d964a 0x210c487880e9527 0x22d44768c0e983f 0x3086391874c91db) (w 0x1222611c1a10801 0x1c8c4e048a5914a 0x309e07b8370984b 0x1bcc3148b2b09f5))) (q (q (w 0x1f4c48d874d0de2 0x296c44c47d391da 0x296e52d884091db 0x30ae1378c29880a) (w 0x8e45ec8af504d9 0x300a616c32d075a 0x2d1c5cb4c2f818e 0x30ce11283509863)) (q (w 0x210261ac21f0695 0x296c1374841923e 0x1d3458684f8986f 0x2e9a61cc72109aa) (w 0x1d3a61dc747164e 0x30f60d48b47968e 0x1d3261fc24b06d9 0x249c3f34c4194de)))) (q (q (q (w 0x1304621c07b115a 0x1f5e3eb8842988b 0x1d52421cb4f1085 0x21845ec4b4f8d0a) (w 0x6240a14c4790fa 0x1fa63f4807a9893 0x20323edc7db1025 0x2cc4408480d923e)) (q (w 0x204e1d0834a9023 0x1dfc478cb3b11e1 0xc7c18b80829677 0x312e2268648862f) (w 0xd82626c68d0c6d 0x2b8a627c0dd0e5e 0x14dc3ac4c518486 0x31565ca84f898a7))) (q (q (w 0x108460d4c578f0a 0x316611683709837 0x316e06c80d514ad 0x313a62ec6f909f1) (w 0x161c27c4c5f94d2 0x18243058a4c98c3 0x1a4402b847e98c7 0xe741a54c658aa6)) (q (w 0x1892634c70b18cf 0x135421084fb1656 0x31b61d1835298d7 0x142a470c8e11239) (w 0xdaa637c34f0e2e 0x1c5c1a84c71866e 0x2f2263ac50b18e7 0x2e543c14bc98ef2))))) (q (q (q (q (w 0x9cc1a74b9598c2 0x290c3a5436b86d6 0xbec596492d925a 0x11a2521c37106de) (w 0x15042874b2d897e 0x1c242834c778b3e 0x2f3c60e862698f3 0x101a5e7c6030cde)) (q (w 0x1d6263dc11117c6 0xe6c1a84c7d8f7a 0x29a42004c7f8672 0x28f41a74a69989e) (w 0x2afe39b8abe9903 0x1e0a455c8ab0911 0x32163b38c838b1a 0x2702643c8f71079))) (q (q (w 0x2702644ca0d0e5e 0x174a645ca250e5a 0x3236293852909ce 0x177c3eac7d51185) (w 0x1ce430c87189187 0x2c3658684f6991f 0x43a3efc9170fbd 0x34c28c4c9181aa)) (q (w 0x325606e810e9927 0x12444c9171111 0x5923e0c9270f82 0x1d1a64bc06f038a) (w 0x1d843c94c998e42 0x136c2d685149937 0x327e02a827c993b 0x1492650c6b5053d)))) (q (q (q (w 0x1e0a651c0d30b56 0x24b43c141e183c2 0x329e3b0871d194b 0x9aa027c04f1779) (w 0x1ba432f4bbd8062 0x123c2d242498492 0x32ae3618a1a9953 0x13da656c4d50a31)) (q (w 0x32c63c18caf8df2 0x247c4978931116a 0x1e1a45ac91d1236 0x16a245dc8bb1662) (w 0x1c143d645a9891a 0x24b43c347ad8f5e 0x2cc645f89188f5f 0x20a659c0f30241))) (q (q (w 0x1baa65ac3ef07e2 0x1c44359836d0496 0x32de39e87ad0f56 0x27b218cc3210631) (w 0x263265cc9830ce6 0x32e665c867d0ce2 0x32ee1ee83db0105 0x129e25684a708f5)) (q (w 0x15ae2b585690a41 0x46265ec24706d9 0x3bc5b04cbf81d6 0x13e2660c36f06da) (w 0x13cc3144cc389aa 0xc408f44f38dfa 0x1354586874a8063 0x14d41eb87aa961b)))))) (q (q (q (q (q (w 0x273a1ebc73b0b92 0xf6420a4cc58ece 0x1bc0ae4397872e 0x27442d989c8998f) (w 0x1c8c4da4cc99396 0x15bc1c64ccb8e42 0x12cc2d24ccd8ada 0x309638e8c24999f)) (q (w 0xe22668c6b90efd 0x19221c4c38f0e22 0x24243f6438f8a26 0xf345e1807a8fdb) (w 0x228645084889787 0x334e39f84550a51 0x14a266ac7610f05 0x1e0a291c5230e12))) (q (q (w 0x1b943d44529948a 0x1fc03e83f699af 0x1f9c493882487ef 0x6ce03d81b319b3) (w 0x336e2ee845f0a29 0x13da66cccd900f5 0x16e45744cdd89e6 0x1c2c1c54cdf8b7a)) (q (w 0x338e33b874c99c3 0x1aac3578ce10f51 0x29143bf4ce18ef2 0x1de414c838a99cb) (w 0x48a674c33f19cf 0x31543c14ceb80ae 0x33be2e487b099db 0x33c62b685690f55)))) (q (q (q (w 0x33ce3a180f906dd 0x78648e876103c1 0x241a48ecac11231 0x122436f88a31252) (w 0x143e388169147 0x1de41c547c7825a 0x33d614b838a902f 0x2a1a67bc12d06fd)) (q (w 0x19f43a64a879276 0x33ee07b836e99f3 0x1c7467ec92d0efd 0x2945974cff8ec2) (w 0x21a649d8868965f 0x18b2436c88510d9 0x33f2680c92114aa 0x19e450d4cfd8b0e))) (q (q (w 0x341611c826a9a07 0x1213bc04704ed 0x2b9c46947c58f8a 0x341e2df8ae78912) (w 0x342639e87770f61 0x2e960028ba51001 0x145a3f6c7ed00f5 0x1972685c4d501ba)) (q (w 0x17ea686c73f08aa 0x34463db8d0f8b92 0x191a689cc5d0f05 0x1edc1cb4d158c06) (w 0x328617c8ca0872f 0x2e4a684c3e91a11 0x29c2fa4b93865a 0x2db619f8b6c8beb))))) (q (q (q (q (w 0x2eaa5d3c66b174d 0x1ce41244bab8a92 0x29b63378a6c8493 0xf9a51bc72f146d) (w 0x1f3c00243e7867e 0x163e580048f9f 0x1ea011c7d90045 0x1f9c03d47cb8fd6)) (q (w 0x1ee3f7807a8fb3 0x2523f3c7f50129 0x1fdc05a40958fe6 0x2d63fc80b48fd7) (w 0x5ea3f7c82102f5 0x20b40f7417b9046 0x7be41581ee8fe7 0x1222175c85705d5))) (q (q (w 0x22c426f44899152 0x1fd6466856689bf 0x159a3fbc8cf0acd 0x23a430745679196) (w 0x1aa648186a88c1f 0x1c0a3fcc9130e05 0x24ec3f54703922a 0x7be49d81ee8fd7)) (q (w 0x159a175c93b05d5 0x24ec35445679276 0x2086487889a8d53 0x252411c90f11f9) (w 0x239c44e4095921e 0x20b647388c69057 0x1fda3f3c8e70fcd 0x24bc43547f791ce)))) (q (q (q (w 0x1fce49787f290af 0x1fe23fac92f0fe9 0x247c44c47f9925e 0x2156442885490d7) (w 0x8a422c8851089 0x221405a4023910a 0x5ee442817a816b 0x21ba419c9271065)) (q (w 0x249c3ec486f924e 0x1f8e49487e28fb3 0x1f123fdc9290ff5 0x24a45c447c59252) (w 0x183e494860e910b 0x200a448c9171121 0x245c41b4803922e 0x137e48b84de906f))) (q (q (w 0x222a002c9090009 0x236403d488b91b2 0x122646c848880f7 0x1ffa3f2c8770fc9) (w 0x21dc40347ff90ee 0x206e43b881a900f 0x20ea414c8771051 0x21dc426483b90ee)) (q (w 0x1f3e43b87ce909b 0x2faa43bc72f1a15 0xe7c1f348998cfa 0x226e3a08aa287cf) (w 0x3244ec2990921 0x1c1c332413d827a 0xd1c1c846618cc2 0x22a63bd800d027a)))))))) (q (q (q (q (q (q (q (w 0x3fa458c7170a19 0x231e09181190a66 0xe42465c70f0a15 0x15bc3bd88a9068a) (w 0x164c3b188a49153 0x23363c387810b06 0xf5404181330711 0x3a409d80bc87ab)) (q (w 0x2c0a074c34709ca 0x181c543413b868e 0x23663bb8b20919f 0x1432473c7770715) (w 0x2d2a474c4b3095e 0x1c6247ec33f07d2 0x1cfc22c49038c26 0xe32484c5230a4a))) (q (q (w 0x168c09a84910ef2 0x1242487c347199a 0x20a489c34719ce 0x3a408c8b6d00a2) (w 0x185c35b40e981d6 0x1f4446d49158dca 0x5b42af85bf011e 0x326c20083ff0f06)) (q (w 0x246c5608a5314e6 0x236e3b08919124a 0x14223f8c39f0fe1 0x1b9432e49178e1e) (w 0x1bbc1bc491f8e72 0xcb411a828306be 0x24a6394835e924f 0x1f9a497c20904dd)))) (q (q (q (w 0xc923f3c063097e 0x1844545493b80fa 0x1cd45034aa38cfe 0x8041354b4b8e66) (w 0x108c27f4b6d8462 0x2fae1188c5a9713 0x1eaa493c3bf124d 0x313c43b83ab0b56)) (q (w 0x2fae11a8bea99cf 0x1482685c30907fd 0x1ccc5a74d178e26 0x346e564800c9a33) (w 0x2d5a68ec821101d 0x242c36f4b578676 0x14ec3aa4d1f80f6 0xa3a691c6851a43))) (q (q (w 0x227a424c12d1092 0x136427c4d25908a 0xc2c03182b89a4f 0x136406a87ea80c7) (w 0xa1430581ee8fd7 0x34ae0d681129a53 0x34b62d785b715d1 0x2064147812d0701)) (q (w 0x206603d87ed1096 0x303a0fbc1f70e31 0x3002697c67b0842 0x180c3244d318a76) (w 0x34ca69ac2391a67 0x34de39682390cde 0x34e63e5889108a1 0x34b25b9c72716e5))))) (q (q (q (q (w 0x145269dc4bf0976 0x18d269ec78f1542 0x1bb412886ab03e2 0x18445ed865d05fa) (w 0xbf43764d3f88aa 0x26d26a0c65d0cc6 0xcdc1a54d4396e6 0x184433f86349a8b)) (q (w 0x35263b68b729a8f 0x13e26a5c2fb04a5 0x14826a6c0c70b12 0x94a6a7c0f90ba6) (w 0x35461b882fb03e2 0x145c6a9c8bf1011 0x6bc0d0896e9aab 0x35660ff834e9aaf))) (q (q (w 0x189a6adc33704de 0xecc5b94d5d8412 0x21146ad4d5f8eda 0x358e47a86289ac3) (w 0x359626087c31159 0x1f2a6b3c25b080d 0x149a6b4c3bb077a 0x35c3e44d4f9a9e)) (q (w 0x35b639b87569ad7 0x35be11680d306e9 0x106420983dd062d 0xa243e187e09ae3) (w 0x35ce15c82b300d2 0x308a6bac2a91735 0x1c9c5054d778766 0x10cc34086329af3)))) (q (q (q (w 0x35f61e387929af7 0x1a2c6bfc53b0eb5 0x360e342875a9b03 0x35fa6c2c54d1801) (w 0x102c1a64d7f8d0a 0x2afa6c3c33706da 0x15346c14d898756 0x356e01f8d5a9b07)) (q (w 0x314a6c5c6d70cbd 0x13cc5434c538e6a 0x35f26c6c2030c0e 0x36326c7c76d0b6e) (w 0x33640db4d918666 0x5ac0b687929b27 0x1db40bb8d7c9b2b 0x2e965d280e69afb))) (q (q (w 0x159a6cbc4d509b2 0x159e26b857b0b5e 0x366626b855f09f1 0x366e0cc81770219) (w 0x1db46ca8d7d0219 0x367646985be9afb 0x367e18383af07fd 0x36860cc83b10801)) (q (w 0x34fa6d1c30104d1 0x16fa69fc73f0d02 0xf0c62787931b32 0x12542f14da58eda) (w 0x234c6d282409b4f 0x126c27d4835906a 0x36ae4428da989f2 0x86019802104dd)))))) (q (q (q (q (q (w 0x221c19988cf0859 0x233e45587c30f9e 0x2de64348b79150d 0xd326d6c5b10bbd) (w 0x182c3244daf866e 0x36ce01f826a9b63 0x9b26dac3b31a15 0x100200ac269002a)) (q (w 0x80c3134db78352 0xf2c1e487e89b73 0x36f6069836e9b77 0x1c845ce4dbf8a2e) (w 0x344629a8d109b83 0x370e01c819f0225 0x1f226e2c1af0801 0xf7c1b64dc7866a))) (q (q (w 0x372e39e8dc9866e 0xd826e6c0b106fd 0x1c746be4dcf8782 0x24943ed89191582) (w 0x9bc0f2826c9afb 0x10026e9c7c91ba3 0x29745da4dd58332 0x36a44554dd79b6a)) (q (w 0x376637c876f0ee2 0x376e019820b04dd 0xacc15884a300d1 0x1f2a6eec201050a) (w 0xf7c2094ddf8356 0x378e417820e9bc3 0x37961af8beb06c1 0x379e100823104d1)))) (q (q (q (w 0x1f24468c03311a1 0x139c38c4de99bce 0x37b629a85fa9bd7 0x37be30886810c69) (w 0x36926dcc6071b71 0x34444d84da5865a 0x1c8c6658c25136e 0x37c619e800c9a23)) (q (w 0x1c8c61287b7136d 0x31b4162840e9be7 0xf041df8ae8858b 0x37d601c80331bca) (w 0x5d46fbc16f06f5 0x1bcc26c8df501ce 0x10b427d8b170e02 0x22ac3e18807110e))) (q (q (w 0xe844b04df58066 0xf7c5c04df98746 0x165645385949703 0x442453c03f08cd) (w 0xb126fdc19b01b2 0xd4a162c06f1976 0x286c4d38dfd844a 0x25bc1d389a09bff)) (q (w 0x380e1d389a69c03 0xe9c4bc4e0592ea 0x38146ff4e079356 0x101a6ffc6bf0d76) (w 0x2ba4704c30f0356 0x16046ff8e0b9b42 0x1e043c185910942 0x249452987671b3e))))) (q (q (q (q (w 0x1e426ffc91b14e6 0x233a36dc3c50db6 0x16fc26a8b1701ae 0x2fa408987930066) (w 0x2ba40db83c517fe 0x24943ed89191582 0x35f438e891b14a2 0x234c45588290e9e)) (q (w 0x180c41a45bf910a 0x1f2419a84d9150e 0x20d65608a671bb6 0x44a5f4c4d709ed) (w 0xcd46e64e0d811e 0xaac10387cf1b9b 0x9b413788350d92 0x44c087808f1ba2))) (q (q (w 0x35f42df80790072 0x1f6c422891910d2 0x1d3c48d8a51124a 0x229444288ab0e3a) (w 0x277a41ac489120a 0x26f2707c74f1bfe 0x35f44698daf1b4a 0x1edc51488850e3a)) (q (w 0x24645608a671426 0x36963a7891b14a2 0x1d3c48d8a731495 0x384e55b83509c23) (w 0x286c0b2822500e6 0x2a1a70ac975134e 0x229426b84f70c42 0x1c8c1968d910f92)))) (q (q (q (w 0x269c0b282c5137a 0xb140b2462192ea 0x1c7461289791356 0x1b242448904858b) (w 0x1ec42d83128d93 0x385e1e18790920b 0x36bc51489bd1be6 0x1a6c6fc8a130f6e)) (q (w 0x36426f9c7670d7e 0x22ac3db87cf058a 0x3040648e151426 0x246c59289191b4a) (w 0xa141bf4da58e9e 0x5843e781250666 0x28a441a80c10192 0x25d450988ab0f6e))) (q (q (w 0xfe43a7891910d2 0xe8c4ba4da59b4a 0x16046f98da51c33 0x1e0c2c885870942) (w 0x2b045398e0f1c22 0x1d9c3a789191236 0x37ce1968bd89b4b 0x27f26e3cdc706f1)) (q (w 0x3e40414da59b4a 0x10a41058c0e81f3 0x204a607cb2514a2 0x36944ac4813844a) (w 0x13ec0b48d969b4b 0x386e210889917fe 0x273a70ec8470fd1 0xeec1ff4da59b4a))))))) (q (q (q (q (q (q (w 0xef42004e1f860e 0x9b2710cae90332 0x17246f64e2386b6 0x1c0426c8cf69bdb) (w 0x229430387c89c4b 0x4345ff8df49c4f 0x37743e44df58226 0xc0c6fa80c10192)) (q (w 0x1f9445287d1036e 0x1f3a414c8ab1052 0xdec0198285066a 0x5ac0b3810f06fa) (w 0x38a64558df502d2 0xa141bf817106f1 0x30406487c90666 0x7ba714c8a51c52))) (q (q (w 0x1f24117c22f0516 0x1c0437e84d90c46 0x294427c84ff181e 0x80c303822e8517) (w 0x30406487c90666 0x23c137422f8516 0xe427f81130c46 0x1c7439183ce8517)) (q (w 0x18341468a870702 0x1f1443a812d0666 0x21a43f4807b102a 0xe063e08de2851b) (w 0x28a2306c6fd0c91 0x378e4de88759bc2 0x21d468887f9065a 0x38b639189bc9c57)))) (q (q (q (w 0x38be44c816917fd 0x373e19680d91b9d 0xefc6f24e319bc6 0xcb45f74e33865a) (w 0x1c7443a8e2c97df 0x2c41e78b789c5b 0x1f0419a84d901aa 0xf3e107882f10de)) (q (w 0x27ac5028b6707ad 0x2f6c51043d7941e 0xf5c437c9ef1412 0x11ac6f182391452) (w 0xfe41e78021162e 0x8b41378dd101a6 0x10b21e7ce2d04da 0x365c41884fb1116))) (q (q (w 0x1b6432243d7841e 0x224c41c844f0482 0x2c5c37e80e7100a 0xf5c000802109f6) (w 0xcd43048a868003 0x20bc41987c10482 0x11ac2788021041e 0x9bc6e888f70002)) (q (w 0x1814312400184da 0x1b6c7198de28043 0x1c8c70d8e2a841f 0x294437886f30e3a) (w 0x378c7198ae887af 0x246453385bf1c62 0x1f6c60783d707f2 0xf5e3a7891b124a))))) (q (q (q (q (w 0x10b22dfc2df1145 0x209c44381b71c5e 0x1f0644287c31bea 0xcc0db8169021d) (w 0x22144138df50f82 0x59e0b3837a8f83 0x13ec0db870102d6 0x22146fa87c1104e)) (q (w 0x37844538d108f83 0x1c8438f82c508a6 0x344446742c59bf2 0x80c3e98d2f09e2) (w 0xe464840038006 0xc1eb8de30f92 0x246441a88a510ea 0x24943ed83f9164a))) (q (q (w 0x1d3c48d8c0f14a2 0x1d9c2c385811bf2 0x384436186c10d76 0xf5e6be8e308007) (w 0x299c452822f15d2 0x1f6c1458df91232 0x135c3798925108a 0x1d3c48d8a5109f2)) (q (w 0x1b0435d86c30006 0x1d9c54640039c22 0xb146c887c8845f 0x30444288a5111e) (w 0x161c2c084f50192 0x1b0c36086bb0ece 0xb9c16f82688517 0x3241458620858b)))) (q (q (q (w 0x1b046fc80030182 0x24643b386c30d76 0x248c4158b2514a2 0x246c539822f1c22) (w 0x13643fc40038e9e 0x299c1eb428b866a 0x38921ebcdf91232 0x83c14687e9102a)) (q (w 0xfe4560886914ce 0xcb41bf420f9bf2 0x1b6c40a8de3025a 0x44c0db8d93104e) (w 0x2b04434820f0066 0x20dbcdf907f2 0x24404783cf1c2e 0x21401c810f0226))) (q (q (w 0x1a7c14581b700f2 0x2b04364869b0d3a 0x248c41588451232 0x246c52889250fb6) (w 0x1d3c6fc8e2d07ae 0x81c6e687c88003 0x3744137810f0556 0x37d43e0808f0072)) (q (w 0x24644348a67114a 0x294449287db108a 0x435f874f1236 0x1d9c2c385810b1e) (w 0x29cc1178e1107f2 0x1e0c001874f1236 0x1d3c48d8a730ece 0x6de6fc8e148003)))))) (q (q (q (q (q (w 0x374a107ce291051 0x229410780390616 0x16042c781b70d7e 0x21a453387670b0e) (w 0x1f6c42288551232 0x8bc1fc8a51124a 0x3043a7891b14e6 0xc00087830192)) (q (w 0x246c5398e0f1c22 0x63b38da50e9e 0x27f2001cddd0f89 0xcc08740018002) (w 0xec40b38400836f 0x5a40bb85de82cf 0xf3e48e8792851b 0x2d9a000c00112b1))) (q (q (w 0xc7e2098419063e 0x3572000c001139d 0x8946f743d78c0a 0x1b6e3088a208c43) (w 0x178c27b84950981 0x286a3e0c1af0b0e 0x28823e9c6791bfa 0x188650d89ef0c42)) (q (w 0x17e429184cb01f1 0x93c2e4853508aa 0x1c8c4378a09137a 0x28846ff874b0e42) (w 0x1eec4ef8a1b13de 0x2f2a07cc7450f7e 0x310c3e047bb8612 0x5923e0ce091b42)))) (q (q (q (w 0x1b8c354407780ee 0x2ba4378890b0512 0x367c6d0874b00f6 0x24c45298abd1c12) (w 0x1d9c3c0892b126e 0x1dcc38c48279bae 0x4dc05d88298922 0x85c006833d02c2)) (q (w 0x1ae46f78d7b0452 0x16042c78975104e 0x28a439c86110b22 0xa09bca211bae) (w 0x1f8427c80c10192 0x1f643f481a10de6 0x367c6d084070e96 0x215445b8abd1c12))) (q (q (w 0x1e0c49b893114a6 0x286c4f78309026e 0x1f4c3b389df134e 0x433c867d0ce6) (w 0x4de2c38ca48007 0x13da001c00312b1 0x1bcc3e9c931116e 0x209e2c38cfd0efe)) (q (w 0x28a467f85911c29 0x106c4138a130f6e 0x89431086370d72 0x286c51086110546) (w 0x1c8c6d789bc904f 0x1e0c4988abd0e96 0x21403b482f8b0e 0x18cc6bd820f0876))))) (q (q (q (q (w 0x1e0435c86bf00ef 0x21543ed8a5114e6 0x246c4ba8a6710d2 0x16042c78919124a) (w 0x1c74653874b0b22 0x20bc50987b71452 0xfe43b38827134e 0x286c510861113de)) (q (w 0x29cc1178e14841f 0x26f4391874b1236 0x1da21dc2a31ae2 0x1ae436386bf0b02) (w 0x8bc3c0878312ea 0x21543ed8a5114e6 0x249448d8a6710d2 0x286c30887671232))) (q (q (w 0x38b43a54077934e 0x83c21d882f00ee 0xfe43b389ef1442 0x19cc33e86790cd2) (w 0xe000800312b2 0x27f203bcbc10e95 0x367c3e040038006 0x24c445b893714a6)) (q (w 0x1d9c3c1893511ca 0x25d41d189df0b0e 0x1bcc49888b71a9a 0x1d9c2c381370f06) (w 0x24c445b84fe841f 0x1644117841b0877 0x8947028637018e 0x160445547c18546)))) (q (q (q (w 0x1e0c3e886c70d7e 0x294c5398d9f0f02 0x249448d81990356 0x2824390874b16f6) (w 0xc246eb8a291bda 0x284c30887c1134e 0x286c4f78a2101f2 0x3e6107876713be)) (q (w 0xa107c591194d 0x19e433e867301f2 0x1d2a000c0010cd2 0x22dc55e84f90de6) (w 0x31c2c8822f1262 0x41d180f992ea 0x4ac2b340018006 0x27f400089588007))) (q (q (w 0x13ac19e87188003 0x600089ce89d7 0xefe1e083bf0f95 0x24c22b3c58714f1) (w 0x1ed456d47c190d6 0x35245528c4e904f 0x532417c3c3065a 0x2a1a418c1270326)) (q (w 0xcdc1a748338d42 0x20e61d38350906b 0x21ae39887b31b09 0x21d607b84e91691) (w 0x2ab2445c7351b01 0xd341a9833d0676 0x229e41688649127 0x233e345854d16bd))))))))) (q (q (q (q (q (q (q (q (w 0x1e0a18fc3a1063d 0x135c2c08a798fa6 0x31c0d08bfe95b7 0x4b440d88aa96f3) (w 0x206e1bc837b0d3e 0x13da621c37b0162 0x19ec688c6250dfa 0x2a4c0874d2f8842)) (q (w 0x1d526bec4fb1ae3 0x9426c0c7350a6e 0x198c32e8d8585fa 0x1b0c6ae4d978e66) (w 0x164421d822e9b4b 0x82c3e7443b818e 0x136427988ab1b1a 0x1b0435d87010de6))) (q (q (w 0x302c6978adb09ee 0x22dc49584210cf6 0x161c3c1893111de 0x8b40ff826689e7) (w 0x4440698371106a 0x16cc3c74adb866e 0x24cc3c04d2f8e4e 0x36943618d8d94aa)) (q (w 0x374e1d3834c9b9b 0x1b5c3224dd7866e 0x88c10a8d1a9bbb 0x1c3c2904de386a6) (w 0x37d61d189649bdb 0x21da56bcad70f0d 0x172454a4dfd9186 0x10dc58c86369bff)))) (q (q (q (w 0x2f6438085149c1f 0x240447f8867105a 0x240639682390c92 0x1bf45ec88a70a29) (w 0x1cb433a89010dfe 0x38461048bce9203 0x385619783310f89 0x386e06d80d714ad)) (q (w 0x16ee45285bb0f95 0x16ea0fec29b03f9 0x146428d84dd0f92 0x136c26e8a4c8b77) (w 0x38a619b83709c4b 0x2eca1ebc6bd07ad 0x2ece1b6836f049e 0x1bec3c84e2b9976))) (q (q (w 0xcc06281129c5b 0x232c25689169c5f 0x38c641188629197 0xdc40f883db04a5) (w 0xf6e19b8835157e 0x22926a8cd51157d 0x301a719c44f1122 0x1f8c3f44c07845a)) (q (w 0x5340a8817100d6 0x2d8e19f8b629c6b 0xa7a71bc21918fd 0x229c43b4e3983f2) (w 0x4d41c648a7989e 0xd1467a4e3b868e 0x38e617a8e3899eb 0x38f63e2888f089d))))) (q (q (q (q (w 0x38fe17d82fd0f51 0x390639a85311529 0x31c2c88c55045d 0x390e348875a98ab) (w 0xedc722c19d0801 0x39263b389ac9c8f 0x1422725c4430019 0x30dc2034e4d8e2e)) (q (w 0x34c2d58908986f 0x394630886629c9f 0x31bc19e833b1c95 0x1ef457e4e53869e) (w 0x395e52d826c9cab 0x238a6eecddd0f4d 0x307c08848e39042 0x1c2c3ab4c1f84de))) (q (q (w 0x396610f868d069e 0x240272dc82d11fd 0x68c0864901889a 0x314619d8c509cbb) (w 0x397e28b8d530219 0x432730c5430eb1 0x2a4e0d084f91526 0x13da731c49915d1)) (q (w 0x29444604b2b9656 0xd8c42e810e9ccb 0x348639a8d2090bb 0x24fc28a86f91a5d) (w 0x191447f88fb105a 0x119c12e864891f7 0x2c9441088230c52 0x313a12ec8c1118a)))) (q (q (q (w 0x2c941d586270dfe 0x20f441f841314ce 0x37460f826f0322 0x1ccc2a38b4e983f) (w 0x1ccc3438756969f 0x19b4301825c9ccf 0x1116016844484bb 0x39a628b86f916e5)) (q (w 0x371443c88bf1582 0x39b647b86449cd7 0x145a737c6fd0c55 0x39c606e8c4f0e02) (w 0x47a739c4390a15 0x1c6273ac50b004e 0x1bf43224e778c2e 0x39ee06985229cf3))) (q (q (w 0x141a73ec76b15d1 0x135428a4e7f89c2 0x39f63b48e7c9d03 0x1a262cc32b18b1) (w 0x18ca741c7d90fc2 0x1162222cd47088a 0x33ca319c45b0a76 0x149c6468717031e)) (q (w 0x24fc7344c8d8a46 0x21964328861105a 0xd42734c3170821 0xee453d4e8583fe) (w 0x2a8428d4e879742 0x16cc2da8bc49d13 0x3a267448c9a9d17 0x189c746c8f10f0d)))))) (q (q (q (q (q (w 0x1d1a747c83503fe 0x339637886f719ca 0xdba748c2251ca5 0x306429187170f3e) (w 0x336c27b479f81e6 0x14ec7214c1991ca 0x3a5617f83f49d27 0x1a1c3324e978f3a)) (q (w 0x3a660d18a808ccb 0x3a6e013802d04f5 0x3a762008be30221 0x1e0a74fcac11935) (w 0xfe43de4ad195a2 0x13542c38b949d43 0x3a8e2a3875a972b 0x106c2864ea58d22))) (q (q (w 0x3aa61de8ae89d4f 0x1bdc3bf4eab8776 0x1a343ab4ead8c4a 0x29c2758c7371d5f) (w 0x16ac6ee4eb38e6e 0x3ad641188b89bbb 0x29c275bca731181 0x101a75cc7310f6a)) (q (w 0x1d6a75dc30f0362 0x2ba275ec7330cfe 0x391c1da8ebf8362 0x228a760c3ff080e) (w 0x176c3c14ec38abe 0x12842be88a49d8b 0x1e0a763c7830f02 0x3b2e2be8ec98eca)))) (q (q (q (w 0x472766c7090a15 0x1a343ad4ecf838e 0x3b4e1d383529da3 0x3b5639887b317f9) (w 0x1d9464e8eb70f05 0x3a4e39a8e929daf 0x3b6639887b50eb1 0x2ba276dc6851829)) (q (w 0x38541b14edd892a 0xc3c62d87e91dbf 0x9ac136820b0406 0xedc1da8867108a) (w 0x31ce6398adc9dc3 0x388c0884ee3874e 0x1f12711c7db108a 0x43c772c0c10192))) (q (q (w 0x3ba606989089dcf 0x1cb406e844d1959 0x1e4455283649dd7 0x1aec1018a4c9ddb) (w 0x3bc62b485d29ddf 0x3904565818d0a12 0x3bce27085310e6a 0x3bd63c98af90bbd)) (q (w 0x94277bc7010a31 0x1f6c4a24ef985f6 0x3bee0d78b730222 0x177a77ece150fd1) (w 0x142277fc1af0b0e 0x62c3d54f018bd2 0x148c38784e901f6 0x1922291c5c90a42))))) (q (q (q (q (w 0x219c41183630dfe 0x3c0e39688c9118a 0x1bf41b18e310c91 0x113478185190e02) (w 0x224a782c72d01ba 0x1ee46294f078746 0x35fe3998d7e9e13 0x3a9a785c18d01f5)) (q (w 0x8c452b4ea78af2 0x162c4424a57846a 0x1ee43ae4f0d8afa 0x16d46aa81109e1f) (w 0x24e46e24d558336 0x1a1c22c8ef29273 0x2bb4752875b0f6a 0x2ba2788c7350a62))) (q (q (w 0xcf451e4f138db2 0x2cfc6304f15869a 0x2cfe5398a510b0e 0x3c5e4cb86c31399) (w 0x3c66343869108b1 0x101a629c7b318a5 0x1b1c1884f1b835e 0x1e1c3b1876515d2)) (q (w 0x3c763ec88590f06 0x3c7e3b186bf0f01 0x15f42c588ab0622 0x1f443ec88591e3a) (w 0x142242cc3b5076e 0x2f0a78ec4e10a62 0x14c43ad4f2185ba 0x3c9655c864a9e47)))) (q (q (q (w 0x191a5fbc91917ed 0x3c9e5ec82390dfe 0x1d22794c60d0a29 0x1782795c71f0ce6) (w 0x3432046c08d0112 0x3cb63088bdb1b0a 0x6ee0e581bb0105 0x47a797c8370f95)) (q (w 0x1ea2798c12302fe 0x189a799c6e907c2 0x1d047154f35964e 0x3cde421874c9c57) (w 0x16b466d4f3984d2 0x3b262c18ec89e77 0x2b2a799c7391e65 0x3cf607987430a66))) (q (q (w 0x177a713c6051c4d 0x1d322bfc57f0b5e 0x1bd437f8f3f9e6a 0x1d8c35d87809e83) (w 0x3d1662e877e9e87 0x2c727a3c43918e9 0x1cec6f54b1d842e 0xee41e74deb8eea)) (q (w 0x34f21e7c71d176a 0x16cc47d86f70dfa 0x1d6a47dc44d0e4e 0x3269ec7330d0e) (w 0xce45c34f49805a 0x115c6c187bc970f 0x3dc73386871136 0x3d2e19b824b06e2))))))) (q (q (q (q (q (q (w 0x8647a583e90751 0x399c41a834d1b0e 0x361e125833706da 0x2b8c08b8a3d16a5) (w 0xcdc1b886870eb6 0x1e7444d4b538496 0x361c5a9851f0cca 0x92c19b837106da)) (q (w 0x147e343875b1cce 0x84e11082130019 0x185c1b6879d0dd9 0xd0c6134b538e2a) (w 0x2d4c5d686ec984f 0xbfc3ce83710172 0x320a5d6c34306da 0x16345684d878ec2))) (q (q (w 0x399c1258b529e97 0x9e4050827a96a7 0x3d3e2c88cc29e9b 0xdc27a8c5870f05) (w 0x1e0a7a9c341049a 0x3d561968bd9175e 0x3f27abc5490a1d 0x6bc5ff4f59830a)) (q (w 0x3d7602a827e9eb7 0xd9e19683c306cd 0x28a27afca731689 0x2a945b94f618e62) (w 0x1c9c06e83c306ce 0x3d9619c834e9ec7 0x1ed45144f67939e 0x2d965b282569ed3)))) (q (q (q (w 0xe747b5c3390699 0x3dbe7b589ce9edb 0x1aa63e282870d51 0x22aa7b8cf6d139d) (w 0x3dd635d8f738d82 0x277a7bbc7b913bd 0x6ec2074f799ed2 0xe8c6d74f7b8732)) (q (w 0x1a447b087569efb 0x3e0610e83529eff 0x3e0e063859119d9 0x31c2c888bb09f1) (w 0x3e161ce834c9177 0x2c8a7c3c3c31a91 0x3e045b54b238676 0x2d527c0cac916d7))) (q (q (w 0x1b743c84f8981ea 0xa7a7c5c7250776 0x20c1ea81851792 0x90c7bd831b0642) (w 0xe641b7836d048e 0x3d620c2c33f07a6 0x92c1b843d5816e 0x183630685189793)) (q (w 0x14327acc4e50a19 0x2fca7bdcbb70e26 0x86c13f4bf38682 0x1c62023c31d008e) (w 0x9413e4f8d8d62 0x38141a64f8f84f2 0x91c1f7836c9f23 0x9e47a68326848f))))) (q (q (q (q (w 0x178c5678786864f 0x3e4e0d1858d159f 0x269a7cac33d069d 0x12b42234f979c6e) (w 0x1e027ccc50b0a12 0x166c2484f9b998a 0x110c7bd86130b46 0x29cc6584f7b976e)) (q (w 0x6a45674cb194a2 0x1c5c1a74acf8b1a 0x306a7cec4e5147a 0x3442746c5871d1a) (w 0x1e1449888b711de 0x16440638c569a23 0xf840dd4c5789aa 0x3e6a7cfc4190822))) (q (q (w 0x10846884f9b873a 0x3e8e10c88349f43 0x1d843c74fa5934e 0xdc40c5836c9f4f) (w 0x2dcc37c85149f53 0x10843144fab8b66 0x107c2128a4c9f5b 0x3ec625f846a9f5f)) (q (w 0x312a7d9caf7069d 0x58a625c66d0c06 0x178a7dac39f026a 0x14aa7dbc4bf0362) (w 0x111a7dcc4e901ee 0x29cc3c34fbb891a 0x31460058c509f7b 0x3c8a699c66d1a65)))) (q (q (q (w 0x3d7c49e4f238e6a 0x3efe0638c109ebf 0xb1e16386ab0da5 0x14827e0c5691e39) (w 0x16c13d4fc38e2e 0x33cc041405b9e9a 0x1aac222427b9976 0x184432e8d41091a)) (q (w 0x39463418e50888b 0x38ca027c68f009d 0x1492719c5b30b5e 0xf52238c52b08e2) (w 0x86c13b4f4d8e86 0xf4c19f836c84ef 0xc861908f5c9f8b 0x288c12587411ca1))) (q (q (w 0x3d7638386349ca3 0x22fc47b8e790a31 0x180c33686269cf3 0x27fc2708a0a8c4f) (w 0x17dc0e685a89f8f 0x1bac22c84cb0bfe 0x3f263848adc8b53 0x3f2e11c86751e09)) (q (w 0x327e6c6f90f01 0x2f8c0864fcf842a 0x1d9c1d68f5497c7 0x397606e8e5c9eab) (w 0x48c24085f5023d 0x10dc28545f580ae 0x3f4e1ce8f809fa3 0x2ce27eac2990721)))))) (q (q (q (q (q (w 0x172383c7070d16 0x3cc407f4fd7813e 0x347668e81109e63 0x3f6625f81ad08d2) (w 0x11247edc21d069d 0x9fc17782568893 0x2efe0258bbf04af 0x146423380d30061)) (q (w 0x23ac47988bf1056 0x180c33684210c52 0x472479c44d09aa 0x3f7e0698fdd8322) (w 0x10843248eb509f5 0x13ee30184d5089a 0x1c0a549c5911525 0x3bf2381cc4f10ce))) (q (q (w 0x3e0275ac0390066 0x4d40064efd8746 0xe7c0b2816100e6 0x247e30b891e9fc3) (w 0x34c248ac7731229 0x3ddc5094d318e6a 0x3ee63a18fb89fc7 0x3f22613c743184d)) (q (w 0x1ccc6c14fc98a8a 0x348e39a8d229b07 0x20e26bdc6111af5 0xd140fe4fe5867a) (w 0x1996399866483fb 0xd9a123c73d048d 0x19b460d43678e52 0x9de18e82769837)))) (q (q (q (w 0x34a23f5c3310fd5 0x1dc40014d298666 0x1dc6390874a8007 0x2ea2796c6811e59) (w 0x13c5ef4ba98a7a 0x1f9e0d387e6809f 0xc7a5efc7431a9d 0x1db47b14d4f8f6a)) (q (w 0x39e63958e789ec7 0x39c2793c72d1e4d 0x1cbc51a4e718e5e 0x3a363368e8c946b) (w 0x3eaa5d6c7411759 0x1cac4794fab8e4e 0x39ae2d98e6a91e7 0x2b6a79dc4db1e75))) (q (q (w 0x1fc1944adb8e6e 0x123436a43238646 0x125462243298da2 0x5d42ef85dd0122) (w 0x336c5b982e9173a 0x22dc27b893511ca 0x135439385b31262 0x24ac5608d2f117e)) (q (w 0x1b462c387610f06 0x147a0fec61b03f9 0x3043f5451f8e82 0x1fae3a18ba88dab) (w 0x3dfa586c7211619 0xec7ec4b9d9ef2 0xf6e39b83da9753 0x111266dc7271cd5))))) (q (q (q (q (w 0x31c54944458e66 0x16a603f85a89527 0x2c62735c0510231 0x2e4458cc4370a92) (w 0x362e1168d8a9eff 0x82c187830718b5 0xd945e6826d065e 0xfc433884517b2)) (q (w 0x3ea7ecc2390e5a 0x2a540c68f99000e 0x3b847ec40fb89c2 0x3b8611c872d007e) (w 0x2f62497c67b125d 0x1ddc4e74fd99732 0x336666c81b49fcf 0x2d463018b511ab9))) (q (q (w 0x3fa62c884d519d9 0x16340d485b31de9 0x1b042be8ae89fd7 0x1d847a18ba10f06) (w 0x3fbe2c587869fdb 0x3a7c43c4ff18d82 0xee44dc4ff39b8a 0x20140734ff5943e)) (q (w 0xee44de4ff78fda 0x3fee03681649ff3 0x1abc40b4ffd8396 0x1dec09c838c902f) (w 0x29445398f449fff 0x3e863618fa0a003 0x26c2801c5510eb9 0x1ec4855005807e)))) (q (q (q (w 0x402601c8110a00f 0xba43c7500b835a 0x1cc16a500d8f26 0x1b0c1048b28a01f) (w 0x404e5228b44a023 0x239a80ac4431161 0x30469348e787b2 0x303e0648c0e9a4f)) (q (w 0x32a2572c48d15c9 0xf0c4944ca9891a 0x405e01e8b2c9253 0x40664e087b3136d) (w 0x406e4d487b31355 0x407629f855308ad 0x407e50d867b13dd 0x263c50d866f1441))) (q (q (w 0x350e6a189b6a043 0x20e2366c6cd0921 0x3747444839842a 0x26344a485b3089a) (w 0x26244c1898712fa 0x1b3636586cc9d13 0x48a811c76116e5 0x2cbc17880830142)) (q (w 0x1a1422d4b2f830e 0xc52812c48308fa 0xd1441c4315863a 0x409e17986ec863b) (w 0x40a637f86f106bd 0x17e251cc4d51471 0x1cdc7e2502b8aa2 0x40be49e8790a05b)))))))) (q (q (q (q (q (q (q (w 0xd761b286f506b9 0x27ba1b2c21518fd 0x340c51350319f96 0x29d45a25033931e) (w 0x161c56b503587fe 0x153429b8456a06f 0x3c8c7518456a073 0x40f65e08f2aa077)) (q (w 0x40fe19880d506c5 0x41065d88a751741 0x1fa2602c7351809 0x410e4428305061a) (w 0x2ba261dc66b1875 0xc3442c5045861a 0x412655e874aa08f 0x1d32291c73b0a45))) (q (q (w 0x24a2680c4211a02 0x8641a94929865a 0x41362c68ca6a097 0xd7210dc21b201d) (w 0x108445a500f8472 0x11d4223504f8b0e 0x14342848631005a 0x414e0d887d0a0a3)) (q (w 0x199a82ac3091e35 0x89463f4d179a2e 0x41660498ae8a0af 0x302282dc3ad1b6d) (w 0x8dc1364c098e86 0x417e1dc8ff2a0bb 0x1e0a830c0d30a35 0x7e412850638abe)))) (q (q (q (w 0x419630381ee84a3 0x8a4833c4e50019 0x394c56a9069842e 0x103a56ac54b15a6) (w 0x3d34638440f838e 0xc0416a4f4d86da 0x41b652b8362a0d7 0x1600287fd01a1)) (q (w 0x1e1a068c0df0f89 0x7941b147fd8b26 0x41c62268514a0df 0x2252839c5331ca5) (w 0xeb41ff50758f9e 0x21962d98864a0ef 0x41e6343873315a5 0x178283dc33f06e1))) (q (q (w 0x143a83ec5df092e 0x2c4c073507f886e 0x28c2589c0b1025a 0x1a147514a318a5e) (w 0x420e3438b5ea103 0x421605180a904f9 0x2f5a843c6c10b29 0x10fc2874bd78426)) (q (w 0x10d42638482887f 0x184431a40498092 0x131e2708a30886b 0x1712518c6ef1905) (w 0x1482844c5e30abe 0x3ec2934f0b9e16 0x1cac4da40fb89c2 0x26f43978a08a117))))) (q (q (q (q (w 0x26ec3978a06a11b 0x422e396908aa11f 0x2884848c72b1411 0x425634f86c8a127) (w 0x423a84bc5790a1d 0x1dcc248508fa116 0x426e39689bca133 0x31c284ec72b1419)) (q (w 0x34c84fc22d0756 0x427684e8a24a143 0x94a851c1750221 0x16a404150a59c7e) (w 0x429e33e89ee8b53 0x1d3a854c4390a1d 0x34c08850ab9236 0x8b46d150ad8fb6))) (q (q (w 0x42c61268ae2a15f 0x10fa5b7c33f16dd 0x185438c443f8b46 0x42d621e8490a167) (w 0x27ae33e867913d5 0x18da85bc4e90e31 0x119285cc775216a 0x19dc4f750bb8936)) (q (w 0x2aa438c50bd9436 0x42fe3418611176e 0x1ec2860c7731205 0x3e3c55450c38756) (w 0x1cac5114f8f8496 0x1c8450350c59416 0x2c4a862d0c50e3e 0x185c3334b1382de)))) (q (q (q (w 0x2e8c32f50c78dca 0x1c9c5034ba38cce 0x335284ed09d0e4a 0x29cc66a50c98fa6) (w 0x43362bc8508a197 0x2d4a867c69b0b7d 0x198438a836d05fe 0x1a0c0274b538cc6)) (q (w 0x1ca439389b4a1a3 0x1fc2684c899912 0x1c9439489baa1a7 0x1ec2645cc8b21ab) (w 0x71409150d78ba2 0x436e0298082a1b3 0x2eca86cc05321b1 0x1140914bb3996a))) (q (q (w 0x43762d587ac808b 0x42d286fc3ab0dae 0x32d466050e19206 0x20c65a8cf29983) (w 0x25f4397898699e7 0x1e6e3cd8520a1c7 0x284a7a8c6ef1ea1 0x71404150e58f66)) (q (w 0x285c3938a02a1cf 0x142c0138f98a1d3 0x1c9c50450eb8246 0x57a877ca2921db) (w 0x89c31c409b8136 0x12b42d242278886 0x43ce3bb8e3aa1e3 0x2d5266bc77319ad)))))) (q (q (q (q (q (w 0x110c28550f581de 0x43e63658638a1ef 0x124287dc3690f59 0x173c00680830092) (w 0x247c273824f049a 0x21d43408bdb19a6 0x12607984550fd6 0x139e37483ef0f61)) (q (w 0x122294c5290e9d 0x434455440498a7a 0x2f22e7c7150496 0x35e451547eb826a) (w 0x340c38b0290eb 0x247e1cd822307ea 0x2f6e4bc872712d9 0x2b426bcc00b2161))) (q (q (w 0x1bbc2c385670f16 0x8747cc50b1835e 0x37dc62150d1869e 0x37de111800c9887) (w 0x2e7c7dc50fd842a 0x2e7e27480f7017a 0x2e3287fc1c51485 0x43fa5c6c33f01d6)) (q (w 0x19fc2224115822a 0x29444168c18888b 0x306626a893d1286 0x440680688a30f1d) (w 0x228c70f8a5b0589 0x261c3688984a207 0x440e8818790a20b 0x2d4a7f4c7611fd1)))) (q (q (q (w 0x92c3a0901d0d0e 0x198430b902696a7 0x1b444fe50278cc6 0x442603e805ca20f) (w 0x13ca885c8f10c59 0x1b444c38a050ec2 0x40742a584450a7e 0x27bc2a589fd0aa6)) (q (w 0x44365098a290aa6 0x44227f5c7611fd5 0xd3c1fa9109804a 0x4434513510f9f0a) (w 0x4446012805ca21b 0x444e03e81810232 0x320288ac3ab2045 0x92c714911781d6))) (q (q (w 0x44363a08337221a 0x177a88cc761026d 0x3374605511b833a 0x302e2108b2514a2) (w 0x357a66ec7411ea5 0x357c4cb4f539582 0x29743a7511d933e 0x44861848f38a23f)) (q (w 0x25964b68d5f12c9 0x3912740c5b31d01 0x15ec4425123877a 0x1f2a892c5df20fa) (w 0x35a2893c195034a 0x38741475129861e 0x12842d788a29c3b 0x335416b8f1f0f22))))) (q (q (q (q (w 0x44743b08ba11936 0xd347c283a707ea 0x1d843c8512b8756 0x2b04539912aa25b) (w 0x3ea431e89191236 0xcdc1b68e2901e6 0x44ae8868bb50e82 0xd341d38d0b1355)) (q (w 0x44c619b8f84a25f 0x44c44e88767026d 0x294c89751339402 0x44ac4c9874b124a) (w 0xcdc3a0836d0756 0x36d44e5512ba21a 0x5141a68f851c02 0x44de4928a53226b))) (q (q (w 0x44ac50b89890e96 0x462895d10d066e 0x14f489cc36f221e 0x1d0419b811501e6) (w 0x44e289dd12b049e 0x357c4e65139866e 0x29cc88e8b45140a 0x447648c891b1582)) (q (w 0x3ac0068229176a 0xd3c7c283a72272 0x1d0419b8115069a 0x44ac126824f221a) (w 0x4dc4fa513da276 0x370289fc7612046 0x33244e489c701a6 0x44fc1d583b306de)))) (q (q (q (w 0x1d0445f8ac12262 0x1aac6a04cc9866e 0x332448c8bb4a283 0x443489d913d0a92) (w 0x7fc89089aa9993 0xd3433e834f074e 0x1524899512193e6 0xcdc66489932242)) (q (w 0x3326895822d221a 0x285c4c491371769 0x277c19b910d1992 0x444e889834e9993) (w 0x100418481a912c1 0x257a895c39b07fe 0x36bc89591339b0e 0xcdc079836f0756))) (q (q (w 0x246c539892514a6 0x6a488c896aa26f 0x444c1fa513b8802 0xcdc079836f226e) (w 0x164486551378e96 0x27dc4f48b971236 0x443489b898912de 0x93c29e85331992)) (q (w 0x44de3a080f31c52 0x27cc0d4867d14c1 0x44dc50b899312f2 0x3cc29e836f0756) (w 0x332419b910d0e82 0x44f61848406a26f 0x44ac89d891f0751 0x294c8868daf069e))))))) (q (q (q (q (q (q (w 0x38a41278cdd124a 0xcdc3a0836f0756 0x450c8118986a287 0xcdc3a0836f0756) (w 0x332489b89191582 0x258478f8ae8a287 0x329c2c6858b0afa 0xdb41278083010a)) (q (w 0xe6c8918e1f0756 0x45163a083372256 0x36bc8a2904d12c9 0x29cc8a180ef2266) (w 0x249448d8ac114a6 0x443489b8cc91232 0x3d2e0d48f4aa267 0x1d2a8a1c7610b66))) (q (q (w 0x398a899d10d2266 0x16d418783070ec6 0x2dec3c187870bc6 0x2394519858d1502) (w 0x6a448d892314e6 0x264c506877112f2 0x44dc664910d2266 0x44ce18489a09cc7)) (q (w 0x8b41278f39123e 0x1d04714836f19ba 0xcdc1a781ff1b5e 0x6540d287d0923f) (w 0x3b2478f913d1156 0x337487e89a099bb 0x27a433e891f01d6 0x16444fb8549069e)))) (q (q (q (w 0x1e043c18e1f0942 0x246c5298a730ec2 0x443450b8337124a 0x285c4c4896f176a) (w 0x247e664910d1cc6 0x1d1a664c02d0a19 0x247c4ef4e638cf2 0x18647ed800c923f)) (q (w 0x44de51e8834a21b 0x247c1258e2901d6 0x7e41c5491f8e82 0x331c041514586ea) (w 0xc3c6b24cc7826a 0x451e202907d0bc2 0x451c183844d1145 0x2494529840520fa))) (q (q (w 0x33628a3c92311ca 0x201407151498112 0x1b7473e514b8fda 0x1e4c3ca819d0976) (w 0x246456085df0bba 0x39f649188e51f6e 0x453678f8ebf2279 0xffc200830f19b1)) (q (w 0x365404881b2a29f 0x454680685df0bba 0x454e3e285b70fd1 0x4556505854b13e9) (w 0x455e4bb854b12d5 0x239457484bb0bb9 0x3b5c49a819d0362 0x1d842d98cd515a2))))) (q (q (q (q (w 0x41ec6a5836e8bbb 0x1fe48174d4b867e 0xd2a817c6090db2 0xdbc17d825303e2) (w 0x41ee19b80f31c52 0xbec12981f1069d 0x1d0c0798e2906de 0xcdc48f91191416)) (q (w 0x24645609022a2b3 0x45663689158a2b7 0x4576505853313fd 0x326c8afc5db0801) (w 0x3cc1b783ab194e 0x267a8b0c3370e86 0x16348a6896d074e 0x329c891858b0afa))) (q (q (w 0x281c3b08f8b1b5e 0x2b045298a7322c2 0x1d2c48c89251236 0x45368ac915d123e) (w 0x2ba418781b1168d 0x329c36c858b0afa 0x45764fd86731f4e 0x45862be901715d1)) (q (w 0x458e6af839d139d 0x113436c858b22c1 0x25cc4b48fa7194e 0x6a454051618b66) (w 0x32e46d7916322c2 0x387c891915d0a92 0x2b04529882b11ca 0x1d2c48c89251246)))) (q (q (q (w 0x162c66a515d8b66 0x405c64e819d15d2 0x29cc415882d0806 0x251449e894314a6) (w 0x45861d98d5f0612 0xe741d389cf1352 0x458c7a59156a2c7 0x11346d786d90dba)) (q (w 0x1d844f8867511f6 0x16cc8ae8a23160a 0x453648f9159229a 0x2afc71482fb2271) (w 0x85c00680eb2273 0xcdc08a88350452 0x191a8acc5530e6e 0x182436c912d180e))) (q (q (w 0x6a454085e31a76 0x23947c5915912da 0x24d450288f71582 0x19d466a84f31256) (w 0x281c4f387610b0e 0x154c39b853f066e 0x45844ce51598da2 0xcdc7c28dd7139e)) (q (w 0x45747a5896aa2bb 0x113436c86dd0ec2 0x27ec2d9867511f6 0x152c8ac915513ca) (w 0x45343a2853f0aa6 0x7843a3514d923e 0x247c29e8cb922b3 0x45867c2895ea2bb)))))) (q (q (q (q (q (w 0x13bc2c3915d2209 0x2af43a3515da29a 0x1d847a55163927e 0x357c4bf839d12be) (w 0x32e46d785b322c6 0x26142998549130e 0x457648f914d22ba 0x264429f854b2209)) (q (w 0x4536509914d22ba 0x180c2108b2b0c51 0x44e639b91389657 0x452a8aec2170019) (w 0x145428d901709ba 0x246449188bf1056 0x4046c787472297 0x16cc226916306aa))) (q (q (w 0x459633988fb0dba 0x259c2c681e11931 0x45368a689de83c3 0xffc0d483091c0d) (w 0x41ec1b783ab14c2 0x294c19b874301e6 0x278c50b874f124a 0x453451289930ce6)) (q (w 0x2d044e84e07923e 0x246c53983371f0a 0x28944c986730e9e 0xb741878e8aa0f7) (w 0x32145408a61080e 0x161c83d89790352 0x294c1aa8e07141a 0x239448d8a73124a)))) (q (q (q (w 0x278c50b874f1246 0x28944c98a2b0ce6 0x44f2703c91f229a 0x1d9c1d8914b1d8a) (w 0xe9c4e882371356 0x4048978f852242 0x246c539892514a6 0xd343398a170e9e)) (q (w 0x28342a489f3089a 0xc1c74549d18a66 0x321461e8a810802 0x405c4e889790352) (w 0x152450689f3089a 0x23947038a010a66 0x248c5298a731056 0x19cc3a789251236))) (q (q (w 0x285c19b83551456 0x4534512899313c6 0x3adc65649d1923e 0x44e43b380d30f06) (w 0xcdc7c28115139e 0x352a4f1c5530e6e 0x34515c3a901d6 0x352e10b8229044a)) (q (w 0xd340ff8b2b143e 0x19d439b8337106a 0x161c4f18993144a 0x27cc50084d5089a) (w 0x14fc2a9854b141a 0x453450b8a2513a2 0x12c00649d1923e 0x2e7c12189e38232))))) (q (q (q (q (w 0x3cc3a18371022a 0x27ce5b08c708487 0x1d2a50fc5b31411 0x2e7a512cdc11662) (w 0x6e48734b618686 0x1440e28118973f 0x27242268faa9c0f 0x3ade3c9876d138a)) (q (w 0x2ccc4f981b913c5 0x19c48b149e39c0e 0xeac5c689e29667 0x16cc6af8c9b139e) (w 0x1e4c84f864893c7 0x23dc28a86f90dfa 0xcdc1214b8d917e 0x1d1c3388ac48487))) (q (q (w 0x250c49f88e5157a 0x1d8477a4ac59936 0x2b144b981a90b12 0x1d1c2c68e7c958b) (w 0x27ec4f2896b0ce2 0x3202562c3ab158a 0x90c56285ab1f72 0x14cc29e836f08b2)) (q (w 0xcdc4e8891f0e86 0x19c43358b068487 0x27b433b8a18958b 0x44743a349ed958a) (w 0x286a562c3371f0a 0x15e4286841b166e 0x1c2407481910bbe 0x3a7c1d5836f001a)))) (q (q (q (w 0x87c10e821103fe 0x27442aa8337069e 0x248c472891b164a 0x312a074c2431232) (w 0x27244e289cd045a 0x3adc1d583b318e2 0x22fc47b8ac101d2 0xcdc1a7821f1232)) (q (w 0x27b43a389d10486 0x274419b834f043e 0x404c3a340e9923e 0x53273ec9a51432) (w 0x22ac2bc87ff019e 0x107c21286bd0a1a 0x2c9459b86270836 0x1d1c492891b103e))) (q (q (w 0x139458181a9024a 0x34502896d015a 0x16bc2d989e7133e 0x27b45628e7d01d2) (w 0x84410c821d043e 0x1554277834f03fe 0xcdc4e8891f0202 0x2b0c4b640cf8486)) (q (w 0x361c4b540e993ea 0x29cc89880e90da2 0x1af649188e51236 0x6e464d83ab13e5) (w 0x271a0dcce070232 0x3a44b28d5f1586 0x2b0447286bd0372 0x15243a589191246)))))))))) (q (q (q (q (q (q (w 0x27441218a1f00ae 0x2d8464040cf819e 0x3d7c4f140e9866e 0x87c50e82191352) (w 0x17720dcc337069e 0x1b740dc91570b1a 0x287433688fb0db2 0x1134277834f043e)) (q (w 0x27c40748a0b0aaa 0x3a6511833708b2 0x2c140dcc6d11601 0x274448f80cf01d2) (w 0x277c19b89d1222e 0x3a65608b8c819f 0xffc047830519b1 0x33c50942438802))) (q (q (w 0x23bc4988b44819f 0x180c33684210c52 0x86410f899f140a 0x1d148aa883503fe) (w 0x281c29f855313ce 0x152c88346bd8a7e 0x33c4e8891f0d7a 0x241c37040cf9426)) (q (w 0x291c3c146bd910a 0x33e0678a288fff 0x272248fc1f10019 0x24c2f049d18766) (w 0x2ba40d8840713c7 0x3e2c7d391230db2 0x15f45608a5311ca 0x246449289230b16)))) (q (q (q (w 0x1d842d98771194e 0x174c0c1811a93db 0x1424285856908de 0x2b2c27084590a4a) (w 0x24743a7411b8e86 0x3cc08d41839abe 0x47404f8a428237 0x3cc48ec11f08df)) (q (w 0x13455449f38e86 0x2b16075800c943f 0x27cc88c89ed13e9 0x1b445054b01867e) (w 0x27cc58089ff160b 0x274489f4b01867e 0x1d2c48c8ac10da2 0x271c339818293a3))) (q (q (w 0x27cc4e8898513ea 0x2c124e8c0cf066e 0x27444ff833713e6 0x25b24e8c0cf1602) (w 0x29cc4f68b019b0e 0x3e14339874f1236 0x27b6067833f13e6 0x1d847c28f4b12bd)) (q (w 0x27cc4f689870b66 0x36924f6c0cf067e 0x289a582c6030cde 0x291479549ed93da) (w 0x267a5b0c9871602 0xe9c5298b8d9b6a 0x27243a48b61124a 0x60c4e74b618ce6))))) (q (q (q (q (w 0x262a5b0c67316c2 0x1ae4334866b1efe 0x2af44c18ba10e8e 0x24f449f8b3314e6) (w 0x2d844bf89871abe 0x33c08d8337069a 0x2d864f689d10c7a 0x8a410b8ac50239)) (q (w 0x2d142018a1d0322 0x32144bb4e7d8612 0xd3c73e89a9074e 0x294c5398337069a) (w 0x282c6af8945127a 0xecc31e80cf0236 0x27b45b08991139e 0x3e140f0411b93a2))) (q (q (w 0x33c19f89f313ae 0x46c4f089810ce6 0x47c50f845883c3 0x1d0c0798c8d13e6) (w 0x644892880093a3 0x1b64145811d01c6 0x3704697864101a6 0x2b044728d8f1d02)) (q (w 0x246448d8923117e 0x16cc3b681010e8e 0x19065a1800c81c7 0x27b61148217086e) (w 0x142c26987091b7d 0x352459b83ab0836 0x246c45f8ac1164a 0x27b44ed8e631232)))) (q (q (q (w 0xd3c8b281ff13a6 0x16cc07189d5066e 0x7844e189d113ae 0x19cc31e80cf06aa) (w 0x38e08d89e11302 0x449c2009129080d 0x38c509411b9c3e 0x15f42c58ebe81c7)) (q (w 0x2584653913d1e3e 0x387c1a68f850736 0x2494529833f2246 0x2c020f0c91b14e6) (w 0x16cc54049d1828a 0x23940f081a913a2 0x27cc48d892314e6 0x786067874b067e))) (q (q (w 0x274689f83b3138d 0xb4272915d2239 0x143c1a78509074e 0x33542bc89d1069a) (w 0xcdc48d8a732232 0x25d24e8c9191582 0xcdc4f989d11b0e 0x784067891b14e6)) (q (w 0x8a410b864083c3 0x7860f0874a8c83 0x357c4bf8d8722c1 0x246448d8ac114e6) (w 0x27cc4c383370e96 0x78606781e1066e 0x27ca4e8c57509d9 0x78451349ed866e)))))) (q (q (w 0x287e0ba851683c3 0x272a0f0c1e113bd 0x472580cdb51f0a 0x85400680eb21fe) (w 0x268470083530446 0x2c0619b81451602 0x294c580820f12dd 0x1d044fb8bb5124a)) (q (w 0xb47e789a09603 0x14242878cdd09ca 0x33544b785790b26 0x294c53991351c3e) (w 0x2ed41a789251236 0x276450a83371602 0x38c0f08a111312 0xe3819e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,124826276785104381853261853),(2,3099206142165107490820),(10,10920940892388331929605),(16,13134568228071808999492),(17,130868728892618215167950853),(24,118757524684809),(34,972865490711093381),(35,1044930232648343685),(36,77077544427637189358575769),(39,8560320698772056490117),(45,70125076996477583451422852),(49,90673421170501635002310673),(59,67078330433644),(61,222654191878160),(70,1585320401456734217),(74,128451320029296518781566984),(77,8117364617537714864273),(90,130869245464505973024653331),(103,76775054664260659010805878),(104,14499532685342140456964),(113,5152346125293940108693591097860214),(116,68625107334774149728633501167850807366),(124,702628068028014617),(125,4990037328446152376214733440073880),(138,74356944617484283339317401),(141,14611262528082074214429),(155,549505682912321621),(157,959369535303106707),(158,986391133604241540),(179,96725650673923516201844767),(189,130869688240410236721250326),(193,38387859353258007407894587),(194,9076667381809801404573),(217,19344510362924130330935312),(219,10330361342607443001349),(220,65591641994331833997467733),(221,106114550341789),(237,1008911880453062808),(247,124825206662251983023669283),(251,9224480037823776596131),(254,1058448727910678691),(263,69827109232669),(265,125905424130194),(269,71333560125763489614766213),(275,8707894651364685750405),(279,208912914014237),(289,792310641760670104535796252696),(291,1148518522240229545),(292,9408884439714182324393),(296,819750801170038951),(299,574473698178420331718269747336),(302,849262534061933683024857694249),(315,779215655408902277),(317,7932969247040450445456),(325,126035018231857714397929491),(326,1585320401322631191),(336,584378427639960483573290868876),(354,10920972448372451778596),(355,1076490616761196721),(360,302093943945400499067974729773),(361,71335294173757310690951308),(373,124825649438156246720266278),(394,97318390276254),(395,106114751766686),(396,106114751733918),(398,102815948365981),(399,1153061705292816544),(400,8560194579840548241553),(401,105564995944616),(403,70124781871093701105991844),(404,15906668716),(430,1396149973036613654),(434,12550774947),(435,11437553315291882373142),(437,7010587004609315913865),(441,869295345141883030),(448,3689546993468761587716),(450,584365431650461100515561529484),(452,855787295844155546),(455,7261394823392441142182530987114519),(459,77077322904563323418026144),(479,1783460091014864912),(487,4686022500403527557175),(490,117658147291287),(491,13134563722822712401961),(493,9187514482736806297750),(499,9224214310602019152016),(505,864796144299327633),(507,1144019321196298385),(519,7121298999746992775321),(538,1062977070912282788),(541,382843355681497113),(543,972894631258988677),(546,76775977064535082183229638),(548,4706083593994918255770733282402440),(567,74356907723996135383285897),(568,74357535088955371766227094),(580,222658218901580),(595,8560284664479895593158),(611,1031445275377049801),(623,14647120165776485146642),(627,77078245480481981489143983),(629,1126035161941237907),(633,4501460470879513813033),(637,2393581855892634958362446972370964),(655,1121523313090568348),(657,633902377437122862257838407832),(660,67078330318940),(691,4501442449882592296985),(693,9076793500193768792262),(703,12987079838376621506589),(714,32040076413534074370097180),(724,42540143930533009022108661474844328094),(733,465525886210932488053107839259588822171652),(735,4095654622005155168305),(743,1040457420286353577),(750,21103888019891378553676998760714477614),(762,5213153737606118457527894126330009),(774,7261949424761318277198634274832406),(775,14499618279578013556770),(784,1062944626661163080),(787,13134568225872584187940),(793,136904634474695),(800,1031443076219437221),(816,1071984270166769830),(818,9187550532425552830630),(852,68629366571461136075786499094900523012),(862,4649079464413601824814),(868,4021867644610805334060),(870,130307497607341),(872,69825498636373),(874,15237393441090730926099),(877,15369789542),(897,2474746155116667824822939088732185),(899,9187591063723694432420),(952,25233924183),(970,1720444884026638398),(971,12101532526851584983057),(973,636378258290560457245764239558),(975,636378258290456873903437832345),(982,1153061708313116862),(983,66528373211228),(989,36876222431851012094763033),(992,3121481),(993,213862125879372),(994,216056316706820),(995,27202085455049552476389380),(996,218255339962372),(997,217706389553168),(998,220459195646028),(999,224852409729028),(1000,224853215133712),(1001,1715922041267961924),(1002,2892119),(1003,3481897),(1004,213858098855952),(1005,3547417),(1006,4464643547772708323360),(1007,3252489),(1009,3219725),(1010,3350797),(1011,1062181872851422762905601449992),(1012,215507366297616),(1013,7748474781955402154131),(1014,220455168622608),(1015,126940679326662691903455254),(1016,71333523232275341860118673),(1017,126034132481866612198375459),(1018,126035018123768025208995866),(1019,129661795582611912733114394),(1020,15385134061506068627506),(1021,3219733),(1022,208914457665565),(1023,549505682912378972),(1025,3252503),(1027,3350807),(1030,3449113),(1032,3121433),(1033,125907034849453),(1034,3219739),(1035,8744815141316982169778),(1036,234973840362461255965449623938842395960839134672732176),(1037,427414925790639929054041969334664504246290),(1038,3416349),(1039,3547421),(1040,3481929),(1041,3481959),(1043,140204444549313),(1044,77078097816450251634606258),(1045,3514697),(1046,3514711),(1047,4685909891718796730393),(1048,85837127659277656353087508),(1049,124826092412250233525387314),(1050,1499300),(1051,3252519),(1052,97868146040989),(1053,3350823),(1056,3449129),(1057,3088681),(1058,3547433),(1059,3219755),(1060,17614096474918247351157474233877225490),(1062,3350827),(1064,3416365),(1065,3481901),(1066,3547437),(1067,3416379),(1068,940863748706375150279445512208),(1070,292170473846215003929512673288),(1072,3449143),(1074,93998668479510228742160406),(1075,3547447),(1076,3383611),(1077,1148554809546907849),(1078,3547451),(1079,1031415580978757704),(1082,1144050659156230263),(1083,12617996332616766644249),(1089,9408839395470833500310),(1090,216061149134924),(1092,3252549),(1093,136904567349449),(1096,3252551),(1097,1876156),(1100,4464440851152175808532),(1101,9371990951564884238505),(1102,981896881503576235),(1104,32040223973968167777640452),(1105,4095654622005155168302),(1106,217710416576588),(1107,28412966877252667945926681),(1108,8154447272264659714180),(1109,224307486343244),(1112,120960574849203),(1114,207264116547652),(1115,3449173),(1117,486435494503358489),(1119,3383639),(1121,1544788004811014176),(1123,64382015229984645896618120),(1125,138003206545613),(1126,217728804552733),(1127,1121522216397775031),(1128,89464347790447414392070149),(1132,9408708775686597656730),(1133,933445177369813485993280913454),(1136,1697910392007295008),(1137,2892105),(1138,3514721),(1139,9408708775686597656746),(1140,130306423800013),(1142,2695489),(1143,3449189),(1144,3121509),(1145,534836342184368728903346888740),(1147,3383655),(1149,38387453524891685003911241),(1150,1148520721598988442),(1152,31133308234815862561234985),(1153,9224480051571094864050),(1154,2361403943108284235792),(1156,8191327264458147430550),(1159,66801010702470958015553683),(1160,4501537032623404761138),(1161,65893984296366659362726035),(1162,1148547663124029610),(1163,138003475005653),(1166,9076770962401871995030),(1167,91820295078020),(1171,94912114086816707875545129),(1172,1396185707433091110),(1174,25569468534),(1175,89464237222574612355031048),(1180,1724931987959431193),(1181,797232803100295327),(1202,945850874408271339471099142172),(1256,963886882651070610),(1265,12986944728735714377745),(1269,1026930674324283433),(1270,118761685704857),(1273,972895729294393497),(1295,103367511432038389123637279),(1298,4464643542276626882582),(1301,334876068249772904929979877332076234743955),(1302,92919806705796),(1303,126459139006569),(1304,208915196026909),(1305,12986944727088997072925),(1306,103374594981762692249214998),(1307,103374594995273491332653087),(1308,103367511400512091415044121),(1309,12617964804669589348377),(1310,11342749842),(1311,123706736386205),(1312,17114816716),(1313,9076622340864248823952),(1314,3121529),(1315,209465086230632),(1316,549505682912411752),(1317,25502253115),(1318,3911115109376611991556),(1319,262473817026242664836754456580),(1320,3416405),(1321,3547457),(1322,3481957),(1323,16624242828372074685399044),(1324,47189459978138878384724701075998933008),(1325,2629929),(1326,3088705),(1327,207262304419872),(1328,4464643547772708438048),(1329,1053968771944571045),(1330,1026915284316102803),(1331,3383607),(1332,26296534932601183614009369),(1333,255035295425001064963609272352),(1334,33249445000048514215288873),(1335,3088695),(1336,1153058410315030681),(1337,3416445),(1338,3121473),(1339,21542944860),(1340,549489737779003460),(1341,209461327675424),(1342,128657961754837),(1343,123708011561121),(1344,1585320401456857117),(1345,106114550341785),(1346,886458763938104537794700689430),(1347,15237560108916392214578),(1348,123706736386201),(1349,70126147164364328548991108),(1350,208915397255197),(1351,70126147101307334279970948),(1352,120960776315027),(1353,3136315823436142419990),(1354,9076798002144061595846),(1355,128657961754781),(1356,11843381719552337231934),(1357,886400735498763035597200613417),(1358,9224480046622621474994),(1359,3449175),(1360,3137879),(1361,75264155698213596261810308),(1362,3137847),(1363,9076798002144061595798),(1364,12282388612),(1365,14094316844858177667182),(1366,125905155670162),(1367,15369281682),(1368,12987079838376689066016),(1369,100065961246871),(1370,12013682820),(1371,1466500),(1372,3088743),(1373,9076870067985375895718),(1374,3449209),(1375,136901949841558),(1376,3383679),(1377,12986944728738130567197),(1378,824247802519543940),(1379,1031445275242807429),(1380,1540243),(1381,9076770979996407218326),(1382,631423777423076956279640989874),(1383,486442091439202333),(1384,549492487162134560),(1385,1121531562716471449),(1386,9482747985449224675481),(1387,486439341653360672),(1388,140754200355045),(1389,6004286564365278253979297961418760),(1390,1013428677710069917),(1391,8560320693827207323812),(1392,2023588),(1393,74356833937019841417511058),(1394,129207650459804),(1395,192971404951628),(1396,3911115109377417396240),(1397,115457101795695840444506167),(1398,140754200223957),(1399,2023612),(1400,1004422574141300882),(1401,9224480051569819533475),(1402,2548009),(1403,1044961020786139300),(1404,3137889),(1405,1153058409174204585),(1406,1153058409308528856),(1407,140754200232119),(1409,959364587500781715),(1410,1603338098971090985),(1411,900812845280428104),(1412,1153058407294771353),(1413,12617998500),(1414,544986138285875268),(1415,1121531562515169481),(1416,97318120980524),(1417,3320801272524366372887),(1418,8412490010766983078020),(1419,1531271707766587412),(1420,1031449123533430937),(1421,120960977666261),(1422,15369470115),(1423,119310501748832),(1424,77078245241767559389659290),(1425,12617851043),(1426,3416421),(1427,3088741),(1428,4501491969136185868300),(1429,257522661737870854670061740068),(1430,99135754568056224639754248),(1431,972882534752018585),(1432,3088727),(1433,1724945185656070217),(1434,9445881521099196866743),(1435,13134626772667739963428),(1436,8560320698775009566884),(1437,196271013724252),(1438,16712130759),(1439,229254684647444),(1440,25502122043),(1441,118761551593619),(1442,208915732930605),(1443,544992733878943776),(1444,8523368657784919367830),(1445,136905774383190),(1446,9445859000902036734078),(1447,1153058409308397769),(1448,299617156803705809000378769449),(1449,9187518999530573209753),(1450,1148518522240098454),(1451,12617883811),(1452,1062977070912282820),(1453,105014837387408),(1454,12550824068),(1455,136904768684215),(1457,1107991623756079254),(1458,574473698178451860764287623304),(1459,140200686117008),(1460,103366039773330),(1461,12617851026),(1462,89464347821972611783745544),(1463,1148553157460549782),(1464,75564800543957035869487248),(1465,14093884496543493054526),(1466,9445881521098324631742),(1467,140200551866512),(1468,84627943648315082530856985),(1469,545000430460338208),(1470,544971292731113504),(1471,1540228),(1472,1148524020133937302),(1473,15369388201),(1474,25502122035),(1475,1126004372998037658),(1476,12544200348022356475909),(1477,1062977070777532579),(1478,792346309020244724388410646569),(1479,968378385771675798),(1480,8707908163813708046537),(1481,1396185707433091094),(1482,549492486692315156),(1483,206716306792489),(1484,1720444882952634419),(1485,11585127269531094761514),(1486,1121506819476275264),(1487,95668317429913),(1488,25502408812),(1489,74357719596934553090203814),(1490,25993897523213369436422148),(1491,13134626775416653520932),(1492,31435650307131915578294289),(1493,8560248627436069265541),(1494,9482702941203526369427),(1495,3121463),(1496,1441221704109449264),(1497,77078097838949006170071184),(1498,25233973369),(1499,8560320698775009304709),(1500,1040457422299799716),(1501,97318457319582),(1502,10921089541962360733732),(1503,41376927457355189521493255825501921413),(1504,25301041260),(1505,38083524784860919274651664),(1506,38083487868852574695440400),(1507,12953542820),(1508,9076838516396282683542),(1509,4501491996075563024409),(1510,89464311009554755215458312),(1511,32644797613767974040444964),(1512,25502253155),(1513,14021128836867211173924),(1514,486424497843789872),(1515,8523427183136846692498),(1516,11437445230550093021225),(1517,1144031963566235676),(1518,9076766458802244731033),(1519,628941247846624910751009652919),(1520,114861087431616193937244196),(1521,1445673074249875476),(1522,8560320698774203957381),(1523,3088665),(1524,1531274456948449348),(1525,16624242828369326241873924),(1526,119859250946199),(1527,11437512782895236112425),(1528,71334187369106840803901597),(1529,1107989974220087459),(1530,1693419988264476745),(1531,226507516338249),(1532,8117490733721517818013),(1533,8707903660214080315556),(1534,1153058410315128985),(1535,10330505466592283009044),(1536,9445854497301805596873),(1537,84628386370159656615223316),(1538,140754200223897),(1539,1107986125592977447),(1540,968378385771675801),(1541,126034354072506568654004260),(1542,12544240881519320178708),(1543,126034354072502717410123781),(1544,102762421346442267177754644),(1545,10330613566177009647636),(1546,1121531562716373145),(1547,1121531560635736217),(1548,948297736983371661381382873161),(1549,13134568225872584286281),(1550,2924841),(1551,23386178475116391508501625372891050633044603117576),(1552,206716307046455),(1553,1441187619047448601),(1554,139650191532151),(1555,118209782268051),(1556,1337604827618082848),(1557,257511175503540295367609548808),(1558,257522660409556646080314417160),(1559,84628386424220445135052825),(1560,4464440864347859001376),(1561,125906699305133),(1562,125906699305129),(1563,31434469602905265302405128),(1564,4464580490782332067860),(1565,4464643549974282149924),(1566,4464580493529634439197),(1567,9076838520244908998825),(1568,170982179258472),(1569,52174673558427725714604732584797896727),(1570,2988714853098133372944),(1571,11843273600171703156777),(1572,1004422576154566802),(1573,108203214751036999385817126),(1574,9187509997279993208996),(1575,11437373172956055093273),(1576,9076761955202013356184),(1577,140204444491991),(1578,382851052262891545),(1579,4501491990579346907161),(1580,1107986123713830951),(1581,16624427273292065200537604),(1582,1531291499445788692),(1583,11843201542577665228825),(1584,1531277205324840980),(1585,3800475185030400983044),(1586,9187383881097264046233),(1587,102816283918493),(1588,135802236731549),(1589,267426484283635823224025587732),(1590,12953354397),(1591,118761551593636),(1592,104465886920854),(1593,8302007727799416422557),(1594,972894630655262884),(1595,1013427027637207197),(1596,1112510068736827588),(1597,2398292919958219440136),(1598,9372067521006631846080),(1599,12550774948),(1600,11946762386),(1601,208915397353501),(1602,208913719320605),(1603,2941225),(1604,139652339515511),(1605,139653413257335),(1607,9408965504506401276067),(1608,10330424393002091962376),(1609,12618253054838091432006),(1610,10330568524683177787400),(1611,8117414164280441512081),(1612,206716307046487),(1613,1720444884563509310),(1614,12618104424505784590406),(1615,8560194570494699421841),(1616,131403183644834),(1617,9076770979996205047831),(1618,67078330433628),(1619,8523817052),(1620,129207650459860),(1621,15301713965),(1622,12618104419007823659030),(1623,1531291499445788740),(1624,229254349103172),(1625,7969961814378463568008),(1626,140200551833744),(1627,77380661294717442215755945),(1628,1035937876733272169),(1629,106115691372688),(1630,9076653868811560542377),(1631,824246703007883400),(1632,77078097622773474673238160),(1633,1531274456680013844),(1634,1523835),(1635,465521978473616115633981989011),(1636,990909030104080517),(1637,117659958976631),(1638,8154447273364238590130),(1639,1067476271821963476),(1640,208923115077724),(1641,8523395679932774949014),(1642,25502408796),(1643,9445881518899972595902),(1644,29015916919841163728584720),(1645,38386973832963681820024854),(1646,940931146726656037728729505821),(1647,38387305910397901178519568),(1648,77380661362296176107815099),(1649,1693419988264460361),(1650,544994935519862876),(1651,465557790725608767029774573819428694540313),(1652,8670825501939333521581),(1653,972888031773327513),(1654,549489737779003412),(1655,77078245480485829981429950),(1656,9445881518899032973502),(1657,9408807852129016725648),(1658,9224227824150619988131),(1659,52177918776150750376049100243536674834),(1660,1693419988264230953),(1661,9076766462650871070867),(1662,4501550554418477015125),(1663,69827109421148),(1664,299617156803705807899793629220),(1665,125352446599209),(1666,89464348038150891455676424),(1667,32040076422541273759055902),(1668,1148548761762881719),(1669,1441187619047579689),(1670,8781695141208057897161),(1671,77380661308244735987212448),(1672,36876222463396003850133572),(1673,1711554781552222228),(1674,108203214782563847118823462),(1675,609138438938069845619039060134),(1676,1153058409308422345),(1677,12617793668),(1678,1481701871268839432),(1679,4095654622002202001424),(1680,1153058409375523017),(1681,1153058409308414153),(1682,2695465),(1683,1531274456545304595),(1684,124825391170226766032961571),(1685,10330613544186441506824),(1686,38387305919409498479771664),(1687,14093884496544365551703),(1688,1153058409174196425),(1689,108203214751036998446268454),(1690,886400735277397602011667947561),(1691,13208332683067693391913),(1692,3763460089245669244944),(1693,38387305919409498815537198),(1694,136904701575337),(1695,76775312972733532064891048),(1696,76775866397583089350754502),(1697,945853897755955137763760128054),(1698,12617965732),(1699,1121526065091354788),(1701,40878426391629576381728754039671455897),(1702,12544222866021097381913),(1703,1148554807130562720),(1704,616568496988352207100021350550),(1705,2810137),(1706,292183168932578180672694435848),(1707,1008892082800304153),(1708,1458213),(1709,89467262628228033266655257),(1710,107598382910851810972770345),(1711,14093884482798926438459),(1712,15975704583742106705928),(1713,15938455309578213556260),(1714,3911115112128210075664),(1715,11806208963692498034720),(1716,1783495275789672464),(1717,14647106626386340798468),(1718,140754200363191),(1719,9076653868811559428119),(1720,1535741218305245192),(1721,408356786708674301568382375699105685045252),(1722,777464732087661040797475020845),(1723,11806488200064876650521),(1724,74357461265932685575217304),(1725,1062976521022054601),(1726,25692699239097478362071048),(1727,136904701567177),(1728,1153058409375604951),(1729,136904701649097),(1730,1076460377775333538),(1731,208915732897821),(1732,136901479809087),(1733,9076843046387409870887),(1734,23958863980),(1736,562205623273948927328412147479558953918485),(1737,29016581061176261829951504),(1738,14093884496544901898271),(1739,616564265785070709825361739938),(1740,1531276106215890964),(1741,10330604558978157584404),(1742,14462679751585358856222),(1743,1441187618846269481),(1744,1441187618846138393),(1745,10921269685947455553572),(1746,13134550210374361522217),(1747,12986944727638082101280),(1748,1531270608053706772),(1749,118789506040538483139428372),(1750,12986944727639021322271),(1751,1540279),(1752,108203214755541697383677987),(1753,89464347903035205851840537),(1754,11806488200064876781609),(1755,1441205211435089949),(1756,13134568226422339739683),(1757,1765480877145907216),(1758,1107989974220161047),(1759,6937193208378928433816684970303570),(1760,12618117933655130808342),(1761,10330361344806667583505),(1762,1441205211435089945),(1763,983019296370716496260558503940),(1764,1148553157863202982),(1765,140200686051494),(1766,4501473983878291365929),(1767,11437512782895235981337),(1768,10920940892388331905032),(1769,11946795165),(1770,1441187619047464985),(1771,12282339485),(1772,15054074455645969932308),(1773,89464348029139843910148101),(1774,487326889899282490291595814244302061297734),(1775,14610114065644726239257),(1776,9445881489759759949984),(1777,1540269),(1778,6287839149721668752245907385352196),(1779,89464347821974261319671843),(1780,8052849504587070771455789512204306),(1781,1148542164492017842),(1782,9261373532570816012486),(1783,1062976521022021796),(1784,12013813892),(1785,11437445230550361497641),(1786,869298644414054428),(1787,95118830092434),(1788,106115556016156),(1789,10330613560679854186504),(1790,240188780772717486579109855257),(1791,77078097811945552831226054),(1792,1008910226822627356),(1793,12684861484),(1794,12683935772),(1795,761194658957279377),(1796,1441187617638129681),(1797,6490633543660498175476173768040473),(1798,10330397371404327723016),(1799,8560320693277451428004),(1800,32644797613767974040477737),(1801,12617810052),(1802,216057726263300),(1803,115457101795695841518247991),(1804,12953559068),(1805,26295833830209098598187012),(1806,32038231518424479794708496),(1807,1441221704109383721),(1808,6490685541978367998283194533355536),(1809,8782540868951955669640180626825224),(1810,3911101602428839280644),(1811,3726688208735562776580),(1812,135252212498582),(1813,8523265057399155925136),(1814,14093884494345342009395),(1815,10330361346456203501573),(1816,2941239),(1817,38387305919409498479984711),(1818,386576056485756745253679241136164585996292),(1819,12550774953),(1820,128654404575399),(1821,9224227824150619857043),(1822,3173164278886158188548),(1823,9445881521099733590183),(1824,1121518367436087494),(1825,1121531561642631337),(1826,1441205211435089951),(1827,1441205211435032607),(1828,102266796204086),(1829,1031441425877975186),(1830,120960776315059),(1831,7969961829224554422295),(1832,74961850316706110682103910),(1833,125908578640036),(1834,76775977064535082988667072),(1835,11843278096073809510408),(1836,140754200338601),(1837,2941271),(1838,84628386433217747979804692),(1839,292182262238213470250569220116),(1840,1153058410315129045),(1841,1693419988264460329),(1842,2810197),(1843,140754200354985),(1844,9445602264933595455646),(1845,761196308224721041),(1846,124825944802264998271008838),(1847,13134568224771864559652),(1848,103374594981762692249215001),(1849,972894631594893445),(1850,7969952822022146015365),(1851,9224480051571229081778),(1852,124825649627337670324174870),(1853,999917878962077719),(1855,990910679707459780),(1856,103367843581523604846321734),(1857,22971287808256118655918084),(1858,12617924645),(1859,572016530666479648),(1860,313097000292076250240241151360950155591720),(1861,240189082819596848264777154576),(1862,3984960646214729769033),(1863,6751994776918835347548),(1864,125908578640045),(1865,136903627710633),(1866,9372022455321329352862),(1867,9482702919763586662558),(1868,1585320401456832537),(1869,1044943426788049029),(1870,2398355970353002627080),(1872,141304291655745),(1873,1121531562716471497),(1874,1121531561441304745),(1875,117112081981509),(1876,314468809833462620075262853136),(1877,38387305887873854989656080),(1878,114861087431616193937244228),(1879,1153058410315161769),(1880,1153058409173934249),(1881,1153058408100192409),(1882,16624611794784794387357705),(1884,1148554808472903833),(1885,1441205211434917905),(1886,136904701681880),(1888,792313665255936879660489957424),(1889,33551602663468981058895918),(1891,1783634367836143713),(1892,25502113821),(1893,25502163035),(1894,135804183290052),(1895,972883632921452694),(1896,1121531562515169449),(1897,11611177117),(1898,140204444491929),(1899,4353868501142951616582),(1900,140204444418241),(1901,1121531562649264281),(1902,32039854998550446904426512),(1903,118788399289918011486683140),(1904,8782540881042911078844440020066329),(1905,8302007727798409789597),(1906,1769961385082691605),(1907,118787292336643255465852936),(1908,8191327264458147430423),(1909,103366957998189880329822233),(1910,314473646569911867457222787094),(1911,269901457261914398696541405188),(1912,1144037465621504158),(1913,9372067508911399936198),(1915,12618104419006816870422),(1916,860287595661549730),(1917,2576168106353008928520021565685768),(1918,12953395357),(1919,12986944728738130567193),(1920,9482639886412911648978),(1921,103669226418631031535222806),(1922,31435871731112846156939289),(1923,15369511069),(1924,136904298913985),(1925,4990007617582793537179848369430674),(1926,216061149192285),(1927,1121523865665339585),(1928,9187487473235683451049),(1929,314470321470415540719135735824),(1930,12617851045),(1931,1026922981165473850),(1932,136904835653801),(1933,1441205211434975257),(1934,136903963369685),(1935,25502244909),(1936,38083524784860919475978256),(1937,136904768676053),(1938,113945612425733335698423846),(1939,886458763938104537795170590761),(1940,7261949424761318277202483706642470),(1941,206716307038249),(1942,69823915659915026832359586),(1943,162181052350480),(1944,65289890285392778077814920),(1945,9445881521098727104687),(1946,13909331477518141374500),(1947,163285597864040),(1948,36574359943344680266416164),(1949,7140254967139149950700523096711237),(1950,968391031162069145),(1951,36574359961389869128499236),(1952,4464598511778850562084),(1953,25502244965),(1954,14021056779272367808532),(1955,7969952817076692615301),(1956,108312969625746),(1957,549492487161913373),(1958,7010587004609114628248),(1959,1531271707766267924),(1960,208915196026965),(1961,15237582615368918638651),(1962,3800443646087973494825),(1963,990909029500354713),(1964,120960574849171),(1965,84628386370172851560062996),(1966,1112518865903722660),(1967,210565000372269),(1968,16712130686),(1969,38386973832960382815485977),(1970,1532068),(1971,1343546),(1972,141303955857534),(1973,1540283),(1974,1532061),(1975,1540154),(1976,1286202),(1977,1837528578465243226),(1978,224307687759962),(1979,141303956119616),(1980,141303955308608),(1981,8560320691625230835845),(1982,12953510045),(1983,8707908163812835532953),(1984,1540265),(1985,549485889286545433),(1986,12550815901),(1987,14093884482798926389303),(1988,1148518522240098451),(1989,14093884496543895527471),(1990,9224480053770520772786),(1991,8560329682332482404521),(1992,11945738268),(1993,486442091438907417),(1994,1343635),(1995,12550742060),(1996,8412688192243150422148),(1997,208919894138988),(1998,14295916713),(1999,9445881489759759892637),(2000,36876074875927667019423789),(2001,12282339497),(2002,12282306604),(2004,1107986125593821343),(2005,115465033918153988346789950),(2006,107598235323386772274618404),(2007,32040260867454665727688722),(2008,99135754568056224505536520),(2009,127558718357668),(2010,8117409660680814092428),(2011,12986944727637813633041),(2013,1058471270181019780),(2014,27985281116),(2015,102762421346442267177754649),(2016,1121518917460353237),(2017,9076798002144061472947),(2018,1107991623756079270),(2019,1117008714118381652),(2020,1112512817314111641),(2021,3800421132487614603289),(2022,25502253139),(2023,95118829961348),(2024,1031443076219551945),(2025,12550742173),(2026,75566534542408513138040986),(2027,900812295256481924),(2028,945879886450987580949023612969),(2029,11946762373),(2030,118757524684833),(2031,118757523726359),(2032,8117409660681149743261),(2033,141303955062848),(2034,95118762942611),(2035,17114816570),(2036,572004987136352276),(2037,38387748641262868724432925),(2038,114852638791301385588817936),(2039,208914457829453),(2040,208913988067405),(2041,38387748641266717015130137),(2042,9371972910221762240575),(2043,25993897577256564964868112),(2044,100064081485887),(2045,8117414157133615865989),(2046,8117436690524915507333),(2047,8080529691580627828893),(2048,1878060424416108564),(2049,1153058409375604889),(2050,7379517314305567694857),(2051,201763470950416),(2052,10330361346455935041553),(2053,10330613552982870114321),(2054,14093884496544902397999),(2055,11437445230550092947478),(2056,4501460443938794315788),(2057,207266465488941),(2058,1031445275242553477),(2059,99135754568056224639950865),(2060,9482747950257939415094),(2061,9482639858369324580908),(2062,136903761911961),(2063,125357748199465),(2064,126459139391593),(2065,1720444883154165822),(2066,75263602228335191608819848),(2067,76775866388575338125205670),(2068,1396170314471628838),(2069,75263934305763912938946713),(2070,1121502422638190758),(2071,314473646569898379200141180978),(2072,7379161548077886939161),(2073,136354744041577),(2074,4685927894022879576109),(2075,3984933615818724737056),(2076,136904298930375),(2077,1121531562716471495),(2078,549505682241282089),(2079,11437512780695071825939),(2080,572016530666479664),(2081,32039854976030249945767966),(2082,262470491963639807555798409246),(2083,940863748706375150279445553192),(2084,28253823094),(2085,12617883817),(2086,69827109330973),(2087,1697912591366135881),(2088,8597173647378755453093),(2089,15089873537195483340830),(2090,11806353092075116109849),(2091,15369461933),(2092,32039854998554295396581406),(2093,11806353092076055748637),(2094,89464348038147043567673352),(2095,38387748641266717015072793),(2096,12618253054838561235014),(2097,208915397337179),(2098,124825317342716425280978979),(2099,117112149655684),(2100,125908377297061),(2101,8707709974639616819249),(2102,51509978297187238379037696593942937604),(2103,93696104699460626273296406),(2104,103367511472574634396368969),(2105,1031442526463361177),(2106,179772432990212),(2107,1441187618846335024),(2108,1121523315103834265),(2110,1585320401457225760),(2111,1031445275444158665),(2112,1121531562649362633),(2113,1121523315305275561),(2114,1044950023857815697),(2115,269902968825107387188026966044),(2116,7140274776597630169522229465055262),(2117,117659958960231),(2118,14362787959),(2119,126458199982199),(2120,14362271847),(2121,15436791927),(2122,4021840617514543185963),(2123,118761551593565),(2124,140204578652364),(2125,12214788199),(2126,139653413519479),(2128,100609542119447),(2129,10330460425648139870216),(2130,633902378359595182176460923042),(2131,109959283810345),(2132,990910679573143685),(2133,27918278760),(2134,1950141653927010312),(2135,10921269720586299711524),(2136,4686008976409901932569),(2137,9224480048271284650147),(2138,1053968221517553861),(2139,9224480046622352752787),(2140,631425288764845945698136006820),(2141,99135754550045674891190342),(2142,125357748330601),(2143,619044377104023640624369950889),(2144,9408947492308190380210),(2145,9408965512754617892927),(2146,136354878636151),(2147,9408947492308324499622),(2148,572007735915855940),(2149,27985436764),(2150,118761551708253),(2151,4095668132804037279793),(2152,68916741670855888258613417),(2153,123159329734831),(2154,126456052047991),(2155,5172633493308538213648956292317342),(2156,972888030967963793),(2157,905319193217540233),(2158,1153061708312854623),(2159,1153061699789250623),(2160,619044377030187124733630783666),(2161,963870387090677800),(2162,141304358969440),(2164,1144037465016688736),(2165,68916741670855888258465945),(2166,14362337399),(2167,17047404663),(2168,1008927827197329605),(2169,9408695264887715373203),(2170,1148518522240098457),(2171,1031443076219551877),(2172,8671001163216125796516),(2173,77380661366792628439670935),(2174,11611185298),(2176,7748194942241507995822901554790476),(2177,34894767854672817187231200924641290297292339093540),(2178,7896161319036190990376),(2180,900812295525097609),(2181,14056905430107817541668),(2182,1040456320439099538),(2183,5152227273378725239267321370091657),(2184,900812295524974729),(2185,60453338438700719104270486),(2186,1720480069539602519),(2188,572023681049174101),(2189,12986944728738600329247),(2191,21542936680),(2193,1441221706257014815),(2194,118789948762400101063368736),(2197,792338753787405065603863003177),(2198,1720444884563640382),(2200,12550856861),(2201,8264916016938707460137),(2203,12282306706),(2205,6490896006897984519865370287808574),(2206,1441187617906696224),(2208,628947897713490627246704836806),(2209,572010484829003805),(2210,5071211524843159262822411359510678),(2211,4203841572908173929498881587372563255813021728),(2212,29015916919841163728584713),(2215,6490608777303409500866889977659416),(2216,520009945263176621170682714665577571647512),(2217,314466089934700802862443790340),(2218,8006850782430895980628),(2219,8006589573652508475420),(2220,572023681049231452),(2221,1697926885017313342),(2223,11806353108571011948606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a645f906101d1 0x180c6e641e19256 0x281c502899f1603 0x419c7cc4b61930e) (w 0x35261118215191b 0x31f25b0c76116c1 0x38e0718737019e 0x47a6c7c73718f9)) (q (w 0x3a7e6408e7d81d6 0xcdc5c14eb7866e 0x33c75b80e29d7f 0x3b1648c87469d6f) (w 0x38a490c8211241 0x290c08e4ef5a26e 0x3bd47dcc0eb1f4f 0x3adc0288337019e))) (q (q (w 0x54c0ee4ef581c6 0x2f408e834d02fa 0x3bd4384913701d6 0x3adc0288337019e) (w 0x87c64640cf81c6 0x15c025834f0422 0x323619b8e9f01c7 0x1fa274fc0cf1451)) (q (w 0x3c7c3c18eb79e1a 0x3e64016850a9deb 0x1fae27487ea9e1b 0x41863f6830f0029) (w 0x39440088051c2a 0xcc45cc86dd0b6e 0x8e45ec900f1e4e 0x246456088f714ce)))) (q (q (q (w 0x2cda83dc925108a 0x26fc4d989b90842 0x19d448d907b164a 0xdc01e9152a0f7) (w 0xcbc1988b990dba 0x21145ec8f27179a 0x23d453388f71582 0x1084301862911d6)) (q (w 0x1d3c4ff8a1d137e 0xd4283dc67520f6 0xecc4d6509f955e 0x44644d950e78772) (w 0x2b047ec50ff937e 0x1c3c05e4fd994ce 0x43c2883c1351c76 0x5940ae802f0ade))) (q (q (w 0x10a431450f180e6 0x1e543b48d1ea22f 0x161c53b4d1f879e 0x273c4d4876d1a16) (w 0x40d288ec39d074e 0x1bdc88151218612 0xf5c31485850af6 0x21ec5608b251816)) (q (w 0xc2410483ff10f2 0x295a2bdc67b0842 0x16161af836101be 0x2a8a4f1c08f13c5) (w 0x365c331800903e2 0x30648114aa38c22 0x4492605c5b30b0e 0x192c0d98dbb0db2))))) (q (q (q (q (w 0x208441188dd202e 0x19d474088c5117e 0xf2c2d98239089a 0x41843e241b38792) (w 0x1b740728801100a 0x3c9c197833102ee 0x8e45ec8fd9201e 0x231647b8a670772)) (q (w 0x18a2740cd0b1c01 0x40a41c7506183fe 0x8e43398fd9201e 0x36121c7c8f714ce) (w 0x3616331865d03e2 0x32e4511867513e1 0x41d683a8450a207 0x271c092832d06f5))) (q (q (w 0x13a407687eb017a 0x88c10a800d067a 0x342c4ce83a706a6 0x24944348a530ec2) (w 0x279433e874f1232 0x1fae2aa91191366 0x44962d98761079d 0x14f488c89b313ea)) (q (w 0x15ec4d447eb8fd6 0x8a41118a1d20f6 0xd340ff89ff156e 0x4042aa89f10a22) (w 0x6e44ff911d06a6 0x6e674f87eb13fe 0x6e42aacf6d21cd 0x44644ea41b99d3e)))) (q (q (q (w 0x6e60dc857b93c2 0x6e44c291191321 0x26cc36889b48373 0x19fc55147eb8a7e) (w 0x8a45024aa38e66 0xd4c19d800d09e6 0x342a83dcac9069a 0x267c88ec93714a6)) (q (w 0x161c83d83a70f06 0x41ee4fa89e70ec2 0x37da893c3b90da2 0x44a61a683530676) (w 0x342c4ce83a71bc5 0x449c811894514a6 0x14fc3f583b920f6 0x10844ed47eb8aa6))) (q (q (w 0x27745288aa309ee 0x30648a881b311be 0x16cc3b085871816 0x27544eb89d309aa) (w 0x3a7c08087eb135e 0x40742a9853f028a 0xee460541b38372 0x26144c389830fd7)) (q (w 0x3a7c0d9898112fa 0x6ce0dc85530a7e 0x342c4d08e811bc5 0x28543a5892514a6) (w 0x26dc4c483b9028a 0x6e60d989d91d3e 0x8a44d09121141d 0xd3419d800d0446)))))) (q (q (q (q (q (w 0x2842605cac906a6 0x299c5078bd91546 0x272c43c9035065a 0x38041ce8e810612) (w 0x6e42a9901d1816 0x26dc4c489d90772 0x6ce0a28e9f0366 0x14320dcc02b088d)) (q (w 0x1bdc79a4c19a16a 0x347c0d891469d03 0x3db44d64f35846a 0x26d44d8867d0306) (w 0x1524299854b137e 0x41ee2998a088307 0xee4893d15b0e95 0x2ec41878feca25f))) (q (q (w 0x44bc513513597de 0x60e2a5818320f6 0x25f44c89125130d 0x14cc74f8183224b) (w 0x270a0c1c1b30a96 0x2b0481183c31eda 0x274c33e874f1232 0x26bc4c089e113ae)) (q (w 0x14cc2a58e9f0306 0x302a0c1c1b30a92 0x294c68589a1074e 0xee433e874f124a) (w 0x26244ec8a1513d2 0x152c2a48183136e 0x1e420c1ce9f0366 0x294c89d41b3995e)))) (q (q (q (w 0x43fa605c74b124a 0x3352605cc0b0772 0xee40d490ff94f6 0x27fc4df89770b12) (w 0x302e0c18e9f1816 0x25a2829c19d20a5 0x258c8ab896d0fd6 0x6a42c490fe8fd7)) (q (w 0x44bc7f589f4a25f 0x44e68a189b4a25f 0x1fac89c83b9225d 0x302c3a2853f0aa6) (w 0x275a3f5c1831d3e 0x27542bd853f0da2 0x694202457b8fd6 0x83c50a47eb861e))) (q (q (w 0x15ec0c1896f13ee 0x46c19787c89817 0x30c5338a530b0a 0x65449589370196) (w 0x43fc66a8fe9034a 0x26dc1dc89f70b22 0x302c29f8a031312 0x3a7c2bd89d912de)) (q (w 0x3cd41af457b8306 0x2e643ca87690ed6 0x2b0451b8fab16e6 0x240448c8a67117e) (w 0x25a41dc85b3172e 0x258c8ab895f12da 0x1dae4728a808b0b 0x26c42d98b971246))))) (q (q (q (q (w 0x24060d489bf136a 0xee47f5904d1415 0x15242a585851202 0x60c2bd84ef0a66) (w 0x14cc74f91251d3e 0x27822c2c57b0a96 0x60c2c28967209a 0x347a2c2c57b0a96)) (q (w 0x1e54070835f05ce 0x22fc5338a351732 0xee448c838f1582 0x3864db867d0e9e) (w 0x329c1ff84a1219d 0x16e43b08ba10f22 0x294c53987eb01c2 0x249448d8ac1071e))) (q (q (w 0xee433e874f1232 0x25bc50a8a0313d2 0x16144db898913b2 0x15ec2a585330a92) (w 0x3f0a070ce9f0306 0x1b5c68b41838e16 0x1bec5cc87910b56 0x1cfc1ae8361045a)) (q (w 0x1616173835e8af7 0x15ea3f5c22306a1 0x299c22a8cd301a6 0x44644fe457b9582) (w 0x276610591169203 0x24fa480c901144d 0x29d46c34a35a092 0x1ec42d8310946f)))) (q (q (q (w 0xb7c716835e8623 0x8e44944c0b85b6 0x345611c8d1499a7 0x192c542844b1cf5) (w 0x24f268bc2390ce6 0x161c64d8d1fa196 0x155674f85551c5b 0x26d473dc73518f9)) (q (w 0x155474f85b31e6b 0x3a7c4d9896301c2 0x3f5424845559202 0x2a8a7d5c347026a) (w 0x2a646854fc388ae 0x24a455287929533 0xee47164aa58eda 0x3d545a54e2d8aaa))) (q (q (w 0x161c7b689cf18fa 0x24040708e2d0b66 0x44d44fc4e2d8aaa 0xe9c4e788932246) (w 0x29cc685899d1eda 0x251449e8a5310ce 0x39ec4fa4fd58772 0x3847168fd52046)) (q (w 0x25d42aa83b91202 0x3843688f348aab 0x61c09f4e2d9d3e 0x3a7c71689b2830f) (w 0x28dc2004e2d9202 0x6a471683b9146f 0x136407245558aaa 0x39ec8824e2d89aa))))))) (q (q (q (q (q (q (w 0x277c2aa890101c2 0x14242bc8ca68aab 0x329c8af83ce9203 0x1d841dc892514a6) (w 0x3cd62708900879f 0x28da7ead0a70e91 0x3cd45134a378352 0xd847278c9a9e6b)) (q (w 0x3cd27f4ca671582 0x1f4279ac55501c2 0x1b7c451890d097a 0x2abc2728900897b) (w 0x439c1ce833906a2 0x139448785089203 0x265410a8223001a 0xd4448089b9168a))) (q (q (w 0xeac8738339073a 0x258c5608a732046 0x1d2c7a589191236 0x24064da87610b66) (w 0x3eaa487c3cf1769 0x24027d5c4910ef2 0x3a7c79a8a27121e 0x2e42487c55501c2)) (q (w 0x328c8074f358d16 0xe42651ca671fb2 0x2e320c3c38b030e 0x2a9453385b310f2) (w 0x2e36196823917b2 0x341c5843f1139 0x1c5c38784e309ca 0x26e244ec31d073e)))) (q (q (q (w 0x26541878e911fda 0x342c1ff91231c3e 0x251449e8a5314e6 0x3db48738e7b1a86) (w 0x39ec48751058ec2 0x425c3bf511781c2 0xe1416686b9005a 0x124414c8391165e)) (q (w 0x2274006843f00e6 0x1c5c38784e309ca 0x31f2166c31d073e 0x2e344d2843f8e66) (w 0x1c2c63e4b2f8772 0x273c59783a7069a 0xee488b8d0b1eda 0x243c74f8555220a))) (q (q (w 0x2d2c63e4b2f81c2 0x3db44e7832d17b2 0x21e45338ac12046 0x3a7c88283b9165e) (w 0x2cbe2aa890f01c2 0x10025a5d12b1ed5 0x273c4338b931fbe 0x25b48118b4b128a)) (q (w 0x25b25a5c3b91b6e 0x21e45609023146e 0x26f41dc8e7b1696 0x243c0708e9f165e) (w 0x2cbe4958782921f 0x263a5a5c70918f9 0x15e466a490f921e 0x246c5398509171b))))) (q (q (q (q (w 0x3f7e4f084e10e96 0xb3484f802d1629 0x142471d83510716 0x245c287839d0672) (w 0xeac1e185791386 0x29cc472902322a2 0x246448d89231582 0x3f7c4eb85b30e96)) (q (w 0x38408081450ec2 0x243c4f089af0aaa 0x393c3c942cd9d3e 0x3f7e5398d86962b) (w 0x41344b351059236 0xb3648789e1059a 0x3ca633a844d1e51 0x3904293818d1de1))) (q (q (w 0x3c74285843708b2 0x37344cc4ef18e6a 0x44965c28bd8a22f 0x3f644a2892b10ce) (w 0x146a895c5b32046 0x15bc09d80d31e06 0xf0c4e18f6d0b4e 0x16cc2bc82392256)) (q (w 0x20b44118f288277 0x4ea781c9431282 0x274c0068675089a 0x10dc729821713ae) (w 0x3a7c4d790f71de2 0x2d2c2858509095a 0xe6c88b413b93ba 0x3db419c85a7199a)))) (q (q (q (w 0x1d841d583c31386 0x31f40ff8ae09de3 0x408c49e8b250c52 0x180c73d89d71de2) (w 0x106c09d89db0cde 0x2d2c284850b095a 0x3a7c4d780e113ba 0x243c2aa82cd1302)) (q (w 0x38607082cd087e 0x24941c788451189 0xee43398f2b1232 0xafc45485a48277) (w 0x5760ae816100ea 0xd32070c0e11425 0x242215fc3390736 0x13a4076811f00ae))) (q (q (w 0x15561228662859b 0x334173801f0365 0x200440287fb0fda 0x1fb2066c0af01ca) (w 0x38b43c8880505ce 0x33606684f90df2 0x6c420280930bc5 0x16962db911a8367)) (q (w 0x3361af80cd06c1 0x42123fdc4d30a41 0x134403f80a916ca 0x22a61078a268153) (w 0x23bc45b8e6f09ed 0x318400f84f6921f 0x3343f487011c2a 0x299c5d881b305be)))))) (q (q (q (q (q (w 0x2b043c8893714a6 0x22dc1dc87611256 0x24d447285a51262 0x24c2066c58719aa) (w 0x1b4406641b3921e 0x277c08089bd1152 0x14fc73d45a59d3e 0x3a7c36889b51153)) (q (w 0xee451b80cc921f 0x40448786d1019b 0x22a44eb490f8b4a 0x16962d2890f0da2) (w 0x39621e7c3cf0e95 0x2d144fc890f8f7a 0x3fac4b583a7133a 0x408c49e8a731f02))) (q (q (w 0xf3c4ff88a913ea 0x3a7c4d983b901c2 0x2a22d2c5a513aa 0x1a4463284810862) (w 0x3b455a40a980ae 0x48c08e804b01c6 0xd3c10f90d09153 0x2d9664084e51697)) (q (w 0x116413b8655008d 0x340788e7303ba 0xcec0c185250752 0xb34640870b0672) (w 0x3e040ad85a70ad2 0x142c28488a9095a 0x10d2023c53309c2 0x19dc4dc8183843e)))) (q (q (q (w 0x2e8464c86b90cd2 0x2ccc5398abd1376 0x439c6a1893d127e 0x16cc7a589631eda) (w 0x26fc4da89b10ec2 0x7742a4890083bb 0x35d45d041dd937e 0x21b4539832d07fe)) (q (w 0x24f44e789a914a6 0x408c7b683a7128a 0xf3c8aa8f8112ee 0x9de27783b9146e) (w 0x347a166cf9d0a11 0x282c7ce9023219a 0x394a1e7c3b9079e 0x9dc1e74435843e))) (q (q (w 0x56c09141dd83ba 0x2c2402b86910bea 0xf3e3de8a7084ef 0xd345a582770a11) (w 0xf3c385870904ef 0x7742a5907908b6 0x16940708e9f008e 0x19dc0c189da83bb)) (q (w 0x2e8464c86b90cd2 0x2ccc5398abd13ba 0x32620c1c93d127e 0x276c4988677157a) (w 0xd3c4b3821f1b0e 0xf0c4e183391eda 0x27844e981832046 0x38a0c1c54b0a92))))) (q (q (q (q (w 0x644091804b156e 0x15e42d9876115a2 0x11c4eb81830a12 0x16940ee89af1f3a) (w 0x2efa023c0e11d3e 0xd3a071c0090d1a 0x11c50941838e2a 0x7763618e86808f)) (q (w 0x2df21e7c88f08a1 0xf3c65645a5861a 0x1a1c30c8554879f 0x10dc3208c748aab) (w 0x10dc3208bb88beb 0x11e0238a288cab 0x391c78f90451d81 0x1dec3bc8c189153))) (q (q (w 0x392c45849018e1e 0x391c8218ec09667 0x126c250862c9763 0x30663098634977f) (w 0x4b263ac69116bd 0x2a1a68fc4d709b2 0xcc0894d4389b2 0x38b62c890fe9aeb)) (q (w 0x4112046c08d0221 0xb943234e4b9e3e 0x39be34d88a28c8f 0x6c24f83091c69) (w 0x101c2008e1f1c12 0x294443e815109fe 0x31c405880d103a 0x3a7e184892e9cf7)))) (q (q (q (w 0x3792741c0111d05 0x294462e4ef19c2a 0xd7457a82669fd7 0x304084810314ae) (w 0x2f8c20241098192 0x32b46a9810e880b 0x354e14082b297c7 0x1dfa821c7610acd)) (q (w 0x9ba0d9c4210366 0x253a822c03f0cfa 0x2562842c94b1c6e 0x3246ba50cd808e) (w 0x2a865508b989aeb 0x3bb616d82df1dd9 0x1e241fc90432199 0x1e0c53a8f1aa087))) (q (q (w 0x161c86588dea1a3 0x1cd429d8c7ca197 0x445e07b800c98fb 0x273c88dc2bf134d) (w 0xada897c3b32257 0x34ec74186bf050e 0x32477280430976 0x39c6098111018e)) (q (w 0x35a43f487df1006 0x22dc78d8d270612 0x24c452987db10aa 0x1d848978783126e) (w 0x178c1de83bb0772 0x3bfc2d98587035e 0x10c04990d08087 0x1d840d790cb0bc6)))))))) (q (q (q (q (q (q (q (w 0xfe486690430b0e 0xe744ba40438f12 0xa1e1cd8c3281cf 0x1b4406688351299) (w 0x7fc3c483f9008e 0xecc7b340cd8086 0xcdc6ac48038ace 0x200e3b088029827)) (q (w 0x3326b4c3b3139d 0x10e02181ff1006 0x284a066c32d139d 0x85c5c540438086) (w 0x1a942b188189007 0x326c3c88e090162 0x2fbc6e78b9b06f6 0x21a45608a531726))) (q (q (w 0x1d84495893714ce 0x310c5c94819865a 0x21e45c5ca6710d2 0x299c11889289d07) (w 0x1e4240cc92b1032 0x299c56089291b16 0x3d9e0d587e89b17 0x410e51e90fd12f5)) (q (w 0x4ba865c39b134d 0x30fa097c56509b2 0xb481245658e82 0x357261fc22b0d2a) (w 0x257a812c6030cde 0x2642866c97f073a 0x396c32550d1947a 0x13ea72dc44d195a)))) (q (q (q (w 0x16043c144fb8cda 0x420c81c889aa26b 0x3e3c571489b8d0e 0x40e43329027175a) (w 0x1a1c39b90830a6e 0x13548384bad8496 0x409e069811c9f1f 0x47441a80eb155d)) (q (w 0x221289cc5510392 0x864769513b8b1e 0x3402e8cbea27f 0xe9c1118215192e) (w 0x25dc4d481c91da6 0x32fe3608cde992f 0x27ca8a3ce0506a5 0xdb28a5c3370a72))) (q (q (w 0x3403f824d221e 0x48c075802500ba 0x154419b81c9023a 0x2a32887c8350e6e) (w 0x10848a6c5910fa6 0x443c8a8ca1b12ea 0x1d843c48a0909aa 0x11742a88b5f0d2a)) (q (w 0x15444f983f90086 0x442a8a9c3370086 0x442e5a286c30412 0x453464b857914f1) (w 0x282a53cc45d09aa 0x19ec8858a792296 0x454c4c88a1d0842 0x288253cc7610086))))) (q (q (q (q (w 0x10c2a88c979d7a 0x288253cca79144e 0x455e2a891539a7a 0xd4c1ce8e951745) (w 0x1d848a68977221a 0x282c26a878907f2 0xdc47d480eb147a 0x1d04125842106da)) (q (w 0xcdc8ab8a23143a 0x15447684e95a296 0x115c74a8e510e6e 0x11740218a792296) (w 0x48c07790da94f3 0x153e2a78a89023a 0x1d6a728c5511d79 0x163c66f4e958d2a))) (q (q (w 0x34cc62c8a86a21b 0x48a62cc8f70c06 0x23bc60d514b80a2 0x45365a286c31262) (w 0x2b8610f8ae11da1 0x2cf422451578aa2 0x1a4472180570e16 0x95e12b8e9a8893)) (q (w 0x48a74dc1c90245 0x934544822b004a 0x29cc546515b849e 0x10ee21d8974a2bb) (w 0x2f28afce3b21a1 0x358a05ec0f50262 0x19410680350046 0x1962a889588047)))) (q (q (q (w 0x269a098c7371d2a 0x180c6e68d63a1fa 0x20d451087611436 0x1fc7d380eb2042) (w 0xcdc39b89590a9e 0x263c02181310a9a 0x3489c8a2a9f4f 0xfe44ac8a2b8e6e)) (q (w 0x89410b8daf0086 0x3e9e41a8fa70452 0x2a3287ec5a102c9 0x44c44b8513994ea) (w 0xa1c8988960a2c3 0x2c3a143c33f22c2 0xe6c6d751618a9a 0x40845808a1aa2c7))) (q (q (w 0x2a348988974a2cb 0x19d401f8d61126e 0xc248b288cf13de 0x38b28b1d163134e) (w 0x19d46ad4e2d8342 0x21f4467884113de 0x269c1848d0b22ca 0xecc71689751bae)) (q (w 0x10c3b09163139e 0x31ea467ca211f4e 0x4327d3c1ab0076 0x233c4c748119022) (w 0x34d428988c4919f 0x23dc7ec8841201e 0xee443c887d14ce 0x10040b6914e8a27)))))) (q (q (q (q (q (w 0x447454648c59c3e 0x3db415f8975134e 0x447643c88c49a6b 0x24a47aa8a670b22) (w 0x175c69a89cf154a 0x8e41dc87610086 0x2e840b3881a9a6b 0x215c14588790ec2)) (q (w 0x217c533858f0b02 0x24a47aa832d1032 0x180c7028f6b139e 0x8e43b08a1b22ca) (w 0xee45108d351c5a 0xde484a8ba08517 0x29cc43c8d0b0ec2 0x299c2c7858110ae))) (q (q (w 0x24a47aa832d10be 0xa2c30f8f6d139e 0x8e469a8e2d12ea 0x233c51089bd0772) (w 0x2b2482183528517 0x263a467c97b074e 0x16847d5428b8516 0x1dec7d54d358b32)) (q (w 0x58403a806f16e2 0x3409a8d351f6a 0xd961b28c7f0446 0x111269ac03f04d9) (w 0x1ccc75e91612072 0x40e66eb8970888b 0xde484ac1e7047d 0x24a412d862ca29f)))) (q (q (q (w 0x24ac4988a6711de 0x96e3b0878117aa 0x1e4464d85631145 0x21a45608bef06f6) (w 0x458e196876114ce 0x3b4c56480251f9d 0x2a344ba8e051d36 0x1b0435d91631256)) (q (w 0xecc53c89bd04b6 0x442c4d382bf139e 0x286c33489ef0842 0x1d14728875b1b06) (w 0x15443b087330c7a 0x231464d425b8086 0x24ac49b8ac114a6 0x263c12d8958857f))) (q (q (w 0x164473d8b7884b7 0x269c6eb89750342 0x27bc80f84212216 0x13bc2228d831436) (w 0x1a843154a798f12 0x2434214820b0dbe 0x1f443f48ef10f22 0xc1c5338ac111de)) (q (w 0x24ac49881990356 0x1d843c08e872082 0xe741b24b798772 0x387c70543658672) (w 0x458c3c188790b02 0x269c1b289cf1032 0x2de465586c10d76 0x25d43b080431436))))) (q (q (q (q (w 0x26f422283b91c5a 0x10c3c484ef14f2 0xa2c4c7825b0c7a 0xa2e0cc8dde84b7) (w 0x2a3240cc16d19b1 0x20460d080c71022 0x3b9a5bcc22318fd 0x38246e887e91c36)) (q (w 0x234452987db108a 0x3dd266cc8450612 0x1aec2df4ddf8f9e 0x1a6c8864e0b8d82) (w 0x326c3c88f8b011e 0xffc2008ba119aa 0x2a7c5298a73127e 0x1d8477588c91182))) (q (q (w 0xcbc11f4e7b8772 0x299c41b8c4f06ba 0x3bb4186892b0f96 0xee43b09035168a) (w 0x1cdc5fe423f81ba 0x3f0c29b8afc97fb 0x28848a689a69d37 0x19469e89ef1436)) (q (w 0x11244ac40659c6e 0x19627780650a9a 0x6547c5831107fd 0x43fc5608a53034a) (w 0x8bc2c8892b126e 0x269c10c8ed312ea 0x34f44f78a21229a 0x286c4ac85510892)))) (q (q (q (w 0x1944e7876d0766 0x96c12c804309de 0x32b4321879080cb 0x26f406e83b906ba) (w 0x15347498c751412 0x96c021914d13de 0x66411f46438ec2 0x26f429b8e871412)) (q (w 0x190c510889b1a7a 0x24ac53388bf1582 0x38dc4d38b451956 0x96c12c80430f12) (w 0x2b043214eeb9436 0x2d144958a67117e 0x3bb67028f808c87 0x26f429b823f1411))) (q (q (w 0x294c44d8d3d1b42 0x2d1432189371442 0x273c1d98e2d1dda 0x1e240328a1b1dd6) (w 0x19612d82590086 0x31d211fc1991ecd 0x2eb473346438a9a 0x22fc6498c58975b)) (q (w 0x418441a4c59889a 0x1cdc3018c5911d6 0x3462649c4d50842 0x455c4ac4d3d8a9a) (w 0x96c03280431dd7 0x1cd429b875a9de3 0x19475f825a9ecf 0x16c0c1804e9eeb))))))) (q (q (q (q (q (q (w 0x26f2027c68d043e 0x3bc47ba8a091cf6 0x19434680431ece 0x2c1c41a405b84b6) (w 0x258a583c61f0c86 0x87c8b08f8318d2 0xee487389b10ec2 0x2ebc5c94c69960e)) (q (w 0x1ae44e78ba1175f 0x45844ba8f5d1eda 0x26f44f78e2d01ba 0x1943468043043e) (w 0x282426a8c6904b6 0x19402d8b071dd6 0x10c7b3804304b6 0x16e12d80650d1a))) (q (q (w 0x13bc3c484451441 0x16e02d80650086 0x1964d38dd712e9 0x263c5139165041e) (w 0x96e02d87610c7a 0x26f2222c74317b9 0x16c4c78a270276 0x1604710425b84b6)) (q (w 0x329c7048f430d82 0x1dfa583c761207a 0x2c1a5eec58f0d82 0x2b045298a731f16) (w 0x1d2448c89251236 0x1d844c78a271436 0x96c31e902100b6 0x273c6da89a684b7)))) (q (q (q (w 0x2a344ba8f6d1bae 0x249448d8a5314e6 0x289c09d8f2b137a 0x4ee02d8761131e) (w 0x16047558d0b0d91 0x40f47048cd50942 0x29cc4928a530ec2 0x35a2583cf2b1236)) (q (w 0x1a6c4d3879106ca 0x2b0481e8b070d7e 0x3cac107891912ea 0x10c3b0898f144e) (w 0x96c09d861f00b6 0x96e6b781108277 0x88c03982d30921 0x3db4107897485a7))) (q (q (w 0xafa583c3b3139e 0x289c02185d7041e 0x23143c942bf80b6 0x24644928ac114a6) (w 0x175c15f8a8d0e96 0x263c58387610086 0x269a15fc05b144e 0x273c35f88c586ca)) (q (w 0x1e42634c3b31d56 0x163c2c08c691cde 0x38246538e1f1742 0x246c5608a5314e6) (w 0x1d2c4ba8919124a 0x263c51382bf041e 0x4ec02d80430ec2 0x83e2d08bf88277))))) (q (q (q (q (w 0x2ba215fc0d31959 0x25d25fccd9b1b32 0x2c1c5134c699eda 0x23c1884b0780b6) (w 0x10042de82df1c96 0x294c64d879107fe 0x1d2c48c89251582 0x33542c0858f0ec2)) (q (w 0xffc16f88da9ad3 0x294c02185d71ad2 0x1e4448d8a73124a 0x1d2c3b089191582) (w 0x289c09d8259160e 0x38541b0404380b6 0x6960d284068277 0x13f246dc7411445))) (q (q (w 0xbd412844fd8dfa 0x6e625881b884a3 0x2bba17ac7b92005 0xcec41c44b18746) (w 0x2c1e59e903a9073 0x335a6b4c739218d 0x1cf45b74cd78e72 0x35be12c910296df)) (q (w 0x39aa2aac7330aa9 0x1cf42734d9983a2 0x366e1cf8faa89cf 0x39ca625c72b1895) (w 0x1cac7c74e218a92 0x2f61a180bc9cd7 0x30ea27dc72b09f5 0x1d045d94c3b8e3e)))) (q (q (q (w 0x35e61a08d789767 0x34521a3c347220d 0x1c7488c4d158cde 0x1e7e3a1879e9cdf) (w 0x42fa73dc31d1fc1 0xe7c6634eeb8e82 0x3bc61a09144998f 0x2a92781c72b1e05)) (q (w 0x1cac72d4aa58786 0x11262a984489cb7 0x2d426aac0db1aa9 0x1c948174b518cde) (w 0x3ca63958f289ebb 0x444a76bc57d1dad 0x1c9c1c74f758316 0x8e2128022871f))) (q (q (w 0x15ea381c72f0e05 0x19ec770457b8e52 0x3a2686a8e889dc3 0x177261fcc3f0d25) (w 0x1d046bc45dd8e4e 0x330639e8cc09af3 0x38a68ac72d1a29 0x1ca455240e38442)) (q (w 0x2a9638f8b508443 0x2caa5a8c6771a01 0x1da47ae4b2b8cda 0x8e06280229a03) (w 0x352268bc72d1a2d 0xc147254d49844a 0xffc04788189ebb 0x135c3fb48198802)))))) (q (q (q (q (q (w 0x5bc5cc83608fef 0x5be5608a6702e6 0x1cfc30890b7155d 0x1db48a789289f07) (w 0x1ef47334f8f865a 0x39443de489b9136 0x2d4c8414e5195b2 0x3496692846696a7)) (q (w 0x2f224e8c0bb13a1 0x16c5134bc98e82 0x3f3e36086249f57 0x2f641108a672239) (w 0x36d27f0c32d0472 0x2432623c32d188e 0x1a947c786df1076 0x24a45cd879105ce))) (q (q (w 0xcb453388691582 0x282429f89f29077 0x1c9c4de833712b2 0x3e0a7c7cfab0e52) (w 0xd3c1a683f50706 0x13cc50e43f59eea 0x27c44c8824f07ea 0x2f24714836f142a)) (q (w 0x27b429c853d066e 0x21d451189bf01e6 0x1c943948f8f12b6 0xfe47d5871b0dde) (w 0x1c7402143f58f12 0x1c6e114834e8087 0x18f43b0825922c9 0x3403f8fb893e3)))) (q (q (q (w 0x4c411182150a9e 0x289c4d38545106a 0x27c419b83f513fa 0x1c94023863d04b2) (w 0x4c64ac878907f2 0x4c41a68d4b069d 0x18f412c833707f2 0x289a2a7c14512b2)) (q (w 0x289a2a7c54f0e6e 0x85c11282291456 0xcdc098834d069e 0x2564023863d04b2) (w 0x4c63c483f90e4a 0x1cdc4ff8fc912ed 0x11c1fa854f0262 0x1e241fc872512b2))) (q (q (w 0x153e3378b008263 0x2abc075846f1cf9 0x18a4478878288df 0x206a4f8c66f0c06) (w 0xca435b481b8942 0x2b0487787909457 0x40ac2bc87831256 0x1b5c54481230146)) (q (w 0xeac1f280830baa 0xea41b68fa90cce 0x115c38984e322b6 0x360c8878f0d1a92) (w 0x9643c483f91442 0x27cc1a7834d0ec2 0x289c4fe83370aa2 0xf964ac813107ea))))) (q (q (q (q (w 0x2ff47288ad513f5 0x1514237834e8bab 0xfe41f285d513fe 0x4c419b83f50f12) (w 0x14fc8aa43e592b2 0x14cc4f6446f8eb2 0x1c9c23789ff10ea 0xfe41f280e10f7a)) (q (w 0x256412c83f50f12 0xf9439b88da87cb 0x32344c741318262 0x256409889fd0a96) (w 0x21d406743e587ea 0x264464685330a8a 0x4c44ac83e513fe 0x33e1fa878907f2))) (q (q (w 0x3dec1a78f951569 0x27f2098c21f0d1a 0x215c1bd43e587ea 0xcb47f0885f028e) (w 0x273c20089291eaa 0x286c88d85130472 0x33c8109165137a 0x1c9431e876104b2)) (q (w 0x34c018826687eb 0x21041a7900f03fe 0x21e443e833914ce 0xc2462383ff139e) (w 0x3a444d340318472 0x3fe41fa89bd0062 0x25641f2854b019e 0xfd601381228063)))) (q (q (q (w 0xfd2237cd49069d 0x14242858f990be2 0x44844d3846f0e2e 0x286c3998d8314e2) (w 0xfd62a58ff91442 0xc41fa8e511441 0x33c3c483f90bae 0x322a018c95907ca)) (q (w 0xc407083f5887e 0x152c067878907f2 0xc612c895907ca 0x38602b804b1f31) (w 0x1c2c3848b3d04ed 0x17c409142778a96 0x2d9438b850901c2 0x2b8413b8a711d4a))) (q (q (w 0x9de2a583f9131e 0xfe413b83f5008d 0xf94018854b0f12 0x2ba2018c959019e) (w 0x9de36080cf8abe 0x3fb2018c031144d 0x29cc75d8e471c3e 0xf964a2893d14a6)) (q (w 0xfd62d1859b1b35 0x7f435b82fd04a9 0x23b475d41fd8536 0x3b5c36c8eab202e) (w 0x177212ac44d11f6 0x23ec12a86d90b16 0x9561dd8675089a 0xa6e184830f1c39))))))))) (q (q (q (q (q (q (q (q (w 0x1de43bd90b50a0d 0xc3c0d245138e1e 0x1756221850e834b 0x26f22eec05b13f9) (w 0x27f44c78a2114f2 0x17c62ee87250e52 0x26f44d38dd722a1 0x236e2f8803090eb)) (q (w 0x1c94876853722a5 0x21d246dc8db0bba 0x1bcc394901f1b9a 0x263c4f786ef0de2) (w 0x21d64fe805b1436 0x3bea3ddc6c30f75 0x382a476c3b901ba 0x3a1c61b87910b5e))) (q (q (w 0x6bc3b083e51fe6 0x16bc6ef4a798772 0x3a747f98e8701aa 0x284a544c3b9035e) (w 0x226c4d94ae1a162 0x1c943948ae113f6 0xc43c483f90bba 0x35aa43ac87511b6)) (q (w 0x312c08d81110466 0x24dc47b8a530fb6 0x27c466a84251256 0x46e0d0803f0ec2) (w 0x1b6466f8eab1935 0x1c9447b8ac10c8a 0x9ac1198e1a9137 0x202441e8e2f0222)))) (q (q (q (w 0x46c2c185931136 0x68461b8307061e 0x113401f866f0c06 0x157c26d85148237) (w 0x3b243608eaa9137 0x29cc31389f19e86 0x3a74187880b164a 0x19bc0d08c370222)) (q (w 0x150c74a4ae1807e 0x2c0639b863d04b2 0x280c0698d89146d 0x25b2570c11b15c2) (w 0x3fca5fecb611bae 0x1c9412a8c478b66 0x35267008dae84ab 0x1b642c5830f1d55))) (q (q (w 0x3b5c61b8ff315a2 0x35240d785b311f6 0x9645708bfd089a 0x153c33787250c7a) (w 0x1422570c03f0ec2 0x13847208bdf0ad2 0x374c4b445698a62 0x279c19b85b31e96)) (q (w 0x15a4570899b13d2 0x1d842a787891602 0x312a2b4c63d08b2 0x24dc47b8a531ace) (w 0x35c28c4ae19256 0x389412e87c91603 0x3b2431186c1114a 0x68457087811e86))))) (q (q (q (q (w 0x97622682030416 0xc443a8c130ad1 0x29cc4f887808ad3 0x31ec088830f1016) (w 0x27c60d087611d3a 0xee45e68a5b0801 0x2b8408d89b495c3 0x1f2208dc1a1007e)) (q (w 0x299c452835f0662 0x1b0435d88791d92 0x8e47438401126e 0x1c944da83b91dc2) (w 0x46c101820b0342 0x46c392876104ba 0x1e0c7c582768237 0x6ac7ec86271e86))) (q (q (w 0x23d449b89450332 0x2f347708ae1107a 0xfc3b089b50772 0x31cc2728df684bb) (w 0x20e44db854315ba 0x26544b18255074e 0x41ac61642559f96 0x344e786b900e6)) (q (w 0x24dc7f28c7f0f02 0x3b841d3883903fe 0x2d844da896d04ba 0x18f412c811b04aa) (w 0xfc3b0854f0cde 0x1cd407d411b8062 0x32fc64d42558a62 0x3d0c12ece091c3e)))) (q (q (q (w 0x29cc43c893f0f02 0x403c42f8a6710c2 0x26c44f383b901ba 0x11642b482550236) (w 0x21d4080863d0e4a 0x9aa08dc0310ec2 0xeac116840114b6 0x1cdc19b8abf06e2)) (q (w 0x9dc06989f084ef 0x304c0d0867b007e 0xecc89045698062 0xe741d389cf133e) (w 0x20f64b68337069a 0x20d428784e51e91 0x25d46bc859f15ba 0x27c639b85431d2a))) (q (q (w 0xef44058a731fd9 0xc3c0698ff30222 0x30dc13b85b3060e 0x19ec01f8d5712de) (w 0x311c7004a5b8e4e 0xe744e783b32242 0x296c3938031069a 0x964018810113e2)) (q (w 0x15a441e8c13066e 0x11bc4d3456990ea 0x14c46c7483d866e 0x30dc184883c93e3) (w 0xfc0d08c130a62 0x2b744ba483d8cf6 0x1e241fc89f114b7 0x20f443a84e10a62)))))) (q (q (q (q (q (w 0x15a601888750ad2 0x28241dc80dd1d39 0x2a24501483d937a 0x2a263c48c89136a) (w 0x2b8601f81a11079 0x143c70281b902c9 0xee42cf81912242 0xfc4de8975107a)) (q (w 0x284a570cae10a86 0x1e2464489bd14f2 0x3fca53cc03f0cf6 0x26542d98c7f21ce) (w 0x23b45094b61936e 0x82c1018a8916c2 0x2b8453c81ff0412 0xfc3b087891912))) (q (q (w 0x22ac6ed87ce91db 0xcbc1988ec90b7e 0x3fa453988410f22 0x21e443d887d1582) (w 0x3a1c20086c10d76 0x6844de83b90e52 0x14c42708a5b0ec2 0x3fcc7278e9c8b7f)) (q (w 0xee43948a13035e 0x14c427085bf137a 0xfc33d856911da 0x27bc08d803110ea) (w 0xcdc5b28e948237 0x28222b4c5430e6e 0x2d122dfca132286 0x3bb422685b303c2)))) (q (q (q (w 0x1c944c78a131412 0x18f42b485bf0cda 0x23b65d6898e83c3 0x15a608087890ad2) (w 0x29e650391431421 0x147c4c49143130d 0x357a53cc14514f2 0xe9c4e789a51ebe)) (q (w 0x284419b834d073a 0x24aa544ca0712e6 0xd345a290cd1ea6 0x26244c3895f119e) (w 0x19941ce8e96919f 0x147c125818b069a 0x233c7338bc90aca 0x29e454483f9066e))) (q (q (w 0xc422b81e10ad2 0x3a520f0c11b10ea 0x14c427083371696 0x28822b4c63d0e6e) (w 0x27c4080878911da 0x15a63c483f90ad2 0xc42b481e113dd 0x16ea0f0c11b10ea)) (q (w 0xec2b4c879117e 0x1aec11d823d006a 0x3c1474e84010d82 0x37422683b91d0e) (w 0x1e24644898712fa 0x8f42b445bb8cda 0x100436086bb0476 0x11341dc8e871e0a))))) (q (q (q (q (w 0x26f401a803b01ba 0x1e24644883d1412 0x3e7452d45698cda 0x15a40d08543131e) (w 0x6bc2dd456993de 0xee451b45bb9312 0x77489f899e8ccb 0x3e0241ec9b512da)) (q (w 0x233e4db81dd1c02 0xee48738f6d12c5 0x20f462388ce91db 0x20f647687891912) (w 0x3744e78baf1689 0x280c4db839d1c02 0x20f46ab81af1f02 0x336a2dfc0310b7e))) (q (q (w 0x16ea41ec3b901ba 0x260a2ddc0310b7e 0xc42b485bb0b7e 0x263c2a191528ad3) (w 0x25f42d9905e8b77 0x1e246448989130e 0x15a42dd85bf119f 0x78408d88750062)) (q (w 0x263c78c875a8ad3 0x40412a85310e6a 0xc408d81e10ad2 0x238c234411b90ea) (w 0x15f446141e18bc2 0x3bdc6274255993a 0x46e08d8a1a8ad3 0x299c3b68b151725)))) (q (q (q (w 0x21e420045bb9582 0x230e87685dc90eb 0x2eb47b3909d0bb9 0x238e7168c688bbb) (w 0x27f402d87291379 0x1a343c485dc91db 0xc408085f111da 0x3d2c63445dd8236)) (q (w 0x161c56845f19426 0x16c3c585f093e3 0xc2463d45f18ec2 0x6bc82b80d3133a) (w 0x26144d9803f157e 0xee42f889e513ee 0x44c44b745f18756 0x20344208ada8f17))) (q (q (w 0x26741848d0b10fa 0xfc0d788ed20ae 0x238c4f289f7130a 0x159c50945f18be2) (w 0x26da476c76111c7 0x23b44fe49e5a162 0xc42f889cf0766 0xfe448785dd0236)) (q (w 0x17762ee811b0f12 0x6841848e57080d 0x17c682b8c69134e 0x17c4476c03f13dd) (w 0x16ac72045f18062 0xc246098c2a94f3 0x31a44d3803f0342 0x8b41b683ab13de))))))) (q (q (q (q (q (q (w 0x415c334898f0be2 0x150c39b833f16be 0x17c62ee811b0062 0x328c43ac1a110e9) (w 0x138439a8a5b1513 0x8e41dc8f051412 0x27bc51089bd0cea 0xd72570c98f0a86)) (q (w 0x115c11684e11dd2 0x16ac36b865d0cbe 0x299c5608c9b0f22 0x1ca418483ff10f2) (w 0x1d844de89a70772 0x1ccc33f861120ae 0x2b86570898f0a86 0x15a653388bf0ad1))) (q (q (w 0x46c01885f115c1 0x390450445f18bba 0x27bc4208d5a95c3 0xc246da887d162b) (w 0x2eb6112883496c3 0x273c0188b61134e 0x263c08d8b5f0cd2 0x2d862f885dd0a86)) (q (w 0x3f2c1108a791411 0x11644de89ef0472 0x1ca46c542219442 0x25d41128ee294f3) (w 0x21e46858d77134e 0x19fc30889bd14f2 0x150c3b082210e66 0x273c5b0898f0766)))) (q (q (q (w 0x177408d80310be2 0x17c610f8f648443 0x10d22b4c0dd0ad1 0x177408d82210a86) (w 0x39047808d808443 0x31ea53cc54309c2 0xc24476cd5711da 0x415c06989a116c3)) (q (w 0x2afa5d7c989157e 0x279c49b803f215a 0x2f368a18d87130e 0x23b647680d3157d) (w 0x355c1d58bcd175d 0xa1c18488ec979b 0x14c430f8bcd12be 0x2b6a143d1310756))) (q (q (w 0x27a401f90572266 0x1a6c7c58d3a91db 0x1e1c2f18a0713ce 0x1e4464d858d2046) (w 0x1d843c4909d1582 0x2f344768988979b 0x29cc406884111ca 0x21e443d887d1102)) (q (w 0x311c4b648ed8802 0x355c476878b179b 0xa1c2988789213a 0x2be474c4287a262) (w 0x23b63b085b31a5e 0x267c57cc0d316c1 0x23b44c39057157e 0x2582476c145175e))))) (q (q (q (q (w 0x257c82b8abf15f2 0x14c41d588ed2262 0x1e4451890e891db 0x21e443d8ac114e6) (w 0x1d843c481a10802 0x1e245ed8bcc95f3 0x23b457c878b2262 0x19fc308865d0dae)) (q (w 0x1cdc2988457050e 0x12ec25f8f12850f 0x19d412a81e111f6 0x42d20f0c5b3089a) (w 0x95635587190ef6 0x36146a38adf0c6e 0x1ccc33f86110cba 0xfc0d781e11376))) (q (q (w 0x26c44da89b70672 0xee41de83bb12fa 0x14c43c48c8908ae 0x26dc7e58a108f17) (w 0x2822476c9e91406 0x32244768c470a62 0xa1c3c585310f12 0x2b7c1a2825493d3)) (q (w 0x36146cb86350c6e 0x1ccc33f86110cba 0x1e2c4f48e8884ab 0x115c14382550202) (w 0x7fc13b42558a62 0xfc74e883501a6 0x16cc50389e70cea 0x427450981af1fe6)))) (q (q (q (w 0x352213bc3b30f12 0xecc3c490e91532 0xa24142829a850f 0x2e6c4cf8adb0506) (w 0x1bd42db8dd3007e 0x1e544b289e7066e 0x20344208d5f0f22 0x21e443e88691582)) (q (w 0xecc14381af1b8a 0x184432e86d715f2 0x115c3b082770cfe 0x9de4c787370766) (w 0x299c4da8df3140d 0x37147f988790b66 0x1e2464483b311da 0x36148a08d46850f))) (q (q (w 0x1ccc33f86110cba 0x273c13b88cf050e 0x1e24298845704aa 0x8842ee811b0062) (w 0x1e241fc8d8e84ab 0xfc0d781e084ef 0x26c44da89b71376 0xee41de83bb12fa)) (q (w 0x26f20f0c7891912 0x250c433882d1ce2 0x28242d98b73128a 0x78474488ed0ec2) (w 0x1e241fc8e550202 0x10fc22c41e184ee 0x1e241fc81e11de6 0x177408d803104aa)))))) (q (q (q (q (q (w 0x1e2448741e18442 0x2ad41a7425587f2 0x88412a81e084ef 0x22b4261411b8236) (w 0x1f043c041e18fb2 0x88620f86c108ce 0x3a0a08dc11b144d 0x1d8474384010d82)) (q (w 0x421a12ac32d0766 0x33546bb8c9b0ac6 0x24fc1bd8f431742 0x218442b8a7310f2) (w 0xecc3b0885f14ce 0x160426b8cec850f 0xef63bc89028537 0x22aa21fc1cd1485))) (q (q (w 0x319a2eec6c70d7e 0x17723c5c33f043e 0xce463347958afa 0x12842af90ce8f83) (w 0x24ba476cba119aa 0x25ca487c3091852 0x25964b689631f96 0x357a4b9c32d189d)) (q (w 0x3af422c49399272 0x58409a8a3c9377 0x2a8473849e98f82 0x24e2432c865189e) (w 0x2e641bd49398766 0x2a663b681270b6e 0x2a861ce839b12c1 0x360c4c791651441)))) (q (q (q (w 0x1d840ee89bd0c86 0x6844d3811b1436 0xe744ba839b0062 0x286c890898e956b) (w 0xea456e87091c86 0x46c2a683f90546 0x2b6e55a89cf0766 0x2be64af83a712f5)) (q (w 0x18a4101828f1b8d 0x3e2c3018e2f0856 0x46c22e8a212042 0x68450d876d0766) (w 0x2c9443c8ac110d2 0x35dc43e880d10f6 0x28225b0c98f0062 0x190c74989bd12e6))) (q (q (w 0x21344438d8316c2 0x1b0445587c3114a 0x29cc7a187811d92 0x35dc43c887b14ce) (w 0x1db456d8e051436 0x13bc55a89cf0766 0x1c1a426c0310236 0x4582383ce43043e)) (q (w 0x153442684371d9a 0x43a2426c8db0236 0x221e3c4805b2162 0x16e02d872913c9) (w 0x267451b83a712d5 0x26144d987bb0772 0x1d8402d89f913ee 0x21343c48ea0933b))))) (q (q (q (q (w 0x46c29d88c293cb 0x27e457f899c93f3 0x2676426803113ca 0x273c19682871725) (w 0x44844d0839b13f3 0x283c4db80dd0772 0x258255ac0311406 0x1d843dd89950cca)) (q (w 0x3fd46238a048ccb 0xe6c33249618f12 0x16bc12a4665873a 0x24e47f98a37136a) (w 0x258433289cf21ce 0xc44678ab5035e 0xee46518b2e84ab 0x1d844c489b71422))) (q (q (w 0x21341fc8c7c8b5f 0x952332c7890236 0x13bc57f86651916 0x2d3c3c4884d0a8e) (w 0x9564f2899d0236 0x273c1ce914312d5 0x221c4fa89f71272 0x34c2332c84d0062)) (q (w 0xfe433288878f7a 0x46c12a884d0f12 0x26764268a1292d7 0x27962a3868b16bd) (w 0x27944de883d1411 0x25ac12a8031133a 0x1e241fc88870236 0x95608d8255109a)))) (q (q (q (w 0x46c12a8e930cc9 0x26846ab81dc8ccb 0x3744fc8e37073a 0x21345018a0f136e) (w 0x7763c48c890062 0x21340ee85bf12c1 0x1e2464484ef0062 0x1a44332854716be)) (q (w 0x151c383811b04aa 0x77608d82550cca 0x151c0ee87351c85 0x77608d82550cca) (w 0xd94533887512e9 0xee406e89a706ba 0x26f450d854f0472 0x9563b08a091442))) (q (q (w 0x286c1968287189d 0x273c8738a09137a 0x32242eb803104aa 0x13bc2fa898f0f12) (w 0x7746d788c30a8e 0x95608d8d830236 0xeac2bc889d0a11 0x2b444ca89cf12c6)) (q (w 0x1eec49c91431fe6 0x26dc4da81af0b66 0x1d843c48c890062 0x23dc7198d36850f) (w 0x3a1c43c86d90d82 0x6bc7f98dc5225a 0xc45018a0707ca 0xd961dc811b08ba)))))))) (q (q (q (q (q (q (w 0x24fc7a1825d1741 0x299c4308a7310f2 0x20f4508900f10be 0xa1c1dc836501ba) (w 0x9763c48c890062 0x233c12e8961141d 0x17d43c48c890062 0x151c12a8d8f03ba)) (q (w 0xfe43c4811b1186 0x9743de8b4e84bb 0x1e241fc88c304aa 0x9470742558236) (w 0x11fc23d80a300b2 0x8544d34059886e 0x36ba143c00d04bb 0xee4544436583ba))) (q (q (w 0x138451089bd14b6 0x14ec39a8365131e 0xc408d825511b6 0x1a1422a8a7886cb) (w 0x46c12a88db06ca 0x5c187809486cb 0x176408987c91a5a 0x2e1475a8ec70b16)) (q (w 0x403c5ec80d5065e 0x1e444fd86dd0db2 0x2b04539880d0af6 0x21fc2d585b714ce) (w 0x3fcc43c887b10fa 0x6bc1dc87290802 0x16c4c289f71366 0xd941fc8d8f0ec2)))) (q (q (q (w 0xc408d82550a76 0x3fe487f40178f12 0x3c742bc85af035e 0x3bcc22a84e10e6a) (w 0xd946c78031002e 0xfe408d82550a76 0x10c424840178f12 0x16202dc5070063)) (q (w 0x219204ac5470d16 0x1c2c5b442558b66 0x5c0ee8ac91c86 0x776461811b0a8e) (w 0x77212ac0dd04a9 0x289c08d80171d26 0x46e7368918802f 0x25b20eec3371811))) (q (q (w 0x5a1b2c9c9073a 0x367488040438086 0x2b2414343e5910a 0x16045f4457b8446) (w 0x16fe02189fc8b5f 0x389c3148eef0c49 0xa145cd45af8b5e 0x163c57446658666)) (q (w 0x20f67ae84068e0f 0x20f641e81ab15d1 0x3daa426c7652269 0x30cc50d48659542) (w 0x21fe19c89a710eb 0x32c43b1849d0f99 0x29cc42687830f0e 0x30cc81c89b88f9b))))) (q (q (q (q (w 0x2276360887e910f 0x21fc461cf4315d1 0x233e3b18ae890ff 0x22762c7889d0f0d) (w 0x1f6c089808b0621 0x1c8c5be874b124a 0x213444e887e91b7 0x171424284c090ff)) (q (w 0x24e63bb8a28913b 0xa6e14d8da915d1 0x1fde3b285810fed 0x28a24b0c7b316e9) (w 0x1b043c3496ba1ca 0x21347a18ae90b1e 0x12747178e34930b 0x22d43ed881f2002))) (q (q (w 0x1d2c18789251236 0x1c8c1db8b7d11b6 0x1fb246dc591018e 0x1f3440581130116) (w 0x164406383d110e6 0x204437c8a92933b 0x101c3e6887a9023 0x236c1e8899d10e6)) (q (w 0x20440ba85910086 0x21ec377915c87a3 0xf4416e840716f6 0x442518e3487a3) (w 0x207c08981510116 0x1e1c62e88bd0fb6 0x128e2c880c7151a 0x22c008849f1c69)))) (q (q (q (w 0x22dc089815109fe 0x24dc49887db103e 0x462c880c70946 0x29445398c5d1519) (w 0x44251c40710f6 0x2dd2008c591018e 0x26ac4d0899f2036 0x2a34092875f170e)) (q (w 0x164440e8a73029a 0x21ce0088864903b 0x294459f8cc31039 0x20762c880c70086) (w 0x21ec43982dd080d 0x21941bb83d1103a 0x1e2c4de43d18756 0x28923c5ccab12ea))) (q (q (w 0x3e044c4481d8e42 0x236e8728b7490e7 0x7a637881e906c5 0x3d844ced0e50f51) (w 0x279636387869367 0x25da4fac84d1c96 0x40643d449f7a2be 0xd444fb8f611b5e)) (q (w 0x39c49c838b1942 0x7cc1a949f98672 0x39c49c838b13f2 0x36bc4db49f98672) (w 0x27e64fc8a2893f7 0x27da4e0cdaf1381 0xe2c65083511366 0x26ce19c80e71272)))))) (q (q (q (q (q (w 0x236e4df88db1369 0x25e44b7896112ed 0xd961bb839d06ca 0x2854505873b19dd) (w 0x27de57385c092df 0x281e02183b710ee 0x1fa440a812f1175 0x5340a88171055e)) (q (w 0x16440638937103e 0x5d4408412f85ba 0x16441bb812f13ea 0xf4416e830d18d2) (w 0x31a42c880c70946 0x5464ce896e825f 0xaca0b8c6b51c71 0x21543e482b50032))) (q (q (w 0xabe49589370daa 0x213478f913b0f0d 0x1fdc49a43d1855e 0xf44251c5dd109a) (w 0x26cc092828103c6 0x24e4514838d0716 0x170c151833901ce 0x78e3e887ed11ae)) (q (w 0x1ddc4c98fd312f1 0xa2c0f1823e8dab 0x6840d781ab0332 0x385483741e38086) (w 0xa2c11f8019055e 0x299c42a82b50566 0x1e1a157c92b126e 0xabc4268f1f0e0e)))) (q (q (q (w 0x2442157c1ab0332 0x3247728e1503d2 0x2fe411f87650b02 0x1f6c45b8877140e) (w 0x24dc4988a67117e 0xed40d781ab1256 0x1c1e39780dd09aa 0x1afc383884d15d1)) (q (w 0x49414082af0d8e 0xce4073838d0716 0x68436a81ab0332 0x78c39780dd0086) (w 0xeac09783fb076a 0x1214243870683c7 0x21dc3f688d70b82 0x664021892b117e))) (q (q (w 0xabe1da81af0356 0xad4159801900d1 0x10c0f189f88033 0x4bc0d781a10756) (w 0x24cc5e840698546 0xacc427885303de 0xf4419782010462 0xe2c09282810946)) (q (w 0x24e419c8365071a 0x1f443f488d70b86 0xa4a0f1c7ed0f96 0x163c1b180190462) (w 0x3c7c3c087870df6 0x232443388550bba 0x212c3f085c110ee 0x1ec3ec87d111ae))))) (w 0x213439780dd0fda 0x7a3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,124826276785104381853261853),(2,3099206142165107490820),(8,210469454047580327518606172185),(10,10920940892388331929605),(11,8523808833),(12,6085386449600359341903236829511696),(16,13134568228071808999492),(17,257522057164194992526507319301),(24,1053962173867958469),(33,8523522113),(34,972865490711093381),(35,1144037463540572278),(36,77077544427637189358575769),(39,9187509982984530083992),(44,574473397201542202150809305240),(45,70730277996751719241498825),(49,90673421170501635002310673),(50,12281282588),(52,463025845603559922831553003545),(59,67078330433644),(61,222654191878160),(70,871594416043372443829702672401),(74,75264081839173659937538200),(77,8117364617537714864273),(84,41376886877676773881656363538500100249),(90,130869245464505973024653331),(94,945856537733341331),(102,12482699315),(103,32040039520038227819085840),(104,14499532685342140456964),(112,68916741670855886178033801),(113,75264118804708954087825541),(115,12685107228),(116,8377088290750267007067692016001094),(124,702628068028014617),(125,4990037328446152376214733440073880),(132,115706307385737793512993606113545685213200),(138,74356944617484283339317401),(141,113945612425733335698653254),(151,6899465125274054819865),(152,1121522215592206493),(155,549505682912321621),(157,118788399289921860918231044),(158,986391133604241540),(168,631424986976139899960044552278),(174,37222684218335597032123073194599071876),(179,96725650673923516201844767),(183,124826276879664029095944219),(184,131403183644839),(189,130869688240410236721250326),(193,1859748),(194,9076667381809801404573),(195,619035913036677177452637946002),(210,1441187617638162449),(217,36876222449880256695836708),(219,10330361342607443001349),(220,125357748953229),(221,106114550341789),(237,1008911880453062808),(238,118210252169369),(240,3542139695506580029456),(241,9542341038747678406220483585748425172409097521189999312314384),(244,11437427212302957174806),(247,124825206662251983023669283),(251,9224480037823776596131),(254,41543162098846422859991187079067631779),(263,8301958174458613334173),(265,125905424130194),(269,71333560125763489614766213),(272,36876074875919419876884488),(275,8707894651364685750405),(279,208912914014237),(287,1765446791144415257),(289,792310641760670104535796252696),(291,1148518522240229545),(292,9408884439714182324393),(296,100067035119783),(298,38387748641262868523048985),(299,4706088540011570805344040878407813),(301,5679683812952524867488520520015880),(302,11074297900),(315,11007049860),(317,7932969247040450445456),(323,90719508267052),(325,1783461189653897241),(326,1585320401322631191),(333,6896321354650824112529804802293776),(336,584378427639960483573290868876),(343,943336607208275648802392907801),(351,12618253054838091456582),(354,10920972448372451778596),(355,1076490616761196721),(358,120960776315049),(360,302093943945400499067974729773),(361,584373592526986848661799149701),(373,124825649438156246720266278),(378,1121523865665151129),(392,1807988108998335512592),(394,97318390276254),(395,106114751766686),(396,106114751733918),(398,102815948365981),(399,1153061705292816544),(400,8560194579840548241553),(401,105564995944616),(403,70124781871093701105991844),(404,15906668716),(419,7010609527554449784979),(430,1396149973036613654),(434,5071072875256490677085600555384860),(435,11437553315291882373142),(437,7010587004609315913865),(441,869295345141883030),(448,3689546993468761587716),(450,584365431650461100515561529484),(452,855787295844155546),(455,1022576860309072855975221190697),(459,77077322904563323418026144),(478,9076856556085707235506),(479,1783460091014864912),(487,970648358311206202707257393174),(488,2329487515279758578020943000453066518539711981326398857232),(490,117658147291287),(491,13134563722822712401961),(493,9187514482736806297750),(498,519972560624373215246591677533022528831518),(499,9224214310602019152016),(505,864796144299327633),(506,8154420250116200046739),(507,1144019321196298385),(514,19647332181193240051105812),(519,7121298999746992775321),(538,125908578640041),(541,702608275677863961),(543,74357239765389462692143254),(546,968374537145335961),(548,9187505485984119988377),(567,972894630923616429),(568,74357535088955371766227094),(580,222658218901580),(595,8560284664479895593158),(600,16577470621),(606,274854729019146898384798203934),(611,1031445275377049801),(623,14647120165776485146642),(627,9408965504507206623407),(629,1126035161941237907),(633,4501460470879513813033),(637,31133566489239492302782484),(638,12544231877068844466196),(649,9261296970277639069883),(655,1121523313090568348),(657,633902377437122862257838407832),(660,67078330318940),(679,549495786166394921),(682,1121523314097201315),(690,1040435979809603753),(691,4501442449882592296985),(692,124825944698663512391999513),(693,9076793500193768792262),(701,103365704196140),(703,12987079838376621506589),(706,93696104951668803683893295),(714,32040076413534074370097180),(722,4464404830053080498193),(724,42540143930533009022108661474844328094),(727,59157542089216054596756726302042636292),(733,68625776815248363576983549843390029879),(735,14228119617),(743,1040457420286353577),(746,1031445275444158597),(750,224307687669805),(760,15369461929),(762,1031443076219478204),(774,7261949424761318277198634274832406),(775,14499618279578013556770),(784,1062944626661163080),(787,13134568225872584187940),(793,136904634474695),(800,1031443076219437221),(801,1121520015763759273),(803,886400735498763035597200678959),(810,1040457422501224649),(816,1071984270166769830),(818,11585127269531094720547),(852,68629366571461136075786499094900523012),(862,4649079464413601824814),(868,4021867644610805334060),(870,130307497607341),(872,69825498636373),(877,15369789542),(897,302086991478316143573624832025),(909,15369388165),(949,1932097572764385309),(952,25233924183),(965,6899843451831405879324),(970,1837528577861197869),(971,12101532526851584983057),(973,636378258290560457245764239558),(975,77682892722613246647263385),(982,1153061708313116862),(983,66528373211228),(989,36875964177433980161040409),(992,12550701213),(993,213862125879372),(994,216056316706820),(995,27202085455049552476389380),(996,218255339962372),(997,217706389553168),(998,229275085799509),(999,224852409729028),(1000,224853215133712),(1001,1715922041267961924),(1002,2892119),(1003,3481897),(1004,213858098855952),(1005,3547417),(1006,4464643547772708323360),(1007,3252489),(1009,3219725),(1010,3350797),(1011,1062181872851422762905601449992),(1012,215507366297616),(1013,103366039806085),(1014,220455168622608),(1015,126940679326662691903455254),(1016,71333523232275341860118673),(1017,126034132481866612198375459),(1018,126035018123768025208995866),(1020,15385134061506068627506),(1021,9076798002144061472851),(1022,208914457665565),(1023,549505682912378972),(1025,129757943210147),(1027,3350807),(1030,3449113),(1032,382841704400756758),(1033,125907034849453),(1034,3219739),(1035,8744815141316982169778),(1036,792310642867488269104174039064),(1037,427414925790647360925518050267516010463250),(1038,544987237797502998),(1039,3547421),(1040,3481929),(1041,3481959),(1043,140204444549313),(1044,77078097816450251634606258),(1045,3514697),(1046,3514711),(1047,4685909891718796730393),(1048,85837127659277656353087508),(1049,124826092412250233525387314),(1050,1499300),(1051,3252519),(1052,11611168925),(1053,8376949639954709760928875253522472),(1054,63144820433327164461106304390191628313),(1056,3449129),(1057,3088681),(1058,3547433),(1059,3219755),(1060,17614096474918247351157474233877225490),(1062,25502113877),(1064,3416365),(1066,3547437),(1067,3416379),(1068,940863748706375150279445512208),(1070,292170473846215003929512673288),(1072,3449143),(1074,12549718044),(1075,3547447),(1076,3383611),(1077,1148554809546907849),(1078,3547451),(1079,1031415580978757704),(1081,123157919563816),(1082,103366039806052),(1083,12617996332616766644249),(1087,940891256269876011321964871696),(1089,9408839395470833500310),(1090,216061149134924),(1091,6936777507562930487324),(1092,3252549),(1093,136904567349449),(1096,3252551),(1097,1876156),(1100,4464440851152175808532),(1101,12618104422306761334854),(1102,7099675295069153010515196986507280),(1104,32040223973968167777640452),(1105,4095654622005155168302),(1106,217710416576588),(1107,28412966877252667945926681),(1108,7708107960332549286373225633529901),(1109,224307486343244),(1112,120960574849203),(1114,207264116547652),(1115,3449173),(1119,3383639),(1121,114851679511058411918966800),(1122,123707608768556),(1123,64382015229984645896618120),(1125,138003206545613),(1126,217728804552733),(1127,4538304407883542151184),(1128,89464347790447414392070149),(1132,9408708775686597656730),(1133,5172633486959906584036008669134902),(1136,1697910392007295008),(1137,8264690830910025089049),(1138,3514721),(1139,9408708775686597656746),(1140,130306423800013),(1142,14020097514201676505137),(1143,3449189),(1144,3121509),(1145,534836342184368728903346888740),(1147,3383655),(1149,38387453524891685003911241),(1150,1148520721598988442),(1152,1130529415317070011),(1153,9224480051571094864050),(1154,2361403943108284235792),(1156,8191327264458147430550),(1159,250085953230210760012963512328),(1161,65893984296366659362726035),(1162,1148547663124029610),(1163,138003475005653),(1166,9076770962401871995030),(1167,91820295078020),(1168,3088713),(1171,94912114086816707875545129),(1172,1396185707433091110),(1174,25569468534),(1175,89464237222574612355031048),(1180,16845856894),(1181,797232803100295327),(1200,9408965514403012862142),(1202,569517102317941753621516615705),(1205,141303955308640),(1209,11437373172956323569689),(1218,14019980406313955082256),(1245,1121522215793787079),(1248,139650594226230),(1256,117661972979867),(1260,107598235323386772274356229),(1265,1585320401456996369),(1266,208913383923757),(1268,8117414171977828270237),(1269,1026930674324283433),(1270,118761685704857),(1272,549492487162077216),(1273,972895729294393497),(1275,38085074460002242498494494),(1277,123157919563830),(1283,465523892166122145608117032978650803658777),(1295,103367511432038389123637279),(1301,75566645434564681091350698),(1302,92919806705796),(1303,126459139006569),(1304,208915196026909),(1305,12986944727088997072925),(1306,25703686262),(1308,103367511400512091415044121),(1309,12617964804669589348377),(1310,11342749842),(1311,123706736386205),(1312,17114816716),(1313,9076622340864248823952),(1314,3121529),(1315,209465086230632),(1316,549505682912411752),(1317,25502253115),(1318,3911115109376611991556),(1319,262473817026242664836754456580),(1320,3416405),(1321,3547457),(1322,3481957),(1323,16624242828372074685399044),(1324,47189459978138878384724701075998933008),(1325,1013428677710069788),(1326,3088705),(1327,207262304419872),(1328,4464643547772708438048),(1329,1053968771944571045),(1330,1026915284316102803),(1331,3383607),(1332,26296534932601183614009369),(1333,255035295425001064963609272352),(1334,33249445000048514215288873),(1335,3088695),(1336,1153058410315030681),(1337,3416445),(1338,3121473),(1339,21542944860),(1341,209461327675424),(1342,128657961754837),(1343,123708011561121),(1344,1585320401456857117),(1345,106114550341785),(1346,886458763938104537794700689430),(1347,15237560108916392214578),(1349,70126147164364328548991108),(1351,70126147101307334279970948),(1352,120960776315027),(1354,9076798002144061595846),(1355,128657961754781),(1356,945881095376780156388046528541),(1357,886400735498763035597200613417),(1358,9224480046622621474994),(1359,3449175),(1360,103916398542876),(1361,616563963479765780579032154280),(1362,4464598511229094699049),(1363,9076798002144061595798),(1364,12282388612),(1365,14094316844858177667182),(1366,125905155670162),(1367,15369281682),(1368,12987079838376689066016),(1369,100065961246871),(1371,1466500),(1372,3088743),(1373,9076870067985375895718),(1374,3449209),(1375,136901949841558),(1376,3383679),(1377,12986944728738130567197),(1378,824247802519543940),(1379,1031445275242807429),(1380,1540243),(1381,9076770979996407218326),(1382,631423777423076956279640989874),(1383,486442091439202333),(1384,549492487162134560),(1385,1121531562716471449),(1386,9482747985449224675481),(1387,486439341653360672),(1388,140754200355045),(1390,1013428677710069917),(1391,8560320693827207323812),(1392,1121518367301746774),(1393,74356833937019841417511058),(1394,129207650459804),(1396,3911115109377417396240),(1397,115457101795695840444506167),(1398,140754200223957),(1399,2023612),(1400,1004422574141300882),(1401,9224480051569819533475),(1402,2548009),(1403,1044961020786139300),(1404,851272691502874652),(1405,1153058409174204585),(1406,1153058409308528856),(1407,140754200232119),(1408,103367511400510442147356691),(1409,959364587500781715),(1410,1603338098971090985),(1411,136904768659655),(1412,1153058407294771353),(1413,12617998500),(1414,544986138285875268),(1415,1121531562515169481),(1416,97318120980524),(1417,3320801272524366372887),(1418,127246822036285114093477913),(1419,1531271707766587412),(1420,1031449123533430937),(1421,120960977666261),(1422,15369470115),(1423,119310501748832),(1424,77078245241767559389659290),(1425,12617851043),(1426,3416421),(1427,3088741),(1428,4501491969136185868300),(1429,31133566511757491043901476),(1430,99135754568056224639754248),(1432,3088727),(1433,8449599694786998321298),(1434,9445881521099196866743),(1435,13134626772667739963428),(1436,8560320698775009566884),(1437,196271013724252),(1438,16712130759),(1440,25502122043),(1441,118761551593619),(1442,208915732930605),(1443,544992733878943776),(1444,8523368657784919367830),(1445,7969952822025300361385),(1446,9445859000902036734078),(1447,1153058409308397769),(1448,36574359961388218787110948),(1449,1121523313090568345),(1450,1148518522240098454),(1451,12617883811),(1452,1062977070912282820),(1453,105014837387408),(1454,12550824068),(1455,136904768684215),(1457,1107991623756079254),(1458,972894630923616425),(1459,140200686117008),(1461,12617851026),(1462,89464347821972611783745544),(1463,140200283398294),(1464,75564800543957035869487248),(1465,14093884496543493054526),(1466,9445881521098324631742),(1467,140200551866512),(1468,12550774917),(1469,545000430460338208),(1470,544971292731113504),(1471,1540228),(1472,1148524020133937302),(1473,15369388201),(1474,25502122035),(1475,1126004372998037658),(1476,12544200348022356475909),(1477,562167574122547296958680329719832165892124),(1478,25503178879),(1479,968378385771675798),(1480,8707908163813708046537),(1481,1396185707433091094),(1482,549492486692315156),(1483,206716306792489),(1485,11585127269531094761514),(1486,1121506819476275264),(1487,95668317429913),(1488,25502408812),(1489,74357719596934553090203814),(1490,25993897523213369436422148),(1491,13134626775416653520932),(1492,31435650307131915578294289),(1493,8560248627436069265541),(1494,15369429165),(1496,792313665255936879660489957421),(1497,9408879909723054481552),(1498,25233973369),(1499,8560320698775009304709),(1500,1040457422299799716),(1501,97318457319582),(1502,10921089541962360733732),(1503,13134550210374026240036),(1504,25301041260),(1505,38083524784860919274651664),(1506,38083487868852574695440400),(1507,12953542820),(1508,1040432131183288470),(1509,4501491996075563024409),(1511,32644797613767974040444964),(1513,14021128836867211173924),(1514,486424497843789872),(1515,8523427183136846692498),(1516,11437445230550093021225),(1518,1711434935388774477),(1520,114861087431616193937244196),(1521,292180146544188121310654791688),(1522,8560320698774203957381),(1523,3088665),(1525,16624242828369326241873924),(1526,119859250946199),(1527,11437512782895236112425),(1528,71334187369106840803901597),(1529,1107989974220087459),(1530,1693419988264476745),(1531,226507516338249),(1533,8707903660214080315556),(1535,10330505466592283009044),(1536,9445854497301805596873),(1537,84628386370159656615223316),(1538,140754200223897),(1539,1107986125592977447),(1540,968378385771675801),(1541,945879886451055117350778314799),(1542,12544240881519320178708),(1543,126034354072502717410123781),(1544,102762421346442267177754644),(1546,1121531562716373145),(1547,1121531560635736217),(1548,1062978720246833316),(1549,13134568225872584286281),(1550,2924841),(1551,23386178475116391508501625372891050633044603117576),(1552,206716307046455),(1553,1441187619047448601),(1554,139650191532151),(1555,118209782268051),(1559,84628386424220445135052825),(1560,4464440864347859001376),(1561,125906699305133),(1562,125906699305129),(1563,31434469602905265302405128),(1564,4464580490782332067860),(1565,544994935452770340),(1566,4464580493529634439197),(1567,317181385900117708693969229146950726860936),(1568,170982179258472),(1569,52174673558427725714604732584797896727),(1570,2988714853098133372944),(1572,1004422576154566802),(1573,13208332683068834390054),(1574,9187509997279993208996),(1575,11437373172956055093273),(1576,9076761955202013356184),(1577,140204444491991),(1578,382851052262891545),(1579,4501491990579346907161),(1580,68626385208281711219426285001946841161),(1581,16624427273292065200537604),(1583,11843201542577665228825),(1584,1531277205324840980),(1585,3800475185030400983044),(1586,9187383881097264046233),(1588,1531932),(1589,267426484283635823224025587732),(1590,12953354397),(1591,118761551593636),(1592,104465886920854),(1594,1121515067961434281),(1595,1013427027637207197),(1596,1112510068736827588),(1597,2398292919958219440136),(1599,12550774948),(1600,11946762386),(1601,208915397353501),(1602,208913719320605),(1603,2941225),(1604,139652339515511),(1606,972894629782691993),(1607,9408965504506401276067),(1608,10330424393002091962376),(1609,41375933351856011534516689358633476169),(1610,10330568524683177787400),(1611,136904567357542),(1612,206716307046487),(1613,1720444884563509310),(1614,12618104424505784590406),(1615,8560194570494699421841),(1616,131403183644834),(1618,67078330433628),(1619,8523817052),(1620,129207650459860),(1621,15301713965),(1622,12618104419007823659030),(1623,1531291499445788740),(1624,229254349103172),(1625,7969961814378463568008),(1626,140200551833744),(1627,77380661294717442215755945),(1628,1035937876733272169),(1629,106115691372688),(1630,9076653868811560542377),(1632,9408663734191557648528),(1633,1531274456680013844),(1634,1523835),(1635,56523702313132271911280787),(1636,990909030104080517),(1637,117659958976631),(1638,8154447273364238590130),(1639,1067476271821963476),(1640,208923115077724),(1641,11437553339481406758953),(1642,25502408796),(1643,1153061708111863998),(1644,589386341235790727596028282970780500959240),(1646,940931146726656037728729505821),(1647,38387305910397901178519568),(1648,77380661362296176107815099),(1649,1693419988264460361),(1650,544994935519862876),(1651,465557790725608767029774573819428694540313),(1652,8670825501939333521581),(1653,972888031773327513),(1654,549489737779003412),(1656,9445881518899032973502),(1657,9408807852129016725648),(1658,9224227824150619988131),(1659,52177918776150750376049100243536674834),(1660,1693419988264230953),(1661,9076766462650871070867),(1662,4501550554418477015125),(1663,69827109421148),(1664,4685954936512707018802),(1665,125352446599209),(1666,89464348038150891455676424),(1667,32040076422541273759055902),(1668,1148548761762881719),(1669,1441187619047579689),(1670,8781695141208057897161),(1671,77380661308244735987212448),(1672,36876222463396003850133572),(1673,1711554781552222228),(1674,13208364209366676987945),(1675,59489240908062784699889769356160589865),(1676,1153058409308422345),(1677,12617793668),(1678,1481701871268839432),(1679,10404346509172259651611),(1680,1153058409375523017),(1681,1153058409308414153),(1682,10957834394281592782856),(1683,1531274456545304595),(1684,124825391170226766032961571),(1685,10330613544186441506824),(1686,38387305919409498479771664),(1689,108203214751036998446268454),(1690,89464347903039054343880729),(1691,13208332683067693391913),(1692,3763460089245669244944),(1694,1153058409308496073),(1695,76775312972733532064891048),(1696,76775866397583089350754502),(1697,124826092412243085223149587),(1698,12617965732),(1699,1121526065091354788),(1702,12544222866021097381913),(1703,1148554807130562720),(1704,616568496988352207100021350550),(1705,11068816619138860818468),(1706,35666890738840109945397256),(1707,1008892082800304153),(1708,1458213),(1710,107598382910851810972770345),(1712,15975704583742106705928),(1713,11074158636),(1714,3911115112128210075664),(1716,1148547113099509926),(1718,140754200363191),(1719,1117019164847710249),(1720,1535741218305245192),(1721,408356786708674301568382375699105685045252),(1722,10330559509787811454981),(1725,1062976521022054601),(1726,25692699239097478362071048),(1727,136904701567177),(1728,1153058409375604951),(1730,609136625549358428175966994597),(1731,208915732897821),(1734,23958863980),(1736,562205623273948927328412147479558953918485),(1737,29016581061176261829951504),(1738,14093884496544901898271),(1739,616564265785070709825361739938),(1740,869287647083937937),(1743,1441187618846269481),(1744,1441187618846138393),(1745,10921269685947455553572),(1746,13134550210374361522217),(1747,12986944727638082101280),(1749,118789506040538483139428372),(1750,12986944727639021322271),(1751,1540279),(1752,108203214755541697383677987),(1753,89464347903035205851840537),(1754,11806488200064876781609),(1755,1441205211435089949),(1756,13134568226422339739683),(1757,1765480877145907216),(1758,1107989974220161047),(1759,6937193208378928433816684970303570),(1760,12618117933655130808342),(1761,10330361344806667583505),(1762,1441205211435089945),(1764,1148553157863202982),(1765,140200686051494),(1766,4501473983878291365929),(1767,11437512782895235981337),(1768,10920940892388331905032),(1770,1441187619047464985),(1771,12282339485),(1772,15054074455645969932308),(1773,89464348029139843910148101),(1774,487326889899282490291595814244302061297734),(1776,9445881489759759949984),(1777,1540269),(1778,6287839149721668752245907385352196),(1779,89464347821974261319671843),(1780,8052849504587070771455789512204306),(1781,1148542164492017842),(1782,9261373532570816012486),(1783,1062976521022021796),(1784,12013813892),(1785,11437445230550361497641),(1786,869298644414054428),(1788,106115556016156),(1789,10330613560679854186504),(1790,240188780772717486579109855257),(1791,77078097811945552831226054),(1793,12684861484),(1794,12683935772),(1795,761194658957279377),(1796,1441187617638129681),(1798,10330397371404327723016),(1800,32644797613767974040477737),(1801,12617810052),(1802,216057726263300),(1803,115457101795695841518247991),(1804,12953559068),(1805,26295833830209098598187012),(1807,1441221704109383721),(1808,959382182840967301),(1809,8782540868951955669640180626825224),(1810,3911101602428839280644),(1811,3726688208735562776580),(1813,8523265057399155925136),(1815,10330361346456203501573),(1816,2941239),(1819,12550774953),(1820,128654404575399),(1821,9224227824150619857043),(1822,3173164278886158188548),(1823,9445881521099733590183),(1824,1121518367436087494),(1825,1121531561642631337),(1826,1441205211435089951),(1827,1441205211435032607),(1828,102266796204086),(1830,120960776315059),(1833,125908578640036),(1836,140754200338601),(1837,272378244514514779922241994774),(1838,84628386433217747979804692),(1839,292182262238213470250569220116),(1840,1153058410315129045),(1841,1693419988264460329),(1842,2810197),(1843,140754200354985),(1844,9445602264933595455646),(1845,12618036868861838139465),(1847,69827109331029),(1849,972894631594893445),(1850,7969952822022146015365),(1851,9224480051571229081778),(1852,124825649627337670324174870),(1853,990894733969850525),(1855,990910679707459780),(1856,13909399033711776538660),(1858,12617924645),(1859,572016530666479648),(1861,240189082819596848264777154576),(1862,3984960646214729769033),(1863,6751994776918835347548),(1865,136903627710633),(1868,1585320401456832537),(1869,5192913422498307452864467721175208),(1871,89464237222583958203867144),(1873,1121531562716471497),(1874,1121531561441304745),(1875,117112081981509),(1876,314468809833462620075262853136),(1877,38387305887873854989656080),(1878,114861087431616193937244228),(1879,1153058410315161769),(1880,1153058409173934249),(1881,1153058408100192409),(1883,3911146643920657825808),(1884,1148554808472903833),(1885,1441205211434917905),(1886,136904701681880),(1887,15369429161),(1888,792313665255936879660489957424),(1889,33551602663468981058895918),(1890,226507516461160),(1891,1783634367836143713),(1892,25502113821),(1893,25502163035),(1895,972883632921452694),(1896,1121531562515169449),(1897,11611177117),(1898,140204444491929),(1899,531478088451285062),(1900,140204444418241),(1901,1121531562649264281),(1902,32039854998550446904426512),(1903,118788399289918011486683140),(1906,1769961385082691605),(1907,118787292336643255465852936),(1909,75566387153117803982545065),(1910,11341758492),(1912,619044375591205964700001263766),(1914,114852454305818212370202640),(1916,860287595661549730),(1918,12953395357),(1919,12986944728738130567193),(1921,115758447680766126273667110),(1922,31435871731112846156939289),(1923,15369511069),(1924,136904298913985),(1925,4990007617582793537179848369430674),(1926,8412688192243150422181),(1927,1121523865665339585),(1928,9187487473235683451049),(1930,12617851045),(1931,1026922981165473850),(1932,136904835653801),(1933,1441205211434975257),(1934,136903963369685),(1935,25502244909),(1936,38083524784860919475978256),(1937,136904768676053),(1938,113945612425733335698423846),(1939,886458763938104537795170590761),(1940,886468435086361993005005873190),(1941,206716307038249),(1942,69823915659915026832359586),(1943,162181052350480),(1944,65289890285392778077814920),(1945,9445881521098727104687),(1946,9187541524128665870537),(1947,163285597864040),(1948,36574359943344680266416164),(1949,7140254967139149950700523096711237),(1950,968391031162069145),(1951,36574359961389869128499236),(1952,4464598511778850562084),(1953,25502244965),(1954,14021056779272367808532),(1955,7969952817076692615301),(1956,108312969625746),(1957,549492487161913373),(1958,7010587004609114628248),(1959,1531271707766267924),(1960,208915196026965),(1962,3800443646087973494825),(1963,990909029500354713),(1964,120960574849171),(1965,84628386370172851560062996),(1966,114851273619632348413141022),(1967,210565000372269),(1968,16712130686),(1969,38386973832960382815485977),(1970,1532068),(1972,141303955857534),(1973,1540283),(1974,1532061),(1975,1540154),(1976,1286202),(1977,1837528578465243226),(1978,7379557914880458875033),(1979,141303956119616),(1980,141303955308608),(1982,12953510045),(1983,8707908163812835532953),(1984,1540265),(1986,12550815901),(1987,14093884482798926389303),(1988,1148518522240098451),(1989,14093884496543895527471),(1990,9224480053770520772786),(1992,11945738268),(1993,486442091438907417),(1994,1343635),(1995,12550742060),(1996,8412688192243150422148),(1997,208919894138988),(1998,14295916713),(1999,9445881489759759892637),(2000,36876074875927667019423789),(2001,12282339497),(2002,12282306604),(2003,2693517395127330586641),(2004,1107986125593821343),(2006,107598235323386772274618404),(2007,32040260867454665727688722),(2008,99135754568056224505536520),(2009,127558718357668),(2010,8117409660680814092428),(2011,12986944727637813633041),(2013,1058471270181019780),(2014,27985281116),(2015,102762421346442267177754649),(2016,1121518917460353237),(2017,616563963479774794375490879656),(2018,1107991623756079270),(2019,1117008714118381652),(2021,3800421132487614603289),(2022,25502253139),(2023,13134550210374361784388),(2024,1031443076219551945),(2025,12550742173),(2026,1693463419175223337),(2027,900812295256481924),(2028,124826276812127627341389865),(2029,11946762373),(2030,118757524684833),(2031,229256698011677),(2033,141303955062848),(2035,17114816570),(2037,1878068670753316884),(2039,208914457829453),(2040,208913988067405),(2043,25993897577256564964868112),(2045,8117414157133615865989),(2046,8117436690524915507333),(2047,8080529691580627828893),(2050,7379517314305567694857),(2051,201763470950416),(2052,10330361346455935041553),(2053,10330613552982870114321),(2054,14093884496544902397999),(2055,11437445230550092947478),(2056,4501460443938794315788),(2057,207266465488941),(2058,1031445275242553477),(2060,9482747950257939415094),(2062,136903761911961),(2063,125357748199465),(2065,1720444883154165822),(2066,13134568225872583958569),(2067,118757994471447),(2068,1396170314471628838),(2070,1121502422638190758),(2072,7379161548077886939161),(2073,136354744041577),(2075,3984933615818724737056),(2078,549505682241282089),(2079,11437512780695071825939),(2081,90719507546152),(2082,89464975092337560468619289),(2083,940863748706375150279445553192),(2084,28253823094),(2085,12617883817),(2086,69827109330973),(2087,1697912591366135881),(2088,8597173647378755453093),(2089,1842025578270933025),(2090,11806353092075116109849),(2091,15369461933),(2092,32039854998554295396581406),(2093,11806353092076055748637),(2094,89464348038147043567673352),(2097,208915397337179),(2098,124825317342716425280978979),(2099,117112149655684),(2100,125908377297061),(2102,51509978297187238379037696593942937604),(2104,103367511472574634396368969),(2105,1031442526463361177),(2106,3763460089244863840260),(2107,1441187618846335024),(2108,1121523315103834265),(2109,119311307055190),(2110,1585320401457225760),(2111,1031445275444158665),(2112,1121531562649362633),(2114,761191903801999384),(2116,7140274776597630169522229465055262),(2117,117659958960231),(2118,14362787959),(2119,126458199982199),(2120,14362271847),(2121,15436791927),(2122,10847144907794861588519),(2123,118761551593565),(2124,140204578652364),(2125,12214788199),(2127,125906699305106),(2128,100609542119447),(2129,10330460425648139870216),(2130,633902378359595182176460923042),(2131,109959283810345),(2132,990910679573143685),(2133,27918278760),(2135,10921269720586299711524),(2137,9224480048271284650147),(2138,1053968221517553861),(2139,9224480046622352752787),(2140,631425288764845945698136006820),(2141,99135754550045674891190342),(2142,125357748330601),(2144,9408947492308190380210),(2145,9408965512754617892927),(2146,136354878636151),(2148,572007735915855940),(2149,12685107244),(2152,1116983427096051752),(2153,123159329734831),(2155,5172633493308538213648956292317342),(2156,972888030967963793),(2157,905319193217540233),(2158,1153061708312854623),(2159,1153061699789250623),(2160,619044377030187124733630783666),(2161,963870387090677800),(2162,141304358969440),(2163,837769594772398143),(2165,68916741670855888258465945),(2167,17047404663),(2168,4543784694620528010216126588977285),(2169,9408695264887715373203),(2170,1148518522240098457),(2171,1031443076219551877),(2172,8671001163216125796516),(2173,77380661366792628439670935),(2174,8301958174457740894348),(2176,7748194942241507995822901554790476),(2178,207266465456157),(2180,900812295525097609),(2184,900812295524974729),(2186,1720480069539602519),(2187,968374536071471236),(2189,1531948),(2191,21542936680),(2193,1441221706257014815),(2194,114859390308636814834327593),(2195,4686017995154834251838),(2196,12617883794),(2197,475180),(2198,1720444884563640382),(2199,69823350956076),(2200,12550856861),(2203,12282306706),(2204,176479804235805),(2206,1441187617906696224),(2207,11611218077),(2211,11006214172),(2212,29015916919841163728584713),(2213,972870438983245969),(2217,136903694557286),(2220,572023681049231452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b465081fb0e31 0x3ffc71d87a90716 0xabc1e844a38eee 0xeac02183b503c6) (w 0x6ac0cc81a106ee 0x1a409783fb035e 0x3d340b8815080d3 0x27ec4e088db0e7a)) (q (w 0xeac1b2838d0716 0x25e20a8c2a30672 0x78e19c87771f0a 0x128c4b1415182a2) (w 0x289c7b08abf2032 0x13bc1c683d51382 0xeac0f182a30672 0xabe08081510a22))) (q (q (w 0xf543d481710725 0x1cf455f87b306da 0x25e46ab896312ee 0x54428882af073a) (w 0x404151806903c6 0x68419c83ab0086 0x32034c12f035e 0x83c24841518fd6)) (q (w 0x12442d08e7a82e3 0x1dec50b89ab12f2 0x21920f1c7770ef2 0x1a609781a100d2) (w 0x2ba4107c58f13c9 0x29cc157c84d1e3e 0xed4391874b1236 0x1a409781ab0332)))) (q (q (q (w 0x19a454590bc86cb 0x106c01f846a87a3 0x12dc26189ef131e 0x1f9400c86b90f16) (w 0x3c7c44288ab115e 0x2154539882b109a 0x1d3c492891b1246 0x13242fc853507a2)) (q (w 0x20c24985a100e2 0x240f981fb0922 0x1ec417c86b51942 0xa0415184ef0b92) (w 0xe340998fff0716 0x3fea00cc73b0672 0xf4614f800d1952 0x661d580191425))) (q (q (w 0x1ea403685e902c9 0x328400680831a12 0x2f1477882d700db 0x26d450183d50e7a) (w 0x40471d81330032 0xe2c1c682a306ee 0x10c4ba83390756 0x6ac0cc81a10322)) (q (w 0x1a409783fb035e 0x8a41a8401986ca 0x10c00c8a2886cb 0x6609781a101ce) (w 0x26f439e8ef100d9 0xf541c582a30322 0x4cc71d81010a22 0xf42036c339071a))))) (q (q (q (q (w 0x26dc041873d1de2 0x13bc71d813300da 0xf541c582a30322 0x4042888339071a) (w 0x28a40d781a112ea 0x2f1416b80e70086 0x213478f820f140e 0x246448d88bf14e6)) (q (w 0x10c00c87210e96 0x6640d083770756 0x1a409781af0356 0x21fa00cc0431272) (w 0x6840d581991542 0x1c8c3a5891b14e6 0x64034812f076a 0x1b60b889b680d3))) (q (q (w 0xf9c03790fd0921 0x3ffc1c5829900da 0x5c60f183391542 0x333c87880a10fe1) (w 0x5c400681650446 0xa6403683e700de 0x3ffc71d89a719ea 0xce40f18aa10716)) (q (w 0x6bc02184ef12ea 0x6403481910342 0x1d2a00cc3ab025e 0x1efc3d540698e46) (w 0x4be67a815080db 0xa6a0a8c57315e1 0x1d9c14482851dca 0x194c13a825282e3)))) (q (q (q (w 0xdb441a800b05fa 0xcdc55f8d6d01fa 0x1eac3d485cb137a 0x3d8408089610f66) (w 0xeb44de41e38086 0xa6e10e88348513 0xb5e7b08bf3001a 0x87c3d886b10c39)) (q (w 0x2e47ca85ab0e32 0x15945f982d715a2 0x284c4c781af0b0e 0x10c7b08abf066e) (w 0x123c35890d687a3 0x3e5438c821f0c3a 0x2fcc16b80b901ea 0x2afc19b8f610aca))) (q (q (w 0x78c3b383d08173 0x415216bca27139e 0x284c4d3858714ee 0x20444ba43d18ece) (w 0xb5c1e8c3d11bae 0x78c1448abf01a6 0x273c1d683ab144e 0x10c51441e38032)) (q (w 0x644e741e383c6 0x20f2144c28905af 0x1d8c76e43e79e3e 0x21343c188b50126) (w 0x29cc4928a531e36 0x248c47285e31236 0x3d42251c1af0b0e 0x3c6c5bd887b14e6)))))) (q (q (q (q (q (w 0x381461944c9835e 0x40cc4c78309134e 0xcdc3a28a210aca 0x1d3c379871f18aa) (w 0x86c88b44ed8e96 0x269c19b8bf3171e 0xbe411282ce8437 0x44c28a3f1436)) (q (w 0x381410d898f061e 0x13bc4ba8f5d134e 0x29cc080884d0602 0x15e42c786b91236) (w 0x29cc11787830f02 0x17243d884ed1236 0x282210dc7670e7a 0x261443a44ed8e42))) (q (q (w 0x3814825898f061e 0x213419b8f5d134e 0x8bc3c1858f0b87 0x13b43a5891b14e6) (w 0x210dc7670436 0x1594273898f147e 0x15e42f4c3371442 0x31542e4878312ea)) (q (w 0x1bcc38f84ed14e6 0x86c2038b7b10f6 0x86e3b384ef0202 0x28842f486e5152d) (w 0x263a276c73d0f62 0x44d38e052096 0x1e0c3c085790bba 0x1d2c48d8a73109a)))) (q (q (q (w 0x25d43e884ed0e3e 0x4042e484ed89de 0x6ac0d081910ece 0x36f440e45e98436) (w 0x40450484ed0b56 0x17a40c8873d066e 0x1d9c10d81a10356 0x11840498c448437)) (q (w 0x239427b85e3092a 0x13244988935116e 0x1bcc7a881af0b0e 0x13263a5874f1426) (w 0x16ac50981af13e1 0xec410d87bf0f56 0x1cf416b8767075e 0x641d583f90512))) (q (q (w 0x10c51481e30e8a 0x41946948a1883c7 0xa140ff821f0666 0x1f2c188834f0f92) (w 0x43404580c10192 0x294c3ed84070222 0x86e12c892b126e 0x27bc3348c931435)) (q (w 0x28248498d6d1d5e 0x1ecc3218c531442 0x15943af8705144e 0x314c51342d78e22) (w 0xa2416b81e289db 0x86c3c142d78756 0xb5c50981af0b0e 0xdb41b7822d01a6))))) (q (q (q (q (w 0xebc3af87050aca 0xa2400c89cf0762 0x86e0f187110756 0x33647d38937055d) (w 0xfc6eb89a70612 0x204450489ef12ea 0x2bfc334854d131e 0x2afc3d980d31ada)) (q (w 0xec41d784ed144e 0xeac1448019139e 0x13cc44342d78436 0x22b44bb84c1074e) (w 0x178c3ec89a90022 0x294c4728e0920aa 0x161c3c18937126a 0x28544c88493035e))) (q (q (w 0x1dd43af87110922 0xec41d781e30ee6 0x86c00c89cf075a 0xf444c7401185ae) (w 0xeac0088abf01a6 0x86c1448019139e 0x14dc291401185ae 0x1c8436180768437)) (q (w 0x1de4c3897b1316 0x101c08882650e9d 0x24c452987db157a 0x3dc64042d7926e) (w 0x170c5bd43d1971e 0x2884069871f05ae 0x64417e86e906ea 0x130627781010002)))) (q (q (q (w 0x19cc8538d0d1441 0xb5c2e18b470cd2 0x1eb42f9888301a6 0x40c88a3f0982) (w 0x13bc08081450b42 0xf444c784930b92 0x21e8c9cf01f2 0x412c5bd898f0322)) (q (w 0xf9c4d38e050b86 0x246c5298a73109a 0x2824390874b124a 0x290424985a107a2) (w 0xebc1d880f9028a 0x13bc0808289139e 0x1c4438680190756 0x440f187050e1e))) (q (q (w 0xec425184c881f3 0x3e44e78a13075e 0x10c51480110032 0x38540f487f88023) (w 0x399473540199dca 0x1ecc73340f9981a 0x6242b985d083c7 0x8041198d2883d3)) (q (w 0xa2626b84f88467 0xebe35a82f90dd5 0xdfa1e8c61d0e31 0x274447e44a38ac2) (w 0x13264268f5c8983 0x1a451344d7841e 0xaba276c87d157a 0x29cc4d382af860a))))))) (q (q (q (q (q (q (w 0x6ac51380691236 0x13b420083ff0332 0xce471d812f0022 0x13b6824887c825f) (w 0x4be4ba812f1379 0x235c77f80d90b89 0x299c3e688e506c2 0x1d9443c887b1102)) (q (w 0x159c20086fb0dde 0x2312291c1af0b0e 0x10040d58199055e 0x444928a5307fe) (w 0x572157c91b14e6 0x1fac03787f1070a 0xabc26b8b771342 0x246c539833909de))) (q (q (w 0x10040d781990322 0x249452983ff0602 0x25d40088a2700d2 0x10c291415d937a) (w 0x57409742af8022 0xd7c16d8ae8825f 0x6ac2c786fb0ec6 0x21343c387810332)) (q (w 0x294c539840107fe 0x2464492891b14ce 0x44513872300d2 0x273c09789bd0d72) (w 0xaa4424412f9fce 0x35416d81e70d3e 0xde41ff884d0f02 0x373c1b0835f06f6)))) (q (q (q (w 0x299c4348a5314e6 0x1a448c89251236 0x1d9c0088a270e46 0x4be09789bd065a) (w 0x4b468f856109f1 0x1f4440a8dd906f6 0x40c16d81ab047e 0x373c20083ff01aa)) (q (w 0x294c528836106be 0x249448d8a6710d2 0x1c8c00880691232 0xeba096c9bd065a) (w 0x5763d587ad0e72 0x317a1c2c7770716 0x6bc2b384010df6 0x3b946d545238022))) (q (q (w 0x1a9c0f685c111a6 0xdec1bc856302e6 0x1c0c42f885714a2 0x170e88f83fe83db) (w 0x28822f4c2fd06d9 0x127446745f38dd2 0x15e458687830f0e 0x29cc42684ef0002)) (q (w 0x17e6390874b1236 0x1e02097cdaf025d 0x4b44e7464394f6 0x4b65138975073a) (w 0x1bcc11f817106f1 0x36843a583050dea 0x22dc55e840107fe 0x24dc498886914a6))))) (q (q (q (q (w 0x5c63b380111256 0x5c43c08b831955 0x263c1238cf3010a 0x28244e78767066e) (w 0x5c61ce8a271c0a 0x132226bc4d7132d 0x87c4d144c98332 0x3458b8f950852)) (q (w 0x1f1a007c00f0192 0xde41be83350666 0x3144007831105b2 0x1e0c2c784c915f2) (w 0x6640d584d70ece 0x29cc20083ff109a 0x246c4348a5314a2 0x1c843a58919124a))) (q (q (w 0x4408081710a22 0xe9c1ce8a270e7a 0x10140608a4c801f 0xde41bd82851626) (w 0x40c88d75139e 0x1bd437787830af2 0x213478f820f0e96 0x21a4539880d157a)) (q (w 0x342c43c887b10fa 0xd5427781010612 0x5c61ce8e050022 0x6440cc83070bf1) (w 0x294c704840107fe 0x5c4390874b124a 0x44080839d001e 0x342a007c975144e)))) (q (q (q (w 0x3c096417189da 0x19442d4400f825e 0x86c1f683eb0f4e 0x1ecc6c085370b92) (w 0x26f2096c77712c2 0x3e044c3412f855e 0x4bc096887286fb 0x10c7b084ef0202)) (q (w 0x314c439412f86fa 0x4bc4e787670ace 0x3a097c37d0022 0x4bc007437d98a6) (w 0x284c1be8a08825f 0xe744e787670ace 0x1d62097c011025e 0x263a1beca130f66))) (q (q (w 0x7b445344059f02 0x135406e832d06c2 0x399c84789bd03db 0x1d9c2b385110086) (w 0x7b2264c7b30022 0x284c264897d21c6 0xe744e787670ace 0x10c0978511080a)) (q (w 0x2822097c00f0022 0x1d9c2b38a1318a6 0x446d7839d139e 0x28848498c92880b) (w 0x3abc2888a1b13de 0xe744e7876703c6 0x263c3d98d6d0cd2 0x36bc3d98aff0a9a)))))) (q (q (q (q (q (w 0x284c0218f61080a 0xe744e787670ace 0x3c008812f1b5e 0x78e3b381ec825f) (w 0x25d20f6c3e906d9 0x3a6c22c412f825e 0x119a202c7b310d6 0x349449744c99a3a)) (q (w 0x348c4f7803f0842 0xc246558e111442 0x38c469b44d79436 0x38140b1456797b2) (w 0x16844d38ab300ea 0x1c3c52084d71106 0x159c51086510f4e 0x10144de8a1b065a))) (q (q (w 0x86c4e786690896 0x4b429b8d810b92 0x3d8400884ef0202 0x1ecc09782590086) (w 0x284a096ca09001e 0x25d409689bd055e 0x2c144358a1a825b 0x217c59288c513de)) (q (w 0x3745108fcb201e 0x78e39781e28437 0x35f40cc81ab0211 0xc24210890f0412) (w 0x4401f88c51436 0x3a6c4f780dd09aa 0x78c4e7825909de 0x34f402180110bae)))) (q (q (q (w 0x10c0f189cf0436 0x26f43d985d70022 0x426096812f001e 0x4244de85231425) (w 0x17f2084c975025a 0x40c25c8cc30af2 0x39ac28c84690b56 0x64426a872b089a)) (q (w 0xff444f88bd1192 0x269c01f83091ac2 0x4b600889ef1442 0x21f458a830900c9) (w 0x2bfc2a68dd7025a 0x1965048d6d0cd2 0x8246b088f50c59 0xfc1848cab0842))) (q (q (w 0x375c4f789a71436 0x1534334806515b2 0x314c3d98aff1ada 0x273c3b388e280cb) (w 0x25d400880652262 0x3e007812f0212 0x15a2032c8d70b81 0xa0c17541098e5e)) (q (w 0x4be89c8400825b 0x78e295847108b1 0x20c65a86e90f51 0x3fac43d421b8e7a) (w 0x4be2c88401025e 0x4ba157c0c71e9d 0x3c00881a1018e 0x4655c874c801f))))) (q (q (q (q (w 0x374413682371c35 0x10c0078a28825f 0xe2c17c87b0801f 0x1e7451542eb87d6) (w 0x1d345378c4e880b 0x135e1468ff688e3 0x1be150806f0105 0x27f4150ce611425)) (q (w 0x148e3c48f6121ca 0x1e247b087b31cc1 0x15a600785228acf 0x37fa2d4c39d13d1) (w 0x15a451345f98a5a 0x1a7e1d68f708ca3 0xef41f5829f0721 0x85c27290f3026a))) (q (q (w 0xce41ce8777155e 0x313c4c343918f82 0x1e042bc86fb1e3a 0xe444c586c30f0e) (w 0xe463c48f611fa6 0x42d43b98ab71205 0x3c74285859b0886 0x4c44c3853109c2)) (q (w 0x1e02098c7891ec2 0x1d9c62781311956 0x27f41c889cf065a 0x21e443d8a6714e6) (w 0x3c34f81af0802 0x26f45138651134e 0x106c6c6862a8263 0xe4650e81ff0a1a)))) (q (q (q (w 0x294c20085d12185 0x24dc0d786b101ee 0x1e1450a84911606 0x167c2d1859b02ae) (w 0x1c6430083910af2 0x2f400789ff0e7a 0x1e8c6138ba28ca3 0x180c51185650496)) (q (w 0x1dcc24885a30722 0x1b0c328870d0eea 0x1d9c51e821f143a 0xcdc4e7834f1f3a) (w 0x27fc39e8daf2262 0x1d947634391801e 0xe440984651914a 0x27f21c8c9a91322))) (q (q (w 0x15a41c8469f801e 0x21ec5398f9a8d4f 0x14c405c83ab0802 0xcdc1a68f9d1696) (w 0x159c39e8ea50f12 0x4c434f86a7035e 0x159451040b98722 0x100431383ab0d4f)) (q (w 0x24dc4988a5311de 0x7fc50d89ef1f36 0x15a40d7834d069e 0x3a9475f80b90e22) (w 0xe44098873d0d3e 0x2e475f8caa8173 0x2e64d3898f0262 0x442098c70d2171)))))))) (q (q (q (q (q (q (q (w 0x1894102846318b6 0x19b43138023159e 0x68456b8305061a 0x24c447789370fb6) (w 0x180c361858d0f0e 0xe4605c89748047 0x286c4f780231441 0x1a443468687137a)) (q (w 0x3d941d4835288c7 0x2e41fc821f0d0f 0x1d8c30286a88d6b 0x2ec406280bf0dc6) (w 0x12ec2d68e5d0046 0x3e4c74c8a0913de 0x1fa42988547121a 0xc143ad8e470fa2))) (q (q (w 0x294c3ed88e5061a 0x24ac49b893515ae 0x32ac4fe8a1b0f0e 0x1e247b0800f0d6a) (w 0x118c4de858d035e 0x269c51385690722 0xe461ad8d328047 0x762011c023131d)) (q (w 0x180c74741d9814e 0x286c655858d08c7 0x148c5108975134e 0x289c05c851f001e) (w 0x1d5c75886690046 0x263c51380230e7a 0x1c8528ae28a47 0xcdc39e88350456)))) (q (q (q (w 0x181619b8b4a8ad3 0x1634301866d1d1d 0x28844f78a1b1956 0x3afc8728975134e) (w 0x1a7c2918ea50a3e 0x289c011873d0172 0x36da05cc98f0047 0x148e1d68c8514ea)) (q (w 0x1322354d0b50c71 0x343a264c425006a 0xd0c67d46b58a5a 0x1b8e71b80b88dab) (w 0x3c8c7688f1901f5 0x40407dc5311c86 0x2822374c7891ec2 0x21e45338703989e))) (q (q (w 0x26f41d6832d0802 0x159c89f8d570e0b 0x2e437189cf0dd2 0x2e47d18a270d3e) (w 0x1b2e3658c188173 0x410a371c0b9131d 0x21646e246e99592 0x249448d8a5314e6)) (q (w 0x6bc5be874b061a 0x195c37547078e46 0x1e9c38c83eb0d62 0x1cec3bb833916ea) (w 0x5fc0ec46578b92 0x138444186b50bee 0x20a0ecc52d0b92 0x1e9c1f9818b05fe))))) (q (q (q (q (w 0x76453e877316ea 0x1cec2fc8add0cae 0x14b42e484e11106 0x320c5c3f90202) (w 0xe74108821d21e6 0x19428b41d98f82 0x1964b680dd0fda 0x1d9426d90630a2d)) (q (w 0xbfe4b68ae901ba 0x12143638fcd00c9 0xffa032cf1f05fe 0x145a17fc3b5060a) (w 0xfce37c87650b82 0x177426d855f0a2d 0x235c1f987830f02 0xfce06e87ed0fa2))) (q (q (w 0xb42242c59f0b51 0xb463b3832d075a 0xc341db83f31411 0x29cc17f84070802) (w 0x249448d88bf14a6 0x332c4de874b1232 0xbfc24280648b53 0x246c45f8a5314e6)) (q (w 0x273c3a58919124a 0x6442eb878905a2 0x26f40d581990342 0x332c2eb87890b52) (w 0x1a7c0c589a700cb 0x411c509418b8dc6 0x1d2c48d8a7316fa 0x7646ab42d18e46)))) (q (q (q (w 0x76637183ab05a2 0x272a242cdc51425 0xeb416881d9035e 0x1d2c4928a53090a) (w 0x62c4d386e30e46 0x6ae0d585a48317 0x37520ecc3f31405 0x1c1c0ec42d1876e)) (q (w 0x246445f82ff0356 0x294c168891b14e6 0x766391874b124a 0xada0c5c18b1379) (w 0xd8c0f381e500ce 0x38543e283e70bba 0x2fc3f487d11d92 0x4440868a5b0026))) (q (q (w 0x1f6c48c8a670356 0xbfc48d8a7310aa 0x1d2c4928a5305a2 0x6844ba40678e46) (w 0x220c0698add00ce 0x19e29684e10b92 0x1efa0d5d0070dc1 0x62c3a283f900ce)) (q (w 0x1892033c69f0dc6 0x19c4d3418b8936 0x1e2403281d880cf 0x269c03386e30d3e) (w 0x446254065937a 0x5ac85140678e3e 0x79619b836c83b3 0xade3d887b30ba1)))))) (q (q (q (q (q (w 0x11e0e98a83008d 0xb460f881f506d9 0xc421f9c5450245 0xffc154c2d90552) (w 0x21a4529837902ce 0x1d245248919124a 0xaa43c042d98ece 0x29cc1bc816707fe)) (q (w 0x249448d886914a6 0x50a154c7671232 0x2aa242c4e509c6 0x7c4115827104e6) (w 0xe9c1b78371196a 0xcdc0af816517da 0x247c1b842738e7a 0x8c4ac449b9606))) (q (q (w 0x8e12c874513be 0x17442b8848f07a1 0x15c63df8cb687a3 0x9f41b4824b07a2) (w 0x156c052809f08ea 0x2f401180f703be 0x1424286800d1606 0x28fc7ce821d0422)) (q (w 0xe9c0a9815b173e 0xcdc6d78247069e 0x8aa011cf7d0e7a 0xd3c1d3815b1992) (w 0x1dcc73b409f869a 0x11d66cf8eb6843b 0x27a2d2c0bd0019 0x124204fc023066e)))) (q (q (q (w 0xa7419484b7122a 0x12de03f80a704a6 0x12dc0ef817f1485 0x56c0ac800d005a) (w 0x36bc41a8ae3074e 0x3df439e83372262 0x27c27184e50046 0x56652f874e813f)) (q (w 0x273c4d487670f75 0x43444ad8a15143a 0x19e452444b793c2 0x276c36187670e42) (w 0x275c4c089991386 0x17063b3854e8b53 0x151c2e887bf0f4d 0x167c2858f7d0a5e))) (q (q (w 0xcdc3b987190d62 0x168c2cd84910e7a 0x25622fcc4e50a1a 0x3de43a282590172) (w 0x8ac58180eb0ab6 0x1c3c483a702ae 0x17443d388350016 0x1c64358859f07e2)) (q (w 0x1cf427283370ee6 0x36bc2d1859b0922 0x2c0c0ab8ac88173 0x142c2fc80b901ee) (w 0xfc419b84e50a1a 0x7de52081f68173 0x1e9a036c59f00d9 0x3ef22fcc7bf0d62))))) (q (q (q (q (w 0x265c4e6891b0d86 0x14a437787670e8e 0x3dc1e8806c8caf 0xcdc05e8b030172) (w 0x55c2cf873d1efa 0xe9c32b406d9b5e 0x195e2bc8daf073a 0x3dc38c83d10bf1)) (q (w 0x342488b030ee6 0xcdc0fb802d0b4a 0x166c2cf873d1efa 0x16966d781570b46) (w 0x1d9c78b45f98a16 0x124235ac7830f0e 0x29cc35a478b843a 0x43143a587bf9236))) (q (q (w 0xa6c65c8e730a5e 0x2bcc24847c78e8a 0x1b23e6d099001a 0x12443b9834f0b4a) (w 0x1e2c3e387cd0016 0xe741d387450cae 0x15e42cd85a31b5e 0x1242036c3370e7a)) (q (w 0xcdc03685a5a182 0x1b62d1859b0e7a 0x166c39e83370b49 0xfbc15b45a58b46) (w 0x15a457182530102 0xb428585310a96 0xa6c39e8337106a 0x288c2e08a1c856f)))) (q (q (q (w 0xa6c15b89911352 0x1c64358861b001a 0xcdc2488773043a 0x17e215bc9cf0e7a) (w 0x2e4282844718ea 0xf4411586b10f62 0x87407b834f0e32 0x2f42488b030ee6)) (q (w 0x169415b80070016 0x167c39e833700da 0xe9c1ce85a30b36 0x94a036cdaf02ae) (w 0xa7205ccc3f21a6 0x2b8c05c8915049e 0x9411481230652 0x1cf419b883516be))) (q (q (w 0x2e60068a270536 0xb440f982170809 0x2e4513883515fe 0x56c1d3839d0b3e) (w 0x139427087131b5e 0x1b438784910a02 0x2e639e85a30b36 0x1c845028679130d)) (q (w 0x2abc3df874f0e96 0xe742bc834f1f3a 0x13942708daf074e 0x1b605c833700da) (w 0x267c4c387bb12a9 0x1bbc3908a03140a 0x267c82a89548173 0x33c28b41579406))))))) (q (q (q (q (q (q (w 0x8b4172837501a6 0x2efc13483ab02d6 0x82413783ff0112 0x33e33c8309227a) (w 0x265c6d08e0908e9 0x283a14dc94b1342 0x33c15bc95720aa 0x1da067c1570536)) (q (w 0x268a03bc97f0ece 0x33c0abcf431e3e 0x294c4228b2514e6 0x249448d87bf117e) (w 0x2e403b874b1232 0x3c6c4d040b98b52 0x82415b40cf9296 0x294c4228269019e))) (q (q (w 0x33e4f5874f124a 0x26243b386c31795 0x262c4bf897b1292 0x210c82240cf819e) (w 0x274c10486790e9e 0x26644ed898112a2 0xc244c740cf819e 0x6bc33c8158856f)) (q (w 0x252c4d089a312f6 0x6bc33b8158880b 0x262c4a489831312 0x27ac18485c282b3) (w 0x37320acc40502b2 0x1d9c33c8a490de2 0x270c4ed89810d86 0x2f043a744059332)))) (q (q (q (w 0x260c3b386c30cee 0xa6a23ac98b12fe 0x1efc5298a7302ae 0x19e43a789251236) (w 0x57a0abc9a312f6 0x6441ba829b97da 0xc240678b47045a 0x55c0ac83ab13d6)) (q (w 0x10140ab8475080a 0x55e7408a48819f 0x26944ee8d0b1319 0xdd6566850c82b3) (w 0x1bdc43d8b250c55 0x82436187bb20aa 0x24bc60e862c880b 0x19ec18482090d86))) (q (q (w 0x2e7c06784b688eb 0x2c16883ef147e 0x129413980230456 0x3df40dc84470916) (w 0xe9c1ce873d00da 0xcdc1a7802d069a 0x140c86c80fc819f 0xfc465a837109c2)) (q (w 0x2c16881f103ee 0x10c439e8337069e 0x9f41ea809a83ef 0xda42b8409b86e2) (w 0xf4405581551606 0x11cc04d824b04e2 0x14bc2a484770a82 0x2f428490510106))))) (q (q (q (q (w 0x3d2412380231f3a 0x33c21881f70456 0xe9c39e806d1efa 0xcdc1a7802d069a) (w 0x3a940fb822a8137 0xb41a683a70e7a 0x2f604d8337069e 0x5fc07e83ef173d)) (q (w 0x8ac24d800b05a2 0x1294139802302a6 0x2f40dc84470916 0x1cf4036809b1e3a) (w 0xb41a683a7073a 0xdd2011c337069e 0x85c3178f4909ca 0xcdc1a7806d0046))) (q (q (w 0x2d540a140238e7a 0x152c04f815f07aa 0x1384287839d0ace 0xe9c115802909c6) (w 0x13945578f9d069a 0xd3c03680230a1a 0xf540af402d866e 0x57a04dc1bd16aa)) (q (w 0x26c24280fd087e 0x1394270873d0ab6 0x45414d81188137 0x27c016809a813f) (w 0xe9c11580250052 0xd3c2728aaf1f3a 0x8c287850d09c6 0x1cf4036834d073a)))) (q (q (q (w 0x2e425b402d866e 0x27c016854718ee 0x3df411580250052 0x134c1a683a7073a) (w 0x143c7ce84e309c2 0x8c28684e5155e 0xcdc1a7873d00da 0x266c3b38c58804b)) (q (w 0xc244d18997133e 0x1dc52983ff02b2 0x16a43a68919124a 0xc24808402d9972) (w 0x26a450e89910ece 0x431401689e1139e 0x18403884911ad2 0x3d5c2a5809f08ae))) (q (q (w 0x32d41b88ae3022e 0x9416881f10756 0x13942718f9d155e 0x143428784d309c2) (w 0xd3c1ce83a70046 0x3df439e806d069a 0xeb46f94023866e 0xb6798811e804b)) (q (w 0x95a036c6c317a5 0x9640324071804e 0x26e3748d4480ef 0x29cc55e8a310e95) (w 0x44a04fc87b10fa 0x99416b84d7017e 0x15942f1897b0126 0x24d419b87db11ca)))))) (q (q (q (q (q (w 0x28c44d28995126e 0x1d3c3b8871f0e46 0x3c6c2c681af0e96 0x5e482c40b9813e) (w 0x3a642f184990ec6 0x239476487870f06 0x2f648d892314e6 0x16341d581af0172)) (q (w 0x2e604f8f1b05ba 0x3a64363817907cd 0x29cc4728ec90f0e 0xb742c6891b1246) (w 0x33e04f8f1b0172 0x158c1bf82a7029d 0x1fb45e288d70b8a 0x24dc0bc8869103e))) (q (q (w 0x1c8c5188f4b1256 0x1d2c3b886f50dde 0x6bc05c830d019e 0x3c6c16e858d194e) (w 0x22b444e40b9813e 0x1fb43ec8b9711ae 0x23942f180930622 0x28c47a5893502f2)) (q (w 0x6bc3a587710dde 0x3c6c16e858d194e 0x2f405c82a3013e 0x163404f8f1b05ba) (w 0x16343ff40b9835e 0x33e33d8da4817b 0x370428a80df20e9 0xc0c159411589aa)))) (q (q (q (w 0x18c52c81178506 0x1e1449b881f10aa 0x68c2c686c30ece 0x54e2988e7e8287) (w 0xf141bc82e30f21 0x25459e8c0082ab 0x1cd476841598a8e 0x3c4ae41f78a7e)) (q (w 0x101a12bc0171402 0x1b0c0d942658352 0x9c63e089468367 0xf1c1bd81730f25) (w 0x7b639e81ec82e7 0x1422139c5b30a35 0x23b41ff427d89c2 0x294c5398c9b0f22))) (q (q (w 0x2464492891b1582 0xa0e3b080170e3a 0xa0a14dc7790e31 0xebc3d442a78766) (w 0x344a16bc7770716 0x1dfa171ca5114e6 0x3b6a188c7630d76 0xb1c13f43698e66)) (q (w 0x9c016427f8882 0x35a477c8cd6805b 0x3f8c3688f78858f 0xdfe46e8e9886eb) (w 0x259a1d7c8f11609 0x32400c43d1873a 0x1fa44338a5118c2 0xf240d688c91182))))) (q (q (q (q (w 0x3746fe88770796 0x1d842d984d504aa 0x146a00cc5870e52 0x22fc0848e7921be) (w 0x19d469a410981ba 0x1fe43638c6284ab 0x2e221eaca730f0a 0x373c83643e78192)) (q (w 0x3b9c44743f1865a 0x5e469c84510072 0x313c1188239046a 0x24943ed8a6706c6) (w 0x246445f851910ee 0x1fba218c0dd09aa 0x16d4093851b153e 0x10fe19b8d50824f))) (q (q (w 0x2dba220c767150d 0x1db470b447381e6 0x126e1e185ba88ef 0x1b1415c849f0c59) (w 0x12de5938624893f 0x135e3b98f8d0f51 0x2d92280c33d1695 0x2c2453885038e16)) (q (w 0x39d47cc455b8a96 0x145413984d301a6 0x16cc392845d089a 0x31d405445158c3e) (w 0x3b42054d0790a96 0x27bc28a8a1b0a06 0x116c4a1882d0152 0x28a483c85112046)))) (q (q (q (w 0x174a28ac54b1d72 0x2b2c29080f11f82 0x3c8c27087351e32 0x3ddc7f185151412) (w 0x3ae483c855b1442 0x3c61fc89fd0a96 0x3c8c39a8ad50d29 0x3b3c64289748a2b)) (q (w 0x9cc81680d3139e 0x8e4539882d137a 0x3c0c49e8943045a 0x28242d99023089a) (w 0x263c51087250a2a 0x27bc75c8a290a96 0x2a0228ac3f91fc6 0x156e76789751fba))) (q (q (w 0x32144e7833908dd 0x25d40e390ea88df 0x1bf46d289a708de 0x156c069851709a6) (w 0x2c94539882d11ca 0x16cc811893d1286 0x28a42a58a0921de 0x407c1fc8fe31d72)) (q (w 0x10341a9446f9436 0x142c7cc80270246 0x3af423784e11e1a 0x11be2a5898f0a2a) (w 0x1a5428586311ca5 0x29c43ae87090e66 0x142a237c54b08de 0xbd438483f308f2))))))))) (q (q (q (q (q (q (q (q (w 0x284c7f18e6103aa 0xd4a17ac54b07f2 0xfce4d383a10af6 0x1c5c0fa8e210019) (w 0x7d61a9834d1592 0x286c35c868b1efd 0x2c945398b050f0e 0x25d4811858d127a)) (q (w 0x288475c8a290746 0x263c0fa83f305ea 0x2cea0faca0908de 0x15e417acb050d86) (w 0x286c3b08f1d07e6 0x263c51081f51116 0x7d62378eb91452 0x11bc0fa87332101))) (q (q (w 0x1c01641f593fa 0x408a016cf990a16 0x3c40fa446f9ebe 0x8a40c1863881e3) (w 0x3ac1b741f58886 0xf7c0ee451587be 0x13a407685268ab7 0x15962b98c488ac7)) (q (w 0x159e10082071499 0x3c7c107884d1149 0x15c63088bfa8ad3 0x18b22d2c7390439) (w 0x3a9c67f45a99d4e 0x24c13745c18c5a 0x170e0d680390bc6 0x2f822e2ca450f0d)))) (q (q (q (w 0x4222fccb2514e6 0x42638f8671089a 0x21ec5928a7300d9 0x184633c8209227a) (w 0x29cc592820900d9 0x5ac17291488c5f 0x294c1ff826904de 0x1e543c042e5908a)) (q (w 0x1ed43d546578f06 0x29746e246c59ec2 0x3cbc84a46e98e96 0x59c16d808f04be) (w 0x41dc200835f06f2 0x1c8c529886710da 0x206a16dc3ad065a 0x1e0c0588561028e))) (q (q (w 0xdec0b384011492 0x294c16d8a7306c2 0x249448d8a6710d2 0xeb419687231232) (w 0x23b43c840b18ece 0x33020a3c7611936 0x59e07583431c0e 0x42aa16dc3c71531)) (q (w 0x36da1a1c6790c5e 0x246a05cc0b9013e 0x8240a143618c5e 0xde63618a488287) (w 0x1d621e3c73b0f51 0x2d122b0c7350a76 0xde433c883b1256 0x1bd639187670786))))) (q (q (q (q (w 0x1e2e06c81930219 0x2c823cac19f2011 0x239a09cc3390272 0x174417547bf8672) (w 0x1f3655783288f8f 0x6242e847c18f82 0x1f863b68aea8fb3 0x1f963b2857d0efd)) (q (w 0x298a3f7c33d1605 0xd3c78e8ad515ca 0x1c6476a8a711eda 0x1fc619c877709c2) (w 0x246a3fbcad514e1 0x152c3ae481185c6 0x138429985089037 0xe641e9840e903b))) (q (q (w 0x20f629e8cb29077 0x48a421c5871681 0xb9420345058a0a 0x40c44de42e594a6) (w 0x21264ac898f1412 0x178a427c5910ffd 0x6b40464853835a 0x89430990f8811b)) (q (w 0x216601f8d048c27 0x9aa3f0c5b30fc1 0x33f2045cf390116 0x12ac26746fb8df6) (w 0x52e0a581108957 0x2fda144c5810511 0xe5446c44cf8212 0x1ddc1e348658672)))) (q (q (q (w 0x2b6451043c787b2 0x1a5e31e869690cf 0x1a4a22cc63d08b1 0x18f422d46938c7a) (w 0x185e30b8a2088b7 0x298a30ec63d0c39 0x1964510486b8c7a 0x193e3278a208cb3)) (q (w 0x2882439c63d145d 0x198c510465d8cba 0x197e32f8a208cc7 0x2882330c6611441) (w 0x18f437546678cce 0x94e31e82528dd7 0x2882340c6811441 0x1d0451046858d0a))) (q (q (w 0x1a263448a208e83 0x2882341c6831441 0x1cfc51047338e66 0x1ce639c8a208e7f) (w 0x1a5233fc67f1441 0x92c51046958c7a 0x186630c8a208497 0x2882372c6e51441)) (q (w 0x115451046538ca6 0x9361268a2088ab 0x2882122c2451441 0x93c510465b8cb6) (w 0x21d657e8a20849f 0x288243fcb491441 0x323c51048879772 0x9261248a20913b)))))) (q (q (q (q (q (w 0x288244fc63d1971 0x351c51048a79a7e 0x22ee6f78a20915f 0xf6a45ecd7b1441) (w 0x38ac51043db8c7a 0x233e6cb8a20918b 0x288246bce671441 0x3cb451048db969e)) (q (w 0x23b66bf8a2091c7 0x18ca478cd411441 0x147c51046338c7a 0x23f67998a208a3f) (w 0x2882481cbd71441 0x35a4510490f9dd6 0x24565ac8a209223 0x2882273c4e71441))) (q (q (w 0x2aec51045cf8b9e 0x24be31e90c4923f 0x2882024c0491441 0x2a8c51049339766) (w 0x252e7e18a209287 0x35ba4a8cd851441 0x18f407149558c7a 0x15562aa8a2081c7)) (q (w 0x288232ac6551441 0x2d4c51049579792 0x258668c8a2092b7 0x25920fec63d03f9) (w 0x86c51049658c7a 0x78e31e81e28437 0x2882038c63d00e1 0x18f416b421d843a)))) (q (q (q (w 0x16962d28a2085af 0x28822b8c5711441 0x18f421f436986d2 0xb1e1638a20887f) (w 0x5a31ec63d0fe1 0x1a5439947f18e3a 0x273a4b3c75d0eb2 0x1c743a4496f872a)) (q (w 0x25e6785852692ef 0x23c24bdc52f0a41 0x151c28549858ea6 0x16dc6ca85de9313) (w 0x26362278db09317 0x264636d867f0c6d 0x1e7e29f879f0eb1 0x265639183371379))) (q (q (w 0x35124cbc20916a1 0x79440b8e390582 0x1cf419f83950f7e 0xe5e53f8396867f) (w 0x277a19fc33f13bd 0x1eba40bc9cf072a 0x1c8c35c87af8b0e 0xe5a4ccc9fd1426)) (q (w 0x104a14ac2bd052a 0x10421cbc7b714fe 0x26643db839705da 0xcfc1ec87bf137a) (w 0x12421cbc9df07b2 0x39a24ccc4b319e2 0x1b1436984910b9a 0xf6467087770f12))))) (q (q (q (q (w 0x32840f989908b9b 0xb041a5499b8652 0x239c16b899b0583 0x1ea42e684af0672) (w 0xe5c5138f611ef2 0x277c1ec87770f12 0x266c14a87d8872f 0x15cc24884af02a6)) (q (w 0x1b1446c88e705ae 0x3d844cc87770f52 0x17361ec8ce10f12 0xe2465082bd0821) (w 0x1424298854303d2 0x26642e68717068a 0x1e247b086c50f52 0x17361ec8ce10eee))) (q (q (w 0x6ec491876b12e9 0xaf420a874b0322 0x6ec44e8ca08377 0x13841e382d705f2) (w 0x1ddc50981e90e76 0x16ac1c389bd0e46 0xe5c2e68a2710ca 0x6ee4ef83d9067e)) (q (w 0xbb414f81f306a1 0x6ec14a85ed082a 0xf64432838719c2 0x12cc257850f13be) (w 0x219467085730922 0x5744ef83d9072e 0x5764ef83d90eee 0x15cc0ddc8e90921)))) (q (q (q (w 0xe2438587170f56 0x1ddc670815d11ce 0x5761cb89df07b2 0x12443678ccd158d) (w 0xb0414f41e991d2 0x1ddc0f4870905d6 0x5441c386af07b2 0x19a452340098012)) (q (w 0xca425786370f0e 0xa5c0f981fb0da6 0x5462c686af0d72 0x3409e80bb0375) (w 0x6ec00380088377 0x1abc391897502a2 0x1c2427087c68013 0x1ddc7fe80830a1a))) (q (q (w 0x1f020a8c3d91ffe 0x12bc0a8800d063a 0x3ffc09984910966 0xf641c3800921e6) (w 0x1efc43286af1426 0x5743db8f79144e 0xcfc4de8817072e 0x277c4e7878907b2)) (q (w 0x289c07889588013 0x2abc111832881e3 0x1e003833906a2 0x546270873f0e31) (w 0xa1c0aec2a30651 0x2d741a58ac9155e 0xc740c34007800e 0xd420c3c00b052e))))))) (q (q (q (q (q (q (w 0x6ee0058b570f9a 0x273a0f4c5fd1425 0x28e45044007800e 0x2eea0fdc44b08aa) (w 0xa1e20982ef02fe 0xa562d585b315c1 0x2f1c1168f63139d 0x2564424821f009e)) (q (w 0x25ba14bc9bd1412 0x1fdc0788aef0786 0x3da47f182970202 0x26f43a284ef07f2) (w 0x25647e586e2852f 0x5c5148f610fee 0x1d144de829713be 0x183214bca0913de))) (q (q (w 0x202414fc8bf11ee 0xdb4069822d0222 0xaf619b8737157e 0x444069843f1069) (w 0xeac6e2887d101a 0x43940118d57057a 0x1d1400b8a290f66 0x282439b844d2122)) (q (w 0xaf64c78675007e 0x16cc074837f12e9 0x277c7bc8fe31efa 0x3afc4c78675057a) (w 0xa5c39b87f712b2 0x27bc504844d2122 0xaf62a5811c852f 0x5a43f481ad12b2)))) (q (q (q (w 0x3c20b4c0d30322 0x12fc57480db02ea 0x27f43a281690bc2 0xe647b54169910a) (w 0x26f2160c9df139e 0x2a7c49f87e11efa 0x5a2160c9df0582 0x40343c782d78db2)) (q (w 0x1932175c5b30e4a 0x5a411686d90d3a 0x310c1d583c518e2 0x25144a0886d1046) (w 0x34c06e89bd05d6 0x5a622685b30e4a 0x3de439282c11fc5 0xbb62a58ece8583))) (q (q (w 0x26f44e787370309 0xbb44ac80dd02d2 0x5a606989fd028a 0x3ca447d823705ad) (w 0x208c0b4898f0cea 0x1e042c582eb1282 0x9cc64e870119aa 0x277c16090711cd6)) (q (w 0x3f8c2d987250ec2 0x23744f7844d1ef2 0x64415e41699256 0x237474c8a8112b2) (w 0x286c1c889bc830b 0x1e4c1d58297157e 0x11340c288f71582 0x1c943b080d313de))))) (q (q (q (q (w 0x26f20c2c5b30a22 0x31d414bc95901ba 0x116c0c285470152 0x3c6456540a98a22) (w 0x61639a85311e46 0x5a417680e9052d 0x11342d980a912ea 0x27bc7bc8f771fc6)) (q (w 0x1d6c75287590cd2 0x454c8488a0907f2 0x2d92074c0d3030a 0x3f8a0b4c70b0d22) (w 0x5a440d8f0f0152 0x3744ac8ecf12ea 0x3a47b08737137a 0x61450483f922a6))) (q (q (w 0x2afa054c9fd01a6 0xa5456840e987be 0x1d9c2c680e91452 0x1cdc5b189cf1426) (w 0xec59640e992ea 0xa563fa88c082d3 0x3df44ba81a301d1 0x115c50980dd137a)) (q (w 0x151c2a18a0912b2 0x34c05481850a96 0x3c2478840a989de 0x231c0c88ad081d3) (w 0x207407087670af2 0x181407d863d139e 0x277c00b8a2921ca 0x1d14074850115da)))) (q (q (q (w 0x14c4293818d0b56 0x1164720873509c2 0x14c439a91531da2 0x3ee2a9896081d3) (w 0x20a0c2cb670f55 0x67c62d429789ce 0x240a089c113021e 0x67e125890f09ca)) (q (w 0x27ca15ec52f10fd 0xcdc38d42c18a66 0xbae22a856285af 0x2b7a176c2590dc5) (w 0x307a17cc4e5155e 0x61a194c35303fe 0xcfe3998619153a 0x1ea40f982bb1941))) (q (q (w 0x2c2c1ec87bf0822 0x1d7c3b389cf072a 0x1cdc075843e8577 0x15c413f865c8697) (w 0x1a340258c4d08ae 0x250a13fc1f701c6 0x142a1bfcc97203a 0xd4c38b833b1e92)) (q (w 0xe1e564854b069a 0x1b821c4cf611d5d 0x26ec3cf439185d2 0x2c3a1cbc7370a7e) (w 0x404c67143998aa6 0x32ec1b58118878b 0xcdc1b98d991506 0xd861b08e628233)))))) (q (q (q (q (q (w 0x19521b5c59313c9 0x7448a543738a92 0x1bbc37b8f3e83a3 0xcec108834e878f) (w 0x1ce41268dc88423 0x139e3b08a48887f 0x37a413680390f95 0x29442c88f448a03)) (q (w 0x19ac1bc45cd94e6 0x1921bcc7610e3e 0x3ac5b740658046 0xa8c1d0809a8bfb) (w 0xc6c1d084108137 0x1ed41ef84168637 0x233c00589788c0b 0x3342306c73508aa))) (q (q (w 0x110c45886390af2 0xe841a6463d8e2a 0xf2466f464d866e 0x3d72335c7910f1e) (w 0x162c5298a732246 0x329c492891b0afa 0x162c2f146af8e96 0x2cc45fa46cf8976)) (q (w 0x194c1b64701a0e2 0x15362a68a128ca7 0xfc23489210e99 0x1154331471b8cfa) (w 0x1504509476b8e7e 0x73e0e78a128a83 0x284a2a1c5431425 0x1edc50945378a6e)))) (q (q (q (w 0x1e7e3dc8a128f1f 0x284a2a8c5511425 0x17bc50945458a8a 0x17962f28a128bdf) (w 0x284a0e6c1cd1425 0x167c50941c98392 0x13162628a128b3f 0x284a2d0c5a11425)) (q (w 0x1724509459d8b3a 0x171e2e38a128b93 0x284a2e5c5cb1425 0x17ac50945e78bce) (w 0x132e2658a128bd7 0x284a29ac5351425 0x14b450945398a72 0x17b62f68a128a5b))) (q (q (w 0x284a0eac1d51425 0x166450945978b2e 0x70e0e18a128b33 0x284a0e0c1c11425) (w 0x75c50941bd837a 0x74e0e98a1283af 0x284a2fbc5f71425 0x17fc50945fb8bf6)) (q (w 0x17462eb85d08bff 0x76a2e9c5d70ba5 0x175c26641db8bae 0x13462eb84d0899b) (w 0x169a2abc5d70aad 0x175c0ef45a78bae 0x15762eb855c83bf 0x11a2ebc5d70f79))))) (q (q (q (q (w 0x1ca423b404780fe 0x1b163c486c488ef 0x9ca175c53d05d5 0x19b403342738e4e) (w 0x14f63958bf480cf 0x5ba393c72b20e1 0x19d442c416f8e52 0x1c0639587008f67)) (q (w 0x5520b9c76d02e5 0x1ed44c241558eda 0x49e0cb81268f6f 0x1832032c25900c9) (w 0x1ca42dd41978d0a 0x45639781148b77 0x1d62306c7290cd5 0x17da335c7350a6e))) (q (q (w 0x25ea053c5fb014e 0x1b6c5c845f788aa 0x150432a47b98d02 0x1ef60ea811c8cab) (w 0x1f0639986850eb5 0x152c0168f0d1069 0x1f1e10f8f94805b 0x1a9c125840904f1)) (q (w 0xcdc341821f186a 0x132c0eb85fe84f3 0x31c63689748813 0x161c40887468f9b) (w 0x1f8600789588fb3 0x15d62ba85770e31 0x192223ec4cb08f9 0x24ea265c6ff06b2)))) (q (q (q (w 0x92c48f47f58102 0x7c60f882529023 0x1d6240bcdc315d1 0x165c248481b8aa2) (w 0x222445248238b3a 0x17da436c42b10b3 0xdea2fbc73f09c2 0x1c6243fc32d0786)) (q (w 0xdfa463c3370e82 0xe8c56448d986d2 0x1a1e114868691cf 0x53609480bf0299) (w 0x309247dcbb51451 0x1384875490393da 0x283429c8902923f 0x1a6c36449038e42))) (q (q (w 0x1d0440846c98942 0x1cec2e487aa9023 0x24ee5238c849243 0x41dc200808f05b1) (w 0x2c45338a5317b2 0x1d241d68919124a 0x7a216cc32d0e46 0x2bd41af49418966)) (q (w 0x250e11c832d0f66 0xd06638834104a5 0x316a4a2c1cf0829 0x2db410383030616) (w 0x8e401f87b304aa 0x25ee3618c3a92df 0x30824c2c3790de9 0x20a0abc72302ae)))))))) (q (q (q (q (q (q (w 0x15aa0e1c1c303ae 0x29220ebc73f08aa 0x2645ad49998e46 0x26620c82d5059e) (w 0x2932167c3b11c89 0x1d72095c1290256 0x266e34882d58a9a 0x43d24cecc871895)) (q (w 0x8d4761499f866e 0x1c741af87911936 0x72409149a18ec2 0x26961ca89c69347) (w 0x6ac3f480d11509 0x379c78f83b70112 0x342c17f826d002a 0x23dc529884514e6))) (q (q (w 0x2464492891b14ce 0x19cc11c8f2b0fba 0x3fba068c72d0612 0x17b43d649a98bba) (w 0xf7c17782fd0c0a 0x14f4226811a8c0b 0x3ac08c411b8ce2 0x13b627690768233)) (q (w 0x19dc78680bd0a89 0xb9c0f049ab88ba 0x11c52141e182ee 0x1e1a023c83d01e6) (w 0x24b4525483d8b12 0xeb41968a689367 0x26ee3618786936f 0x1d0c65d8cbd04f5)))) (q (q (q (w 0xc54109832684f7 0x173c7d484e505e6 0x243c4088683033e 0x2ce20cfc7410496) (w 0xcf44bc42138d1e 0x1b6c32f42f38e2e 0xc9e5418122862b 0x1bdc31289d9149d)) (q (w 0x173e1888db90efe 0x80c19782310fe5 0x2762347c7c91c4e 0x32e065842909fa) (w 0x8c414882e106bd 0x2934425868f03d6 0x173c3608489114a 0x7ae5398311164a))) (q (q (w 0xd7c06a82310f89 0x295a148ce150276 0x2fac05f81110326 0x2632089c2310226) (w 0x3643e58c5b1122 0xcf485b435f81ba 0x1a3e15183f289fb 0x449a0bbc1771a0d)) (q (w 0x28b413b47f38e46 0x243e341898e9023 0xc4c1038b6d0f89 0x1b6c31a426384c6) (w 0x18d63ea8ab08627 0xf423eacdf51385 0x273a1e8c7d5072a 0x1f563f983c318d2))))) (q (q (q (q (w 0x1fce4bf8f6d12bd 0x1f524afc9a513a9 0x37c28b47d5a09a 0xee4141497989ba) (w 0x1da435087f8931b 0x1da658f8cea8d43 0xc0c1858d930221 0x26967429045007e)) (q (w 0xc524e0c6031435 0x19a436b863f0e7e 0x9143b54315845a 0x1a7c4ac42458c32) (w 0xfb40e28cc68c33 0xe7c71d8b7707d6 0x704041439f8eee 0x5e454041c183a6))) (q (q (w 0x92c2228a0887db 0x18fe38f8721132a 0xb8a08cc1191479 0xa7c76249c78b22) (w 0x272e22686710e3e 0x27bc4fe84fb1435 0x180c3368fac89f7 0x46608c8834939b)) (q (w 0x27460ea85450245 0xdf24eec67113dd 0x278639e837d8aa2 0x29323e9c7d31085) (w 0x30c2d688e51b4e 0x2e547a58935003e 0x13540d488430fa6 0x1b5c72d49e98b12)))) (q (q (q (w 0x27c62a485be93db 0x1d024fac99f1451 0x27e6638836f03e2 0xcdc7ba89f10239) (w 0x6060c089f501de 0xcdc0c089f9069d 0x28a20c0c0ef0102 0xcdc48e49f1802e)) (q (w 0x48422582be923b 0x20c86d81d308fa 0xcdc29c89f28243 0xafe30b86b683a7) (w 0xf7465d8319193d 0x11f60e1841687bb 0x2cd43d687750ba1 0x1e3c23e49f587be))) (q (q (w 0x2cc06e84de88fb 0x1ef62a287bc8167 0x11c17d818f21b5 0x14945548c09088a) (w 0x1d0c27084591cea 0x11e07985331e7a 0x293217dc54d12c1 0x182c30484bb006e)) (q (w 0x192406f846508ce 0x23dc14f8821193a 0x13dc45988b9117e 0x113411c872f09aa) (w 0x37c63140378cea 0x23dc14f8c9d0c92 0x1baa222c72f117e 0x1eb438887730bd2)))))) (q (q (q (q (q (w 0x2bfa2f4c3df0d8a 0x150c4a546c58a86 0x144422e8fcb10ea 0x151c3e0451184b2) (w 0x254435588ae8dd7 0x1cbe36d865d11e2 0xa6a3e0c68b1d45 0x1a24122429b8c2e)) (q (w 0x21d60d08e2e848b 0xf72478c31908f9 0x20a125c24b0d12 0xa1c208417f82fe) (w 0x2c7c0298122850f 0x27e633e8db287bb 0x350a4fdc1cf0831 0x19cc54d4a038662))) (q (q (w 0x19cc0088a078e46 0xc0413640118e46 0x299c01280b0941f 0x280c2d74a119232) (w 0x180c31289d90efa 0x7413546258b1e 0x3f3c2d740138026 0x229200ec6fd09b2)) (q (w 0x174226cc7630eca 0x1df63d387a9031e 0x1c623d4c7390cb9 0x32921a2c615068a) (w 0x31408949d98b1a 0x373c5f783631b26 0x43c48c8a67065a 0x44e49287db0222)))) (q (q (q (w 0x280e1888f730efd 0x1d22509c19b1b59 0x19e450ac7231422 0x286655e8068942f) (w 0x16dc0bd4a2190fa 0x16120b7c0d902de 0x1a8c419417b876a 0x138429685088b0b)) (q (w 0x1d942be8ca48b6f 0x20ce35c85c48d47 0x6262b981890ba1 0xd7a029c053064d) (w 0xba410183630116 0x223c14887c51c2a 0x345469b903f089e 0xa4633c87230472))) (q (q (w 0xc9e27284e101fd 0x5be0cd83cb02dd 0x1724490840916cd 0x1c24284419b8a6a) (w 0x16e2a3805a8ae7 0x47e08e8fd7023d 0x1db41bd86650255 0x126e296849a8ccb)) (q (w 0x6ac48385b11109 0x19141738d2d0dc2 0x191a2d8c6031a66 0x6c43f4464785d2) (w 0x157c2f041b1833a 0x161444246e18bc6 0x28962968a949447 0x146c26d80db15d1))))) (q (q (q (q (w 0x44226dc44d0e4e 0x1f6c01d84690122 0x28ae491882b124a 0x126a217c859085d) (w 0x1e7c4fd449b89c2 0x161c10481b290b3 0x1f942e741b38ec2 0x29445928a731a4e)) (q (w 0x10240c245cf8b0e 0x10260d48ad6830b 0x10224fdccb506d9 0x29cc89244098b1a) (w 0x28b643c887b14ce 0x6fe0df818d0239 0x4ba18cc5cb0631 0x1f2406d87cb060e))) (q (q (w 0x8dc4ce40d781ae 0x80c1058e1b01ae 0x10945d2803f0cea 0x843138db9015e) (w 0x1f6c4778f5b0222 0x1aec7a189371262 0x2ba40d7803f0cf6 0x1b6c33f87a88043)) (q (w 0x6341a08b8081af 0x7a206dc3df0102 0x172c47842038972 0x23dc6ee8e6a8417) (w 0xd06395844d117e 0x2c94607801d09ed 0x7633d842114a2 0xf2c6dd8a571dbd)))) (q (q (q (w 0x1aac32e46278e52 0x16f451a879291e3 0xf0c5cd47938e3a 0x15e4756499d865a) (w 0x28be28585090836 0x279251ac9191841 0x29cc17f88a90b16 0x1a8c492891b14a6)) (q (w 0x2ec2454c7230ee2 0x1afc49286a314a6 0x1c8c3d7874b0d8e 0x17743fe88aa93cb) (w 0x3c7c12187d11d92 0x287a121c3ff061a 0x1e3c20b47fd8b6a 0x15e42db4a1f83aa))) (q (q (w 0x11f418c87aa946f 0x148c4b643198f1e 0x25f251cc1af136e 0x93c0414a3fa00a) (w 0xeac51f80f506da 0x6bc0698dc50222 0x23942f184b90156 0x24dc49a8a530fb6)) (q (w 0x3d840d787670f06 0x14c451c8745002e 0x18743758f9900be 0x1d1400b8f610e32) (w 0x76c4ef810109ca 0xf58202 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,124826276785104381853261853),(2,3099206142165107490820),(3,15906340922),(4,140203637866554),(7,5704785945),(8,4464607518428148195369),(9,10920940888539839766533),(10,10920940892388331929605),(11,8523808833),(12,4685909891720541560857),(14,126034243351505880654094361),(16,9409543109994727054325461562042998220181288984592),(17,140202028228765),(18,11437445232199628939305),(22,75264044950195710021140633),(24,1053962173867958469),(27,2089328377352247384891298857541673),(33,8523522113),(34,972865490711093381),(35,76774722604847983913517159),(36,77077470577602801947582566),(39,9187509982984530083992),(41,7969898769482178044049),(44,574473397201542202150809305240),(45,75264266338148941280461001),(49,90673421170501635002310673),(50,77076880088120065333403673),(51,4464575992130506924070),(52,25233924151),(54,14021128834667986133028),(55,4787228079226556281432398797979805),(56,574463724540408509378176524391),(59,9408659227293394673689),(61,222654191878160),(69,732897077616888463572055916561),(70,106395802739669487302393873),(74,75264081839173659937538200),(76,633896633858775467216279543972),(77,106115154419752),(79,176479737225245),(83,9445732885817342435424),(84,1121513418157006871),(88,13909390023211369324599),(89,119989208389033215431745559),(90,130869245464505973024653331),(92,544988885588090905),(94,4501550554418208579613),(101,7221379649562506696173298448048133),(102,12482699315),(103,13134536697924534247465),(104,311997463706380299896682291241),(107,9408961004756339834982),(109,77077249117584829019578471),(112,68916741670855886178033801),(113,75264081699544476282822759),(115,12685107228),(116,1121514519011066025),(120,869260704417824792),(122,6902585571404046193784152180762436580187785486723718600510734010220503065),(124,31133566520765790011596820),(125,1153058407294640230),(132,8377269068681739576208006006104089),(137,513165417376982826521168294360587280973832),(138,56826951243935376399853883689315614724),(139,90673421233555328924459044),(140,106115154387097),(141,36574359970396518426009673),(143,7969894252137246015620),(144,465542171180979666169953503517726382678101),(147,2393564519895237873843224539537430),(149,32039338390617948640468996),(150,1022571720197425513278413840422),(151,402911604487639949898563575517626958413828),(152,77078282319927483605622948),(155,549505682912321621),(156,77078245358863898547544221),(157,118788399289921860918231044),(158,986391133604241540),(161,2048763548169756307540695362773012),(163,115466435870715136151371825),(165,84628238598039886771691528),(166,85837127659278206108901395),(168,9224389968582357172326),(169,1121517267924459716),(170,115464000900497403604779055),(171,4464598511778850594852),(172,77380439965326400684359832),(174,15906668589),(179,9408663729242950017171),(180,99135754568056224639819793),(183,130881457555898974932819993),(184,4464643526332030230569),(185,115464000900497403604779039),(187,32040076422541273759055895),(189,93696104951670452951334959),(191,95668317380752),(192,824251101457096769),(193,1859748),(194,5192928283521803696387161423618144),(195,75565907353110007013286051),(196,122609909063777),(197,107598382910851810973163597),(203,41376805728231016304273206454525296742),(205,77380661420831976885592160),(207,75566313294072368422264934),(210,1441187617638162449),(213,4649079464410648657936),(216,1765464384605634593),(217,38387121451963263624781865),(219,10330361342607443001349),(220,125357748953229),(221,130304745816227),(222,88521357631584),(223,1004421477112733849),(224,95668317397088),(225,106114550341728),(228,88521223381088),(230,88521223315552),(231,106113677893728),(232,972883633726759057),(233,118209782161504),(234,106113677860960),(235,8154447287659701805158),(236,1261042532360593416),(237,864779649611399265),(238,118210252169369),(239,7084274890716094791777),(240,274851706446271379486489632784),(241,74357535088955371765809255),(242,135252682399910),(244,9445732885816805687392),(245,312064763486805923853515249992297043929933356560695300),(246,1148520721599053990),(247,124825206662251983023669283),(248,783718705347731559),(250,129757741752453),(251,1121522215726424217),(253,846811742735971365320258936857),(254,41543162098845212495303009005561208935),(257,9445732885813583937617),(261,77077249117588677713010784),(263,208912914161709),(264,1384611),(265,8449626716386238996644),(269,77380661420814381813465190),(270,9408947492306915049574),(272,36876074875919419876884488),(275,8707894651364685750405),(279,208912914014237),(281,15237474508084322050083),(287,1765446791144415257),(289,7708107960029395431205042047402008),(290,968384432145981542),(291,1148518522240229545),(292,9408884436961980653670),(293,7416460417374965014630),(294,100616522457190),(295,100617059360870),(296,100067035119783),(297,783718705347706983),(298,89464311009550906924777497),(299,1144030863786180673),(301,5679683812952524867488520520015880),(302,11074297900),(305,4382510264052988681596956741799475497683533840),(306,1441205211434975261),(312,842263300472537112),(313,12618144956902162350102),(315,11007049860),(316,1031430429822230630),(317,7932969247040450404496),(318,120960776331477),(319,338962115859356504359867089776692574756997),(321,1697926885352677438),(323,9445602264933595406487),(324,186923084324884),(325,1783461189653897241),(326,1585320401322631191),(328,3992255389855853776679693947777307056346963972),(330,103669890460897385476931610),(331,77078245372369197857898598),(333,9076856545638803193958),(335,1022574139598789424553990078486),(336,1153058410315030624),(339,1697926885352677435),(340,113943656854663997803528208),(343,1531271707766267929),(347,92363339210797),(349,1153061708849750139),(350,7933059333877948137574),(351,9224444023324234039398),(352,968391030155395225),(354,10920972448372451778596),(355,633902377805976660794781483110),(358,120960776315049),(359,1441205211435065375),(360,1107989974220054691),(361,584373592526986848661799149701),(362,1153058409375408224),(363,15369429125),(364,544992733879033911),(365,115464000900485858732531741),(369,229254349103124),(370,8782540878925962616342345777643544),(373,9076766468696171503718),(374,1148510821765619737),(377,74356907868122320521814168),(378,4501469480278261342249),(380,1044961022195704019),(381,1153058407294222432),(383,1441187618577834029),(392,208914390753372),(393,1062977070777532518),(394,1031442519617773607),(395,106114751766686),(396,631424986975937237980437356640),(397,1153027620231028905),(398,102815948365981),(399,1153061705292816544),(400,8560194579840548241553),(401,105564995944616),(403,959382731321753751),(404,2854758114638231385315139816026739579228987400),(415,5071218959434718437885429394202726),(416,562189010621888952253021714538878055653449),(417,66527231844393),(418,9224480048271284723875),(419,7010609527554449784979),(421,75262384536037101197746279),(430,1396149973036613654),(431,3991994021096221436962720837807988903877148676),(432,4464643547775124217897),(434,125906699305093),(435,11437553315291882373142),(436,136902687793254),(437,208912377028637),(441,1031441426146336870),(442,1157561999271043136),(444,572023680042573869),(446,1148554810687168608),(447,616563358389612621665173446758),(448,3689546993468761587716),(450,77380661294717442551406770),(451,136903493386393),(452,1153058409173819518),(455,1022576860309072855975221190697),(456,1648386740300103743),(459,77078208510423842835325081),(460,1121531562515046553),(463,9408681745840482754707),(471,1715928089655353385),(478,9076856556085707235506),(479,1783460091014864912),(482,4686017995155102572589),(483,4538444037068069576740),(487,970648358311206202707257393174),(488,103908144267292),(490,567611261144640453711575161008662515957764),(491,13134563722822712401961),(493,9187347844052028670055),(494,905311496300535904),(498,519972560624373215246591677533022528831518),(499,12544200348022356516869),(502,12986944711692143288349),(504,51509978307092269850572739081467461636),(505,1581100),(506,8154420250116200046739),(507,1144019321196298385),(514,30528955919900198123675673),(516,486442090432430109),(519,7121298999746992775321),(535,32040223973972566092587012),(536,7646760600723223946973118197997593),(538,125908578640041),(541,702608275677863961),(543,1148524020133814374),(544,15237542083521692524594),(546,68623504908040029466372902271553159172),(548,9187505485984119988377),(554,118210990497894),(556,13423403111),(557,14362927207),(561,6751994776918969589852),(567,4685927911616743456813),(568,299617156656055272673961721881),(569,1148536115030319257),(570,30528070476184660065198088),(571,1720444884026351671),(574,9408708776785371054176),(578,959382731590189211),(580,222658218901580),(589,8377167544907711762738939083317303),(591,881503981245039526144649830436),(593,94905178264187172429381674),(595,8560284664479895593158),(597,114912388055181),(600,16577470621),(603,13909331477518141374532),(606,274854729019146898384798203934),(608,77076917161775289605742762),(610,114912724066400),(611,1031445275377049801),(612,257522056241844270895053586437),(613,886400735277397584968231051287),(614,114912656949345),(615,633902373599691117791224979481),(616,114912656490593),(619,77380661402828574096343218),(620,26576117836),(621,465525886210972107575158484122153913622544),(623,14647120165776485146642),(627,572023681049264232),(629,1126035161941237907),(630,4464643526331828985904),(633,4501460470879513813033),(637,68916594038297671969849364),(638,1126035161941205139),(640,402911603513987728995903871717833168855058),(641,1112507869512138921),(642,8154420255612885737608),(648,42540346752140164858520735781470150681),(649,9261296970277639069883),(650,77078097667812220329992339),(655,1121496923871871078),(657,436884901942714397),(660,67078330318940),(662,119311441764448),(666,119311441666144),(667,136903762042976),(668,119311441272928),(670,1693419987257712713),(672,119311307448416),(673,136903762026592),(674,119311307055200),(678,136903761928288),(679,549495786166394921),(680,136903761535072),(682,1121505170209136742),(683,8006850814871858249825),(685,1148536115432972441),(686,9150562458240732561505),(688,140754200223945),(689,9076770979995400216723),(690,122608030015634),(691,32039854976019254292553746),(692,217728804364333),(693,9076793500193768792262),(696,1062975417483559014),(697,135804451750101),(698,1108009767845380251),(701,103365704196140),(703,12987079838376621506589),(706,15237542090670196015154),(714,32040076413534074370097180),(715,121510733455456),(716,121510732996704),(718,121510330736736),(719,121510330343520),(720,121509793472608),(722,1148547111690059878),(723,995415378107793505),(724,881477691019204191630880645156),(727,59157542089216054596756726302042636292),(728,3991994021428548795084740422148138633490120720),(731,120960709206112),(733,8377170021392622506955995978620983),(735,14228119617),(736,7221065244830021790680017902805028),(737,7140141072424295327036539052171281),(738,25300926556),(739,140202699612256),(740,140202699579488),(741,140202699120736),(742,1878060423945887764),(743,1032474637598514428479556362265),(744,1004422578033639521),(745,1144036915529629793),(746,1031445275444158597),(747,141304291393633),(750,224307687669805),(754,122610379333728),(755,122610379268192),(756,633902378322701689632673161319),(757,122610378874976),(758,122610110439520),(759,141302077005920),(760,15369461929),(761,140203772993638),(762,1031443076219478204),(763,999917329072070758),(764,15385071003414905454628),(765,9445732885817342558304),(766,1148520721598849171),(767,9445732883617782431840),(770,5192928283218502199704696095301728),(774,7748194942241212847909474656509968),(775,14499618279578013556770),(776,4464566965137224048672),(777,129207985799341),(779,15772442726),(780,14228324417),(782,1053967672365301863),(784,1062944626661163080),(786,4605588502081652497813914902140053595233902633),(787,6287861432944607303451670386704388),(791,1878058225996505129),(793,136903761911911),(794,12655038445049917136928),(798,114856402431540668499271802),(799,824251650809995383),(800,1031443076219437221),(801,549498532529684512),(803,108203214755541699262930991),(806,12953510061),(807,131407277744230),(808,1783634366762328140),(809,74357756499410106474446950),(810,1031441426145919072),(811,1837677563364515885),(812,131406874599526),(813,131404995551334),(814,9076870068534930620518),(815,9076870068534930358374),(816,1071984267951915110),(817,9076843043636752203878),(818,52174774963043871980353569658660691972),(819,9076870065234516426854),(821,140754200223840),(831,136904835899494),(832,128108474212454),(833,128108473950310),(834,136904835670118),(835,1031429879328112773),(836,128106594902118),(839,1581229),(841,1117020815994716263),(842,1049464070926041191),(843,1117020814115668071),(847,14227611673),(848,126035202699305599795609650),(849,66528373121115),(851,855784546461098086),(852,71335257464938191491080356),(855,38387859416308400714555437),(858,1711493215210012764),(862,4649079464413601824814),(866,1153058408100192352),(868,4095668131704727093292),(869,1058473471150235812),(870,130307497607341),(871,1585320400316342304),(872,69825498636373),(874,1108003718585311379),(877,15369789542),(880,1585320401255923744),(881,1148483880039546905),(882,140203773485158),(884,4464643543924417740825),(885,136903493492838),(890,38387859344253005297279021),(893,4464643549973879365683),(896,4464575988282216300617),(897,11437945130108731146265),(898,7896026154417957109785),(899,36573585004457047556947993),(909,36574359835272035051053081),(915,12618036868861838114889),(919,5152348607824586634042575601074278),(921,16712130662),(924,17114783846),(927,16577650790),(928,16577388646),(948,905316444572688480),(949,8560307181928007909478),(952,25233924183),(958,633902378359595186577863262305),(965,10330424396301230874644),(967,141304358510688),(969,4686022500403057770527),(970,10330361344806667599889),(971,12101532526851584983057),(973,636378258290560457245764239558),(975,141303955857504),(980,9408911461861702549606),(982,1153061708313116862),(983,545000433346420821),(985,89464311009554755215458329),(987,5213195836635615418790359745437798),(988,1062975420436652134),(989,36875964177433980161040409),(990,959372833770881120),(991,1148524020469555370),(992,1121531562515144905),(993,213862125879372),(994,216056316706820),(995,15369314451),(996,218255339962372),(997,217706389553168),(998,869284893740441621),(999,224852409729028),(1000,224853215133712),(1001,3579082728200118763579),(1002,572023679639806007),(1003,3481897),(1004,4464643547774856110100),(1005,3547417),(1006,4464643547772708323360),(1007,3252489),(1008,10201243713),(1009,3219725),(1010,208914457829467),(1011,1062181872851422762905601449992),(1012,215507366297616),(1013,103366039806085),(1014,220455168622608),(1015,117108324352147),(1016,8523800641),(1017,92362869375004),(1018,97318323159199),(1019,1121531562515144857),(1020,15385134061506068627506),(1021,9076798002144061472851),(1022,103367511445549188005748767),(1023,549505682912378972),(1025,129757943210147),(1027,3350807),(1030,3449113),(1032,11342594180),(1033,125907034849453),(1034,3219739),(1035,46525130010742220987924431815231873044),(1036,792310642867488269104174039064),(1037,1153058410314539104),(1038,120960709206169),(1039,3547421),(1040,3481929),(1041,128657693253728),(1043,140204444549313),(1044,77078097816450251634606258),(1045,3514697),(1046,3514711),(1047,4685909891718796730393),(1048,85837127659277656353087508),(1049,25301983324),(1050,1499300),(1051,3252519),(1052,11611168925),(1053,7121285486199331594393),(1054,1711427238538944541),(1056,3449129),(1057,208913719533627),(1058,3547433),(1059,3219755),(1060,7896107283539995852903),(1062,25502113877),(1063,4501550554418208481309),(1064,3416365),(1065,12986944727638283067409),(1066,3547437),(1067,3416379),(1068,9187347846801344667744),(1070,292170473846215003929512673288),(1072,3449143),(1074,140200686084250),(1075,140754200338534),(1076,3383611),(1077,1053967672365326439),(1078,32039855012065095822385156),(1079,1031415580978757704),(1081,125352446599271),(1082,10330469437795062718469),(1083,12617996332616766644249),(1087,11585127302516443635738),(1089,9408839395470833500310),(1090,216061149134924),(1091,1031441426146426982),(1092,3252549),(1093,136904567349449),(1096,3252551),(1097,1876156),(1100,4464440851152175808532),(1101,12618104422306761334854),(1102,9408965492959381577830),(1103,900812292571865191),(1104,32040223973968167777640452),(1105,4095654622005155168302),(1106,217710416576588),(1107,76775239122699144586920038),(1108,4464548962834684764205),(1109,224307486343244),(1111,1121526064956604518),(1112,120960574849203),(1114,207264116547652),(1115,3449173),(1117,1062975419631042662),(1118,1062975419899781222),(1119,3383639),(1121,114851679511058411918966800),(1122,7121267469050499432550),(1123,1126024165750923366),(1125,138003206545613),(1126,217728804552733),(1127,616564265600477159501667254374),(1128,89464347790447414392070149),(1131,140754199847014),(1132,75264081834659612936314982),(1133,1153058408100339814),(1136,1697910392007295008),(1137,69218936178212807294337126),(1138,3514721),(1139,12953297043),(1140,130306423800013),(1142,136903627710566),(1143,3449189),(1144,74357682721464103521009766),(1145,534836342184368728903346888740),(1147,3383655),(1149,25235013753),(1150,9445881521096176820326),(1152,1130529415317070011),(1153,9371635109464793604192),(1154,2361403943108284235792),(1156,8191327264458147430550),(1159,128108473401384),(1160,1148547110884655206),(1161,65893984296366659362726035),(1162,1062977070777794662),(1163,138003475005653),(1166,1108004267871117462),(1167,68916741679864736780648601),(1168,9445881521097653338208),(1171,94912114086816707875545129),(1172,1396185707433091110),(1174,25569468534),(1175,136353804116071),(1177,9408663734190483832934),(1180,16845856894),(1181,4464643547774855897117),(1184,77379997211940685752828000),(1185,2393579370944173768337144630509593),(1186,77378373754336014173970528),(1189,616563358463453651052084396134),(1192,609136625364764877852272533606),(1194,1117002665797935145),(1195,824256599686299750),(1197,1121496923871846502),(1199,954867030489038906),(1200,1153058408301666406),(1202,529893348694783285178199670809),(1203,9445854487405328400552),(1205,141303955308640),(1207,6003850765341599132019749510389783),(1209,11437373172956323569689),(1211,206716709838952),(1212,12618104422856248451091),(1213,544992186539024420),(1218,4686017985806435016749),(1220,1121513419298119876),(1221,945892580172179116144766713887),(1222,1697926885352677431),(1224,1121522214451314790),(1226,12013478007),(1227,299617156803692288304012959785),(1228,549505682241290295),(1229,1153058407294771296),(1230,1414200105942573098),(1231,140200014766233),(1232,4259864304158279850849717477395783832358502441),(1233,972863841443577952),(1234,221519074515938639674320420070127446698942906167926806),(1236,15054254585337749282861),(1237,310372913586998235289442821174375993647133),(1241,66528373211195),(1243,3210026235240525332505),(1245,208913988026413),(1248,15301664867),(1251,229253878882324),(1253,4464575984432985718806),(1254,13134545706773861965860),(1256,959372833770766432),(1260,549505682912321565),(1262,109959283810407),(1264,1148554806459310176),(1265,1585320401456996369),(1266,4464548961735173136429),(1268,2474716444253493534305132633931805),(1269,1026930674324283433),(1270,591766774650142890846216044566),(1272,17046634561),(1273,972895729294393497),(1274,633902377916729188879397273697),(1275,38085074460002242498494494),(1276,89464975092333711976595481),(1277,9408947463717465145488),(1281,15054254599082382950490),(1283,108203325463027739284398121),(1287,10921269685947455553544),(1288,13909390002870001524777),(1289,12986944727639021314073),(1290,4464580475937045798953),(1291,4464566965138163687465),(1292,28253823031),(1295,9408708776785370882144),(1296,21542936631),(1297,1022657253765432794820710596658),(1298,9076798001594171441248),(1301,113945095750247388685713425),(1302,11843273616664847376425),(1303,940942032224787532939008999525),(1304,208915196026909),(1305,12986944727088997072925),(1306,226507516346423),(1307,118211794960477),(1308,64683287170418560169599001),(1309,12617964804669589348377),(1310,11342749842),(1311,7379517376978602893321),(1312,17114816716),(1314,3121529),(1316,549505682912411752),(1317,25502253115),(1318,3911115109376611991556),(1320,3416405),(1321,3547457),(1322,3481957),(1323,16624242828372074685399044),(1328,4464643547772708438048),(1330,1026915284316102803),(1331,3383607),(1333,255035295425001064963609272352),(1334,33249445000048514215288873),(1335,3088695),(1336,1153058410315030681),(1337,3416445),(1346,886458763938104537794700689430),(1347,15237560108916392214578),(1349,70126147164364328548991108),(1351,70126147101307334279970948),(1352,120960776315027),(1358,9224480046622621474994),(1359,3449175),(1362,4464598511229094699049),(1363,9076798002144061595798),(1365,14094316844858177667182),(1366,125905155670162),(1367,15369281682),(1368,12987079838376689066016),(1371,1466500),(1374,3449209),(1376,3383679),(1377,12986944728738130567197),(1378,824247802519543940),(1380,1540243),(1385,1121531562716471449),(1387,486439341653360672),(1393,74356833937019841417511058),(1396,3911115109377417396240),(1398,140754200223957),(1403,1044961020786139300),(1405,1153058409174204585),(1407,140754200232119),(1408,103367511400510442147356691),(1409,959364587500781715),(1410,1603338098971090985),(1411,136904768659655),(1412,1153058407294771353),(1414,544986138285875268),(1416,97318120980524),(1420,1031449123533430937),(1421,120960977666261),(1422,15369470115),(1423,119310501748832),(1425,12617851043),(1426,3416421),(1428,4501491969136185868300),(1429,31133566511757491043901476),(1433,8449599694786998321298),(1435,13134626772667739963428),(1436,8560320698775009566884),(1438,16712130759),(1440,25502122043),(1441,118761551593619),(1442,208915732930605),(1443,544992733878943776),(1446,9445859000902036734078),(1451,12617883811),(1455,136904768684215),(1457,1107991623756079254),(1458,972894630923616425),(1459,140200686117008),(1461,12617851026),(1462,89464347821972611783745544),(1463,140200283398294),(1464,75564800543957035869487248),(1465,14093884496543493054526),(1467,140200551866512),(1468,12550774917),(1469,545000430460338208),(1470,544971292731113504),(1471,1540228),(1472,1148524020133937302),(1474,25502122035),(1475,1126004372998037658),(1477,562167574122547296958680329719832165892124),(1478,25503178879),(1480,8707908163813708046537),(1481,1396185707433091094),(1482,549492486692315156),(1483,206716306792489),(1486,1121506819476275264),(1487,95668317429913),(1488,25502408812),(1490,25993897523213369436422148),(1491,13134626775416653520932),(1492,31435650307131915578294289),(1493,8560248627436069265541),(1494,15369429165),(1496,792313665255936879660489957421),(1498,25233973369),(1499,8560320698775009304709),(1502,10921089541962360733732),(1505,38083524784860919274651664),(1506,38083487868852574695440400),(1507,12953542820),(1511,32644797613767974040444964),(1514,486424497843789872),(1516,11437445230550093021225),(1518,1711434935388774477),(1521,292180146544188121310654791688),(1522,8560320698774203957381),(1523,3088665),(1526,119859250946199),(1527,11437512782895236112425),(1528,71334187369106840803901597),(1535,10330505466592283009044),(1537,84628386370159656615223316),(1538,140754200223897),(1539,1107986125592977447),(1541,945879886451055117350778314799),(1543,126034354072502717410123781),(1544,102762421346442267177754644),(1546,1121531562716373145),(1547,1121531560635736217),(1549,13134568225872584286281),(1551,23386178475116391508501625372891050633044603117576),(1552,206716307046455),(1553,1441187619047448601),(1559,84628386424220445135052825),(1560,4464440864347859001376),(1561,125906699305133),(1563,31434469602905265302405128),(1564,4464580490782332067860),(1566,4464580493529634439197),(1568,170982179258472),(1575,11437373172956055093273),(1578,382851052262891545),(1579,4501491990579346907161),(1581,16624427273292065200537604),(1584,1531277205324840980),(1585,3800475185030400983044),(1586,9187383881097264046233),(1588,1531932),(1589,267426484283635823224025587732),(1590,12953354397),(1591,118761551593636),(1596,1112510068736827588),(1597,2398292919958219440136),(1599,12550774948),(1601,208915397353501),(1602,208913719320605),(1604,139652339515511),(1606,972894629782691993),(1608,10330424393002091962376),(1610,10330568524683177787400),(1611,136904567357542),(1612,206716307046487),(1614,12618104424505784590406),(1616,131403183644834),(1618,67078330433628),(1619,8523817052),(1621,15301713965),(1622,12618104419007823659030),(1623,1531291499445788740),(1624,229254349103172),(1627,77380661294717442215755945),(1632,9408663734191557648528),(1633,1531274456680013844),(1634,1523835),(1637,117659958976631),(1641,11437553339481406758953),(1642,25502408796),(1646,940931146726656037728729505821),(1647,38387305910397901178519568),(1649,1693419988264460361),(1650,544994935519862876),(1651,465557790725608767029774573819428694540313),(1652,8670825501939333521581),(1654,549489737779003412),(1658,9224227824150619988131),(1659,52177918776150750376049100243536674834),(1660,1693419988264230953),(1664,4685954936512707018802),(1665,125352446599209),(1669,1441187619047579689),(1672,36876222463396003850133572),(1674,13208364209366676987945),(1675,59489240908062784699889769356160589865),(1677,12617793668),(1680,1153058409375523017),(1683,1531274456545304595),(1685,10330613544186441506824),(1691,13208332683067693391913),(1692,3763460089245669244944),(1702,12544222866021097381913),(1703,1148554807130562720),(1705,11068816619138860818468),(1706,35666890738840109945397256),(1708,1458213),(1710,107598382910851810972770345),(1712,15975704583742106705928),(1713,11074158636),(1714,3911115112128210075664),(1718,140754200363191),(1720,1535741218305245192),(1721,408356786708674301568382375699105685045252),(1722,10330559509787811454981),(1726,25692699239097478362071048),(1731,208915732897821),(1736,562205623273948927328412147479558953918485),(1743,1441187618846269481),(1745,10921269685947455553572),(1746,13134550210374361522217),(1751,1540279),(1754,11806488200064876781609),(1755,1441205211435089949),(1756,13134568226422339739683),(1757,1765480877145907216),(1759,6937193208378928433816684970303570),(1761,10330361344806667583505),(1765,140200686051494),(1766,4501473983878291365929),(1767,11437512782895235981337),(1768,10920940892388331905032),(1771,12282339485),(1773,89464348029139843910148101),(1776,9445881489759759949984),(1777,1540269),(1778,6287839149721668752245907385352196),(1780,8052849504587070771455789512204306),(1781,1148542164492017842),(1782,9261373532570816012486),(1784,12013813892),(1788,106115556016156),(1789,10330613560679854186504),(1793,12684861484),(1794,12683935772),(1795,761194658957279377),(1796,1441187617638129681),(1798,10330397371404327723016),(1801,12617810052),(1802,216057726263300),(1804,12953559068),(1805,26295833830209098598187012),(1807,1441221704109383721),(1809,8782540868951955669640180626825224),(1810,3911101602428839280644),(1815,10330361346456203501573),(1819,12550774953),(1821,9224227824150619857043),(1822,3173164278886158188548),(1823,9445881521099733590183),(1824,1121518367436087494),(1828,102266796204086),(1830,120960776315059),(1833,125908578640036),(1836,140754200338601),(1839,292182262238213470250569220116),(1841,1693419988264460329),(1845,12618036868861838139465),(1847,69827109331029),(1849,972894631594893445),(1853,990894733969850525),(1858,12617924645),(1859,572016530666479648),(1861,240189082819596848264777154576),(1862,3984960646214729769033),(1865,136903627710633),(1868,1585320401456832537),(1871,89464237222583958203867144),(1874,1121531561441304745),(1876,314468809833462620075262853136),(1877,38387305887873854989656080),(1878,114861087431616193937244228),(1879,1153058410315161769),(1881,1153058408100192409),(1884,1148554808472903833),(1885,1441205211434917905),(1887,15369429161),(1888,792313665255936879660489957424),(1892,25502113821),(1893,25502163035),(1895,972883632921452694),(1897,11611177117),(1899,531478088451285062),(1900,140204444418241),(1906,1769961385082691605),(1910,11341758492),(1914,114852454305818212370202640),(1918,12953395357),(1921,115758447680766126273667110),(1922,31435871731112846156939289),(1923,15369511069),(1926,8412688192243150422181),(1930,12617851045),(1934,136903963369685),(1935,25502244909),(1936,38083524784860919475978256),(1938,113945612425733335698423846),(1939,886458763938104537795170590761),(1940,886468435086361993005005873190),(1941,206716307038249),(1946,9187541524128665870537),(1947,163285597864040),(1949,7140254967139149950700523096711237),(1952,4464598511778850562084),(1953,25502244965),(1955,7969952817076692615301),(1956,108312969625746),(1962,3800443646087973494825),(1964,120960574849171),(1965,84628386370172851560062996),(1966,114851273619632348413141022),(1968,16712130686),(1972,141303955857534),(1973,1540283),(1974,1532061),(1975,1540154),(1980,141303955308608),(1982,12953510045),(1984,1540265),(1987,14093884482798926389303),(1988,1148518522240098451),(1989,14093884496543895527471),(1992,11945738268),(1993,486442091438907417),(1994,1343635),(1995,12550742060),(1996,8412688192243150422148),(1998,14295916713),(1999,9445881489759759892637),(2000,36876074875927667019423789),(2002,12282306604),(2007,32040260867454665727688722),(2008,99135754568056224505536520),(2009,127558718357668),(2010,8117409660680814092428),(2011,12986944727637813633041),(2013,1058471270181019780),(2015,102762421346442267177754649),(2018,1107991623756079270),(2019,1117008714118381652),(2024,1031443076219551945),(2026,1693463419175223337),(2028,124826276812127627341389865),(2029,11946762373),(2031,229256698011677),(2033,141303955062848),(2040,208913988067405),(2053,10330613552982870114321),(2055,11437445230550092947478),(2056,4501460443938794315788),(2058,1031445275242553477),(2062,136903761911961),(2063,125357748199465),(2065,1720444883154165822),(2066,13134568225872583958569),(2067,118757994471447),(2068,1396170314471628838),(2073,136354744041577),(2075,3984933615818724737056),(2078,549505682241282089),(2079,11437512780695071825939),(2082,89464975092337560468619289),(2086,69827109330973),(2087,1697912591366135881),(2088,8597173647378755453093),(2089,1842025578270933025),(2090,11806353092075116109849),(2091,15369461933),(2093,11806353092076055748637),(2094,89464348038147043567673352),(2099,117112149655684),(2100,125908377297061),(2105,1031442526463361177),(2107,1441187618846335024),(2109,119311307055190),(2110,1585320401457225760),(2111,1031445275444158665),(2114,761191903801999384),(2116,7140274776597630169522229465055262),(2117,117659958960231),(2118,14362787959),(2120,14362271847),(2123,118761551593565),(2124,140204578652364),(2125,12214788199),(2127,125906699305106),(2128,100609542119447),(2131,109959283810345),(2132,990910679573143685),(2135,10921269720586299711524),(2137,9224480048271284650147),(2138,1053968221517553861),(2141,99135754550045674891190342),(2142,125357748330601),(2148,572007735915855940),(2149,12685107244),(2157,905319193217540233),(2158,1153061708312854623),(2160,619044377030187124733630783666),(2162,141304358969440),(2163,837769594772398143),(2165,68916741670855888258465945),(2167,17047404663),(2171,1031443076219551877),(2173,77380661366792628439670935),(2176,7748194942241507995822901554790476),(2178,207266465456157),(2180,900812295525097609),(2184,900812295524974729),(2186,1720480069539602519),(2189,1531948),(2196,12617883794),(2197,475180),(2198,1720444884563640382),(2199,69823350956076),(2200,12550856861),(2203,12282306706),(2206,1441187617906696224),(2207,11611218077),(2211,11006214172),(2217,136903694557286),(2220,572023681049231452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478386 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac7cc854b12b1 0x5c7b087190c3a 0x15bc3f780f513be 0x1d142bc848f0ada) (w 0x53a07ac00d09ca 0x258a035c87500d6 0x2c0c092806b06e2 0x1fa4069822d0fc6)) (q (w 0x367c167811104d6 0x3edc4c7803f0cf6 0x1f6c40f884511ca 0x1e0c49b893514a6) (w 0x286c4f781af0ece 0x25644ef806b9472 0x26242a585310ea2 0x169c24984ad0a16))) (q (q (w 0x273c00684e501ea 0xe9c16182c90692 0xa8c2bc8d1b0736 0x88c10c81ff0d1e) (w 0x26f207ac225042a 0x3d5410e414f9472 0x8564a4894d12ba 0x185c2d281971419)) (q (w 0x2f643718992832f 0x100443c8a67032e 0x6bc19683ad136e 0x3e640188215137a) (w 0x65e3a280170a16 0x252210ac68f13bd 0x3d4769421d8dc6 0x12e629189bc86e3)))) (q (q (q (w 0x31fc4e78975106a 0x3d61b880f5042a 0x27c210ac8351379 0x74426843718e8a) (w 0x319402b84330902 0x3b020e8c6910aa6 0x3c7c32b87651352 0x15b646d901e8903)) (q (w 0x3ee2b680fb0c31 0x209a07ac0f5134d 0x8e41b4456d8cd2 0x6bc06e8c7a8adf) (w 0x3ec872856f12b2 0x98412f856d13be 0x8e450d867b13de 0x1c4c3cd866081f7))) (q (q (w 0x34843b584550a76 0x27bc39c80fb1412 0x8e43348a1b0cf6 0x61207dca27045a) (w 0x6163c787750b8e 0x15b62ff85cb21b5 0x19a4513882713bd 0x138c25984908adf)) (q (w 0x1f8230bcfd120fe 0x19a458389fd203a 0x3ec36d86630eb6 0x8e439c822d0cd2) (w 0x15b424140fb8ade 0x2c7c0e08433098a 0x3ee07d8a268867 0x120e0e783a302c9))))) (q (q (q (q (w 0x131606e8d711985 0x3052237c3c308dd 0xdfc80f456d8e66 0xd5412c89590ada) (w 0xdfe51386690472 0x1ccc3348ad312b1 0xdfe513837f0472 0x28a42b6c01713bd)) (q (w 0x1baa30ec0fb0adf 0x407a33dca270472 0x19a412c8b070e5e 0x3ec1aa867b0e66) (w 0x3daa33dc239144e 0x1cbe4e786e3872a 0xb8c49e475188ee 0xc547b485870ea2))) (q (q (w 0xd5412c901f1296 0x18743ab879f0cf6 0x8e451387330cd2 0x1d4629d8a08862b) (w 0x1ccc334875b062a 0x34e23b5c239144e 0x355472f8be3035a 0x1dac06e85b309aa)) (q (w 0x1e7c1bf8261046a 0x14ec644845d0eae 0x19a430e875b062a 0xd5411c8a270e66) (w 0x161c262476b81f6 0xc5429d876b141a 0x1d6c1bf80fb04c2 0x1ccc33487570f3e)))) (q (q (q (w 0x27f4513861d0472 0x257c7b542618cf6 0xc56500882f139e 0xf464e783d11ed5) (w 0x31c1e8882f1ed1 0xc563cf83f9062a 0x131630f8751203d 0x25d43e688e7155d)) (q (w 0x13143a8c0c71436 0x1d6c07d867b062a 0x98439986690eae 0xdfc30e8a270472) (w 0x21ba07dc67b13fa 0x8b411c80fb0cfa 0x2812130c0fb1a06 0xc5633c89eb08aa))) (q (q (w 0xdfe06e8ee5079d 0x1a8436f860f120d 0xd6c1ac87910ff2 0x269a1acc7610e46) (w 0xf3e11286551152 0x269a262c6b91365 0x1314004461d844a 0x1952262c6db1722)) (q (w 0xf3c2628a290faa 0xf3e36d87231672 0x2a1c307869d0f01 0x223c36b879106ae) (w 0x32b422584510cc2 0x22fc5608a7306b2 0x1d845da89191236 0x1354391822d1452)))))) (q (q (q (q (q (w 0x3d24275849086af 0x200c1898915117a 0x2abc31b44c58db6 0x183e0c284eb08da) (w 0x2564157848312e9 0x124425984b50866 0x1ce436d84c50c1e 0x12a44a044838f1e)) (q (w 0x120c3d08a41117a 0x1e3c37288c114a2 0x1242241c5f30386 0x25642198b1f030a) (w 0x277c3c7848303f6 0x6162f986e50e72 0x2234216849d0f5d 0x318406f801f0f9e))) (q (q (w 0x246c45f8a51195a 0x161c3a58b0d1232 0x198c32f844b030a 0x8c411a83570e72) (w 0x1b6c33c867d0e46 0x429c1e789fd09aa 0x98411682390cd2 0x415c4d340df81f6)) (q (w 0x32b41ad8d0b030b 0x294c4e786630896 0x24940588739117e 0x10c3a58a291232) (w 0x429c1e789fd01be 0x19a411c822d0db6 0x340c13080fb0e46 0x1a8c5c540df81f6)))) (q (q (q (w 0x1d9c5da89191366 0x3ee1e1832d0e3a 0x3ee07d858b194d 0x98629c81d5123d) (w 0x1d8c24e801f1141 0x32943c38cb105c6 0x1432171ca73109a 0x28b46db40bb8176)) (q (w 0x157c2ca43578b1a 0x10b618682a8879f 0x5c4276832d176a 0x5c600b83b30fe2) (w 0x1d847c583bb0505 0x101a1d9c9191582 0x1fc4357865720a6 0x29cc4928a530ec2))) (q (q (w 0x5c5da83b31236 0x109c6578bdc8767 0x2f921ddca7314a2 0x1a2213c2290d02) (w 0x100483b808f0552 0xaa619683ad1442 0x23dc5608aab1a2d 0x388c16e8c5a8867)) (q (w 0x211408281030026 0x95400a8e3c8207 0x120e4e08010820b 0x3cda24ec8f71469) (w 0xe02254c6730e46 0x12d60478bff0026 0x40c48283fb17fd 0x19cc3d9896f096a))))) (q (q (q (q (w 0x36442287db0472 0x4c706410385ba 0x22543e287d10066 0x1f6c081844f111e) (w 0x211408282dd01b2 0x3c9c30586730472 0x40fc5428a070c96 0x24644928a6711ee)) (q (w 0x187c11c86730e46 0x1c8c3a689590906 0x310454240138ce6 0x19cc39180dd093a) (w 0x4e4ac80130472 0x1e0c75d84a115d1 0x294c1da903d0d46 0x1c8c48d8a73124a))) (q (q (w 0x1bdc11c8a8502ea 0x3c9c081ca070c12 0x246447b8a670ce6 0x7fc6d1417580d2) (w 0xfee1d18c6d081e 0x5d44ed80bd12e2 0x345439184a90026 0xeac50386f70472)) (q (w 0x299c33988f71e4e 0x5d644980691232 0x5d405e8e1913bd 0x281c37b86730e46) (w 0x5d6034891911ee 0x9a404582dd1209 0x12a684485e0881f 0x23dc793810302e9)))) (q (q (q (w 0x1a448c8a670ce6 0x19cc3918c408207 0x19cc24e8f2682eb 0x2abc637449d82ea) (w 0x1134792853c896b 0x299c8138362898b 0x1d3400889190dfe 0x8e426289ef163e)) (q (w 0x40c0ea87230ce6 0x612008ca090026 0x12744e783b901a2 0x282433989df05b2) (w 0x11f2008c4830022 0x20604083e30fea 0x1d844bb84331231 0x19cc3918a2902ea))) (q (q (w 0x4c08180110a72 0x246447b8d1681a3 0x19cc391874902ea 0x3442e480130a72) (w 0x277a008c1030022 0x4e48c8a67004a 0x4e00983fb12e9 0x249442282390ce6)) (q (w 0xcb45338bd90756 0x246c539822f1232 0x3c7c42686bc81a3 0x3744b64103841e) (w 0xe944a24175928e 0x17242e5831702ea 0x277c0bac78f0f5a 0x40c4d38a290dae))))))) (q (q (q (q (q (q (w 0x344539822f0756 0x2fbc012891b0022 0x2f6411c83631252 0x1c8c48c832d14ce) (w 0x1cec2e4852481a3 0x27544eb84e10a5a 0x1a6c2c986bc8207 0x1d9c76487810f06)) (q (w 0x140418581aa874b 0x40c0ba89a71e3e 0xe944ac903f01ba 0x29cc49288450dae) (w 0x24a45f780251236 0x34c5ec83c10756 0x8e41968a6706c6 0x443398a291232))) (q (q (w 0x246453382391252 0x27f2081c0d10e46 0xd8c06989df0f7a 0x40c196891914ce) (w 0x299c11c802501a2 0x24ea068c7231232 0x40e06887230ce6 0x9b4135885b04c5)) (q (w 0x6b4083807b0fd2 0x161203dc2390ce6 0xcb41df8ae909be 0x278c71141078782) (w 0x15f408341758072 0x37481f8bef0022 0x177c391823906c6 0x2f64068817520fa)))) (q (q (q (w 0x2394196891914ce 0x161c33989251246 0x2494422807b0bbe 0x2fbc012892311ca) (w 0xcb45ec83c106c6 0x8e448c8a67207e 0x286a083c0d10e46 0x211413581ff0c6e)) (q (w 0xe4019835e835b 0x11b469b845d035a 0x14ac0f1844b08b2 0x1ec4386870f1106) (w 0x41c2d58a090e76 0x2fbc49280110dae 0x23dc0698bd90756 0x299c1b180dd0ce6))) (q (q (w 0x1c8c11c832d1232 0x1dbc3528cf6820f 0x1fa40d58815090e 0x5d61e0832d02ea) (w 0x288a083c10712b1 0x234c2c585870166 0x12a42f186e111aa 0x24c71140b381ba)) (q (w 0x1dfc34d81ab0072 0x1ec0ba80b30bb2 0x41c4ae903f0ece 0x211443480110206) (w 0x239448d8a73124a 0x24a45f780251246 0x299c5ec83c106c6 0x8e448c80d1065a))))) (q (q (q (q (w 0x4a01cc7230ce6 0x2f641d580390206 0x24644928a67108a 0x4e19682390ce6) (w 0x2c6430986170c71 0x1d2201cc225086e 0x1ee33987230026 0x1a241228bab0019)) (q (w 0x2ce39f82eb08aa 0x1ed46028cc31411 0x40e2f48a2881a3 0x23e4230845f0c91) (w 0x8b435c85cd1f26 0x87c027863b1322 0x27bc6088a1b0d1a 0x1bcc37e841b1d26))) (q (q (w 0xabc6a684ff1412 0x3c4ef879f0b0e 0x361a027c959018e 0x3da402788b71262) (w 0x256400789df0f3e 0x3a4c074404f944e 0x150c4cd850281d3 0x24fc811879f0542)) (q (w 0xf0c0748a0910c2 0x1d141e180f1189e 0xcb44fe80e91412 0xefc09387ca820f) (w 0x2d44648a3a824f 0x1f2409480bf09ba 0x8f411d84c9024e 0x113478281a31752)))) (q (q (q (w 0x286c4f7866912b2 0x3a943ab8a7111ae 0x3d847bc83890542 0x3bf48468975020e) (w 0x2a41fc8355065a 0x2d64fe80e91412 0x146c13985ab0205 0x445451441038e6e)) (q (w 0x20d413a8dcb03ca 0xa840818a9f127e 0x113484880a91ada 0x3a944f781450a3e) (w 0x40e0748a090e6e 0x163413981a30c69 0x11340818f690f3e 0x27bc05481450a3e))) (q (q (w 0x3a450487371d4a 0x25d2054c11912b2 0x2d44de80a91dfa 0xe5478a40a993fa) (w 0x2a44e780b5978e 0x282400c89bc8153 0x2e7434885611ada 0x3bf44ba804f07f2)) (q (w 0x663a280a90202 0x2c4418d83a10131 0x7fc35c8cab134e 0x22e452a89cd1836) (w 0xfe400c89ef1f7e 0x3bf44ba804f11ae 0x187c3a280a90202 0x1e5c0f084648033)))))) (q (q (q (q (q (w 0x208436085190c8a 0x22e463588bf11ee 0x1134210866d1166 0x135466184fb01f2) (w 0x266c504909113de 0x180c2c880190cd6 0x235c06384ef0c3e 0x40477e8975009e)) (q (w 0x286a00cc7450152 0x25d402780191cb2 0x2a43a281011dfa 0x146426584408033) (w 0x2f1c45f88f7139e 0x2cac27b81ff1166 0x113430184210cda 0x39645048a1b09aa))) (q (q (w 0x2c24602909b13de 0x256408c89bd11ae 0x6477e89750b22 0x3e841f9404f8152) (w 0x282204cc5910cda 0x454c29f80f986ea 0x2a400c895907f2 0x286c0fb80f88207)) (q (w 0x3da43b089ef0132 0x25641fc8efd12ea 0x13c08180a90032 0x112422d81d08133) (w 0x13c08180991d26 0x2a400c895909de 0x2f1c0668a86809f 0x180c27b81ff1166)))) (q (q (q (w 0x135447987610842 0x42444f78a291436 0x3b648a98afb1412 0x15443cf866b1336) (w 0x4644de8591009e 0x644ac8efd12ea 0x2f742d840198152 0x39ac3af87970622)) (q (w 0x23dc1a088211262 0x22cc45c88b7117e 0x1084301858709ee 0x19a42a884d5089a) (w 0x27bc50490911436 0x301475787570eb2 0x256439888d71612 0x277c3a2856f05da))) (q (q (w 0x12642d8404f8032 0x1e5c2328c1b0622 0x208452a89311cd6 0x22e445b88bf11ee) (w 0x108433684f71166 0x26622684d50b0e 0x38c3e3821f151d 0x1e0c3b389cf16de)) (q (w 0x22fc498851901a6 0xbb44ac88b3116e 0x13542c384ef13be 0x26450d868d089a) (w 0x4394504909113de 0x13c3a280190ade 0x106c10f8fb28153 0x286c34680a909ee))))) (q (q (q (q (w 0x42442c389ef0132 0x13c8728a0909aa 0x2663a280190ade 0x273c2d587fb0fa5) (w 0x269c7768e371586 0x3a346588cab11be 0x14fc0fb8a1b0842 0x27bc2c384590132)) (q (w 0x277c1768959182e 0x15bc02790e50e62 0x273a04cc7450032 0x1e1c3e98cab1f2e) (w 0x161c27b88b71262 0xd4a054ca1b0842 0x1f1c10f800d04fe 0x282426a80a90db6))) (q (q (w 0x256c80e853f0aaa 0x13c872809922a6 0xbb44ac8c1713de 0x642b7873113be) (w 0x3e74016404f8e8a 0x27f40748ad30d1a 0x25643988c17009e 0x277c3a2856f05da)) (q (w 0xcdc12340198032 0xb44f289bc805b 0x16fc514913f134e 0x289c0e38b9f13be) (w 0x12da016c4ef0032 0x161c361874719ca 0x64513913f134e 0x645138723009f)))) (q (q (q (w 0x18fc02740998842 0x27bc2108099137a 0xb40918057217a 0xb630f8019144e) (w 0x384282815b1f01 0x27f47ce850b0a12 0xb32016c61f005a 0x2adc660404f8b3e)) (q (w 0x16fc16c8a29137a 0x273c5bf83a313be 0x13c00c8a271eda 0x645138769217a) (w 0x48c028804b0c3e 0x268a016c02d0392 0x1d9c00681370096 0x273c4fe833b132a))) (q (q (w 0x87c7b68e53069e 0x289c0168a1b0f8e 0x5e44fb402d8032 0xd1c5b5404f9032) (w 0x273c703839d16ee 0x1c0428b80b101a6 0x21341078f1f009e 0x22fc5298a7305fe)) (q (w 0x2464492891b1452 0x4040a2874b0086 0x1da44f7913f134e 0x282426a87210392) (w 0xb42a289fd0a72 0x44da027c019144e 0x10c4de8a2902ce 0xb42a289fd009e)))))))) (q (q (q (q (q (q (q (w 0x28a41bc8956809f 0x28f450d816701d6 0x269c19b8835043e 0x14600c8a27227e) (w 0x2794454907b13f9 0x269c0278051137a 0xb400c8a27227e 0x13e77e89de805b)) (q (w 0x5c4514402d805a 0x38141ce8065139e 0x3c4fe8145074e 0x26f2028c02d12b2) (w 0x3db401189cf0552 0x289c12c800f13fa 0x13c01689590032 0x3afc65589b2805b))) (q (q (w 0x381402889cf137a 0x3bf44ef8f811eda 0x5140168a290e3a 0xea4016c019144e) (w 0x14639e8a28809f 0x13c10c82a90429 0x289c4ef89cf04b2 0x1a9a027cf810032)) (q (w 0x15e85e88730496 0xf7c123820b196d 0x9e419089dc80cb 0x2824334827b043e) (w 0x315437984d50ffe 0x6451387670b22 0xb44ba811912b2 0x27f44de89cf009e)))) (q (q (q (w 0x10ea04cc9bd066e 0x92c4f78421005a 0x26419b8a1b0d4e 0x13c4de811912b2) (w 0x25d2054c9cf13fa 0x64513802d109e 0x2c64e78a290eda 0x1f64032c78f00c9)) (q (w 0xcdc02b80c70162 0x26f408c89590132 0xb44ba89fd009e 0x2a438f8019144e) (w 0x276204cc019144e 0x286449840a98ece 0xb44ba822f0163 0x26400c8a2713fa))) (q (q (w 0x69c3e84099939e 0x1b7c25e890d0bc6 0x5540b984770d4a 0x2b0400188e5133a) (w 0xcb4495893510d2 0x28dc50440cd8b12 0x17bc19e8b3281c7 0x2641088435069e)) (q (w 0x28a44c28a1b043e 0x273c00c8a270f1e 0x13c7c083a1134e 0x133c2738a2881d3) (w 0x7d433486830d72 0x27bc504800d176e 0x14b438a833d12b2 0x10d41a785450a82))))) (q (q (q (q (w 0x264391821f0422 0x40e0748019144e 0x286c39183c51451 0x12c4e8410793de) (w 0x23f41d583188097 0x16dc5048109189e 0x299c53987850af2 0x41c67189191236)) (q (w 0x1d9c196872313de 0x32ac50d80e9139e 0x3e041d089a70206 0x12c4ac87110e16) (w 0x264108833d001a 0x12e00c8a27009e 0x3402585411ce5 0x2641088f9d067a))) (q (q (w 0x169437a8a288097 0x1e1449888ef174e 0x142c2bc85970062 0x6451385410a12) (w 0x32ac50d89cf0ece 0x3e041d089a70206 0x12c1a781ff1f3a 0x17e2074c099009e)) (q (w 0x338c48d8b250b52 0x7fc07489ef217a 0x1c8c7ce804b069e 0x32ac50d8019144e) (w 0x3e041d089a70206 0x286a025c04f0132 0x26c75f89a706f2 0x28a400c8a2704b2)))) (q (q (q (w 0x13c02589bd00ca 0x269c1e28a1a8133 0x92c4f7809b1d7e 0x28a438e80990d4e) (w 0x64513825900ca 0xcdc027804b137a 0x2a2025c04b137a 0x25d400c8a27132a)) (q (w 0x19602589cf005a 0x645138ebf00ad 0x1a9a02bc04f00ca 0x1c7438f8a2907be) (w 0x1a44de80570e8e 0x32144988abd00ca 0x12c00c8a27009e 0x12e4e7802d12ea))) (q (q (w 0x38dc0254057816a 0x269c2f88caa80cb 0x1d22032c04b00ca 0x1f2446640998b8a) (w 0x246c106820514e6 0x289c38f874912f6 0xb44ba80650032 0x2b43e38a1b10e6)) (q (w 0x3f6a032c019144e 0x26e408804b0672 0x1960258f9700ca 0x32ac4de81911d0d) (w 0x3e7464680e10246 0x38dc2a289a70be2 0x2b6025804313fa 0x142414d85970061)))))) (q (q (q (q (q (w 0x15147ce850b16ca 0x2c43c340b58672 0x1b6c2fe8cab137a 0x289c44e8719001a) (w 0x27f42c887770032 0x2b45148739016a 0x25d4032805713be 0x269c19c8fdb005a)) (q (w 0x1da2058c04b1c6e 0x19434482490382 0x7fc0ab89bc816b 0x17f450d8cab217a) (w 0x2d404d87c71f2a 0x38dc4d380b10e26 0x2b45148019144e 0x26e025805713be))) (q (q (w 0x19dc21088b50e8d 0x1c8c31f89bc815b 0x2a2a058c019144e 0x243c10f90570d0e) (w 0x16440568a1b0db6 0x64513825909de 0x15c05880650096 0x2b622e802d12ea)) (q (w 0x42f44d58cab078d 0x3e744d381ff1436 0x27f471b834f0be2 0x64513845d015a) (w 0x25d4058804b0672 0x22a44de40ad805a 0x323404d8a09134e 0x12c2a480b31c6e)))) (q (q (q (w 0x277c00c8a2700ca 0x2b605689ef00ae 0x26a058c3e90d4d 0x289c71b89a713ca) (w 0x28a405889bd0032 0x277c05689fd0b7e 0x12c032833900ae 0x2b605c89de8137)) (q (w 0x1d2a03bce3700ed 0x1c8c03b8a29131a 0x289c032804b06aa 0x6604d89590032) (w 0x67c3b08cab0c85 0xeac1c18a29134e 0x1a9c0588e371f02 0x27f419c8019137a))) (q (q (w 0x25d41fc800f0342 0x2564032804b005a 0x15c4ef40198136 0x271c48d40198032) (w 0xb606387230e96 0x27f2025c3d90709 0x37b40cd402d805a 0x1ce42e4853508aa)) (q (w 0x325401987c480af 0xcc4228837f111e 0x3742188cad065e 0x24943ed8919117e) (w 0x341118bf080cb 0x36944d3831d062e 0x244450d8d030922 0x38ec099825110de))))) (q (q (q (q (w 0xf6443287bf0272 0xcb44e780090eee 0xd5400c898f0dfe 0x15a004c9df0746) (w 0x284c52b40578f1e 0x402c1dd8311149a 0x8c44378a1b181e 0x263c1b1822d01be)) (q (w 0x161c6938a730032 0x103c6f2407794a2 0x32ac31185c314ae 0x303c1dd85cf0b5e) (w 0x263c0078a1b1a06 0x246453387230032 0x23945928925108a 0x29442c38d271246))) (q (q (w 0x6ec40140b19236 0x2c434088e30676 0x2402b807701b2 0x11740fd80651412) (w 0x1c8c1aa8019131e 0x299c00789df0746 0x24943ed8919117e 0x248c472891b164a)) (q (w 0x1de274909e8013 0x34c04683f1139d 0x1c6429385ab0eee 0x263c17980770a42) (w 0x1de1aa81010032 0xb7462d82011209 0x1ae437d8de506c6 0x27e413681ff0c72)))) (q (q (q (w 0x119c0b4841b14ae 0x286c36d80770896 0x37ec693801d07ce 0x4043a285870aba) (w 0x3c4ef83a30e46 0x1f6c48c8a670e72 0x246c5288925108a 0x429c49188e51056)) (q (w 0x1a400489ef007e 0x263c4fe802d12ea 0x12c4e740778032 0x283a025c32b065a) (w 0xeac0ec841514ae 0x10842d7408d9bca 0x41146e882a30702 0x290418083250926))) (q (q (w 0x1eb449084150be6 0x1c8c046808516ce 0x12c00c898f007e 0x3c4ef878f0b92) (w 0x2c60608c90811b 0xf9c23585790405 0x1e3c2e4808d0846 0x277c1d18077039e)) (q (w 0x211448c8a67001e 0x20ac48d8b2514a2 0xfc05890a71246 0x1f6c4ba800913de) (w 0x263c0168069124a 0x290203bc9fd0032 0x12c2fd8ce70b42 0x16ac00789df0f1e))))))) (q (q (q (q (q (q (w 0x3c841ae404b90ee 0x402c52b83f104da 0x3240c8816d0096 0x37443b8c950222) (w 0x2c403b8a090ab2 0x244f790a7007e 0x299c45f87db108a 0x1ce40348919124a)) (q (w 0x263c08087450f12 0x25d41d187230032 0x27f400789df005a 0x28a473789fc8013) (w 0x329c514404b8012 0xf2c1f240778012 0x36941eb86ff1342 0x28244538a1b1a06))) (q (q (w 0x1c8c1aa845d00ca 0x2b045338a290ec2 0x23ec48d8b251232 0x163c2c08019131e) (w 0x286c655899680cb 0x2363918019131e 0x2c61e5835b1349 0x13c427a83591131)) (q (w 0x1b5c333844b08ce 0x8b411a80b10f22 0x2db43b08723001e 0xab43c040b3807e) (w 0x2d601f89f904da 0x282406e87931349 0x2d405880b30e7e 0x429c046861f0db6)))) (q (q (q (w 0x39ec4d3806513de 0x1dc2bc80010672 0x29cc415804b039e 0x248c56087db108a) (w 0x1d8448c89251236 0xe8c0048a2911f6 0x263c080802d12ea 0x27f400789df0032)) (q (w 0x1f240ec87ca8003 0x81c807830b0606 0x1ecc4b7825516da 0xf32004c239007e) (w 0x113c43b878d02f2 0x3c37f832d0c92 0xb61748871111e 0x36462d830b0a01))) (q (q (w 0x1f14174802d06c6 0x80411c903f040e 0x192406e844e8097 0x223c025902906ba) (w 0x40fc10382010f8a 0x3854016404b8472 0xcc1af900f06c6 0x12c135808b058a)) (q (w 0x23dc45f80110012 0x40fc49288450fb6 0x19cc3a6891914ce 0x1f12004c7230472) (w 0xcbc0168ee5036e 0xb611c903f06c6 0x35d400a808f1209 0x4c4e74033801e))))) (q (q (q (q (w 0xcc1488a1b20ae 0xba401680dd01b2 0x1f6c47b88bf0022 0x24645338925108a) (w 0x1c8c11c86730e9a 0x644c78009134e 0xb7c01987c48027 0x3642278105111e)) (q (w 0xd74197864901ba 0x440098bd92052 0x249442287db11ee 0x1d3448c8a67207e) (w 0x2439182390ce6 0x1892009c019131e 0x2c94528801d0842 0x106c57b8c32803b))) (q (q (w 0xb601f809308d6 0x241406c81d9201d 0xb7c00e8a1b005a 0x1ecc12a869703fe) (w 0xe84009845d007e 0x21144158009134e 0x246c4918a670fb6 0x443a68919124a)) (q (w 0x1c8c00086730472 0x277c00c898f0e8a 0x269a000c9fd001e 0x3c4ef80098c9a) (w 0x4e4fe8001137a 0xc0c11b86470259 0x1bf440b88f7058a 0x13e435f86c70ace)))) (q (q (q (w 0x16442e688311a4e 0xe8c1ca8975139e 0x2c143a882891b5e 0x21145288b250026) (w 0x249448d87db103e 0x19cc38f874d1232 0x44de8019131e 0x4e4fe800f13be)) (q (w 0x760078f7d13bd 0x7600e89c712e9 0xd94681402d9236 0x219405b800d0e9e) (w 0x2e0400c898f072a 0x22f45204033866e 0x16ac68186b90f56 0x135428b8c3918ae))) (q (q (w 0x1e3c02b8a090e42 0x3df44ba85910346 0x43c086803f13de 0x1d9c00e88c11016) (w 0x10fc0698033139e 0xb447d83df1702 0x3c4ef8019131e 0x25d200ec741066e)) (q (w 0x74063802d9efa 0x26f4009800f13be 0x2822000c9fd0002 0x246a009c7210092) (w 0x2824390877105c6 0x161c4f289bd0092 0x19f468186730cf2 0x7600c898f214e)))))) (q (q (q (q (q (w 0x2c3419d8deb1411 0x1dd4275841b001a 0x188411286cd0c6e 0x1b6c213801d134e) (w 0x340c33e90a70e72 0x161c33486790ce6 0x273a00ec019131e 0xb5c82b89bd142a)) (q (w 0x3812019c019131e 0x415c70989cf190a 0x269c01989a7044a 0x25d489889ce8067) (w 0xadc61e8843137a 0x246c539803313ca 0x9ba019c0190e9e 0x178c0d88041060e))) (q (q (w 0x188c21488850fbe 0x3aec42686511aca 0x294c8278787116a 0x248c4728925108a) (w 0x246c53983110776 0x1344f740498b0e 0xbe20d8421005e 0x1d3c01980491435)) (q (w 0x263c0218a29003a 0x28a200ec9590032 0x28244de871d0ab6 0x286c64c8c211cc6) (w 0xce00c898f1a06 0x161c3c38cab07e5 0x2564019891b14e6 0x12655788348067)))) (q (q (q (w 0xbaa025c069137a 0x282433990a70e86 0x28a438e86d10e8e 0xcdc02580eb1702) (w 0x24c455e8069137a 0xe544ba89cf190a 0x277c01988930746 0x256400c898f003a)) (q (w 0x43bc58f8fd4803b 0x3ac0e98b81023a 0x75419b8019131e 0x240c2ad8a088067) (w 0x286c731871d0e42 0x1a44de80330096 0x429a019c019131e 0x28a47958d030026))) (q (q (w 0x26f4021874f0e96 0x4e00c898f00d2 0xe544ba822f139d 0x4c01989de8097) (w 0x230458f81208027 0x34442fc89ef0836 0x340c65582091f42 0x1c8400c898f1436)) (q (w 0x273c2c887670092 0xbbc1d1839512ea 0x378428a8a09143e 0x1cf42ad83df1b96) (w 0xc7c04089a7066e 0x12a019c01903aa 0x12653988930746 0x4545b385f321b9))))) (q (q (q (q (w 0x10a450483dd0242 0x18b402b8b1f0836 0x82458289ef1b72 0x269c391808d1956) (w 0xcc18f8081137a 0x340c50d81d50f1e 0x269a019c019131e 0x2d141f9404b9bc6)) (q (w 0x12450d80331452 0x29cc5928919117e 0x256400e80131236 0x38142bd8ed28067) (w 0x1264d3859112ea 0x116c1168bbd08fd 0x1fc49989fb0d26 0x188c4f78b1f0242))) (q (q (w 0x1c84586841b0842 0x1243c381d31412 0x1d1419b873d133e 0x286c1a18d0314e6) (w 0x39ea024c019131e 0x15e42c889750392 0x16642d082d280af 0xc741cf8e7b001a)) (q (w 0x7aa032c39b0392 0x32c4e380c3109a 0x1de5398b2514a2 0x88c039802f1d59) (w 0xe7c032800d0d72 0x15c03b8975063a 0x26f43918a17139e 0x340c1a189a70092)))) (q (q (q (w 0x263c5398b251436 0x28444e7402f8032 0x263c6eb9057137a 0x415c4e740498032) (w 0x29cc0248975045e 0x159c15840499236 0x271c061814905c2 0x44f41078d0b19ba)) (q (w 0x15e539884d1e3e 0x19cc06f81e70481 0x19613782670562 0x1ce1558a4b0525) (w 0x114c334846913dd 0x444bc83131176 0x1ae441a89bd0e46 0x8042b38073056a))) (q (q (w 0x21c048806503fe 0x15c0da80790112 0x2094425890b0722 0x5ac3e1848913ee) (w 0x3c7c4268891106e 0x342c2b4820f227a 0xbc02489a7056e 0xcc4ef80431452)) (q (w 0x21544228a731056 0x248c53388bf14a6 0x4c48c89251236 0x744ac8019131e) (w 0x5ec1db81aa8027 0x4a00ec01117b2 0x1992000c9fd0002 0x7c495841d10d2))))))))) (q (q (q (q (q (q (q (q (w 0x33b43c190c91a02 0xcb41e185910ec2 0x1a2c1ca89ef139e 0x164417a8a1b1126) (w 0x269c258873312ea 0x1544347875d0eb2 0x28a43b08019131e 0x1e7c3358a0909aa)) (q (w 0xc92009ca270ade 0x104c17883f72252 0x73c47383a310b2 0x217c52882af12ea) (w 0xd5451483771726 0x1e7c3358a0901ba 0x4c4ac872f0032 0x4513856f13fa))) (q (q (w 0x2d8c1ca82868027 0x25d2017c3d31f8a 0x273c6d783a318aa 0x2bfc2a88959005e) (w 0x135400989bd0e6e 0x15bc3cf866b1412 0x4e0008a2713fa 0x32ac005825310cd)) (q (w 0x269c0408c5701fa 0xe8c1d0860512ea 0x36bc15d8dcb1702 0x14dc0078a0913be) (w 0x278419b8aff12b2 0x439439889fd0032 0x2e0008a270026 0xc044d38cab0651)))) (q (q (q (w 0x73c1d18f9f1a9e 0x10846be80c712ea 0x37401f85111436 0x28244ac89ef09aa) (w 0x19ac2a8854d0cd2 0x644c78ed9104e 0x2562017c9bd21ca 0xbc4ef800f1036)) (q (w 0x4c39890e50016 0x2e0008a2713fa 0x273c5578cab17a9 0xadc5648f6d06a6) (w 0x4e00c8de3134e 0x3d545ea88d91955 0x3db470289cf056e 0x25640058587028a))) (q (q (w 0x451389fd001e 0xbe00c898f137a 0xed41db8fb715d1 0x23941ab89ef109a) (w 0x220446c839914e6 0x1afc65586c710f6 0x269c15b903704ca 0x6a429189cf0736)) (q (w 0x2c2c3802f12ea 0x289c4fe800f12b2 0x644c789bd0002 0x25d42918f6e805f) (w 0x2c4de802f0026 0x4e0008a270e62 0x18c15982e11d15 0x21544728ac30806))))) (q (q (q (q (w 0x24dc49a8a0914a6 0xea441e837708e6 0xa8c15b8cab0412 0x3c4ac8019131e) (w 0x277c4ba81a906aa 0x19bc231402f9436 0x1d9c27989ef06d2 0xce2c38019131e)) (q (w 0x42445ca8d9113d1 0x23bc49587671412 0x263c3378c851262 0xcc35d89f30032) (w 0x13cc4f7855306d2 0x269c1cd89cf0ece 0x644c78a1b005e 0x36bc0078959066e))) (q (q (w 0xbe4ef8975144e 0xce1bb8bad0751 0x341a281f90981 0x273c0f687770bfa) (w 0xb5c1cc83970066 0x3c4ac8337005e 0x1cc44ef80131b5e 0x27f40008a270016)) (q (w 0x35c3ce836e805f 0xd2c075845710ce 0x641cc8aaf072e 0x27ba019c3370e62) (w 0x286c279854f06d2 0x20d44e787670066 0xbc0a28f6d1c0a 0x3c4ac80131b5e)))) (q (q (q (w 0x27f400c898f13be 0x4e0008a270016 0xbd47d0868513dd 0xbe3348019131e) (w 0x147450489ed13e9 0x1a2c2f489ef01b6 0x269c0178a1b10ce 0x8b406982870742)) (q (w 0xcdc1ef8dcb1702 0x1cc415d85870032 0x209c3348ed90f6a 0xf544168c9c8067) (w 0x3272021c8f911fe 0x318c09585ad052a 0x1afc02186490c16 0x24ac06887850186))) (q (q (w 0x108c20e84451166 0x155c26a844d006e 0x1cb44fe85871412 0x27bc00c898f0472) (w 0x1f5c4b74037865a 0x31c01f880f10ba 0xdc29f8959185e 0x25d44e789a7065a)) (q (w 0xaec1d183950742 0x1cb43348ed90e62 0x26f43da88670472 0x263c4fe800b0066) (w 0x209c34589ef0032 0xce4498001144e 0x286c347802f134d 0x1ed441382bb0066)))))) (q (q (q (q (q (w 0x451387310026 0x4e4fe800b0b0e 0x27bc3bf83af0d09 0x644c781b31956) (w 0xbe50d87610b0e 0x27bc50482f511d9 0x1a3c4d381b308de 0x644c786e3139e)) (q (w 0x286c51387610b0e 0x64279898e8067 0x14ec07c40378ec2 0x2d7c6b6803713de) (w 0xdc0178008806f 0x5c50d8033137a 0xf6c433402f944e 0x2abc36a80f70816))) (q (q (w 0x1b445048daf106a 0xbc51380190e6e 0x263c66980cc8067 0x24ac53387290032) (w 0x3c1c4ba872f190a 0x15bc0178033137a 0x27f400580131452 0xe844d340138002)) (q (w 0xce16189a6805f 0x269a01bc2c9134d 0xb2c4d340438446 0x15e15183a88093) (w 0xa72032c075134d 0xa8c11540758546 0x1e615186d280ef 0x269a040c299134d)))) (q (q (q (w 0x33a44d3408798fe 0x2361518ca08117 0x269a047c317134d 0x204c4d340939226) (w 0x2ce7da89a68163 0xc8a05bcb87134d 0x33d44d340c18546 0x31e41c89a68187)) (q (w 0x269a064c6cd134d 0x1fac4d340cb9866 0x34636589a6819b 0x269a037c06f134d) (w 0x2d5c4d340d787ea 0x37e15186b481b7 0x269a070c2a314c9 0xcfc4d340e9830e))) (q (q (w 0x3e65bc89a681ef 0x269a07ec227134d 0x3847ca40398072 0x12bc25985068207) (w 0x41e12e8f48820b 0x4263a2879f0add 0xa843ac855104ad 0x4363a280171ec2)) (q (w 0x4a087c0430019 0x4344ef41158542 0x452084c3f30212 0x42608490e50e62) (w 0x419a086c4ef0025 0x1ddc07b41158086 0x48607a850881ef 0x151c28490a920cd))))) (q (q (q (q (w 0x10c7028350824f 0x451a095c71720ce 0x26dc4f3412d8086 0x1c12099c03f147e) (w 0x25d209bc109035e 0x273c0c281b90166 0x4b4006850d026e 0x49c09585090a62)) (q (w 0xd3c548810e8167 0x2ce05989590a96 0x43e19e812d0019 0x432c07b40b38166) (w 0x31c4ba40f78676 0x4c454e40b38166 0x264433f80d1216a 0x12e405940d18db6))) (q (q (w 0x3dc68d40b38212 0x3de4e790cb01f2 0x148c07b40b38166 0x115a07bc109137a) (w 0x168c24882c715da 0x236c4ba80c70b36 0x42405980f511ae 0x187406840b381ee)) (q (w 0x1d4c3cc87a881a3 0x4ae87d866681ef 0x35b409587a30ca5 0x17440a08b0301ee) (w 0x115c01187190eea 0xcdc7c486eb0a62 0x133424585d081ef 0x86c32780ab0f4e)))) (q (q (q (w 0xa5a095c70d1ada 0x122c25285d10156 0x4ac07a850d088e 0x347c480f70e1a) (w 0x14c42a581db00be 0x432c01980371e1a 0x10c12e8d1b20ce 0x147c37580d1106a)) (q (w 0x42405983370046 0x1d1400b8f6107f2 0x10c7dd886a8047 0x14342a3834f0c3a) (w 0x2562019c7130a12 0x17e4e78037829e 0x8c08480f50065 0x25a44b289468067))) (q (q (w 0x65c06b89ce8167 0x3c7429885790b4e 0x1ac43d3818f0ba2 0x123424784d7001a) (w 0x36bc1a8886b0086 0x4240658f8101b6 0x29c4389870d0046 0x1d1400b8f610066)) (q (w 0x3d84538803681a3 0xde3a289cf002e 0x29cc0128e491905 0x9643c887b14ce) (w 0x11341108ed70041 0x26e44d88a3f0cde 0x367c3b389b5129a 0x422c82d81a5059e))))))) (q (q (q (q (q (q (w 0x87405980250166 0x2bb486580368043 0x42401980d11c06 0x123c2d39050804b) (w 0x35b430e886b091a 0x3447018025106a 0xcc38980230212 0x3348338828804b)) (q (w 0x9408485a7018e 0xce3a280171ec2 0xca059c7751539 0x42425985a71c06) (w 0x5c7b080250166 0x1aac3be40338e8a 0x426438c849109c2 0x12441a805e818f))) (q (q (w 0x12bc0a990cb1c06 0x2cc53880c70066 0x1d1400b8f61004a 0x4541a840338212) (w 0x23a4019804981b6 0x940598109018e 0xce3a280171ec2 0x77c03f80a500dd)) (q (w 0x1940b2816302fa 0x232c29880370b46 0xfe40848daf0922 0x1dcc0198a710166) (w 0x3d8401287190eee 0x1a52032c745002e 0x35b457f806f8a8e 0x12b428540a58046)))) (q (q (q (w 0x31e78e85310b4e 0x1ddc01b8fa50149 0x19470180c70e32 0x5c7b080250166) (w 0x1aa201bc1090e8a 0x844e740658c3a 0x19401b40218e8a 0x9405987190ee6)) (q (w 0xcc3a280171ec2 0xfe47cb804e8067 0x3e40749066806f 0xd3a032c70f2196) (w 0x29c45718e3f03e2 0x29627084e50e1e 0x29402f8e030091 0xcc270803700ca))) (q (q (w 0x2cc011810914e2 0x1d1400b8f61004a 0xde02f81088067 0x17e3bb80650e31) (w 0xcc07a8f1d006d 0x94059805f0212 0xde3a280171ec2 0x2d7c28390b50d29)) (q (w 0x1ac4ac40a580b6 0x1d1400b8f610212 0x25d2035c34f03fe 0x1ac08480c78b1a) (w 0x10c08384470926 0x16c28690b5069e 0xcc07a87190ee6 0x2cc02f89cf0212))))) (q (q (q (q (w 0x1d1400b8f61004a 0x10c12e906680b7 0xdc02d883500d7 0x1c643b980a480b7) (w 0xdc02d84e10a62 0x3d401280b30046 0x1d1400b8f610066 0x380c1a640378212)) (q (w 0xfe4027803680b7 0x16c01280b300be 0x963a280171ec2 0xd3c54881070a1d) (w 0xcc07a80250a96 0x152c09040258212 0x82019c10914e2 0x110c1a980711c06))) (q (q (w 0x22c40938f1d0ea6 0x8c08480f51c9a 0x3402183370672 0x5c7b087170066) (w 0x9419d833d0e8a 0x256417688488043 0xcdc01185310a8e 0x5c7b087170066)) (q (w 0x843ac80250e8a 0x863a280171ec2 0xdc2011c0431e8d 0x861f989df0042) (w 0x9645880490a19 0x11c2010c0210025 0x644c740338e46 0x25840ac89c0806f)))) (q (q (q (w 0x414c240404f8032 0x17e04884c280b7 0x1c610486c30bf1 0x2463b389271de9) (w 0x1034168804500ed 0x36bc41a88c50816 0x1d6408c8021066e 0x23c445740458e66)) (q (w 0x1b6c64b88670f6e 0x18cc3ad40a58e66 0x1cc41be40b3967a 0x346183905c819b) (w 0xaf206bc3b715d1 0x125c85d40e989c2 0x19207ac89b0b2a 0x1fc029406589c6))) (q (q (w 0x1fe320883480a7 0x10dc2a48b430969 0x42619d90b281ef 0x12a064c0c901f9) (w 0x1e7c335404b9bf2 0x4560e7897481fb 0x44f417f830900b5 0x76391801c80b7)) (q (w 0x25d207ac44d01e9 0x20ec5f641198b3e 0x28404b832702be 0x2b4c23c805d00fa) (w 0x142458d80270e12 0x31c0e38ecf0246 0x230204bc579212e 0x134c28540c79fbe)))))) (q (q (q (q (q (w 0x4862d980c70e4e 0x11ec23f80a309a1 0x3cd43458709020a 0x4844f783991632) (w 0x34c08f4105992e 0x27bc22680c704e6 0x25d40828443086e 0x286c64b845b1e0e)) (q (w 0x175c04d8a291412 0x174c3bd8344818f 0xf0c0df800d139e 0x11644de8e410ac6) (w 0x222c87b8725008e 0x28a40788a1b192e 0x138439a87450202 0xe1c20690ea808f))) (q (q (w 0x175c02380c6820b 0xc9c884834e808f 0x48c08e80450e2e 0x1bac1c38105081a) (w 0x26c39b8ad30d2a 0xe1a022c61f0bae 0x26f41e189cf072a 0x175c5148045018f)) (q (w 0x1bac17a8020808b 0x11c01b80f1008a 0x1d14080809b012e 0x27f42eb8a290ec2) (w 0x277c06380f0808b 0x40402289fd1d66 0x1165148745002e 0x3f8c0788eb3018d)))) (q (q (q (w 0x5c08089fd13be 0x11651480450e8a 0x434022854b13f9 0x308c0ca8242808b) (w 0x294c53982ff0802 0x3b62023c9251236 0x1d2a04bc0450aa6 0xcb439184ed085a)) (q (w 0x14bc7e8409b875a 0xdac7ae40c789c2 0x29cc1db84071d92 0x249448d804714a6) (w 0x3c6226829e808f 0xdb41b7824f02fd 0x43638e8b7a820b 0x39ca090c3c312e5))) (q (q (w 0x26d44d8800d09c2 0x4ae1e185ba824f 0x142a096c59b12e9 0x47a035c10700d6) (w 0x151472940ed81da 0x47e33a89ee820f 0x4c630a82171671 0x25d209bc523137d)) (q (w 0x165c284413982ca 0x1220a4c4e30a8a 0x1220a7c5091c9a 0x97c15940498e2e) (w 0xa141998db903de 0x2420a9c2090c0e 0x24644348a671f62 0x248c415891b14e6))))) (q (q (q (q (w 0x28a2048c72319f2 0x20415f41578b92 0x5662ed83ce8103 0x249449b8a310e91) (w 0x58e0ac851682b7 0x1c7c33983090fb9 0x794143836e82cb 0x171c5144167866e)) (q (w 0x3c06489fc82d3 0x5b62a2850e8193 0x12aa0b8ceb90089 0x84513409d813a) (w 0x5d600c903282e7 0x1120bcc3370d4d 0xce40324045819a 0x336833850880cb))) (q (q (w 0xc520bdc6db084d 0x1de4040417d8ce6 0x5fe00c88488103 0xe20c3c71d09cd) (w 0x19e401b40398a92 0x29633f80a4831f 0x250a082c7410209 0x1cac08d41958e5a)) (q (w 0x3c639580f08237 0x7f2086c10d002d 0xf2460541978c36 0x67e33a896e8337) (w 0xa3a0d2c7290935 0x14bc553407380e6 0x6b639d8a28834f 0x28a20d8c7731451)))) (q (q (q (w 0x1ce451441b38eea 0x6de3cc8a28836b 0x28a20ddc3e91451 0xf7c51441bf8f4a) (w 0x71e1ec8a288383 0x28a20e4c5f31451 0xf8451441cf87de 0x74e1f18a2883a3)) (q (w 0x28a20edc3eb1451 0x1b9451441df8dce 0x78e3c78a2883c3 0x28a20f3c5cb1451) (w 0x1eac51441eb8f5a 0x7be3d38a2883db 0x1bb20fbc7b11451 0x1e242e941f98f12))) (q (q (w 0x4d609a897483f7 0x25d20fec5a312e9 0x72c4ba41c5838a 0x7360e689748397) (w 0x25d20dec1bd12e9 0x57c4ba416182c2 0x5060a2814082bf 0x15a09fc145027d)) (q (w 0x1aac4014057828a 0x197446782fd03f2 0x1b6c33f87330cc6 0x1360268122828b) (w 0x7ea101c1350019 0x7ee293818d831a 0x2ba401a801f1a55 0x6ec0fb401f885e)))))))) (q (q (q (q (w 0x15e403840359272 0x11ec02a84d083ef 0x165c58d405588fe 0x82e2268466840b) (w 0x6b40ab81a71211 0x1f9a0d3c4e10a5a 0x17da106c03d0616 0x1d2a074c0e9031a)) (q (w 0x7040f6418d91c2 0x1b6c463420f80a2 0x85638e91588423 0x8660d981b10921) (w 0x20a10dc6710429 0xca0e8c1d303a2 0x6b4512421d865a 0x4d40b041ad82ae))) (q (q (w 0x88e07383508443 0x53a0dcc1b90271 0x3a2112ce050232 0x3a6297827d03ae) (w 0x75e0d0913d006d 0x105a086c3090219 0x286a113c1c103c6 0x8ae3b380370f76)) (q (w 0x1c5c28489cf0a86 0xcf400690150672 0x8be19d800f13fa 0x273c4de82d9144d) (w 0xcdc11781750463 0xcec19e800d202a 0x5d619c800f13fa 0x27f44588f4906a5)))) (q (q (q (w 0x8be19e833b001e 0x29cc53081d91185 0xc1c66581330fb6 0x246c2c98583061e) (w 0x14a45a3852d124a 0x3c4fe80b90e9e 0x4ce12c81a10ece 0x4dc4db852d1415)) (q (w 0xdc80f8133137e 0xcdc1178e050342 0x405421c87170a12 0x3c4fe88b1001a) (w 0x5d4010833d0676 0xb6480f82a88267 0xcdc0998a1d1372 0x344588439202a))) (q (q (w 0x3c4fe833b067a 0xce44e781750042 0x2644298817e8267 0x8a419b870b0f82) (w 0xcf400684430a16 0x27f438b833b0202 0x273c1158a27001e 0xbdc5a641378672)) (q (w 0x1c443858075011a 0x30203ac33b0672 0xac01380ab0032 0x79c2f280830a16) (w 0x3438b85e70bd6 0xfe400789fd067a 0xcec0998017026e 0x4f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,124826276785104381853261853),(2,3099206142165107490820),(3,15906340922),(4,12953509932),(5,1736800),(7,5704785945),(8,544996034964021289),(9,212),(10,10920940892388331929605),(11,8523808833),(12,169),(14,51510140719889080027099798538115424272),(15,3122248624135179281621108970147289424837459993),(16,2039852),(17,7969952817076692361260),(18,990909029164744748),(19,67404219161586274731925529),(22,12953509916),(23,12953559084),(24,1053962173867958469),(25,36573843357957120254689305),(26,9076870063034755113086),(27,40),(28,1031441426146336812),(33,11074052140),(34,16711360608),(35,113944800566305167318974493),(36,117112149868588),(37,12952371228),(38,972888031169290373),(39,77380439906779605528412259),(40,16577388670),(41,972888033383882897),(42,574469467749852551992032174177),(43,864795044786577437),(44,574473397201542202150809305240),(45,114859759216481847384317993),(47,1513262256791060513),(49,90673421170501635002310673),(50,117112149860396),(51,4464575992130506924070),(52,25233924151),(53,972894628574543916),(54,14021128834667986133028),(55,75264229480689041124163687),(56,15385052987366524166185),(57,114858947600264554644545570),(58,1153019922374180909),(59,8412471993069535789101),(60,130307833036845),(61,544992183720534057),(63,1031443076219437239),(64,8781713157802972463148),(67,12550701100),(69,8670825501939333521452),(71,106114751643692),(72,164713947521253911576484653103893071511560),(73,65893984296366659362512940),(74,75264081839173659937538200),(75,136902688120985),(76,545000433346478172),(77,4464404832252774948904),(78,14027391117),(79,176479737225245),(82,9187509981886629052518),(83,9445732885817342435424),(84,545000432607911965),(86,864757655418413081),(88,125907034849324),(89,136904768544871),(90,63144333695120128286304008203766382617),(91,1126004372997881900),(92,544988885588090905),(93,990909029164474515),(94,4501550554418208579613),(97,9224227824150619906092),(99,125908511531209),(100,69219342083116677621710873),(101,125906699305004),(102,990910679572824196),(103,13134536697924534247465),(104,89464348038156389416509448),(107,262470491963639815252983791632),(109,12617801772),(111,1711493215209357357),(112,1026913085091373101),(113,117104431571030),(115,12685107228),(116,7933059328925179363425),(118,65289927259953965261021316),(120,124825428261896389149376534),(122,3813873899022399959234829527911831477426921500),(123,125908377215129),(124,12550447148),(125,4686017983607411761180),(126,136903627645024),(129,125355601059885),(130,7010587004608778993766),(131,1031441423663308896),(132,1126035162142490787),(134,571992889824190496),(135,98417162682396),(137,513165417376982826521168294360587280973832),(138,106113677393948),(139,90673421233555328924459044),(140,121510329843740),(141,4464607518428148457545),(143,109958210052137),(144,11437553330685313736729),(147,534854478986523264000006357046),(149,1022603762377029114618651828279),(150,121510733455388),(151,402911604487639949898563575517626958413828),(152,1044961021927170211),(153,120958292074521),(154,102814740275228),(155,6604474863673980330009),(156,990895282853085212),(157,118788399289921860918231044),(158,986391133604241540),(159,981871590588432413),(160,981886983952621597),(161,2048763548169756307540695362773012),(162,75264081771609218152915046),(163,115466435870715136151371825),(164,120410818682976),(165,84628238598039886771691528),(166,85837127659278206108901395),(167,990910679573037100),(168,9224389968582357172326),(169,8377516670289532498559053301358627),(170,115464000900497403604779055),(171,122609975935072),(172,32040039520042627878887452),(173,1945621566457651229),(174,15906668589),(175,990879889287643164),(176,990895282853199900),(177,465525886210947346658641938749858777366550),(178,4464575972336478789664),(179,9445840957363247874231),(180,122610244370528),(182,990909029164458080),(183,130881457555898974932819993),(184,136903493427353),(185,983084),(187,32040076422541273759055895),(188,104465886945382),(189,125907571351654),(190,8412611580464902881321),(191,963880283635122279),(192,824251101457096769),(193,1859748),(194,15369461804),(195,69827109421160),(196,122609909063777),(197,107598382910851810973163597),(198,4464643543926229827616),(199,8121032805),(202,255037713276658311368978759705),(203,5071186779642752109867098759782503),(205,115463853326544813659922479),(207,732891635790272556924393431063),(210,1022603460071742158535991451703),(211,968391027940376672),(213,4649079464410648657936),(214,968391031161602144),(216,16846250110),(217,16846119038),(218,16576921702),(219,141304090452094),(220,68916889186254535148175388),(221,105015911309438),(222,88521357131804),(223,135804652871806),(224,106115691372670),(225,106114550341728),(226,88520954880028),(227,106115691405438),(228,131403384602726),(229,106113677795356),(230,88520417607708),(231,105015642808446),(232,106115691053182),(233,106115691176062),(234,106113677860960),(235,1441187617906597913),(237,105015911243902),(238,118210252169369),(239,131407411535998),(240,131407411134566),(241,141300197212256),(242,135252682399910),(243,122606217838688),(244,9445732885816805687392),(245,1153052361390276734),(246,9445859000900962992254),(247,9445859000902036996222),(248,783718705347731559),(250,129757741752453),(251,15385579910172797935657),(252,131407344418943),(253,4990024949650259334720143267717217),(254,121510330736668),(257,842262201163087900),(258,120411020501088),(261,99135754595085519187116040),(262,129660873150806793201623057),(263,9445858987704877244542),(264,1126025815018365030),(265,8449626716386238996644),(266,69827109388380),(268,16845996158),(269,572023680042500169),(270,36573843357957120523165721),(272,8117414171977224183836),(273,102816283918364),(274,972894623943196700),(275,7121267467951457419360),(280,1116994974383931457),(281,15237474508084322050083),(287,1765446791144415257),(294,100616522457190),(295,100617059360870),(298,89464311009550906924777497),(301,5679683812952524867488520520015880),(302,11074297900),(304,68916704777362242811404384),(312,842263300472537112),(315,11007049860),(321,1697926885352677438),(325,1783461189653897241),(326,1585320401322631191),(336,1153058410315030624),(339,1697926885352677435),(347,92363339210797),(352,968391030155395225),(360,1107989974220054691),(362,1153058409375408224),(363,15369429125),(365,115464000900485858732531741),(370,8782540878925962616342345777643544),(380,1044961022195704019),(381,1153058407294222432),(383,1441187618577834029),(417,66527231844393),(430,1396149973036613654),(432,4464643547775124217897),(435,11437553315291882373142),(441,1031441426146336870),(451,136903493386393),(455,1022576860309072855975221190697),(473,69825498456109),(478,9076856556085707235506),(488,4295442460),(491,13134563722822712401961),(502,12986944711692143288349),(505,1581100),(514,30528955919900198123675673),(516,486442090432430109),(535,32040223973972566092587012),(556,13423403111),(557,14362927207),(567,38387121451964362196967469),(570,30528070476184660065198088),(571,1720444884026351671),(578,959382731590189211),(591,881503981245039526144649830436),(593,94905178264187172429381674),(595,8560284664479895593158),(611,1031445275377049801),(620,26576117836),(621,465525886210972107575158484122153913622544),(638,1126035161941205139),(649,9261296970277639069883),(660,67078330318940),(662,119311441764448),(672,119311307448416),(673,136903762026592),(674,119311307055200),(679,549495786166394921),(690,122608030015634),(693,9076793500193768792262),(694,12885942392),(696,1062975417483559014),(697,135804451750101),(698,1108009767845380251),(703,12987079838376621506589),(715,121510733455456),(718,121510330736736),(731,120960709206112),(736,7221065244830021790680017902805028),(746,1031445275444158597),(750,224307687669805),(754,122610379333728),(757,122610378874976),(758,122610110439520),(762,1031443076219478204),(765,9445732885817342558304),(767,9445732883617782431840),(774,7748194942241212847909474656509968),(776,4464566965137224048672),(780,14228324417),(782,15369281580),(787,6287861432944607303451670386704388),(791,1878058225996505129),(798,114856402431540668499271802),(801,549498532529684512),(803,108203214755541699262930991),(808,1783634366762328140),(810,1031441426145919072),(812,131406874599526),(813,131404995551334),(814,9076870068534930620518),(817,9076843043636752203878),(831,136904835899494),(832,128108474212454),(833,128108473950310),(847,14227611673),(849,66528373121115),(866,1153058408100192352),(868,4095668131704727093292),(871,1585320400316342304),(877,15369789542),(881,1581243),(884,4464643543924417740825),(885,136903493492838),(897,11437945130108731146265),(899,36573585004457047556947993),(909,36574359835272035051053081),(919,1581114),(921,16712130662),(927,16577650790),(928,16577388646),(965,10330424396301230874644),(970,10330361344806667599889),(975,141303955857504),(985,89464311009554755215458329),(988,1062975420436652134),(989,36875964177433980161040409),(990,959372833770881120),(992,1121531562515144905),(993,213862125879372),(994,216056316706820),(995,15369314451),(996,218255339962372),(1000,224853215133712),(1002,572023679639806007),(1003,3481897),(1005,3547417),(1006,4464643547772708323360),(1007,3252489),(1010,208914457829467),(1012,215507366297616),(1014,220455168622608),(1015,117108324352147),(1017,92362869375004),(1019,1121531562515144857),(1022,103367511445549188005748767),(1027,3350807),(1030,3449113),(1038,120960709206169),(1039,3547421),(1041,128657693253728),(1045,3514697),(1049,25301983324),(1050,1499300),(1056,3449129),(1058,3547433),(1059,3219755),(1064,3416365),(1065,12986944727638283067409),(1066,3547437),(1067,3416379),(1075,140754200338534),(1076,3383611),(1078,32039855012065095822385156),(1087,11585127302516443635738),(1090,216061149134924),(1091,1031441426146426982),(1092,3252549),(1097,1876156),(1100,4464440851152175808532),(1103,900812292571865191),(1105,4095654622005155168302),(1106,217710416576588),(1109,224307486343244),(1111,1121526064956604518),(1119,3383639),(1122,7121267469050499432550),(1123,1126024165750923366),(1128,89464347790447414392070149),(1133,1153058408100339814),(1137,69218936178212807294337126),(1138,3514721),(1140,130306423800013),(1143,3449189),(1147,3383655),(1152,1130529415317070011),(1154,2361403943108284235792),(1163,138003475005653),(1166,1108004267871117462),(1171,94912114086816707875545129),(1174,25569468534),(1175,136353804116071),(1180,16845856894),(1181,4464643547774855897117),(1192,609136625364764877852272533606),(1194,1117002665797935145),(1203,9445854487405328400552),(1205,141303955308640),(1211,206716709838952),(1213,544992186539024420),(1221,945892580172179116144766713887),(1222,1697926885352677431),(1224,1121522214451314790),(1228,549505682241290295),(1230,1414200105942573098),(1241,66528373211195),(1245,208913988026413),(1253,4464575984432985718806),(1256,959372833770766432),(1260,549505682912321565),(1276,89464975092333711976595481),(1281,15054254599082382950490),(1301,113945095750247388685713425),(1303,940942032224787532939008999525),(1305,12986944727088997072925),(1307,118211794960477),(1314,3121529),(1316,549505682912411752),(1317,25502253115),(1318,3911115109376611991556),(1321,3547457),(1323,16624242828372074685399044),(1328,4464643547772708438048),(1331,3383607),(1333,255035295425001064963609272352),(1334,33249445000048514215288873),(1335,3088695),(1337,3416445),(1352,120960776315027),(1362,4464598511229094699049),(1366,125905155670162),(1367,15369281682),(1368,12987079838376689066016),(1371,1466500),(1374,3449209),(1376,3383679),(1378,824247802519543940),(1380,1540243),(1387,486439341653360672),(1396,3911115109377417396240),(1398,140754200223957),(1408,103367511400510442147356691),(1410,1603338098971090985),(1411,136904768659655),(1422,15369470115),(1425,12617851043),(1426,3416421),(1428,4501491969136185868300),(1435,13134626772667739963428),(1440,25502122043),(1442,208915732930605),(1446,9445859000902036734078),(1455,136904768684215),(1464,75564800543957035869487248),(1465,14093884496543493054526),(1469,545000430460338208),(1470,544971292731113504),(1474,25502122035),(1478,25503178879),(1483,206716306792489),(1488,25502408812),(1490,25993897523213369436422148),(1496,792313665255936879660489957421),(1498,25233973369),(1499,8560320698775009304709),(1505,38083524784860919274651664),(1506,38083487868852574695440400),(1511,32644797613767974040444964),(1514,486424497843789872),(1523,3088665),(1527,11437512782895236112425),(1537,84628386370159656615223316),(1539,1107986125592977447),(1551,23386178475116391508501625372891050633044603117576),(1552,206716307046455),(1553,1441187619047448601),(1560,4464440864347859001376),(1563,31434469602905265302405128),(1588,1531932),(1596,1112510068736827588),(1597,2398292919958219440136),(1610,10330568524683177787400),(1618,67078330433628),(1619,8523817052),(1634,1523835),(1637,117659958976631),(1641,11437553339481406758953),(1642,25502408796),(1646,940931146726656037728729505821),(1647,38387305910397901178519568),(1649,1693419988264460361),(1660,1693419988264230953),(1669,1441187619047579689),(1705,11068816619138860818468),(1708,1458213),(1710,107598382910851810972770345),(1712,15975704583742106705928),(1713,11074158636),(1714,3911115112128210075664),(1718,140754200363191),(1721,408356786708674301568382375699105685045252),(1731,208915732897821),(1743,1441187618846269481),(1746,13134550210374361522217),(1751,1540279),(1754,11806488200064876781609),(1755,1441205211435089949),(1756,13134568226422339739683),(1757,1765480877145907216),(1759,6937193208378928433816684970303570),(1761,10330361344806667583505),(1766,4501473983878291365929),(1767,11437512782895235981337),(1768,10920940892388331905032),(1773,89464348029139843910148101),(1778,6287839149721668752245907385352196),(1780,8052849504587070771455789512204306),(1784,12013813892),(1788,106115556016156),(1789,10330613560679854186504),(1794,12683935772),(1796,1441187617638129681),(1801,12617810052),(1804,12953559068),(1805,26295833830209098598187012),(1807,1441221704109383721),(1810,3911101602428839280644),(1815,10330361346456203501573),(1830,120960776315059),(1841,1693419988264460329),(1858,12617924645),(1868,1585320401456832537),(1871,89464237222583958203867144),(1874,1121531561441304745),(1876,314468809833462620075262853136),(1877,38387305887873854989656080),(1885,1441205211434917905),(1892,25502113821),(1893,25502163035),(1921,115758447680766126273667110),(1935,25502244909),(1940,886468435086361993005005873190),(1941,206716307038249),(1949,7140254967139149950700523096711237),(1952,4464598511778850562084),(1953,25502244965),(1956,108312969625746),(1964,120960574849171),(1965,84628386370172851560062996),(1968,16712130686),(1972,141303955857534),(1973,1540283),(1987,14093884482798926389303),(1989,14093884496543895527471),(1992,11945738268),(1993,486442091438907417),(2007,32040260867454665727688722),(2011,12986944727637813633041),(2019,1117008714118381652),(2028,124826276812127627341389865),(2031,229256698011677),(2040,208913988067405),(2053,10330613552982870114321),(2055,11437445230550092947478),(2056,4501460443938794315788),(2063,125357748199465),(2066,13134568225872583958569),(2079,11437512780695071825939),(2082,89464975092337560468619289),(2086,69827109330973),(2090,11806353092075116109849),(2099,117112149655684),(2100,125908377297061),(2105,1031442526463361177),(2111,1031445275444158665),(2114,761191903801999384),(2127,125906699305106),(2128,100609542119447),(2131,109959283810345),(2135,10921269720586299711524),(2138,1053968221517553861),(2149,12685107244),(2157,905319193217540233),(2160,619044377030187124733630783666),(2163,837769594772398143),(2171,1031443076219551877),(2176,7748194942241507995822901554790476),(2178,207266465456157),(2184,900812295524974729),(2189,1531948),(2197,475180),(2198,1720444884563640382),(2199,69823350956076),(2206,1441187617906696224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478386 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xae0d08a6b006d 0xeac01582a1137d 0x7840ef802703da 0xcac38a80750d6e) (w 0x46419b87110e16 0x27f42ce85970922 0x4cc00b8137001e 0xae4b58a26804f)) (q (w 0x17942854075802e 0x574355844303de 0x16742488075004e 0x1c4438581370b2e) (w 0x3400789fd0e2e 0x5c099833b067a 0x1bbc3c1402782e6 0x21f45398abd0e96))) (q (q (w 0x14bc093407590f6 0x26e429486771362 0x1bbc39087231996 0x2346628ca4811b) (w 0xcf42bc83370672 0x4cc00789fd0676 0x2e42cb40ab804e 0x1c5405580c9025a)) (q (w 0xcf400680270266 0x2ae00789fd0676 0x1d1419b83390461 0x110c31b8669004e) (w 0x8a438a800f13fa 0x30619d833d001a 0x30406f808d1259 0x4cc2bc80270156)))) (q (q (q (w 0xce419e833b066e 0x1d3a013c00f13fa 0x280a046ce2f17ce 0x337c3e886c10316) (w 0x14a2055c5bd0b72 0x1c740d6817d146e 0x436c0e782d08183 0x136026812300ee)) (q (w 0x71404181cf0209 0x11e023874a80ef 0x3260e0805102cd 0x3743a68a6f06c5) (w 0x15040dc40df8e46 0x4161128119004a 0x36ec11c80d906b9 0x48e0cd890481b3))) (q (q (w 0x14a093ca5704da 0x28488840538a92 0x4ce0b4820e825b 0x106420981d3011d) (w 0x3ce07981a6826f 0x20aec045144d 0x8920b3c15d09de 0x59e0b389fd0a8a)) (q (w 0xb9447a893700d9 0x572036c2090612 0x1b401b41758002 0x5744ef8167031e) (w 0x3e42036c1011436 0x1b44ef8959004e 0x5f6277800a82cf 0x273c1c583ab1a15))))) (q (q (q (q (w 0x1d7c3b381f310f6 0xae4594800d10a2 0xd4403080e10052 0x1b0c18482090272) (w 0xa82014c0271436 0x153c0da8a2712d6 0x354c1c540e18ece 0x20c43d81db10a2)) (q (w 0x6440de81cd080e 0x273c07389390052 0x1b0c184820901c2 0xa601381191436) (w 0x2562070cf610541 0x59c0be89fd0052 0x59c1a1806d13be 0x2562014c0371436))) (q (q (w 0x277c4fe800f02ea 0x164c360809880db 0x5d688d823082cf 0xd54610891b0c5e) (w 0xd820bec6790e8a 0x3ac5048d630e42 0x14448e80f3106a 0x57433c817d137a)) (q (w 0x1b42a289df1436 0xff417080d681e7 0x18c15983d70b06 0x2144592807110fa) (w 0x11d441f8841083e 0x19a44f7803f1d3e 0x6842a1875505f6 0x1b0c1848209179e)))) (q (q (q (w 0x1b0c5e781b5144e 0x25640b982090612 0x277c0798a1b00da 0x1b144de40d78052) (w 0x1b401580d7144e 0x19e43a282308057 0x3060608a0881af 0x1aec5398ec915d1)) (q (w 0x2984524891b0762 0x5763b3874902ce 0x18a2060c7210181 0x167428681ff0836) (w 0x1c6424880870c02 0x22c05b80c3027a 0x24e486580f900ca 0xeac592815d139e))) (q (q (w 0x298448d8307061e 0x9c33c87490fba 0x19602881a10c22 0x5d403286ef0181) (w 0x19e44ac81a10c22 0xa450d802b0e8a 0xdc4ef806d01e6 0xeac0bc40298032)) (q (w 0x412015cccb0c86 0x382032c1151bf2 0x1b6009802903c6 0x22e06e814b1929) (w 0x322036c06d144d 0x208c48b40b7805e 0x3fa060c5450362 0x47403e805304c2)))))) (q (q (q (q (q (w 0x4fa029c1d50a8a 0xe340f3816909ca 0x24e419c81ed0e32 0x1242061c1e3072a) (w 0x16742cb801103c2 0x3860f585fb0dae 0xbc0f181d5026d 0x2d32079c02912b2)) (q (w 0x4160da81b103c2 0xd54000810300a5 0x2564036802903a2 0x55c07f405381e6) (w 0x384081811d03ce 0xa40ea835503c6 0x256403680010a8a 0x14e01b80f300a6))) (q (q (w 0x14c01481c11379 0x2844e8800081e7 0xdbc17780ef0106 0x14420b833703ca) (w 0x1b40f180f3137a 0x256401481d500a6 0x24146ed8de480a7 0x273c1968dcf17de)) (q (w 0x24644928a67108a 0x19e41fc87230e9a 0x74404281c70756 0x20e50d8029137a) (w 0x2042c02f0829 0x17b42f5802f029e 0x78c0f3808f010a 0x72400889bc810b)))) (q (q (q (w 0x8b406f408f8dae 0x1a6422b8a090cc6 0x407085410a5a 0x1c3449c89cf065a) (w 0x44050c1b503da 0x1b5c04781c3137a 0x78c041808503d6 0x286c33c87450052)) (q (w 0x1b401481e3016e 0x26f2041c03700a6 0x3d0448c8a670e06 0x82433c86c30e9a) (w 0x7040ab8ccb0756 0x14b40fb80a6810b 0x1d34504891b0002 0x3d044de87230066))) (q (q (w 0x21410486790d86 0x78c1d581c103a2 0x145c37e8da48067 0x246448d88bf164a) (w 0x26f450480dd0e9a 0x16ac0ab8ccb0cf2 0x29b405040859436 0x19e43618745137a)) (q (w 0x7ac04781c30dae 0x286c0f18033010a 0xcdc6df40858052 0x22fc5928da50dfa) (w 0x1c843a689191236 0x16ac0ab86791412 0x14450d80290066 0x1b40298083010a))))) (q (q (q (q (w 0x21148578416811f 0x72449281c303ca 0x78c3908aa50e9a 0x28602882090cf2) (w 0x40f2865b0359 0x1b0c0508a09154a 0x78c01981eb00a2 0x1b40148085011e)) (q (w 0xdc50d808300a6 0x39c1c540298032 0x622019c9390672 0x6ec01a839303ba) (w 0xd619b80511272 0x33c315801b10d9 0x21ec4288b250572 0x1f947f886f71762))) (q (q (w 0x8241848f1f0f02 0xa0401940538d86 0x215468582b30756 0x26fc029893714a6) (w 0x82427780e7070e 0xce18486c30812 0xcc4e78bd51379 0xce0b983090d86)) (q (w 0x3e42029c0d71435 0x1b670280db021e 0xcc1a1911b00a5 0x277c00980291436) (w 0x15d409f403392b2 0xa0401a83930cb2 0x215447782b3204a 0x16344dd89371262)))) (q (q (q (w 0x24e40dd80e706da 0x1b0c184833700a2 0x3cec7db8d72806b 0x12140af40539412) (w 0x152402640838a1a 0x15e4029404d80a2 0x106c00d808313de 0x373424f862d0de2)) (q (w 0x23bc472804d203e 0x1dc03088bf10aa 0x24ac49b8931126a 0x1d9c525854f2022) (w 0x40c01a89cf00ae 0x286c0b983090d86 0x277c6d781810052 0x20d40ff83370582))) (q (q (w 0xdba01ac0330026 0x294c6db83ab158a 0x3814021825d02b6 0xd0c41a8daf066e) (w 0xa450d80350cf2 0x2564019805113be 0x9a460383fe8067 0xce0198036806b)) (q (w 0x33c444801b0855 0x214459284d90572 0x1bdc56b887b0b16 0x8243619055080a) (w 0x286c0b987bb0612 0x3e01481af001e 0x286c00783431f21 0x3e01989df004e))))))) (q (q (q (q (q (q (w 0x6e01480b902e5 0x6c18486c30811 0xa450d89df001e 0x96c4fc400f8066) (w 0x3c4c7401b807e 0x2c8c6f88350801f 0x3e00c800e8067 0x1e045e286f90ff9)) (q (w 0x5e445f8a73136a 0x246448d8305061a 0x26cc3a58b7b0756 0xaa021c1af0dd2) (w 0x25640d780430dde 0x10e104897a8057 0x1365e1813b0fd1 0x3d843ab806f0eb1))) (q (q (w 0x72c0e84053944e 0x18670c84110832 0xdc12c80530025 0x1be7b48a2680a7) (w 0xda029c00f00a6 0x10e50d80530086 0x289c029c1710025 0x26f2041c00f00ef)) (q (w 0x1840648301183e 0x1bc458040619c32 0x10947d7845f1c4a 0x18b41eb8db91aba) (w 0x12ec4988a3311de 0x3e4c3c388c111be 0x1842c681a300e2 0x19a44f78a09007e)))) (q (q (q (w 0x3da43ab88db15da 0x25643618a270026 0x6d400780290106 0x286c01b82090086) (w 0x286c1a180368053 0x3a014c0290087 0x1242007c02907e6 0x1dc4ef402983fa)) (q (w 0x22aa030c00f002e 0x1f443bf87e50b16 0x1b64185816f1262 0x23ac47a88ef0dba) (w 0x1b0c5828a6d179e 0x286c104800f0ec2 0x1f1408b87e880e3 0xb6c0a68143018a))) (q (q (w 0x21a42c681a302a6 0x23bc40f892b1582 0x1b0c10480631262 0x3c5a2893710aa) (w 0x14c409540779436 0x1c4504892b01d2 0x26f42378a4b0e2e 0x4c6d783d1069a)) (q (w 0x256450d8e190d86 0x5c4ef803700c2 0x1cba038ca27001e 0x256401b807100ee) (w 0x3c00b89df00c2 0x19a46e640618086 0x150c4b3875d009e 0x277c51380450f3e))))) (q (q (q (q (w 0x640078761002e 0x286c01b80610016 0x6944eb40178086 0x5ca021ca670242) (w 0x7ec290404f802e 0x1b5c89640618ad6 0x26bc02189c280e3 0x10c8738c228087)) (q (w 0x2ed44928a531232 0x8f436c80aa80ef 0x19c08d8a2b0a36 0x19dc3b08603089a) (w 0x29cc5928919117e 0x3c38e8ce31236 0xd72033c0dd1436 0x337c3068dbb05ce))) (q (q (w 0x22c44291010076 0x329c7a181671d92 0x2b0453386770ec2 0x29cc49287db1232) (w 0x3c38e8ce31236 0xee03380dd1436 0x192033c0eb0f79 0xcc43134065802e)) (q (w 0x49a041c36306ba 0x376c01f889901aa 0x3c38e80170246 0x53a042ca1b0cf2) (w 0x246c5398b8d002e 0x286c33c800f12ee 0x23e00b802f006e 0x370c3c5808513dd)))) (q (q (q (w 0x24645608a6707f2 0x25dc49288450fb6 0xdc50d8679001e 0x181c7648a4c810b) (w 0x124c2e086290d76 0x3e4043844703fe 0x246c5398b25002e 0x286c33c800f12ee)) (q (w 0x21e20d80c5017e 0xee4e2803b1391 0x11dc0b38f431145 0xec7648cd317de) (w 0x2140248025010e 0x24645608a670e3a 0x3c4bb891b14e6 0xbc01b8a1b0cf2))) (q (q (w 0x2e34047852d002e 0x3c4bb891b14e6 0x26f401b8a1b0cf2 0x2600b800912b2) (w 0x24c04083ab00e1 0x273c007871d002e 0xcf46ac8b36804b 0x106c0068b41004a)) (q (w 0x15e42ce80310d72 0x53c1028a2f0a16 0x2c94539804901b6 0x25dc48c891b1582) (w 0x242a0802f0046 0x3c50d867900ca 0x1b12004c037002e 0x2402740238f3e)))))) (q (q (q (q (q (w 0x2b2403583528013 0x5c0048545005e 0x9602f808c8013 0x3b247048e1f1d51) (w 0xbe6118f4302ce 0x2a44726806b069d 0x29145c64031802e 0xc401dc71d0e92)) (q (w 0x3c01b8a1b0cf2 0x2494529802e8063 0x19e43a3891b14e6 0x277c007871d1436) (w 0x24018854512b2 0x80c5b8402f806e 0x5c017806c8063 0x2c00780090ada))) (q (q (w 0xbe00b806c8013 0x398a002c0af0009 0x3c017871d220a 0x5cc01b8a1b0012) (w 0x3e30f8009802e 0x1b6c296851302a1 0x71c06140178012 0x1260458cd4805f)) (q (w 0x44406281930099 0x37464a87950226 0x24943ed891914ce 0x18f4709404f807e) (w 0x17e004861d0196 0xef43bd80291201 0x138439f83390e32 0x1f5407d8a09139e)))) (q (q (q (w 0x1a032c0090db6 0x243dc86b91496 0x614662805e800f 0x24e40a8405f8012) (w 0x1ae00486db0672 0x1a8c78f86c7003d 0x1c8c4938a4b0122 0x29cc48c886914ce)) (q (w 0x1f6c01f8dfb1236 0x7e0078069124a 0x24e41a890690e31 0x7c4e780718672) (w 0x1c85389ef00be 0x246c5398065036a 0x1b6c27789bd00d2 0x22003c0091c32))) (q (q (w 0x4d484f401f80e2 0x4540b089cf0672 0x21fc00481191c32 0x1d845da891910d2) (w 0x386408a8161024a 0x41485a405f8232 0x5a42b283ab0176 0x28240f489cf043a)) (q (w 0x78c00f90a7013a 0x1b6c4de805f036a 0x58409c85b70caa 0x2408c8e19022a) (w 0xe5400f4007800e 0x26f439180a9139e 0x2436d904d036a 0x12601f804880bf))))) (q (q (q (q (w 0x24943ed89ef1412 0x16dc5da891b14e6 0x2432a8ca70af2 0x44a032c9bd00be) (w 0x69c22580d31456 0x2fbc0278a09035a 0x33e401f891914ce 0x429c4f789cf0e46)) (q (w 0x1940da802f137a 0x17c32a83f90db6 0x1e01b80070012 0xbe340813111c5) (w 0x1da003c007144d 0x29cc0c2806d1b0e 0x18744438bb51236 0x87c019404f8012))) (q (q (w 0x2436d8683176e 0x26044c6897c8067 0x15c435c878080bf 0x246c539805f043e) (w 0x277a02fc0090ec2 0x439c6854065a0aa 0x1ae43dc80650086 0x294c48c8c691742)) (q (w 0x2ed448d8a73124a 0x1244eb40438012 0x24943ed898d13a6 0x44f2024c91b14e6) (w 0x5c02489af0342 0x19542bc80770672 0x17c021904d0f06 0x249448d8a5314e6)))) (q (q (q (w 0x1c3b0804f176a 0x1c1c4e140178012 0x542021c7231366 0x2adc01580498432) (w 0x39c21e8043135e 0x15c401986370d72 0x1b6c3418bb7043e 0x25f2015c0090202)) (q (w 0xae01589810e0e 0x197421e81e100f1 0x1a0c10f85710c6e 0x10e00481b50db6) (w 0x26044be809b0fe5 0x19542db84570086 0x24036802b0232 0x332c26389b08057))) (q (q (w 0x30c45bd8b7d0af2 0x19418481af00ea 0x277a027c00913be 0x195402fd0a70462) (w 0x1b40158c69009e 0x5d44ef402b8012 0x18744438037214e 0x20cc2b8404f8012)) (q (w 0x26bc4c08069043e 0x19600480b90b1a 0x115c03580570065 0xce00486550086) (w 0x25f40d08723008d 0xce03280331302 0x6846188b7d1361 0x2b432a89df0612)))))))) (q (q (q (q (q (q (q (w 0x5c015804f0066 0x122003c009000e 0x18dc4438457087a 0x1b6c341821f0086) (w 0x1c51340178012 0xae0178008800f 0x2413881351559 0xbc43f894e805f)) (q (w 0x45458e8161024a 0x243b08e190232 0xce4498008805f 0x10e019904d1c31) (w 0x289a023c53301d9 0x429c10a40438086 0x33401b8579144e 0x41c2a28229042e))) (q (q (w 0x1c4ac80f70086 0x386444940498012 0x24ec4e7404f8012 0xcc1ca8037214e) (w 0x26f400480f70e46 0x1c62032ca27009e 0x85c44990670692 0x19408380c10452)) (q (w 0x1b6c02481b512b2 0x5a024c009000e 0x1b6c3418bb7156e 0x1f1c13b40178012) (w 0x1d844ec806c80d3 0x277a035c56d0e3a 0x1c68538749131a 0x256430e806b020d)))) (q (q (q (w 0x1ae0048049000e 0x1a0c5db821f00d1 0x2602034c0090db6 0xac85340758766) (w 0xee41418a090e92 0x1f5403a89df0e3a 0x26ba015c56d00d2 0xda015c02b0766)) (q (w 0x19542b6871d00e2 0x1ac01589bd0012 0x17c01b402b8092 0x25640b981850072) (w 0xe600480070092 0x26202fc3730011 0x39c66e85930d8e 0x29cc17f8231003e))) (q (q (w 0x3084492891b14a6 0x1c8c01b90a713be 0x26f400481b50db6 0xac01c8a2700be) (w 0x1e003804912b2 0x7e0f181b30265 0x22015c68b0011 0x87c0044039886e)) (q (w 0x17e22180088093 0x22034c6310011 0x85c004406b887a 0x1d6114800880e3) (w 0x2203bc6370011 0x41cc0044081963a 0x21e85a8008810b 0x22045d0f70011))))) (q (q (q (q (w 0x17d4004408f955e 0x24e2ea80088123 0x2204ac0950011 0x4384004405980b2) (w 0x2760fa80088137 0x22050c9010011 0x219c00440a79322 0x2b633f80088157)) (q (w 0x2205bc8af0011 0x221c00440bba0fe 0x30e3408008817f 0x22065c7f70011) (w 0xb5c00440cf8db6 0x35e32a800881ab 0x1b2206dc2f90011 0x84c00440e1801e))) (q (q (w 0x3e007842e81d3 0x22076c7b90011 0x5ec00440ef8f82 0x2c6058800881e7) (w 0x2207cc61d0011 0x3dc00440fb8212 0x31e063800881ef 0x2203fc07f0011)) (q (w 0x4c400440a5814a 0x40e0a2800881ff 0x22083c1070011 0xeac0a340098422) (w 0xfc1168d6103ca 0x211453989ef016a 0x2464492891b1582 0xcdc0588741176a)))) (q (q (q (w 0xdc853871d0ec2 0xb482680d712b2 0x93c35981f881af 0x1d0406786630cba) (w 0x35e06b8a268213 0x43e00680eb0fdd 0x43a088c0d50aee 0x419c00481110282)) (q (w 0x20d41ca807d00e2 0x35c06a834d118a 0x1f6003802d066e 0x2447481b100f1) (w 0x35e07680f320ce 0x402c00d86c71ac9 0x211404c818d03fe 0x1d943b188350fb6))) (q (q (w 0x1d3c29489250dde 0xdbc06980b10346 0x256400dc58d066e 0x3d64047410fa14e) (w 0x21c24888350b3a 0x43c0f1801f020a 0x1d040e08037005a 0x354562401f944e)) (q (w 0xdbc12680d7003e 0x1d0403e81c103ca 0x7e00383370162 0xb602f807500ed) (w 0xdc4ef81af0219 0x1ab403c405f92b2 0x3e4833800911d2 0x2fc06180ff01e6)))))) (q (q (q (q (q (w 0x3e441a407781da 0x277c15389ce80fb 0xd4c272808e817f 0x28407388c70187) (w 0x277a06bc0cf0232 0x294c05f80d703ae 0x1f402f8bb5124a 0x143202fc56d12b2)) (q (w 0x2408480690076 0x115c853807120ce 0x3541608037106a 0xcdc2b6807700be) (w 0x14340d8808680bf 0x138c46340698012 0xa203bc0cf0366 0x1a449c81b100ae))) (q (q (w 0x3e403890670012 0x1dc06a834d106a 0x1c00f833700be 0x2940248102800f) (w 0x2b40558b071ed2 0x13f407d800c8013 0x86432e845709c2 0x2dc03580790d56)) (q (w 0x1bac067802d014e 0x2401087450ada 0x254200fc733015a 0x15b400b801f160e) (w 0x33c01087450012 0x6da004c733015a 0x2c1c38c865d0212 0x2d7c19b8d6d01b6)))) (q (q (q (w 0x1c05687330012 0x23a003c013019e 0x2641a891d01d6 0x299c3ed900b0105) (w 0x1cb411c892b126e 0x46405d4017800e 0x3da43ab401f8a82 0x1e7c16a40219ec2)) (q (w 0xb602480e88053 0xb202bc0c70025 0x132016c0490306 0x234807900b05d2) (w 0xdc00880dd0ce6 0x16d400381a3137a 0x239474c8a091562 0x24944918a670fb6))) (q (q (w 0xfe43a580a91232 0x13602781a30b1a 0x413402881c10035 0x13c02680370ce6) (w 0x24bc5138959000e 0x4a00dc00700ae 0x6e00d804d81ee 0x1fb42ee820700c5)) (q (w 0x200440288070f8a 0xdec0aa812901ca 0xc42a836705b6 0x299c4348ac10466) (w 0x33541e1892b126e 0x8e439687670b1a 0x31e2001c007065a 0xac02a8ea5094e))))) (q (q (q (q (w 0x4c04a85470072 0x1c00d802b0166 0x37a00dc01b012e 0xe5411c89cf065a) (w 0xe403f8091137a 0x289c4ac8a09000e 0x116c01680590cd2 0x15040638037000e)) (q (w 0xe602680130036 0x6c01c802b0051 0xa625f88528037 0x9b2015c5910429) (w 0x8e46dd830b007a 0x1842844039800e 0xf639b84e10a62 0x3ca428d90a116e5))) (q (q (w 0x16cc45f88f71582 0x27ba026c007089a 0x86c00340558036 0x2674152825480af) (w 0x218c0ca88570fae 0x273c66983c310be 0x25647b580070472 0x15401b89bd0096)) (q (w 0x15fc57440599c32 0x16340d180290d9e 0x256400386d90dba 0x2464560898b0022) (w 0x16345cb892311ca 0xa600387250ec2 0x2a4014911b1359 0x15402c80370e4a)))) (q (q (q (w 0x20fa014c173000e 0x5c3c3405f9fbe 0x9540cf8207055a 0x256411c805f0f66) (w 0xdc02a8029137a 0x5e00380590b1a 0x8e42d98f031f0d 0x11c0474029800e)) (q (w 0x3f1c29980850116 0x11e505801b09de 0xa4023800313fd 0x40412c86e3139e) (w 0x1d8433a83f3017a 0x26f402980070e4a 0x15401b804f002e 0xd447a4850c8007))) (q (q (w 0x46411080810186 0xe3c0bb40178672 0xa601c900f1fb2 0xbc00b80b51389) (w 0x8e4025807b0002 0x6c70c8115137a 0x21a433980030ec2 0x29cc49288451232)) (q (w 0x1c01b8f2b1236 0xdc03d912a8003 0x3643e8402f800e 0x254c81f8de90616) (w 0xa400382390e4a 0x12842ee88a5110a 0xbc4cc8cd51d92 0x1d8400886dd0db2))))))) (q (q (q (q (q (q (w 0x299c00d86730006 0x29cc49288451232 0x401b8f2b1236 0x5fa000c9bd000e) (w 0x289c003801b01fa 0x332000c0030002 0x41c2a2809d00e2 0x1ae42bc859113fa)) (q (w 0x246c539899919aa 0x1144aa87611842 0xdc000804f0036 0x289c4de80070006) (w 0x60018001008a 0x1ecc19c83951d09 0x1540038959139e 0x1d2c03d8925108a))) (q (q (w 0x26f400380370e3e 0x3c45680248007 0x125478f8ec90f86 0x1d140328012804b) (w 0x6fc04d40298006 0xd2420b85ff0a16 0x4b402e80a320ce 0x52403880750066)) (q (w 0x304083854513a2 0x2c0f181d50036 0xa4001803704b2 0x403740038002) (w 0x2bb40bf40018006 0x4001801b144e 0x289a000c013000e 0x600080530006)))) (q (q (q (w 0x2824558804d11b9 0x1d8439281a3006e 0x1c027858d0002 0x4c01e805512b2) (w 0x10c000801b08b2 0x14c0214003800e 0x43c01b40038006 0x1440e0801b009e)) (q (w 0x6e51380010006 0x1e1c06286bf001d 0x42c10586cf1466 0x202444b88dd1256) (w 0x13bc5768a0901e2 0x256400981a3007e 0x34c0f2822d0162 0x14419b81c106de))) (q (q (w 0x163401b80210cd2 0x6c7b480c91c32 0x1c02a80010006 0x1c4e58a08801f) (w 0x7941168055144e 0x774028836f01a6 0xcdc00780030382 0xe00780530002)) (q (w 0xfc38d80250415 0xc00083370162 0x248c415891b14e6 0x1c22686710e8e) (w 0x3c0718056801f 0x1c940018959006e 0x19c4027802b13fa 0x3e513800700aa))))) (q (q (q (q (w 0x400780230015 0x17b4284400f8006 0xbf411381eb0bd6 0x1d40f8906705de) (w 0xc0f1883500e2 0xcdc02881c106da 0x3c00c80070002 0x3d22007c0030016)) (q (w 0x1514033807f00e2 0x2c0018001020e 0xc2000c003001e 0x5c0388075039a) (w 0x9c11180a101ce 0x260c07a89868007 0x136c4e4400b800e 0x38246da8159138a))) (q (q (w 0x16dc001800b227a 0x294c45f84ef0e4a 0x2e34491882b124a 0x246456087611f16) (w 0x2e843638f1f194e 0x227c3a7891b14e6 0x4003856d12b2 0x5e00089de801f)) (q (w 0x5940d7801f001d 0x15b400b869f006e 0x1c4ac806d0032 0x44bc530400f8002) (w 0x15b439280370ce6 0x5c0d080070002 0xda00dc00f12b2 0x684003802182ca)))) (q (q (q (w 0x2564007801b002e 0x3292007c0010ada 0x84036401b8ece 0x8e0038017035e) (w 0x1bdc3b386471789 0x8c4ac4025800e 0x8c05c80168047 0x1c7c05490848053)) (q (w 0xae00380290046 0x19cc49d911b129d 0x8c38f802b1292 0x2522015c0070052) (w 0xac0d48165005a 0x1c01480170046 0x23941f68ae8805b 0x248c182830d0976))) (q (q (w 0x2dec0c68db70ec6 0x27c4ec874b0d46 0x1c7c2c6802d12a6 0x8c01580290352) (w 0x25fa011c007002e 0x227c38f800b0036 0x386c0b1400b800e 0x8cc65286c71c4a)) (q (w 0x279c3b389b31b3e 0x3c7c48c88bf138a 0x38240b2891b14e6 0x1c7c3a5892514a6) (w 0x128c2ee401b800e 0xcd44d98ca500e6 0x1f245e28025108e 0x8e4145823f0fa2)))))) (q (q (q (q (q (w 0x411412a80d11ba2 0x38240cc801b007e 0xc240b28d0b11a2 0x3c7c00c889f0016) (w 0x294c4228a731056 0x248c43488bf11ee 0x1d2c48c89251236 0x7c2db84ef0e3e)) (q (w 0x8c08c8003001e 0xe003801700da 0x3e400b8027069d 0x2c0d080208017) (w 0x256400380170006 0xc30c80168007 0x289a005c1730007 0x2bc5d240038006))) (q (q (w 0x300c0cf828d025e 0x203442088e5041a 0x21f44408201040e 0x163482a8c7b186e) (w 0x5c0058309035e 0xd3a00cc007007e 0x3744002401b8092 0x27bc01f8f5b18f6)) (q (w 0x210446881af101a 0x2c00b905510fa 0x47c00582b709de 0x5c013801b006e) (w 0xc0078f6101de 0x31c22d4005800e 0x9c001801b012a 0x27ba005c007002e)))) (q (q (q (w 0x14005811f0032 0x3ba002c007006e 0x2562005c00f1ec2 0x1600b8619000a) (w 0x1b1422c81ad02fd 0x3c001896b0016 0x5c30c8007000a 0x262002c1010007)) (q (w 0x1c38f86c70b16 0x113440e89b48017 0x7fc0208579106a 0x9a400a864b0f06) (w 0x34411b82e9004a 0x1c0018ae91d56 0x194402d87df000a 0x2c685891911ee))) (q (q (w 0x6747658f1f1d76 0x1b41848a53227a 0x2494422891b14e6 0x1c339871f0e92) (w 0x446c00e89ac800b 0x44f475d876300fa 0x24ec66a8b850f06 0x29cc002858d0352)) (q (w 0x249448d8a6714a6 0x19cc00b87491232 0x289c003871f006e 0x15b47b080ca800b) (w 0x600080030e8a 0x3b240704005800a 0x19cc896818719aa 0x89448d8a731582))))) (q (q (q (w 0x246438f80050a8a 0x1c00180371e56 0x5c03e911b21ce 0x26b435c81968017) (w 0x61c0438009011e 0x24c48b800d0772 0xffc0b685731522 0x140a485450076)) (q (w 0x36d4184867304b2 0x1c795892514a6 0xdc00b800b0006 0x19cc00082308007) (w 0x446c03e8037002e 0x2240d54005800e 0x4411c82ff04da 0x294c1ff816b108a))) (q (q (w 0x19cc38f8749124a 0xd2004c0070612 0xcdc41a805103fe 0x29cc78f8009137a) (w 0x246c0b28a53108a 0x19cc38f8749124a 0x1400380370612 0x289a001c0170006)) (w 0x980030002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h64 h74 h90 h92 h120 h122 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z865,Z4139,Z865,Z865⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2488⟩,⟨⟨(R u71 Z330 71),Z3618,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,Z1869,Z2676⟩,⟨⟨Z546,Z3792,Z546,Z546⟩,Z1182,Z2144,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z739 71),Z3984,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1473,(R u62 Z2335 62),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R (R Z4158 u56 56) u120 120),Z906,Z906⟩,Z1726,Z2547⟩,⟨⟨(R u71 Z366 71),Z3661,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1075 u69 69),(R u37 Z1913 37),(R u37 Z2712 37)⟩,⟨⟨(R Z597 u92 92),Z3862,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1225,Z2217,(R u57 Z3002 57)⟩,⟨⟨Z770,Z4010,Z770,Z770⟩,(R u90 Z1537 90),Z2370,Z3251⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3510,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),Z1757,Z2606⟩,⟨⟨Z444,Z3718,Z444,Z444⟩,Z1109,(R (R Z2034 u39 39) u56 56),(R u62 Z2770 62)⟩,⟨⟨(R Z649 u69 69),Z3884,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1276 121),Z2260,(R u121 Z3040 121)⟩,⟨⟨Z791,Z4049,Z791,Z791⟩,Z1565,(R Z2406 u39 39),Z3317⟩⟩,⟨⟨⟨Z247,Z3575,Z247,Z247⟩,Z980,Z1830,Z2643⟩,⟨⟨Z512,Z3760,Z512,Z512⟩,(R u7 Z1143 7),(R u121 Z2093 121),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R Z701 u74 74),Z3961,(R Z701 u74 74),(R Z701 u74 74)⟩,(R Z1364 u28 28),(R u37 Z2285 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z810,Z4076,Z810,Z810⟩,Z1588,(R (R Z2460 u44 44) u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z4143 u56 56) u120 120),Z877,Z877⟩,Z1634,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z339 7),Z3635,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2683⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,Z1193,(R (R Z2166 u74 74) u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z746 71),Z3992,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1494,Z2342,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z910 90),(R (R Z4164 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,Z1732,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3668,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1080,(R u101 Z1934 101),Z2722⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,(R Z1234 u120 120),Z2221,(R u57 Z3012 57)⟩,⟨⟨Z774,Z4014,Z774,Z774⟩,(R Z1550 u126 126),(R Z2380 u126 126),Z3259⟩⟩,⟨⟨⟨Z180,Z3522,Z180,Z180⟩,Z950,(R Z1763 u97 97),Z2618⟩,⟨⟨Z455,Z3724,Z455,Z455⟩,Z1119,Z2052,(R Z2776 u56 56)⟩,⟨⟨Z663,Z3940,Z663,Z663⟩,(R u90 Z1319 90),Z2264,(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z797,Z4057,Z797,Z797⟩,Z1571,Z2414,Z3322⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3589,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z992 u28 28),(R Z1843 u44 44),Z2647⟩,⟨⟨Z520,Z3767,Z520,Z520⟩,(R u7 Z1149 7),(R u121 Z2106 121),Z2850⟩,⟨⟨(R u7 Z710 7),Z3968,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1384,(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z827 1),Z4107,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1592,Z2464,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z892 90),Z4148,(R u90 Z892 90),(R u90 Z892 90)⟩,(R Z1654 u92 92),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3645,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1047 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2693⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3833,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1205 u56 56),Z2170,(R u121 Z2941 121)⟩,⟨⟨Z758,Z3996,Z758,Z758⟩,Z1498,(R u62 Z2348 62),(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,Z919,Z1749,Z2583⟩,⟨⟨(R u1 Z398 1),Z3701,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1097 u30 30),(R u101 Z1938 101),(R u101 Z2738 101)⟩,⟨⟨Z626,Z3876,Z626,Z626⟩,(R u57 Z1251 57),Z2252,(R u121 Z3026 121)⟩,⟨⟨Z778,Z4038,Z778,Z778⟩,Z1556,Z2386,Z3263⟩⟩,⟨⟨⟨Z184,Z3528,Z184,Z184⟩,(R Z964 u67 67),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2626⟩,⟨⟨(R Z465 u26 26),Z3746,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1126,(R (R Z2061 u103 103) u120 120),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R Z678 u30 30),Z3945,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R u90 (R Z1339 u74 74) 90) u122 122),Z2268,Z3084⟩,⟨⟨Z801,Z4064,Z801,Z801⟩,Z1579,(R Z2430 u103 103),Z3328⟩⟩,⟨⟨⟨Z288,Z3608,Z288,Z288⟩,Z997,Z1852,Z2655⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,(R u71 Z1163 71),Z2122,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z719 7),Z3974,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1391 u92 92),(R u101 Z2316 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z840 65),Z4111,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1598,Z2477,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z901 90),Z4153,(R u90 Z901 90),(R u90 Z901 90)⟩,(R Z1658 u92 92),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z362 71),Z3654,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u37 Z1908 37),(R Z2699 u120 120)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z3858,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1213,(R Z2194 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z764,Z4002,Z764,Z764⟩,Z1529,Z2359,Z3239⟩⟩,⟨⟨⟨Z158,Z3503,Z158,Z158⟩,Z926,Z1753,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z428 65),Z3712,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1102 u30 30),Z2011,Z2753⟩,⟨⟨Z635,Z3880,Z635,Z635⟩,(R u121 (R u90 Z1268 90) 121),Z2256,(R u121 Z3036 121)⟩,⟨⟨Z785,Z4044,Z785,Z785⟩,Z1560,Z2394,Z3309⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3545,(R Z188 u67 67),(R Z188 u67 67)⟩,Z970,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2633⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z2817⟩,⟨⟨Z692,(R (R Z3956 u56 56) u120 120),Z692,Z692⟩,Z1355,Z2273,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z805,Z4072,Z805,Z805⟩,Z1583,Z2437,Z3338⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3614,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1018 u92 92),Z1860,Z2662⟩,⟨⟨Z538,Z3786,Z538,Z538⟩,(R u71 Z1171 71),(R (R Z2140 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z725 7),Z3979,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1469 u30 30),Z2329,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z849 65),Z4134,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1606,Z2483,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4140,Z868,Z868⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3619,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1025,Z1870,Z2677⟩,⟨⟨Z547,Z3801,Z547,Z547⟩,Z1183,Z2145,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z740 71),Z3987,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1477,(R u62 Z2339 62),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨Z61,Z3467,Z61,Z61⟩,⟨(R u90 Z907 90),Z4159,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1727,Z2560⟩,⟨⟨(R u71 Z367 71),Z3663,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,(R u37 Z1915 37),(R u37 Z2714 37)⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z3863,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,(R Z1230 u120 120),Z2218,(R u57 Z3003 57)⟩,⟨⟨Z771,Z4011,Z771,Z771⟩,(R u90 Z1538 90),Z2373,Z3252⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3512,(R Z164 u3 3),(R Z164 u3 3)⟩,Z945,Z1758,Z2613⟩,⟨⟨Z447,Z3719,Z447,Z447⟩,Z1113,(R (R Z2035 u39 39) u56 56),(R u62 Z2771 62)⟩,⟨⟨(R Z651 u69 69),Z3885,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1277 121),Z2261,(R u121 Z3041 121)⟩,⟨⟨Z794,Z4050,Z794,Z794⟩,Z1566,(R Z2407 u39 39),Z3318⟩⟩,⟨⟨⟨Z261,Z3577,Z261,Z261⟩,Z982,Z1831,Z2644⟩,⟨⟨(R Z514 u3 3),Z3761,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u7 Z1145 7),(R u121 Z2096 121),(R (R Z2831 u39 39) u56 56)⟩,⟨⟨(R Z703 u74 74),Z3963,(R Z703 u74 74),(R Z703 u74 74)⟩,(R Z1365 u28 28),(R u37 Z2291 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z811,Z4078,Z811,Z811⟩,Z1589,(R (R Z2461 u44 44) u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z4144,Z880,Z880⟩,Z1636,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z340 7),Z3639,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1034,(R u101 Z1891 101),Z2687⟩,⟨⟨(R Z568 u44 44),Z3824,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1194,(R (R Z2167 u74 74) u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z748 71),Z3993,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1495,(R u62 Z2343 62),Z3230⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3477,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z913,Z4166,Z913,Z913⟩,(R Z1734 u33 33),(R Z2566 u58 58)⟩,⟨⟨Z386,Z3670,Z386,Z386⟩,Z1083,(R u101 Z1935 101),(R u101 Z2729 101)⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,Z1235,Z2222,(R u57 Z3013 57)⟩,⟨⟨Z775,Z4016,Z775,Z775⟩,Z1553,Z2382,Z3260⟩⟩,⟨⟨⟨Z181,Z3524,Z181,Z181⟩,Z952,Z1765,Z2619⟩,⟨⟨Z458,Z3733,Z458,Z458⟩,Z1120,Z2055,Z2786⟩,⟨⟨Z665,Z3941,Z665,Z665⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2265,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z798,Z4058,Z798,Z798⟩,Z1572,Z2418,Z3323⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3591,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z994 u28 28),(R Z1844 u44 44),Z2649⟩,⟨⟨Z522,Z3775,Z522,Z522⟩,Z1151,(R u121 Z2109 121),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u7 Z713 7),Z3971,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1388 u92 92),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z828 1),Z4108,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1594,Z2465,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3439,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R (R Z4149 u56 56) u120 120),Z894,Z894⟩,(R Z1655 u92 92),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3647,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1049 u5 5),Z1905,(R Z2695 u120 120)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3835,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1206 u56 56),Z2188,(R u121 Z2942 121)⟩,⟨⟨Z759,Z3998,Z759,Z759⟩,Z1499,(R u62 Z2349 62),(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z155,Z3498,Z155,Z155⟩,Z921,Z1750,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z402 1),Z3707,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1098 u30 30),(R u101 Z1939 101),(R u101 Z2740 101)⟩,⟨⟨Z628,Z3877,Z628,Z628⟩,(R u57 Z1253 57),Z2253,(R u121 Z3027 121)⟩,⟨⟨Z779,Z4041,Z779,Z779⟩,Z1557,Z2388,Z3296⟩⟩,⟨⟨⟨Z185,Z3531,Z185,Z185⟩,(R Z966 u67 67),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2627⟩,⟨⟨Z493,Z3752,Z493,Z493⟩,Z1127,Z2064,(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z681,Z3948,Z681,Z681⟩,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),Z2269,Z3095⟩,⟨⟨Z802,Z4067,Z802,Z802⟩,Z1580,(R Z2432 u103 103),Z3331⟩⟩,⟨⟨⟨Z290,Z3610,Z290,Z290⟩,Z999,Z1855,Z2656⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,(R u71 Z1165 71),Z2126,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z720 7),Z3975,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1392 u92 92),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z843 65),Z4113,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1600,Z2480,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3449,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z902,(R (R Z4154 u56 56) u120 120),Z902,Z902⟩,Z1712,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z363 71),Z3656,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1067,(R u37 Z1910 37),(R u37 Z2703 37)⟩,⟨⟨(R Z594 u74 74),Z3859,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1219,(R Z2195 u44 44),Z2999⟩,⟨⟨Z765,Z4005,Z765,Z765⟩,(R u90 Z1531 90),Z2362,Z3245⟩⟩,⟨⟨⟨Z159,Z3506,Z159,Z159⟩,Z932,Z1754,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3713,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1103,Z2022,(R u62 Z2758 62)⟩,⟨⟨Z637,Z3881,Z637,Z637⟩,(R u121 (R u90 Z1270 90) 121),Z2257,(R u121 Z3037 121)⟩,⟨⟨Z787,Z4045,Z787,Z787⟩,Z1562,Z2395,(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3550,(R Z189 u67 67),(R Z189 u67 67)⟩,Z971,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2639⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z2821⟩,⟨⟨Z694,Z3957,Z694,Z694⟩,Z1358,Z2274,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z807,Z4073,Z807,Z807⟩,Z1584,Z2439,Z3339⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3615,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1020 u92 92),Z1865,Z2663⟩,⟨⟨(R Z540 u67 67),Z3787,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1172 71),(R (R Z2141 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z728,Z3980,Z728,Z728⟩,(R Z1470 u30 30),Z2330,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z856 65),Z4135,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1614,Z2484,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3427,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z871,Z4141,Z871,Z871⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2493 57)⟩,⟨⟨Z334,Z3620,Z334,Z334⟩,Z1028,(R u37 Z1875 37),Z2681⟩,⟨⟨Z548,Z3816,Z548,Z548⟩,Z1184,Z2154,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z742 71),Z3990,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1487,Z2340,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z908 90),Z4161,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1728,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3665,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1077,(R u101 Z1932 101),(R u37 Z2716 37)⟩,⟨⟨Z599,Z3864,Z599,Z599⟩,(R Z1231 u120 120),Z2219,(R u57 Z3010 57)⟩,⟨⟨Z772,Z4012,Z772,Z772⟩,Z1540,(R Z2376 u126 126),Z3256⟩⟩,⟨⟨⟨Z178,Z3515,Z178,Z178⟩,Z947,(R Z1760 u97 97),Z2615⟩,⟨⟨Z451,Z3721,Z451,Z451⟩,Z1114,Z2048,Z2772⟩,⟨⟨Z652,Z3886,Z652,Z652⟩,(R u121 Z1279 121),Z2262,Z3052⟩,⟨⟨Z795,Z4053,Z795,Z795⟩,Z1568,(R Z2408 u39 39),Z3319⟩⟩,⟨⟨⟨Z264,Z3578,Z264,Z264⟩,Z989,(R Z1839 u44 44),Z2645⟩,⟨⟨(R Z515 u3 3),Z3762,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1146 7),(R u121 Z2100 121),Z2843⟩,⟨⟨(R Z704 u74 74),Z3964,(R Z704 u74 74),(R Z704 u74 74)⟩,(R Z1366 u28 28),(R u37 Z2294 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u1 Z814 1),Z4105,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1590,Z2462,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3434,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z883,Z4146,Z883,Z883⟩,Z1648,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z341 7),Z3641,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1041,(R u101 Z1892 101),Z2688⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3825,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1196,(R (R Z2168 u74 74) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z749 71),Z3994,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1496,(R u62 Z2345 62),Z3231⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3479,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R Z1735 u33 33),(R Z2567 u58 58)⟩,⟨⟨Z387,Z3689,Z387,Z387⟩,Z1089,(R u101 Z1936 101),(R u101 Z2734 101)⟩,⟨⟨(R Z621 u5 5),Z3874,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1248 57),Z2250,(R u57 Z3014 57)⟩,⟨⟨Z776,Z4034,Z776,Z776⟩,Z1554,Z2383,Z3261⟩⟩,⟨⟨⟨Z182,Z3525,Z182,Z182⟩,Z958,Z1773,Z2620⟩,⟨⟨(R Z461 u26 26),Z3735,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1123,(R (R Z2058 u103 103) u120 120),Z2798⟩,⟨⟨(R Z675 u30 30),Z3943,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),Z2266,(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z799,Z4059,Z799,Z799⟩,Z1577,Z2424,Z3324⟩⟩,⟨⟨⟨Z284,Z3596,Z284,Z284⟩,(R Z995 u28 28),Z1846,Z2650⟩,⟨⟨Z523,Z3776,Z523,Z523⟩,(R u71 Z1158 71),(R Z2112 u97 97),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u7 Z714 7),Z3972,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1389 u92 92),(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z830 1),Z4109,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1595,Z2468,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z895 90),Z4150,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1656,(R u121 Z2523 121)⟩,⟨⟨Z360,Z3651,Z360,Z360⟩,Z1051,(R u37 Z1906 37),(R Z2696 u120 120)⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,Z1209,(R Z2191 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z761,Z4000,Z761,Z761⟩,(R u90 Z1527 90),Z2351,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z156,Z3500,Z156,Z156⟩,Z922,Z1751,(R Z2589 u122 122)⟩,⟨⟨Z410,Z3708,Z410,Z410⟩,(R Z1100 u30 30),(R u101 Z1941 101),(R u101 Z2742 101)⟩,⟨⟨Z631,Z3878,Z631,Z631⟩,(R u57 Z1254 57),Z2254,(R u121 Z3028 121)⟩,⟨⟨Z780,Z4042,Z780,Z780⟩,Z1558,Z2389,Z3297⟩⟩,⟨⟨⟨Z186,Z3534,Z186,Z186⟩,(R Z968 u67 67),Z1799,Z2630⟩,⟨⟨Z496,Z3753,Z496,Z496⟩,Z1128,(R u57 Z2067 57),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1341,Z2270,(R Z3099 u122 122)⟩,⟨⟨Z803,Z4070,Z803,Z803⟩,Z1581,(R Z2434 u103 103),Z3333⟩⟩,⟨⟨⟨Z293,Z3611,Z293,Z293⟩,Z1000,Z1858,Z2657⟩,⟨⟨Z531,Z3783,Z531,Z531⟩,(R u71 Z1167 71),Z2135,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z722 7),(R (R Z3976 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1393,(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z845 65),Z4132,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1603,Z2481,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z904 90),Z4155,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1723,(R Z2537 u97 97)⟩,⟨⟨(R u71 Z364 71),Z3658,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1070 u69 69),(R u37 Z1911 37),(R u37 Z2706 37)⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z3860,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1220,Z2203,(R u57 Z3000 57)⟩,⟨⟨Z768,Z4008,Z768,Z768⟩,(R u90 Z1532 90),Z2366,Z3246⟩⟩,⟨⟨⟨Z160,Z3508,Z160,Z160⟩,Z935,Z1755,Z2594⟩,⟨⟨(R Z436 u74 74),Z3715,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1106,Z2026,Z2760⟩,⟨⟨Z644,Z3882,Z644,Z644⟩,(R u121 (R u90 Z1271 90) 121),Z2258,(R u121 Z3038 121)⟩,⟨⟨Z788,(R (R Z4046 u56 56) u120 120),Z788,Z788⟩,Z1563,Z2401,(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3572,(R Z190 u67 67),(R Z190 u67 67)⟩,Z973,Z1818,Z2641⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z2824⟩,⟨⟨(R Z699 u74 74),Z3959,(R Z699 u74 74),(R Z699 u74 74)⟩,(R Z1362 u28 28),Z2275,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z808,Z4074,Z808,Z808⟩,Z1585,(R (R Z2456 u44 44) u64 64),Z3341⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3616,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1021 u92 92),Z1866,Z2667⟩,⟨⟨(R Z541 u67 67),Z3789,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1174 71),(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z733 71),Z3982,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1471 u30 30),(R u62 Z2332 62),(R u62 Z3166 62)⟩,⟨⟨Z859,(R (R Z4136 u56 56) u120 120),Z859,Z859⟩,(R (R Z1627 u28 28) u30 30),Z2485,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4142,Z876,Z876⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z336 7),Z3632,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1030,(R u37 Z1885 37),Z2682⟩,⟨⟨Z551,Z3820,Z551,Z551⟩,Z1187,(R Z2164 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z745 71),Z3991,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1490,(R u62 Z2341 62),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R (R Z4162 u56 56) u120 120),Z909,Z909⟩,Z1729,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3666,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1079,(R u101 Z1933 101),(R u37 Z2719 37)⟩,⟨⟨Z602,Z3866,Z602,Z602⟩,(R Z1232 u120 120),Z2220,(R u57 Z3011 57)⟩,⟨⟨Z773,(R (R Z4013 u56 56) u120 120),Z773,Z773⟩,(R u90 Z1543 90),(R Z2379 u126 126),Z3258⟩⟩,⟨⟨⟨Z179,Z3519,Z179,Z179⟩,Z948,(R Z1761 u97 97),Z2616⟩,⟨⟨Z453,Z3722,Z453,Z453⟩,Z1117,Z2050,(R u62 Z2773 62)⟩,⟨⟨Z656,Z3939,Z656,Z656⟩,(R u121 Z1280 121),Z2263,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z796,Z4056,Z796,Z796⟩,Z1569,Z2411,Z3321⟩⟩,⟨⟨⟨Z267,Z3579,Z267,Z267⟩,(R Z991 u28 28),(R Z1842 u44 44),Z2646⟩,⟨⟨(R Z519 u3 3),Z3763,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1148 7),(R u121 Z2102 121),Z2847⟩,⟨⟨(R u7 Z707 7),Z3965,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1367,Z2299,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u1 Z823 1),Z4106,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1591,Z2463,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨(R Z889 u26 26),Z4147,(R Z889 u26 26),(R Z889 u26 26)⟩,(R Z1653 u92 92),(R Z2511 u33 33)⟩,⟨⟨(R u7 Z342 7),Z3644,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u101 Z1901 101),Z2689⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3830,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1199,(R (R Z2169 u74 74) u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z751 71),(R (R Z3995 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1497,(R u62 Z2346 62),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3488,(R Z87 u74 74),(R Z87 u74 74)⟩,Z918,(R Z1737 u33 33),Z2577⟩,⟨⟨(R u1 Z389 1),Z3690,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1092,(R u101 Z1937 101),(R u101 Z2736 101)⟩,⟨⟨(R Z625 u5 5),Z3875,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1250 57),Z2251,(R u57 Z3015 57)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1555,Z2385,Z3262⟩⟩,⟨⟨⟨Z183,Z3527,Z183,Z183⟩,Z961,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2621⟩,⟨⟨(R Z464 u26 26),Z3739,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1124,(R (R Z2060 u103 103) u120 120),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R Z676 u30 30),Z3944,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),Z2267,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z800,(R (R Z4061 u56 56) u120 120),Z800,Z800⟩,Z1578,Z2427,Z3327⟩⟩,⟨⟨⟨Z287,Z3606,Z287,Z287⟩,(R Z996 u28 28),Z1848,Z2651⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,(R u71 Z1161 71),Z2117,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z716 7),Z3973,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1390 u92 92),(R u101 Z2311 101),(R u57 Z3123 57)⟩,⟨⟨Z833,(R (R Z4110 u56 56) u120 120),Z833,Z833⟩,Z1597,Z2473,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3445,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z899 90),Z4152,(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z1657 u92 92),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z361 71),Z3652,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,(R u37 Z1907 37),(R Z2698 u120 120)⟩,⟨⟨Z581,Z3854,Z581,Z581⟩,Z1210,(R Z2193 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z762,Z4001,Z762,Z762⟩,Z1528,Z2356,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z157,Z3501,Z157,Z157⟩,Z924,Z1752,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3710,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1101 u30 30),Z1957,Z2748⟩,⟨⟨Z632,Z3879,Z632,Z632⟩,(R u121 (R u90 Z1265 90) 121),Z2255,(R u121 Z3029 121)⟩,⟨⟨Z782,Z4043,Z782,Z782⟩,Z1559,Z2392,Z3300⟩⟩,⟨⟨⟨Z187,Z3536,Z187,Z187⟩,(R Z969 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2632⟩,⟨⟨Z497,Z3754,Z497,Z497⟩,Z1129,(R u57 Z2070 57),Z2806⟩,⟨⟨Z688,Z3954,Z688,Z688⟩,Z1352,Z2271,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z804,Z4071,Z804,Z804⟩,Z1582,Z2435,Z3335⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3613,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1017 u92 92),Z1859,Z2661⟩,⟨⟨Z535,Z3784,Z535,Z535⟩,(R u71 Z1169 71),(R (R Z2138 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z723 7),Z3977,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1447,(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z847 65),Z4133,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1605,Z2482,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z905 90),Z4157,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1724,Z2541⟩,⟨⟨(R u71 Z365 71),Z3660,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1072 u69 69),(R u37 Z1912 37),(R u37 Z2710 37)⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z3861,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1222,Z2205,(R u57 Z3001 57)⟩,⟨⟨Z769,Z4009,Z769,Z769⟩,Z1534,Z2368,Z3247⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,(R Z940 u3 3),Z1756,Z2601⟩,⟨⟨Z441,Z3716,Z441,Z441⟩,Z1108,Z2029,(R u62 Z2762 62)⟩,⟨⟨(R Z647 u69 69),Z3883,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1274 121),Z2259,(R u121 Z3039 121)⟩,⟨⟨Z790,Z4047,Z790,Z790⟩,Z1564,(R Z2404 u39 39),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3574,(R Z191 u67 67),(R Z191 u67 67)⟩,Z977,Z1819,Z2642⟩,⟨⟨Z509,Z3759,Z509,Z509⟩,(R u7 Z1139 7),(R Z2086 u33 33),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R Z700 u74 74),Z3960,(R Z700 u74 74),(R Z700 u74 74)⟩,(R Z1363 u28 28),(R u37 Z2278 37),Z3105⟩,⟨⟨Z809,(R (R Z4075 u56 56) u120 120),Z809,Z809⟩,Z1586,(R (R Z2458 u44 44) u64 64),Z3353⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3617,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1022 u92 92),Z1868,Z2675⟩,⟨⟨(R Z545 u67 67),Z3791,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1175 71),(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z736 71),Z3983,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1472 u30 30),Z2333,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z864,Z4137,Z864,Z864⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2486,Z3420⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
