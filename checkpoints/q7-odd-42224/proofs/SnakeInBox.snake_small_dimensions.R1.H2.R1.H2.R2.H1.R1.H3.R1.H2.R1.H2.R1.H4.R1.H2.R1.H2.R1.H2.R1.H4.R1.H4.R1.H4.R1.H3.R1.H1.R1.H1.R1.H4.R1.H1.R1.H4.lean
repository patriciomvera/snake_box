import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2313457 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482895930) (lf 286725) (lf 286725)) (lf 62125695672337) (lf 140202833862871) (lf 3326211)) (node (node (lf 3288473609) (lf 17046683727) (lf 3288473609) (lf 3288473609)) (lf 139100906021021) (lf 1908967) (lf 3522881)) (node (lf 85835946946058649289785356) (lf 8486466157489704943750) (lf 69826438291503) (lf 3383707)) (node (lf 15369281669) (lf 14295916691) (lf 17181884648) (lf 13087506460))) (node (node (node (lf 2483134469) (lf 14362001472) (lf 2483134469) (lf 2483134469)) (lf 3691405331) (lf 7181475939) (lf 3326223)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 69823216705591) (lf 7449960491) (lf 3375445)) (node (lf 6375858207) (lf 1925315) (lf 62129856913457) (lf 12483354682)) (node (lf 1908901) (lf 999917328870719638) (lf 16846250171) (lf 11543273516))) (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 94905178124558541550665770) (lf 1062977070778040516) (lf 3178785)) (node (lf 117108525670547) (lf 581699) (lf 62129722662957) (lf 3539301)) (node (lf 35736342732817) (lf 663631) (lf 1007699) (lf 15435874311)) (node (lf 90673421238059478307602444) (lf 1794139) (lf 14093884496544902398014) (lf 548916))) (node (node (node (lf 112711552835717) (lf 131954818023496) (lf 112711552835717) (lf 112711552835717)) (lf 33539064504349) (lf 9076870068535266394310) (lf 3473717)) (node (lf 1677910037) (lf 125908377215173) (lf 139104396091565) (lf 3359091)) (node (lf 15235063971) (lf 132506252353741) (lf 1126035161941164210) (lf 647192)) (node (lf 4228243499) (lf 15101239453) (lf 17249067249) (lf 1597494)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 11879702701) (lf 8265145767599913156766) (lf 3482023)) (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (lf 138551150084252) (lf 16175145189) (lf 3211591)) (node (lf 10537361557) (lf 110514274869385) (lf 140203907735787) (lf 3539327)) (node (lf 56628540137507) (lf 1744981) (lf 8389615707) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 16107044928) (lf 13221568645) (lf 13221568645)) (lf 33538661720085) (lf 15369789603) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866543) (lf 15906726059) (lf 3539285)) (node (lf 10671579287) (lf 5167947789) (lf 13577312605488510795824) (lf 13422362631)) (node (lf 1044931881714614408) (lf 9076798001593970114710) (lf 1711436586065690684) (lf 13892943916))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 138001260044443) (lf 1062977070777794724) (lf 3260711)) (node (lf 30238247673875) (lf 1630403) (lf 68726792429613) (lf 3457383)) (node (lf 53330676293649) (lf 1712335) (lf 679987) (lf 16912539772)) (node (lf 130304812884133) (lf 2056411) (lf 141304358985967) (lf 1695796))) (node (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738221977645) (lf 9076870068535266164902) (lf 3408183)) (node (lf 2214797333) (lf 117111747289221) (lf 130307497500845) (lf 3252619)) (node (lf 1351717) (lf 132505178546321) (lf 8523800631) (lf 15033171992)) (node (lf 12819243183) (lf 16980287693) (lf 17249050849) (lf 14227767350)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 16174686353) (lf 6510338081) (lf 3178761)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 35738356244511) (lf 16175145161) (lf 3195211)) (node (lf 6936696433977169445004) (lf 1044949476249731208) (lf 131407411994799) (lf 10470088732)) (node (lf 15503515811) (lf 14295916693) (lf 8523833403) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 11363464594523139899412) (lf 8634112179769926238370) (lf 3522841)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 35738356260913) (lf 9224444023324234498218) (lf 3490145)) (node (lf 14966579351) (lf 1712333) (lf 9445818464107210014896) (lf 14227767303)) (node (lf 102815948431523) (lf 6510272585) (lf 208915598770236) (lf 125355869110316))) (node (node (node (lf 13490069641) (lf 17046683715) (lf 13490069641) (lf 13490069641)) (lf 9224227824150619963546) (lf 108203214782563847118798918) (lf 3309867)) (node (lf 47832446984211) (lf 55530505183301) (lf 132507057873069) (lf 3309935)) (node (lf 123156108132508) (lf 1712209) (lf 2023635) (lf 11543085080)) (node (lf 8707655931444491223180) (lf 15101288661) (lf 9445881521099734106334) (lf 15301640244))) (node (node (node (lf 1433759) (lf 15034081376) (lf 1433759) (lf 1433759)) (lf 68723839311917) (lf 57731273498697) (lf 3440955)) (node (lf 10404368998033204142098) (lf 8412634141899923931268) (lf 9298240007368015970476) (lf 3375485)) (node (lf 55528894341157) (lf 1728595) (lf 2089207) (lf 16912449560)) (node (lf 12819226791) (lf 1135030266031079580) (lf 3162371) (lf 15435874358)))) (node (node (node (node (lf 1089541) (lf 13422362688) (lf 1089541) (lf 1089541)) (lf 3557187619) (lf 17248821457) (lf 3211535)) (node (node (lf 5570224147) (lf 131955757547606) (lf 5570224147) (lf 5570224147)) (lf 69823350956087) (lf 1925227) (lf 3490125)) (node (lf 4228128799) (lf 1925325) (lf 9372026984762097385646) (lf 1105972)) (node (lf 1368201) (lf 1761367) (lf 16980598971) (lf 11543150636))) (node (node (node (lf 73735) (lf 14228676692) (lf 73735) (lf 73735)) (lf 11437512784544503578662) (lf 13134568226422340206628) (lf 3391773)) (node (node (lf 29139004465157) (lf 139654083887216) (lf 29139004465157) (lf 29139004465157)) (lf 1441187619047702560) (lf 68726792478821) (lf 3391845)) (node (lf 35736342749209) (lf 13758931085) (lf 1007735) (lf 15033171975)) (node (lf 1053937981860438178) (lf 6510256153) (lf 1153060609606910140) (lf 139649520484396))) (node (node (node (lf 9887797112474236461060) (lf 117661166649416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35738222026805) (lf 131407143526599) (lf 3309873)) (node (lf 86871553228934) (lf 97926090784102505085681668) (lf 139104396091621) (lf 3441009)) (node (lf 2885984291) (lf 62127843385361) (lf 2056371) (lf 524312)) (node (lf 1433647) (lf 14698586269) (lf 9445881518900173848766) (lf 17046683700))) (node (node (node (lf 1187857) (lf 16107044943) (lf 1187857) (lf 1187857)) (lf 68723570810909) (lf 128108608659657) (lf 3408193)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 69826572574827) (lf 3473789)) (node (lf 15369281699) (lf 6107619411) (lf 17114783959) (lf 10469425180)) (node (lf 35737416622125) (lf 69825498701911) (lf 3252619) (lf 12482773050))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893058618) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446929) (lf 140202833862815) (lf 3350935)) (node (node (lf 3288604689) (lf 17047347326) (lf 3288604689) (lf 3288604689)) (lf 139100905906333) (lf 15638257865) (lf 3547567)) (node (lf 10478020867438799962132) (lf 1646665) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 125905692565637) (lf 14698602707) (lf 2056315) (lf 109961632350236))) (node (node (node (lf 2483200005) (lf 15033172032) (lf 2483200005) (lf 2483200005)) (lf 12550824099) (lf 7181492323) (lf 3358995)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 69823216705583) (lf 16040960235) (lf 3391829)) (node (lf 10805829783) (lf 1925339) (lf 62129722499121) (lf 524295)) (node (lf 1450121) (lf 1108007568553951382) (lf 16846119099) (lf 13087637548))) (node (node (node (lf 1237127) (lf 15301640259) (lf 1237127) (lf 1237127)) (lf 94905178124558541550665754) (lf 1062977070778040484) (lf 3244321)) (node (lf 117108525670533) (lf 680003) (lf 68727060930637) (lf 3359079)) (node (lf 53330676293661) (lf 647239) (lf 1007667) (lf 16107044871)) (node (lf 103915728511147) (lf 6376087579) (lf 14093884496544365527102) (lf 1597492))) (node (node (node (lf 112711552966797) (lf 138551887888456) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860085) (lf 9076870068535266394278) (lf 3506485)) (node (lf 18143619768329) (lf 117111478853765) (lf 132507057627309) (lf 3391859)) (node (lf 12013854883) (lf 132505178579089) (lf 2023543) (lf 1695768)) (node (lf 7449468971) (lf 16980385997) (lf 17249067233) (lf 13422362678)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 16174686383) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (lf 1564735) (lf 15638241481) (lf 3227975)) (node (lf 10537361549) (lf 1044949476249747652) (lf 140203907735783) (lf 196615)) (node (lf 56628540203047) (lf 5704933445) (lf 8389615675) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 16912449600) (lf 10000375941) (lf 10000375941)) (lf 1387141674136125476) (lf 15772475619) (lf 3277079)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 140200551866527) (lf 16040943843) (lf 3211609)) (node (lf 12819095707) (lf 7315496973) (lf 13577312604388730732592) (lf 13422878792)) (node (lf 10994736874783114616866) (lf 6510272597) (lf 208915598884924) (lf 116559775957036))) (node (node (node (lf 9740205138888510980100) (lf 16107724912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7010609527555859234970) (lf 1892455) (lf 3309863)) (node (lf 30238650343447) (lf 1728707) (lf 68726792233005) (lf 3539303)) (node (lf 87046200935750735069642768) (lf 1695943) (lf 13651140118577370775602) (lf 17046683655)) (node (lf 130303739076749) (lf 1794203) (lf 141304358985951) (lf 14227767348))) (node (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 35738221977629) (lf 9076870067985174806694) (lf 3424567)) (node (lf 1677893641) (lf 125907840311429) (lf 139104127393965) (lf 3449251)) (node (lf 29140078338083) (lf 132506252353681) (lf 7986798679) (lf 15301640216)) (node (lf 16040468655) (lf 14295867549) (lf 141304224686305) (lf 14362001462)))) (node (node (node (node (lf 1597587) (lf 139650460008506) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 1585320401457250336) (lf 3244301)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 69823350956091) (lf 1974505) (lf 3244363)) (node (lf 1302559) (lf 745549) (lf 140203773485231) (lf 11543085063)) (node (lf 15503581351) (lf 117112149942421) (lf 17114833147) (lf 131951865233436))) (node (node (node (lf 13221666949) (lf 1695811) (lf 13221666949) (lf 13221666949)) (lf 1387141674136010772) (lf 1876069) (lf 3195163)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 35738356162593) (lf 1941613) (lf 3514795)) (node (lf 14966841503) (lf 15906513101) (lf 8892402629997261095088) (lf 14228185172)) (node (lf 129205167038635) (lf 6510272537) (lf 16980599021) (lf 126455380754476))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 9224218816401005428890) (lf 108203214782563847118798886) (lf 3457325)) (node (lf 47832447049751) (lf 55531042054213) (lf 139104127639781) (lf 3342703)) (node (lf 123156108116112) (lf 62128917192781) (lf 2023603) (lf 426008)) (node (lf 8707709976289488486540) (lf 16980386011) (lf 9445881521099734106302) (lf 15435874356))) (node (node (node (lf 1695903) (lf 15301640271) (lf 1695903) (lf 1695903)) (lf 68723839311901) (lf 62129454243913) (lf 3522875)) (node (lf 10404369013426501156891) (lf 8412670172895966150788) (lf 9298226494919463764140) (lf 3391869)) (node (lf 55528894275589) (lf 5839167571) (lf 2023655) (lf 17046683672)) (node (lf 16040452263) (lf 1135026967093543068) (lf 3187075) (lf 16107044918)))) (node (node (node (node (lf 872488965) (lf 647232) (lf 872488965) (lf 872488965)) (lf 3557187603) (lf 1153045214564843680) (lf 3244303)) (node (node (lf 82814444134824463330082835) (lf 138552827412566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823350956079) (lf 7315742763) (lf 3178833)) (node (lf 6375612447) (lf 1794255) (lf 9372022478413690945710) (lf 442375)) (node (lf 1908903) (lf 5839052823) (lf 17114816747) (lf 11543167020))) (node (node (node (lf 188423) (lf 14362001475) (lf 188423) (lf 188423)) (lf 11437512784544503578646) (lf 13134550210374361710628) (lf 3440925)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 1441187619047604256) (lf 68726792478765) (lf 3424613)) (node (lf 53330676293663) (lf 1941709) (lf 974947) (lf 15033491552)) (node (lf 1417261) (lf 5704851481) (lf 2089087) (lf 442420))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 35738222026797) (lf 131407143526567) (lf 3375413)) (node (lf 117658348609670) (lf 117111747322053) (lf 132507057823949) (lf 3457393)) (node (lf 6644080675) (lf 62128917192721) (lf 1859795) (lf 548888)) (node (lf 3288719403) (lf 16980336797) (lf 9408965512754617893054) (lf 12482723894))) (node (node (node (lf 1140957193) (lf 16107823216) (lf 1140957193) (lf 1140957193)) (lf 68723570745373) (lf 15638257893) (lf 3440961)) (node (lf 120409073868947) (lf 127008023060679) (lf 69826572574823) (lf 3506557)) (node (lf 125905692565667) (lf 5839151123) (lf 16577781975) (lf 102265050841116)) (node (lf 62126769446959) (lf 69825498701855) (lf 3260675) (lf 12482797626))))) (node (node (node (node (node (lf 1106053) (lf 116560715481146) (lf 1106053) (lf 1106053)) (lf 11215908654132681342992) (lf 140202699612375) (lf 3416479)) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (lf 138551150198956) (lf 16175145189) (lf 3178821)) (node (lf 10478020867438799912972) (lf 57729796874309) (lf 110621361574202983892762670) (lf 3441023)) (node (lf 1026915284114751620) (lf 14430134419) (lf 8523849851) (lf 10469629980))) (node (node (node (lf 4630814725) (lf 15301640256) (lf 4630814725) (lf 4630814725)) (lf 12550824083) (lf 15504023779) (lf 3473683)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 69823216705567) (lf 15906726115) (lf 3424597)) (node (lf 12819112095) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 1105984)) (node (lf 1908913) (lf 1108003719927611542) (lf 2072701) (lf 109962706092076))) (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (lf 94905178115550791936065562) (lf 1044961022799544484) (lf 3178789)) (node (lf 85771907383428) (lf 811075) (lf 68727060930605) (lf 3408231)) (node (lf 35736342700049) (lf 778319) (lf 811091) (lf 16107233392)) (node (lf 103915460059301) (lf 1827035) (lf 14093884494345342271550) (lf 13422362676))) (node (node (node (lf 918820095555379332) (lf 139651399532616) (lf 918820095555379332) (lf 918820095555379332)) (lf 68723570860077) (lf 8781695141208057757862) (lf 3522869)) (node (lf 2214797335) (lf 125907571875973) (lf 139104127590605) (lf 3424627)) (node (lf 15235113123) (lf 132506252353737) (lf 8523800679) (lf 14227767320)) (node (lf 7449468967) (lf 15101173917) (lf 141304358904033) (lf 647222)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 1843297) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 131955623329876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244535) (lf 1908965) (lf 3342663)) (node (lf 10537312397) (lf 1044945627757707400) (lf 140203907735727) (lf 1105944)) (node (lf 10846928735012479320070) (lf 1531270608053633044) (lf 8523833451) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 17046683712) (lf 11074117765) (lf 11074117765)) (lf 1387141674136125460) (lf 15504007331) (lf 3408153)) (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 105015844126878) (lf 16040943787) (lf 3318163)) (node (lf 14966579355) (lf 12249124497688531337228) (lf 141303419347153) (lf 1695751)) (node (lf 10994736881380318601250) (lf 5839167561) (lf 1711436586065690684) (lf 117659287601196))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 9224227824150620029098) (lf 61029942616103) (lf 3195179)) (node (lf 47832447000599) (lf 1859779) (lf 132507057873125) (lf 3211631)) (node (lf 123705863954589) (lf 1827023) (lf 2056439) (lf 17046757502)) (node (lf 6936768500368374268044) (lf 14967070931) (lf 141304358887647) (lf 14362001460))) (node (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 68723839311925) (lf 1908841) (lf 3522871)) (node (lf 10330320810210796666888) (lf 125908377182341) (lf 9298240007368016167116) (lf 3187075)) (node (lf 55528894275619) (lf 8855446076609906966728) (lf 7986798647) (lf 15435874328)) (node (lf 12819226795) (lf 16980287645) (lf 17248952545) (lf 15033172022)))) (node (node (node (node (lf 1597603) (lf 548928) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 17248821471) (lf 3293453)) (node (node (lf 5570207763) (lf 125358687682646) (lf 5570207763) (lf 5570207763)) (lf 35738356211759) (lf 16175145161) (lf 3260747)) (node (lf 2214846491) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 11543830572)) (node (lf 1368229) (lf 14295802005) (lf 16980599019) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 1695939) (lf 13221798021) (lf 13221798021)) (lf 34638307581975) (lf 59930162274341) (lf 3277083)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 11806208975238779502624) (lf 62129722712165) (lf 3539297)) (node (lf 1318945) (lf 1679557) (lf 9445818464106941382832) (lf 14362001415)) (node (lf 102816082649251) (lf 5839069209) (lf 17249050861) (lf 131952938975276))) (node (node (node (lf 24740957921293) (lf 13422420040) (lf 24740957921293) (lf 24740957921293)) (lf 9224227823600260169882) (lf 108203214755541699262988326) (lf 3522861)) (node (lf 84023517438318590189256710) (lf 55530236715013) (lf 130307900350637) (lf 3375473)) (node (lf 1335331) (lf 62127843418129) (lf 2056419) (lf 442392)) (node (lf 8707709974640019669132) (lf 15101288605) (lf 9445881521099733975230) (lf 16107044916))) (node (node (node (lf 1695919) (lf 15302516836) (lf 1695919) (lf 1695919)) (lf 33538661785629) (lf 62129454227529) (lf 3350935)) (node (lf 102815008792731) (lf 1630279) (lf 1957999) (lf 3416479)) (node (lf 10773348923200854310916) (lf 6107603027) (lf 2023639) (lf 94568469331996)) (node (lf 16040583343) (lf 1826911) (lf 3195139) (lf 16912449590)))) (node (node (node (node (lf 2483101701) (lf 1695808) (lf 2483101701) (lf 2483101701)) (lf 3959873587) (lf 1859683) (lf 3260687)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 69823350956063) (lf 7449960547) (lf 3244369)) (node (lf 2080595991) (lf 1925327) (lf 1974385) (lf 1105974)) (node (lf 1450149) (lf 52232641470487) (lf 17114816731) (lf 102266124582956))) (node (node (node (lf 319495) (lf 14362894422) (lf 319495) (lf 319495)) (lf 11437512780695877238806) (lf 13134568224772871192612) (lf 3490077)) (node (lf 46732801122309) (lf 1441187618913386528) (lf 68727060930661) (lf 3457381)) (node (lf 35736342732825) (lf 15906480269) (lf 974899) (lf 15301640199)) (node (lf 90673421238059478307651620) (lf 6510157849) (lf 14093884496544902529118) (lf 12482723892))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 35738222026781) (lf 127008828350631) (lf 3391797)) (node (lf 18143619768341) (lf 125907840344261) (lf 132507057823917) (lf 3482023)) (node (lf 2886000675) (lf 101553310987325458780586000) (lf 1859763) (lf 1597464)) (node (lf 3288719399) (lf 15101239501) (lf 17249067261) (lf 524342))) (node (node (node (lf 2214731789) (lf 16912449615) (lf 2214731789) (lf 2214731789)) (lf 103916399599773) (lf 16175145191) (lf 3473729)) (node (lf 981871590655615122) (lf 7896134315035445444742) (lf 62129856897071) (lf 3539325)) (node (lf 11611185285) (lf 14430150867) (lf 2105591) (lf 10469507100)) (node (lf 35737416605713) (lf 105784551419033653416149022) (lf 3285391) (lf 13087752250))))) (node (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (lf 11216124826914795126800) (lf 140202699579551) (lf 3449251)) (node (node (lf 5436219409) (lf 123159530176596) (lf 5436219409) (lf 5436219409)) (lf 138551150198940) (lf 132506789388489) (lf 3227973)) (node (lf 10805813403) (lf 44535120437257) (lf 132507192090855) (lf 3473791)) (node (lf 1368103) (lf 8043744303020015894674) (lf 8389615723) (lf 13892812828))) (node (node (node (lf 10000343173) (lf 15435874368) (lf 10000343173) (lf 10000343173)) (lf 102266595197074) (lf 15772459235) (lf 3178773)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 69823216672799) (lf 16846266603) (lf 3490133)) (node (lf 14966595743) (lf 1679437) (lf 13577312605488510992432) (lf 1597575)) (node (lf 1908873) (lf 1108007568553853078) (lf 208915598884972) (lf 11543371820))) (node (node (node (lf 1630343) (lf 15435874371) (lf 1630343) (lf 1630343)) (lf 105015911211163) (lf 1062975421309026468) (lf 3227943)) (node (lf 1237015) (lf 1614019) (lf 68726792429645) (lf 3424615)) (node (lf 53330676293657) (lf 909391) (lf 811059) (lf 16912449543)) (node (lf 103915728511141) (lf 1794259) (lf 115457101795695841518534718) (lf 647220))) (node (node (node (lf 385041) (lf 14227767375) (lf 385041) (lf 385041)) (lf 68723570860061) (lf 9076843046387410583718) (lf 3359031)) (node (lf 18143619751945) (lf 125908377247941) (lf 139104127590573) (lf 3539315)) (node (lf 8338730055520019054755) (lf 123709085524113) (lf 8523800663) (lf 14362001432)) (node (lf 7449600047) (lf 16980385949) (lf 17249050865) (lf 1695798)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 6510338129) (lf 3383707)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 35738356244527) (lf 15638241481) (lf 3162443)) (node (lf 12684861589) (lf 1044949476249747592) (lf 140203773485287) (lf 10469212167)) (node (lf 10847144907794593103878) (lf 14295916741) (lf 8523833435) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 1387137825643986964) (lf 15772442787) (lf 3490073)) (node (node (lf 29139004465171) (lf 139653278580836) (lf 29139004465171) (lf 29139004465171)) (lf 139650795946142) (lf 15772442795) (lf 3342687)) (node (lf 12819095703) (lf 14027432133) (lf 9445818464107210014928) (lf 1695879)) (node (lf 102816082665643) (lf 5839167513) (lf 1711436586065690684) (lf 123156845821996))) (node (node (node (lf 13490004101) (lf 16913031292) (lf 13490004101) (lf 13490004101)) (lf 9224227824150620029082) (lf 61029808365607) (lf 3244331)) (node (lf 30238650327059) (lf 1613893) (lf 139104396091627) (lf 3285391)) (node (lf 123705863938193) (lf 1958095) (lf 2023651) (lf 10469212184)) (node (lf 8707709976289488486564) (lf 14967070875) (lf 141304358756543) (lf 15033172020))) (node (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 35738221912093) (lf 62129454243941) (lf 3359035)) (node (lf 1269787) (lf 7822338331541218279556) (lf 8855504637150434525356) (lf 3219847)) (node (lf 29140078338053) (lf 8855446076609906966672) (lf 7986667575) (lf 16107044888)) (node (lf 16040452267) (lf 16980222109) (lf 1157564759124345056) (lf 15301640246)))) (node (node (node (node (lf 873787397950718084) (lf 1597504) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959857203) (lf 141302345490641) (lf 3162383)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 35738356211743) (lf 1908937) (lf 3342667)) (node (lf 2214846487) (lf 1695949) (lf 9372026984762365821102) (lf 425991)) (node (lf 1450151) (lf 117112082825364) (lf 16980599003) (lf 139648446742556))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11437260579116744491030) (lf 13134568226422340206660) (lf 3326235)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 1441187619047702576) (lf 68727060930667) (lf 3375461)) (node (lf 35736342749213) (lf 15906480325) (lf 9445818463007429755056) (lf 14362402902)) (node (lf 129205167022243) (lf 6510256201) (lf 17249050813) (lf 138550008840236))) (node (node (node (lf 9887652997286160605188) (lf 116561655005256) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1548349) (lf 131407277777095) (lf 3178801)) (node (lf 84023517546408279781031942) (lf 55531042086981) (lf 139104127639725) (lf 3408241)) (node (lf 2617548835) (lf 62128917192777) (lf 2056403) (lf 12482723864)) (node (lf 8707709976289488437388) (lf 16980336853) (lf 9445881521099197104318) (lf 16912449588))) (node (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723570810925) (lf 15638257893) (lf 3375425)) (node (lf 102814874558611) (lf 56630687899719) (lf 62129856929895) (lf 3441021)) (node (lf 11611185315) (lf 5704933395) (lf 17114783975) (lf 10469408796)) (node (lf 1450033) (lf 69825498701915) (lf 3227907) (lf 17046683702)))) (node (node (node (node (lf 4630585349) (lf 14227767360) (lf 4630585349) (lf 4630585349)) (lf 3691405347) (lf 6913040483) (lf 3293455)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 34638576148511) (lf 8255299691) (lf 3342673)) (node (lf 4228112411) (lf 1794243) (lf 62129856946225) (lf 12482723847)) (node (lf 1351817) (lf 1108007568553951430) (lf 17114816699) (lf 11543248940))) (node (node (node (lf 581639) (lf 15033172035) (lf 581639) (lf 581639)) (lf 11437512784544503480342) (lf 13134568226422339960868) (lf 3522845)) (node (lf 83418980732527781374738436) (lf 565315) (lf 62129722662989) (lf 3506533)) (node (lf 53328528777241) (lf 1695823) (lf 1007715) (lf 15301927012)) (node (lf 90673421238059478307651596) (lf 1549285556453179416) (lf 14093884496544902529086) (lf 524340))) (node (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (lf 68723839311931) (lf 131407143297191) (lf 3424565)) (node (lf 13745439023113) (lf 112713432342661) (lf 139104396091597) (lf 3539313)) (node (lf 12013838499) (lf 123709085556937) (lf 1728691) (lf 13422362648)) (node (lf 4228259887) (lf 16980386005) (lf 141304359002353) (lf 548918))) (node (node (node (lf 3288473613) (lf 16913129596) (lf 3288473613) (lf 3288473613)) (lf 139100906021037) (lf 15638257865) (lf 3506497)) (node (lf 1286173) (lf 8486430125394151096454) (lf 69826572574767) (lf 3359103)) (node (lf 15369347237) (lf 14698586323) (lf 2105577) (lf 10469531676)) (node (lf 62126769446957) (lf 140202833862875) (lf 3293443) (lf 109963645616186))))))
set_option maxRecDepth 524288 in
private def p2313457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcec251832494470f1c1e2839e94430cd4198830a93e327c4303c6070455176616382c90615175e2ec854d0bad0fce18c83f2943f0d3c1a48534943b132426288aa94370d5c2954a19884a1182461ca1704591ff62cf87fd1185285e32f89990b55285606383f50745284e0c08442942305dc0d881cc941f06c40b34a0d8b0a1702505c6ed0be2000a343c6e90d0d28262bb850b08c1281e2bb842d0ac1189e2ab82cb0b720f1c3134a05842a02cc3164a03916a15b43fb4a01913a15bc3fb49ff8d020ae24fec26d10591a5e34b83148c5b08b431680ec93f7183c4f349f9876622724fbc21704b208b24fac215047927ce131895a93e3150c2a385af0d7a10e24f7c215137127b606580c911bd271e12f89c691e7098c47948c185a623024f5c5a913d3245429549e7819a15bc11d49e5891a11124aac4bd086d231610288c500d11af64aa86bc93c712f42d4463189021602306c60d0c61199e1de87728c331864034460f8cce183c33b82b893c3107c22848d78b26220c2ca88530c0a235c44849df88fe16024eec5e9114d273e12e89ce8d271a4c18a49cf827a0ae2460c41f086d10fe1698475087d18162c987d90c0a02dc3b946058b26165442988830c0a230232ec49710c918162c985950b32204c3ec89cf105a181409e87728c0b085c116865d0c0a19e43fb828d0571276e24b858093b30ee445349d782fe110a4eac54d0b01274e245858093a311ec22149cf9106214c13088c191821e5a34ac2e7088d17f618a85fd0d29270603181d68c5f1acc31748d5884e2352304c2e50889181e32f86610c0e182437b86bd1381273613f81b303a9272e212857b05f611e423341538ae611fc0a949c983fe13144e3c58b051a16a44e2c8e9056d270e01d803d0479270621c853f0b51239610a826911c926fe47182b692f316e419a8978937b051c48d85a8937702dc11949b984ee08aa313c33b09520c9205fc003017e17c43768626936f10941708479088926d60c082ed088926ce28484cf0a5d26c60b4822a935f0a6415b4903920619ba4d6c8f713351bfe37f87010cb526ae47086f08417082c03b419d833a14da4d4c4cd134f109c22049a5885a0644233468f8aaa174a2f9c5f30d1e0c524d1c4fb07f2170a4d0c21704b208aa4cfc20306b614aa4cec30109060bf24cdc5850b51266637586f6932f128c28b81f503de09320a9c2fb12be156c233415182a201b40a945c5825a0f3c20545c38b8a14e42e149598b22090246ec53d0a861702353c8dd04551a9637586a48c17197c33186070c161bdc3538958932b15a4150823a91db09cc47649938a8616aa4c8c2e10881263e1ba838c931b13ec292498b8d220c5231ec60b0c79262612d8810856b096415a498785520aac03b4985880215e42ea49838362094a4c0c5990b3e22ea4bfc3f90b8125f610480768c77233c31d48ed91da04024bdc4910b0125e62ca8597064925de1e1841292eb244437849738aea0e8a4b8c5710bba16024b7c26d0ee125b6134826d0f6d25ae212844092d3139c22146398dea18e24b3c9330465259626c844292c708cc48cc9190cb925864a4830d061e0b741b748ed91da0af215ac28d0569257e17d857b07492466302891892bb161426485a892b7162c2d548e791ce10ea4acc38d0a8216aa4a8c5730aea0c0249fc951127d255e2a6824e92ab1b7437c495385c211124a8c30f061a0b6c1b7494f842a08ba4a6c8dd08750cf60e681cf067a01924a5c179088925261a4834b061d18fe306863e8ca71b7432949478dae1ae637a86b8928b0b1c164830c92871ae430286d70a55250627085b8927f0c3c186832f05e524f613c8104927715e41d1493982fe06a249bc6290c671bbc31949358f3e083c4144933919219e2326c6ef0c9923b64768638907320e400b493186ca0c3a497c73310d201da496c381015124ae170848f06191aee37586ba92531ff43908016924f221c2f18890889f113c2df46498d9e1922492c57308ee1602491c069062a1864377869092430c8c1f8491f890a160248ec0ef018e02a248dc8e90579239614c88e5056d1ac635986b0923319e415e491786fa0e9248ac6f30dad242648486fe8d8f1bac363466d8c1a19b2489c48d0885244638086fe921f16642b04129884a11ec23140a58252029406c490d86fa0e8a335c7050dd619aa485c37f0ac124263808676920f1834332490586fa0e7a316c65d0dea18b2370c54b0b561b84481c7010de1240630783710c231b842a5404b80d2012c30b86ed0c21188602e81d68c0701a4301862091ff09dc0b8822a91fb121426e844291f7051c15c48f98b5e08b447bc8cf0ded23d630586a691e7085c11648f1892614da477c8e9057123b637a867891d716ac474c6790de71bd437948e78d6e1b0e38086c291cb08e4471c67711c31c0433348df800601a42fa86ef0c3117e624985808bef000c2fc85f691bb198446dc6dd0d79236610a822c8d03183434048d787ae0fa419246a38dea1a8a46ac3d307c60c92469c003062a17dc374869287e70c8c1f948d18cf6085411588cf8c0e197a466c58b0b51232e1b582110a69180600186030c01232637a865c918f01a410388c58c2e1bb432b48c38b361674192414d829e053403b43218642005a460c3db07de0c9245fc18b09fa114a45ec1ff056d) (ReplayFast.packedGroup 6 0x2a9612f82630f7d2a8e15085be95431d2c4288922953f1ce441f8922953b051415e411d823a090a54dc9c30e351a6e34d835c8e7b21cc421873d12452a661c18560952f05142ff4a9588520b32549c13905712a4625081aa853f0a7c11d4a8f90fe005400580130dd52a361fa85c08e2321a43884a458b2e16543b1800b14891b3e2ca859714a9137e36784de802f138427580168d9f1364272801790f600540058013002d137e455887509be005400586ce95171f5426c87d09513085c5284a458ec616542cb8a44950f0974542c14305712a0e16582cd0ac116f609c829105710fee05b89f6868f0d1c1a285bc85870b0c1628610854b16441fd82a48547164415184ff0b7d192627a846282bb16442b4828d043a0ae433b88e10cde2444282823912b2090c54085c10b7e032406581e502ba0f0c078818f0c9218d253cc25914f12a061498a6294ff13ec2b285bc854b0a942e04a7d926608aa388c00b0e2129ee14989ce94ab207452a4a7993ee0a4c5384a7792660ada36dc00b0db529d62b887f694e70eec1d7885894e324cc15c4a6f85360a742ff4a6d8b220a4c4bf4a578f92295a535c147027a1e32534c7e7002a002c00986e694cf251c2934a658b2225fa4e8c42513a1298e2c88a5e83e7118423381f30a2d29862c88293056e242452f497f8ace25fa52fc56509f616fa521c00b1485297623f846294b70fdc1fd89228d67002c35946cf80261b3a52cc5dd1059295e00a801300161b8a52ac0150026002c3724a538cd616fa528c0b70459293e1d083a50b9a156c2304a4d86a6248a001c0030ca206aa525c57313bd1ace00980150d6524de078893701a9292617d8461148f156c1cf4a45802a004c3744a43802a004c49446db802a004c36d4711802a1c424f6c5e91045273606688209333128c28b49958ae615d444b498b888a110c19b82ee92c315cc2f3895788fa16024a8c0c7030e054a4a2c569047124fe2bb850f08c1214e0a18102909f09f402e81cc9097227c0b68845907e21bc39c88de908307ec25b89228c4309f4310483d8c061aba41cc2ed006a13b40eb483583621a4400a4831844a26640094817844a28941f580f70026168412747e1842a1cbc11687c3919219a23d1c3a1074615ec17f4781884e158218fc22504460c7a3aec219043617da3a2c04d01191cfe2a989568e4f0f2c2d187270e6f088c12947338aae0e5a397c21504751cae10a82388e4f168c18f80fb044a094a232c4650a9e11a207dc0fb063d1c5643481b10366002c388c0130ddd0b060d781b1058201da322c02f00c905d650585f70c8a1a4c26381748e0320740d9800b103a06c40d980130dc91bd64b0893e802f1d1400b46ed8e761bb2375c7490dd51ba638686e88dcf1c7437346e58e4a1b92371c7190dc51bbe39988388dbb1cdc36e46db8e221b6a367c73f0d9d1b263a686c88d671c5435946ad8e561ab233ac34b13290c9639783248593011c164434386962542180c34b06010bf61a582fc85ff0d2c17f42c18e5e19d201fc343058200fa192c7270649005600a83248017002c192401380260c9200bc84b002d1bb642080168dd7213c00b46e98eba005a373c7e1002d1b9640b80168dc71f0c00b46dd907a005a36dc781002d1b3e42280168d93214c00b46b38f46005a356c831002d19d641a8016863f0c7c00b42c98592005a165c2cb002d0b1e1638016859b0b3400b46378cea18da034c6ad00d1000e35680028c2b1ab430a45fb8d9e17ea323c6e90c8d1a2e374868a8d071bbc4c545f58dde17d230bc6ed0c2d195634186548c471bac311461f8dea187a196c6b306591a6636e86da8c4b1b74364461b8e02186a2a5c6e70a95188e372854a8c3f1b8c2a5432d8d320cb204dc6250135186e311809a80d3187c03446178c2e01a22ffc61b00d1000e2ff80028bf717ec001493f928a24fa2ecca1f0bb1272601d89ec91cb15a44724315868e0c524bcc2c712f1265e1a78996809709c44e440398072012a46ac2cd11a922fe2b688be9367135c4e6499d8bbe26ca4cac2c91339141610e8994831b00f40c6418f807a063a1fec3470a090be61a283fc85b30afc16c403f807e0be21aec34106b9035e01d80d681ab00ec06a4559869215624a8c2c912a10bbe16382ee86df0d241b7436d86920db206cc04301b1036e02180da8a2b0d3c28a440b869a102a1c3c2cb070d0bc616382f08a2f0d3c28b4519869e1462218c2cd086110261a6840886030b2418042fd85920bf228dc34f0a350bfe16482fe8b8b0d342e240a580860292229c4fb083e114a520c57b05f6118230ec61d00d128fe1a985248beb17d400146738d0619ca337c7010cdd25f6106897c8be3000c0ba85f10dda1912308c7010c211b360d8824c8d2316841264503841a01da18ac3150a061a4437786cc947b0e8c2ad846294770fd41cf4a3986e6226251bc3c9078a175251ac5ab146723dc11949998b4206cc126465f9332197a518c81905f6209a320c0690c2e1bb43204a2f89ba28b60bf8448874f09e405d88c287430e842a883a6945716142d5468f8af60bec1d3461d8d9e18722acc33106dd0946285868f1411092e1288559049526664cc89f2944b0f241e5824e8bb3176451246658d060854332822c85e70b1c1794a2980be05f40ea4a278b0a285a512c5350a6e)) (q (ReplayFast.packedGroup 6 0x2944467867b135e29344094b4b96a2201c4d8840d0e420e245a58a4d8bc604bc57f848114992d464d8840d0eae0ebc1da87ff092e2d2c57fc5710bc616024d8c32f10221fe44048757028e2b6457689b1162e246a4d8c32f10221d5c57687f915b220240a382bd0cf21bcc4648aff0b021ef42d585851026178448d89b1101d2bb6197881115da2bde56c87f895db2bdc3ab87db065e204457688070aea1ef410a8a510cb6233c48886f716a220245a9880b091a160459b85e3101e1fe440985b10b0a15a414c851f0b7d2d4e576880716a2202457b87570f7a1f6c10a8a51119e1bdc33088db16a62acc19788110bda178c407881316ab12f44cd4b5388da120458b8497101a23043ff4b5195ee0ee43ab46bd8d7a266a576caed15ef1d5c390880515ee20245a58af18ae2178c2c08481092e0bfc3ff812f15e12d2e4098b2b8fb615a440288090eae0cbc40887f90f7a2b6414c82151686201c1be8b2b0fc208b4063865b12e62d264888aae968708542c28b2d13cd2bde3ab8af70eae10343fc832f10222b6457f8b430fb60df45a480c707460fd45a5880f092616042f088130ad22d3e14c8b4d941a242447d4b4b865e20443fc8ad90e3e1fec4008203169616c4598884096971bf448387db0f7a085419788110ff22b643ab80e104592d263ab840d0ff20cbc4088ad915fe1f6c3de8215028e2d0c38f87fb100218b405580b5015a0e5c5a4867905720a5414c83bd10261ffc24b82e10b02202c2f0880f097a080c2d886190dfa17d4483816d04552d2619788110e3e1fec40086f30b5616c42c28589162e204c2c085e1101e2d1e1018841898621025a1c7570fb60cbc40880cb168620243fc87bd052e2b6456d86770cf22384379872f168b14e42d54b438eae2d0c09c87f896871f6c3ab80cb0eae1f6c19788110ff21ef456c82150c5a281405b877b07c220125a0c2150f792cfe09880d8967b031c17a83a4949f0bec5274b3b8aea2b5c48b8b3982620f142054b378bda2aca529c56908ce11840c384f514a61caa59ac5710bc2160258bc32f1022124c2468b17101d2cce2a88396966316242d54b2f898616c2596c6690de616aa4abc57312ad2cae05983e10ef52ca6119822b016a1d72593c6190bfe17d43ae80ad04591ff629384f50ba60f743fe49e993d216c2592c4370a7e169a591c29b053a248a58fc4b7163d2c860fd884112462c7e2c385a8963b12042344b1b8cf22c6637985b093d712f423a89ea93c311bc2b284fb13c1114e2378452962f12f440549b1877a1ffc1dc8805096612f440582e10892264c4d84b118d7a16c2582c99b053223ba57dc2cf086d2be613882b695df10a4222844309ca0bba197c75715de2bec1974929874a0e7c098809d01b10d6e58288fa865f2bbc404875715ee2be42ee8aef10121d5c19787ff0afa179c407835b101611bc40682fb16262c521adcaf90ff22bbc40487570ffe15fc2f3880f162220341ad81ff0f3a139c0bf844905c22c521adcaf90bce203c2ee881309f61fe43ed82990ad22bbc4048757028e1ef42be857f0e3e1fec4008b090576031c06586770cfa238448886990e56297c2e1818b0b1a163c1fa835b074614a42ad83850966110c509817912512c463ed87bd0ffe2be42ee88130bce203c3fc8b0d13961e740c381ff11c90cbe3de832f0ffe2bbc404875716222c561dc880496232be42ee88130ff21f6c14c8aef10121d5c0a3857d0bce203c1be8b1316221c2434082b904d60fb43bd4b1185f6203427d856916221b2c33685c3142a1cba589c37d074a2b5c09883d708152c4617a82fb101a13ec587ca5f0a7e1142197c32f100d2c36273817f13a12c2e14d81fb0575296e27d8a5f0b86163452d4b01818e0e82526c49705fd0d6e1ad8a4c95ff15d4580432f95de2bfc40441eb890a110419785370a5e07ac28d4afd89222aca57cc75715de202457c8afc96130aec471872e95f32bbc404849715f12c1e0a180bb057a2c16499822c960713042934b01900e0ecc4044aff87661d5a57ec3bd0ffd2bee1de880895f31d5c5598af78766201a57ac5730b012bce05b87e095e30ed44034aef95de0f7c4024aef95de125c3ab83bb0ffd2bbe2f48ab3100e2bb61d7875695d7184432d4ae985da00c42244ae78bd22aca4bcc4d90b7225e42aa844095cb17742e94ae38ae618c2570c48d0881259606383f50f45245624489648b5b16b448a852895bf1f6c2c587f495bb188c37b4adb852e04ec15c4ad984da097c3de4ad78aea2412344c5f50d1200fa56ac173045d2b4e56586eb0d9b088c3664acb844a03dc12742118ad202ec565420b8422082a568c5ed0b0211f424882fe959f125c566c3bb10c52b2e13582990fc12b2610a8299047504be2ba8401073e0e842ab8385130a04bc06c4ac7807e1a2c3494ac587722292561c3350e652b062a185be957f06dc0b3421f843e08842fa4abd85c2111455dc55b072d246e48d85b09573266c48a8526956f236c37c85a8956b16a448a8524956715d42c0449b8486025c1208243093603c431b8696893b1274308466b85420874532866b13cd2a7e4378a9e9563216c17d8892955f0fd45064aad85222ab415c42678b16099c2d54aad822a090a555c421086d2aa64308899139622c214fc21d01960a7a553c5090b361742326c64d0c31) (q (ReplayFast.packedGroup 6 0x2ece111842d02ee283a5d8c49315652e161be8905125204c4178800701b12b262b48ac88c93061c3244b21842a0a641ad44e389c6134454745078366134428384b095a316842548254957f006c2c04839957611021f9c06f07e507ae26d81ea85d30ba441c434386862b42322c42f157d11962cf859b0b3a1912022c045008e1192589c34b069e1192158c2031641081e158820687e7011c1f94b078aea2c4a577c26b160d20e6017883892930afc5c246f592921bd2342c2bf0d09293e0048aee8aef15dc5274ad384fa2b4a550c881154120d6111883481cf138c07342518aee0942568c04715a123062f1812e90a709cc429447188e223025d7c5ed12f52c762b98b1c966b11f459a4abf84462afa4efc57513bd2eb65a08822802f135c00b4a438aea274a49fc42b127d1ace3d486b28c8b200c52141f18b4207c219cc3390c8919d602386748687011c1a14301808e0c0217fc04705fd2e6e441800b17352e661d7889c8a97279c336854a803715c400d88910aea22741d78b989283179c4a04b998ae21dca00dc57100361d341a18575113a1dcc5cc8033004e0ed4432849706192e662b88575113a006c3b98551072e0b8c5cc4bab8a9e2ea62458952974f06cc1294b9d8f86279a53ac2591739006e2b8801b07c229d25d2c2e1072d2e8e1da889c973f051c0ff891a973b0a343f0401b8ae2006c53ac8a70aea247648e889c8c1f183c395491d87661dca00dc57100361f622a9c8f70b61006e53a8215003615c43cb8575113a220c2b1854d0aa61dcc06680b307be070c45d82790fc208b414586630c7a20b409e828d0206037c07781b704a9070e1e883dd002901ee16a81730875006e2b887970aea22743648b9f115e2e8c3ec801b173a219200dca75042a15c42b988b5083e1d341a18575113a158c2a68553092e20b400d80ab013e08b43b9865b0cc2033409e88e111b61f84316823d05160a34024818701be0c3c186873f04aa0d9416788b908de2e2c21d87b902d2070c0d4401b94ea15c44168303042a15d444e8573116a22042b18773019a04f4059862d045a24743f0866303160a5c31e8105003601ec01c4ba38ae21f6413c83df11752e862628b18923b08542b185510aa608b432d866311c218f411e891d02052e7e2b8874d068615d444e854f091a1dcc1da886505c2254c0cf830c973b0ed43b94b9b9106005400986c897330ed443243f38a2a0bfc1b3841b029e0fca1e6c41f08e210e2099c133079a102a042c085010614a25cbc54f0885269e170848f891e269a5cac4d30b712e4e26288ac97230ec44104b8f89822e2c4a3898c85fb011c17e4b8d81861b8a5c5c17109822bc2531c4bd0fde12cc26289d102fe1e6a4bac97514c52e26216819108c52e065c08856970f0ef44314b8585a20b544694b83877a21825c0c3bd110d2dfe29c85a896fb1744099840896f70edc3b24b79936a109c1f583d900152c461cb82cf162210da178c397066a0bc25bbc3bd0fd92dd61de8822956f12f455b8af696e705fc3cf4b71877222425b7c3b30f992db6262899a8a03159414d85010b7d2dae259852886670ccc1b742f385e60cdc29b4b6788de2d9a5b4c3af11352d9e25e8ab896cb22942f388a296c709c44ae4b61911e179c4464b5f904207fc3d64b5d8f6e17743dc4b5b903e07fc3d54b59904e07fc3d94b57904a07fc3d84b538772208a35ec4bd0d7a2bda5a8c8290bce20aa5a5c82d0bc220a25a0c5ed10512cae17d830c962f1c0c37985a6962b1bdc4ae4af7897a2bc620f846f08712a661d787cc94e30d3c1a685d094170ecc41049c1875e2082420c8411362221c1d9888493630ee41d7889290831d943b483ab0ecd204e1dc87ce901f0524159824102b2076c46f43ff87fe16742ea480d80520bca405c3b9103d201e1dd87c4900302ec05987648fff09e4135882a8db71e1c36d44698af6120c17d846883e316642d18a8e83db07b40f881668ffb16742bc8a988f7b00543de47fb8026002c06247bd8026002c192822715051c862c384b90b511c7e2a284368dbf150c2d4468594161a1416c466582da05cc3ae85f5015e08b2197c16d0bed039e10789c081c7142c2bb85d10266174a06fc7570fb60cbc40889b101ce15a43fc87bd15b20a6410a80df15e61cbc59588e10cee23ea06fc0df01c629c411640eb842a08aa073c32f10222bdc40987f90eae1c840738af11011039e3ed8b4110021fec38f832f10221f6c07389b1010203ac36f82070dfa241c33246df8eae051c15c86791192199611687bc8caf081c15c40eb936203ac3ab461782d62c9a103c295052e081a183c587097616a2103c6170cae16ac2d885870b12210449184cb040d039e3ab830710122c5418388090cca0cbc40880e70cf21bcc46485710eae1f6c40185810bc2203c3de8215045608b40b480b30ef616c425984bd1016112422182e7084e0f645214665865e20442368493162e125c40789e906ae1ffa183c0e70cfa1a6433c86b913622bfc23684810926123458b8497101a203c40587ff083e14ac183843681cf15c44d887570fb6200c57688090bc6201c4028aff057a0adc2368493162e039c145880f0ffa1ef433286de95db051c15e48078eae1c8452683af100d26c63ab87db065e20443908aed0ff22b644d88b51100e2d2c40287bd042a) (ReplayFast.packedGroup 6 0x1c8c14085990446147421781b70e6e093407a828b13020abc25881d903da12cc2698169104a2bc423787270d6e2e3c10089110a21042e0da859905020f9c004810b0b760e1c2ba84e500e601d43e4887710e21f9c43682af0532268c36687090f521a040ff8269135d13961c3857d0a2e13bc27284d306d915f6140859904461cfc12680f9036e00542be8bd48a2f14742dd89810516072c1c385750a9e166414083e704460fb41f783db002a06dc39b84b101ea12cc15781ed02d2250c28b888b11420ee43b6451789f62bc423786b70d76244436c85c30a4e07fc5af83f90f5d0e1e2dd85990502088c28e838707de0f6c277851706da10bc0db84b11302093228bc5bb063a01cc03a87c910ee21d453482af12261b343d444ef8852145a1c3c5bb05020f9c28e8627062e0c74039807506360fb42da82af131a166411180110d9a09342778165091a293c2b08a43070d26360bc817709dd26060fa85188c4f088c2cc828107de0db40db824d0e6e03d421785610646072c2dd80110966134c1f68387055e07b40b489430c4e125c2da8ab292871ec45ab87d10fde09a45ec46278c4e11bc27d894303fe2d6c3d284710d761b643d783571319250e23785270dae1ae44a187270f5611c43d249438f9611c43e246278f661f4c5ac888b1142217c0b8843f08ea0d5c4a1460d83fe1c9a1b6c3db0029042e0da85990446147400d86450396189c08388af085205e424685610886139426983c70029041e2cc864500360a04111800f0bba2f5c2dc83e707b600540db860d0e6e261c083810b0b02125c0d281a706d9191600d834f069a220c2ee85d08c4f10cc0da82810b320024111851d0c4e1ecc3e98b59116a09a40b885dd17ae16e4277860d05161fc453b80ea8c4f10cc00d81b50502166428e8645130217745eb85b909de10bc313819b0b0126063ec89130f71189e00d81b50b32088c2b086450502260448987a916ba189a4c0c01b0b32088c2b082810f921f642ee86278c4e059c0d08abe922709a410a86a7971605c4353436d86da0232322c43305021664111851d0f761e6c3fb826903fe2e2c2ee8bd70d8216e427786810c1a0a2c15b41b5836a244c45641b5801222cc43f81cb0fae06d441589bf0036260445d87b703fe14742148179091a110c222833709e21fd42b687d7105605e432287f5030e095c508828b132d28460bc8429091a110c25183230446158456885db0ba603d42f188a508120df4508888e937f1edc0ff851d09f61c9c456842902f212342218445066e13c4322818711ca1fd2393c4c10e4d06d63eb887f03961edc00488b3137e10a445681b5105526fe3eb887f03961edc00488b30446147448988ad02f212342218445066e13c430686450516061c3fa856d105607fc1348997937e1caa489c82b001222cc3eb887f039606d43db4727971611bc533451782f2244a288c35314b506d65c586c1120e05c413480eb0fe9002628e842d176615cc0c884811626118c00487b710561f5c3fa877103fe09a40da82230a2215820dac2230a3a26045f48bd9036a05a40b345118446147428888a515fe22ec5ec816902ce19140da85168a2308540a382bd0cf223241d98a5111360df444740098ae610b4111800f0012166414085610a2217745eb850f0c4e1c9c00a45118502166411189970a2128461dc87708a2310b41118557078e0fbc00a81b70e6e12c4288824d01ea0aba4aec27115f223a44ae447f88fe290211fc889016e1daa0eac88d0ede0ee445141cb847e09f40d881cb02ee0cec0ea49839266236211fc27d001e00244c181b1039600545088736846f08fc29e823694bb11fc188497d8ae6297234dc6f70a8e1aec21c41f184fa06c40e5869b044625f407a8253067607c25f6c5470a7608e25f5c6c31222278453f82f514752fa62d0859f0a2d2f9e470891115922f9650a85c08d3709f40d881cb02ee07522f9c5f30d3520d613687dc8397003c004898304fa018c0e58834976706445d945038362003c004898304fa140c41a824b00c6284607a897d801e25f45084bdf83a60734259816908711a560bd84e90d29140e0078bdf03d22f94095850297c32f8415d4be58362003c004898304fa1cdc1f5801497c708544f34be1828e0adc4b78752839706c40078009130609f4111806300ba00544c3842f0e6e168409582af03da07d40e584b097bf06c40078009130609f411181771422213c0318015085e1cdc0f6812b00ed2f763ea8a5f0fa52f6e17180c3072d258e059813d12c52f6610a8a7d135d2f5e2ee859317ab0cec2dc4bd38e96178c39c4bd1905a178c4114bcf8fee178c3f64bcd915e17844554bcb854225125e4c8c90de6264c1164921863224825e3c0b90eb9260e13e80f90b460c7c4c14bc5836e1cda58ac8cf16292f0e4d682329783017c0eb4bbf87721fb25dec7eb076a1f8a39bc5a10e6d1336266844295870fac1ec8a688d2306bc0e6461d8b4603e4127460d89521a4206bc29905261f6c2cc87f50b42168c53487e50e360a7414d83bd07721f8c3f482db15860fac19880ab0ef209cc1d981470b0616ac37e86810c1a18fc0818105092e0c440248aed01da01fc04b861d0c56035a5ddc8af05321fba594c26d16512ee626385b0976f136c2668a8e8c8319040a54bb585160a342ea859f01bd)))) (q (q (ReplayFast.packedGroup 6 0x229c3fb856d116a15bc44e8b07128b0bec0e5c3bd10c9005e00b81ca8387005c0e141f1802e07c2281c0170a051fee00b87fa8f7b005c3de48d5802e2de243bc01712f1082e00b820a8017005c0054013802e004a40bc017102d20c600b8830802b005c00a4875802e261a438c01711a901de00b8076829b005c0a647b390e221dc43a88330ac617743d987dd0ada18c441347b38bba158c134879b0ada18c43d948778b26167c4a1487590e221d443b894381be0964552882a90ef21c443a88350ada21ec240856310ee1602461c1fb17c121ee459826d104d21de00b88710bc615fc43a881d039621dc3ff825710f6250c136882311861b9416f887e928722944a18b8705bf013c16f8b2a9287005c18c81cb0ac62b4c37585cf070a0e7c17d886307760d3243dc017103a072c43b87ff04ae158c43d826d1046230c372805f02fa01d452a83d91015230e2b18acb070a173c1cf82fb10ff0ef440c487b802e158c3a488a510f6143c21581b308c6065c0ca884f00ea261c02f8ad290f70ee41a640758a1e10ac0d9807508c520d641a87f490ef21a4136887690eb005c12b85630bba2f5c2dc84d710f60f6c43a87bc90f721ec43f826b11071f742b6882690ff1de42b6879090f717742b1863090ef1f742b7882090eb005c2dc84d703960f9c1f683db0e22002c00983b90dd921c6396882d04d6200c396879707ce229c3e48b7090db167c1118a0690d31fd42b7889a906725b441582770f3d0bae274818305d6112240ec7ff0f2a09b43be480393fa22ea3f3c017144a004c005832515051b6e5ea85b907ce0f4c36d84d70ee91f261f687968f530fd42e1478784da289a396c5670ad2159429e872d0fe21fac3f484810f0e1f7457387f504da294446786f70132298c59b87f28f0f15a43968bbf0fd11d8e1dc83bb10b51cb62b485390a7a1f743b183df07c21fd439687788ec715a42b285670fd61fc42dd87ed16760bec39bc3bd0fc51cb613580b311851916513822a8a0f10ac2d085068c4f121459b45d78bda2ec22bec32307ae0d32299c7f50fd20fb43bc452f94fa0af2288c89b1166223c43182fb15ad0d36447879507d60f64547421187da0f5c1f486da80e70a4c12c82b8802f005c43f834d10e201cc1ef886880e701cc1a688710ec62074288801710fe1f9c3e480cd04220f9c3c3434d80e60ecc3b1434b88e2251c292407390da15d41a5834d00e5145e35c8b8a8a23005c43f88830b261912280c64714dd13960b68b2689c716342c78ac713c10cfe13488bc862f05240f6c203057906de05680b50c01005e00b881c822f03345794017836e005a03ac1970399005e3e48075110607b43e480750fce220c2c285ab0ad2161400b86f10dfa23844888681120e1cac2df89af01d623640f28203022d01d618b8074822f008c419872d067e0ae4397872b0122045c0ecc15711bd01d63f385bb0ae201d40ec85e3057221c40a38762862f1f9c00b86770cf2238446486f301d62364271856d16fe21dc25e831689c7138c0ec8023002e2c7c419872d067e1cbc395809102ae17dc2d58589165e1a4a271c5bb003510e60ac8002869f13142d44349978e08ca039c073073d0c5e1a4887480e70d2c039834d062d0d2623b843880eb220c00d8074802f005c271431787420e1406c4017802e21ec1a4834f0afe14cc0fb85e11106179c43f881d062e21d410787e70f520a644ae44e3802e21ec1a4834f092614ba03ac07500e60d341a785d714e2167c156431790f60d3c1a48017090a14bc40e85e710fe14cc10787a904e210e443b85e1110615942f6887106960d3418b886915ae21b41fc87e7169e1d8a18bc3b90ec507661a68317069e076226fc26b15091376523846a889b0524301431b82fa2f02085c21d1795041e35c8470813309b44cd4017896621ec18d810b09ba005c27188750f92083c2498a1f103a1784441826d13361bc44708099030e0c743f34099841e124c50f85e1110620742f68871020e21dc3f3858504da266c37889110a02159420f86fd120e1a0447086f710661cb419f8387042a0c7458280eb15b62b243118189010605cc04c88de836b024411e410b821621ec24981b510fe179c0cb8a1e836b124c3d484b306920d3c40e8271032e06d221cc34b069e15cc50c431d842a0a644a2425b884a294a085c7a910f6096c08541d985160a3423285da821721fc3d4831d062e13cc40e82710966042c3d4881d04e2122403a8073069a0d3c50f81d903ee1f9c15683870bae220a12dc87b020e21dc259831b063a137c2888803103a1f9c12d854d0bce13943e4425b903a200c146821d04b612cc28b88830b221f242b6841f06960d340b880eb0cb6198447089110c22236c395823b06e210e422680c70b8e0ea41ce886c8a2f164c2ef8a7089cb107c0b884e508721b0448389a08a2312cc3e485e7103a107c0b8859909ca10e4360890704d203ac3f344e582e211b440e8645156609a43f3876310da08540758299173907663d4881d04e2287c0fb87e703b20e1e4d788e913350db62c285a683db0a643f341d99106006c2cf8a70836f09b43e441b58a6a042e2f685e10fce1d8c4388883028e2c12083c47d1625002600481b50216207428e81b7020e20b20dbc3e710461efc0e5879f036e0fbc1b641b7904e13ec2dd88151036) (q (ReplayFast.packedGroup 6 0x1ac4378866f0a7a158c04780a7044a0e8c06f83f5138e203c20940439626277c2408b1305f624fc59a8971005214f42b185e30aee010c3b0875b0e161d543b887690ed61dbc558884502e605b437e8681120e0c5c56d822d015606443b280b10bea186414a88c283230df456b839705b610142038464808712042bb804305f610944e58a41032206542e68445073e0b941c282ca962700a43aa856f0ecd2c1e2408a53005209b44b8877095cb121455f4ad38bc2178c4514ad1812602fa563c3d905cd2ac629c853d142e08aa554c27f0b712a963d784d7137d2a162c98ae494fb166c1734a77920e0df411680ab162129c63c082e694cf299c1d583b710b1299e44283b110ad203e09d880e94a700a45294a03940615942b487f0940328042b485670fd5294e3b985690ea9291e240849705fd28ee0a18a7892df25bc3ac467587a21762235c46b0cea118a0e1c3d10385119e24182fb148e119a3bdca3b04d609643bd4a4f903e09b44474805903e09644024a3b8ff209843be4a2595961b9a50fc929072d28661f489be84230e24108834c942316741738444940f0a0412741c387ba070c0058013059224124eec00b0026005436e49bf8026002c00a86ec937b0b1c22242e785da0b9c1928013002a0b1a4d7c2e709d211224c6cb53103d261e021804707492606286807687e70fcc03b494787762062475c199061d21a600880d8908b14e44f147b3910e0f9c3c4461789ae0f6c388445f884a05fc22241db83b6277445d41db8bba178c452402983b600a430b87b3108a21a424082ff0776117c2b6885e90d300a42b18580908b158c4ed47b38772076e0ed80290ac618c42b5472d96d6274232bc1ff15d915ae3f4856d111514461f48a54868b217c1da889683b700a430b872d0ac6076c55f8481092e0bfc1a2845f8fda1fc4097856b0fd5076e014872d0ac6076c1a2c56d0ade2afc2468481092e0bfc44b823f86fa2e141d241db80521cb455f84970e6d00a630b87b30a7214f42ee85e10bc6076c1a281d50052221c3f68a510ada233c45086f70b5212f4288889e8053076c30b85e10bc61ecc2ee89470afe0d140ea85390a7a0ee43f488670e6220dc32b88cf045a08ac05a8169005208fc0b684bd137a2dfc10181fb0dfa2c9c3408ada805315bc442856d1116051c29c8563084a274422284b3066e26f45bf81f716b61bf426a86810e220ae42ce840507061ff4145828d073e176c06f804708be0c7c01481a88caf051c33d86f7062e195c5764345914a0ee444741db8afe185c2ee87b30e5a14ec29e81db0fba2d2c415856d0ade209c410837d068a209425e8b7f0dfa241c11680ab01662c443be83d907d611d452a881905f624fa1a2c61703b61f742b688270bba20ac3968bd1169615fc3d9853d068a2dfc37e8907045a08ac0558169157a21fa1a2c4b3098a2dcc4e841db8c2e178c2f0857f0bba1ecc29d853d0ac60d1445288a30fda15b42b788a111260df40ed889f097a2dfc37e8907045a02ac0598b110f1a0f641f5847510b62ac42bb839f127e04c4232c01301b1076e1a286170bc61fb42b7889306fa15b445085e111461774452857f0f6614e429e8563084a26d42888b7f0de21bf43378681120e08b411580b5016602b43c683eb08ca0a341208aad138e05640ed82031089119606f846510da158411286ec8a2312cc26289d102fe1eba1a2c6170bc21ecc39685390a7a158c0a38511130e0d1443c88490e861fcc5e6856d0ade22c444c837d130208b411585ab016a02b40b686fd0df617d434086b115da0ae456d81df0c320ef4043886108260bec51d4345930e14440a386170afe1ecc43488cf131a23ac5a286fd0df61ac434089af06820d1420949af83f607fc101856f0ada051c15c8adb05160a3406f83bd0b3e14f411680b30ac626fc3a087350e261c3c4d78728937f14f411680ad016602d411585630c3226fc42e882f09c926fe2cf89bf02da17d43bf87a1107626bc42349bf8b3e1e3c5ab88a9112a26be13e82fb0aee0df45658997967e0e7a4c6c53d10d2233c1158169045a02b405980b5028e14e43f287df0e361de43f784bd11fe05b44de8b7f0f3617d40fb820303f61bc437e86190cde1a0455682b901be0a2c2cf801704fa2b2c373805f039a06cc56148698a7221a24c3c6170bc2261c3f9856d0ade0ef44588861155206544db49878a2215fc3d9853d130208b411588eb168a02ac0b4820303fe07ec37e8abd0d020ef40a382b9051614f411680b3016a1f8c42a8729105e1e943c18adb051a235459380df02aa09f440b86ac930314e450b48698dee16aa288c6170afe17743fa88690ada15bc5c388b307120c0c17d8511127e10145108a8e92f3089437549478e5a202c5e848eb8a7223ac576494589022aca30bc6170e5a158c3fb856d0c6222d230bc72d12f21ee444088510e961ecc29e87f7105a251c45d89450bda22e426281ff16fe1bf43408907057a0cfc4dc814502720a540b7861692f31cb42b187f70ada22d424085810e5a1ecc29e8947117625142f688b912f222bc25e8b7f0dfa241c528822d112202cc1f0879692f31cb43fb856d116a14f40bf89d1096613a426a8b7f17361bf44838a5107a222424a2c72d0fee15b445a856f113a229c1dc8891128a2cea4a3c72d0bd2229c5b8872d0bd2) (ReplayFast.packedGroup 6 0x9a4529878c8743025c1d084f985321fb21d0c0970ed20e8427c45c18f1a29ac5ae87ec89f313e4467867b0572039457987ec89f302dc1e1c8d90fd90e8604b876904d609a412c878d0f5e037c2cc83ef09f219a43818841077615d442d87ed1592031c1d083830b32005c39d89bf16be0f0c0be832089f3025c13487af04d61e3412c80df07de1da405b88c90fda253c0b483db0787166400b873b137e2d7c4d9805f06410e8654383a311420fd45f242e589ae06cc0e740978772025c152c2990ea9025e1e18097050609fc3a780d50ead025e1e182e50eae03543a780970ede2504151c3ef148903564008a3a812f03fc27c81690b821dac0b680d5012e27da06ac70b0eb61d8405e80b10bf617dc31583a10e12299415282a301aa17fc3aa814904062c221d0c21707411706273848d0886109c1f783db02a913e64d080978cb6025c3aa42e5878607c4385875b0ec216644a0876f05ca1d3c400814309be19dc33c89110c7223243518105046608b401085430a92086410d88dd0b7e0e3430083f709f20ca434b42e585ca0f0e0f8875112fe1d3c2e082810eae1c2c3ad876107861d5204bc909012d17060f8875112fe17043ab870b0eb61d8454a876f10ee1dac3aa817117c229b404b4a95867e19dc4888a65012e1d522e0c1f10b821d3c4bfc97f0ea917062cc8751099e1dbc1db875f152a05a40b8876b092e170254ac33f0cf223240758754899f179c1f785b907b6133a2e0c3ef07b617040aa4a29884e110a267c4cf02a907c612b826b0e9e09a43a8825905ca037a0c1c5990b4a07c40c183ef07b62d7c37449a587de0f6c388871509ae074a172c5a503e216641f783db16be055437484d7036628a2048c48b0892110c1728a948107008c39780910105076624089a481070adc15c872b010607740ec4b1589922c121cec58505322384488844f0e5e0e74506431d85322384488831d0b7e061c2354b0f8b0a09b41df844f842a0a6447089110c22113c18e4a61826e1992503c4fb0d86244458746738b2209645408a610e12080c0fd8681120e19cc15c822d155a02ec32046ab962a23fa314c4d704fe06cc4d981cf041a01921dfc585178102e6063837d07320e2407588d902ae02bc05c85f507ae18a435580d5077e044c1818bc68ccb18642ff8665069125fe0a18b5c926f04ac157441194561bc437e89110d021044506480f842a0e9a2e2c257103e0a0414180df16b629821d0c681120e19cc40741338b320e941d0855f0b8a04cc50345c1884e134c22143c38b222f84488897f012f09642c882150532238433789111592090c15285c1012e0f0c49b4be18cb619dc46c8adb01622f825f2c4fb0b85240610a89011739203e2c8825900e6203c4d04a6d93421bfc5364be184d2196c33b88d901d60adc05e816b03fa07e446f469184121a425ecc8f711b12ce62ba839705c20bfc56b8b3907492f361128560979723844888be50e5d243e3c082250dc910be217890e92cb25942e04bc788161e8a5e0c6f10b55140e281827d0abe155c1bf8381059609341f581b300152ec64268585058503f612680fd04a52e7614c8be6971f122c4c8490f8446243a5c2c14304e60ae25bdc8e1122208ec4b28a0c96f3050c5a9479d8f6e097c3ce4a3d8cd21c0c397872b0b7e031c0c384f5147925465648951063903f609580fc96e7179c48f4b7197aa16e41ed84cf0e212dae3e989610fa92d7e11280f7174e004a0c1c3db07de017c0c189b3001521de2f3887696030bd45804b5d84d602ec5acc9830571137648888e105f61a3c063857b046e08ec0c3854311ba16fc1fa84f509b92a1e347895f0b8a157c5434a1987ae286243bc48510ed2d4e1398b5296af02ec46c444d827611325a9c8ef14552d3e01d803d046d02a611280a8824b04941574a5394a61eba59fc4e714812cae14c82930fb502a61c280a896270eb440c4b078de627ca235c4f508d5183627d860c86d312541b44ad184fe1e62558c2b90cee19e448888c911ba08aa554cbc90e050da61b4830e8a230f5c2884a8d89ea170a543c133049d121e1708487061529f617180368823104415c4a77841a01da12ec25d04b21dda1d4c3710a822a341d44a53850625042ca859707de26fa520c599155119363cc842184de1dda0d5c66f0c22090c1228421051e19340d549df82fa1bba30dc0f30c350d261a4822a92d3017c3774909922229b2461c96d0fae09c43cc480f901e0ada436cad912861f5a24dca87121229b208ec11d093504b61ec83eb14ad049e0968127022102a607b80a8908b0f4c5344155801600540aa47fd8b3a10142ed46fb8b3e2b2a223c2ed0306111a2bbc8bb0ad21fd229ec3b70ebd14ee45d85671135064614582b8808705fc4b440298052010c3aa856d0ed9010e014875914a62c1c02189451625055600986e88087010c58985e10bc617740aa819088cb0a540fd82b6832300a429d853d0ee21da43b5875f0ede0edc42284bd08ea1d9453b86fc82ab010c5898481084a17742f185e1005214e429e87550ee21da43af876f15620d5c0b489d1088a12cc2d486fd120e08b45bd80230a7205a44e884b30b521bf434086f10cde1c2c3ad8761084a158c1c4837d05da055437481910ffa29f42b041558a7214f40aa886d01be0a345438ad10485064629c85a90df6))) (q (ReplayFast.packedGroup 6 0xbcc59b81e3039e02dc13683bb096e137414c88d90ce6045c2c6c8cf0f1619ec1aa44dd875e1faa25bc7e308d22162256c299096e2362234c299022d0bce0cb82f303c61f4c233c57308cd0bce0cb84690aea124c0f185ed05e511a6234819685e7112c0f183890f9a0c041d687c506ca0c2c46e81a3009e0bca234c1e308cf17b42fc41cf83c61d4c24985ed15661d543b38373161e2bd43b6409784da025c0e7445b853202dc46c81170cb6226c4708950886b2cf44f044178b0a12f404c86f112220d1c37e826d0e161d6c3aa82990682046a0cbc197116e22ac3ea858504da1dbc05b8417116215cc24087f30532045c46c88990cb623245a48a3c882f02dc1368585083e1fcc14c811711b2226432d85751201065e0cb88ad0fa209b43b580b70fde07b651388d8839f02dc13685851552297a0cbc1e30d4607b43eb8471086a22cc2b984810fea0eec4318a4b082e065c1d785c311361c243368950832f16ec1fa83af11360bec524868f08ce116c0638195032e07cc57984a3095a095c0e7896c882f13d41d7889b05f62924234841711d510d623880b7109a1d1c27d87f5042a137421a83af0b861c2438383bb120e19b4312822f15aa08ec4f0816d01921a2221ac58f0b1a150410a841f08de13ec05b887d109a078c20683f5075e226c56683030c92196c35086b70daa08bc2f98435071917ce21b85270a4a0b5c10185f28c9323845038b010475137610a841f14be1c2438187070cda187c312823b13ce0dc44f080c711360bd434f447185321fd20f6c6a30b0a12f458b81ed04da1eec14c8471097a161450684dd0b4d13fe09c864889bb0fd437887bb05321f4c1dd84dc83db11c425e858513361bc437e86f712221a0448386bb068e07b42df8a0d056e0ae427f852107ea080c09c82c507761aa426e80b7137623640b9816d0e362c9a26ec7bb0f8a137454c41ed85320a6c14e87bb0e361f7c0f64471897a161427d846f083e063413687bb0532297c38187070d72189434c8471086e278429287c5059e0bd41a8849706151d0610a8a508d7b0eec3f146a98e82211c3e981ed937629440b9816d0eba2c9c18981ec8d47078c20687710e161d843a987550b0a12f41368299042a02641d3811a88a702ec1a086a90e12297c2a185410b1a163c11688cf0cf60adc15c820303f604dc49182d707190d063408907056e0ae410181fb14c1063623784fb097a16144cd86bd0d462ad4378820303f60d04361891108a616fc01e8157053206324c6c3af1131041e23981068db7260c19f43a9843a0a4c2c889cf0cee238448886110a0a031c1d4469f8aea0e92210c25707ce108427343c384b20f0c2f4825704d609a436d45ad87ce1d3a273c7990b3229045ea84d707a6295a261c5d7113507ae18c81ea896f2f2c32d431583ca0c521aac3d506ca12442f682b703ee1762123c24702210c4e09c8a96858b0afc16284368237161437886fd12221a042df8a0d056e0ae427f811b0406190204bc58505360a7404b820314de180c3578313168e02643788911075e0be453f4313816e263451a4097853a0a6c05b84fb0b0a025c18984c3179216b41d7870306aa139c53f4097816e025c0a282a50579025e14e829b012e13ec2c28a6f0c061a7c4c68b23096e2c7c55c86f908e61a641ae8528931b02dc2d586fd0dee241c3528a51131e00943ae497f87aa0f944b7cb5f0b42004a4b4c4c5070d19ce09e8b528a03085c1498672831b14040c6493180fe231a38fc71f0719041e48a84c1020e1b5a48ac1ff1605242624484d910e2110246ec4951261210e1388b6c907b21c448a4805875a1d9a3c3c09f04a91a8e27d8b66837301c40dc41e38b760e2400181e30f9d19260a2861882172384488810b0c9216fa08ec67711c219bc08e850483c716ec1c481e28c57161429a853709ea12cc58b85be89cf20f417c41e38772078a21ec2c5057e10f442144cf891a139c51643c38b32037a151c2a3099d078e3a98003800626343ac40d589d62952001c0d500061d944438a4f111e17040aec8fb0cf21bcc51540d5800603540ae81e311490a965e4867883c709b405b87870785057600183b901ab1da43b8896f054a104204bc26d144e26ea001c5a5012e1d94443814701aa2d84446815d01be20142c88293042e01cc33b86790cde2444464895914ca16fc0f184a1110a15d448f88370e6222244fb89a102da05cc056817100050576443862b026716641408b7081ab025c443876502661a8c06f815d01aa1e220aec8870eca051c12b80ff02b91a8e140862a8267025c09988870eca18ae2e0878904d602cc26f8679119223643f44133812e04cc2e0c2990fd104ce07f8097110e1d940a3813301be20140ae41339082025c2e087e907de1d9409981f7002e16641ed89a516be25a2099c575110e051c15d8b090cee031c47086c312220ef442b849712a2222c09984fb05ea170c4f083f511120e8c2ad804282bb05743f445c1812e1d943d58269110e195c33c88c90cee23843f484f995920e8607088d8812f025c1d085a50ed217045b288a304ae13e4315463986ea0ddc07845c18c7209fc14188090526170231cc7af0c72037c14084f90b8118e61fd8293119e17ee33d833e8743025c1d085a516ca228c3b484f90bf618ae24987ed022e2acc44945fb84d6) (q (ReplayFast.packedGroup 6 0x1d5c3a881830e9d18ae2f6891e8c53030406186e88c1f0fac2b2c3d908b506362b2818c8bf70ec43af45f38be600a404845f3812215a43dd4165895e059421845ad8ad223844888ac113cd163e0058015150516362a1823a896f02ec13588d885af26cc01584b684530b5c25f871e810708a4041457d8ad215f21a0c26b068115f62bd8a3c8acf00a45e5454b80522e7218ec029063914862b7854a869711cc1a545018052183a25bc3190c5112b62b28a06873b159c1ce449b84d6258a241c0290fc1060e141818282670fb4099447f8526126a08bc56f022d0b7e24182de88f700a453a446980522bca22fc27d12fd0b9613f82e486d301441b4445b84fa25ba229c2731689113e23d845e878310a434a43a980521cba1d3c0290e5507662b981d886c30f7c50c43498af21ff217cc57115090bbe1c4857c83db13645db41eb8162078e10d822c8303080c0a0c14105790406483863f069208b408080210eb9046e15c846509fe037410f823a820f051410182ba81cb1bc437e89110d0216fc29082b6812f09c40ff89c5108502460f18389020e123404880970a3a17b431380e5107a1364484818116d616b418182ef06c20672072c1e3020e025c2f68925023603940f18097020e189c04888970fe221ec234411b83c6041c04b85ed012207aa072c1e3020e025c2f6809101c9025e0488107091a078c04b85e915ce046c0f683c3124a17ca0f6c5e903d724943e9411b8bd20396492876c812f0244083848d03c6039408d88b3012e25b440e817f08be274419b84d507aa2a3a04bc11b012e024445987f501ca116c566411b812e039405b8091020e09b40f6826d0b761fc43f9842514c6026437e8907137605a44e883bb075e1f8c3f589cb08fe064c4cc40e5812e0244083848d03c61eec14c87d30fae19cc3bb80e5118605fc22f89d1066e13541ea8a5681cb078c0838091012e1f5c3ea87d30f76123420680e5023605fc3cc81ff12d1046e21287c70e2e0a644e8844509660cdc4cd8387160a1bc40ff820303f604e448887990c06283426a86af14ae0f0417c40e5875e025e3b881e3020e02443aa8753042a0a64246840d0b0a09b41d3876d084a1dbc38587610236210c04c87510966275a048c10703c616ec1c4844b012217b43138301012e20f4484818110e207aa04bc44b03c6041c048862706020ea404b80e505320eec227889b10c6045c46e8baf12da067c2a788fc889f0ea40f181070122189c04b80e507760a6405b826d0ce6236408b858d096d03961d481e30122041c31384dd012f1dc43b384530ea902461d48107091a078c0488ae70786025c05b804301ca0a6446c8117119e22642fd87ac808721c402140e583c6041c1d48091091a025c57384dc812f0f0c2f4840d07121dbc38587610eaa140414c80df07ce2cfc3a7875110021b6a048c3a90d12163c05b862b0aea024445b87f30b0a09b425688d906e2113c32d4091820e12340f183a9016e103404b86490d1e039412b896d103a250c0bf83d50e92024427484d5151d039614c80b711b22bcc467867b01ca0ae2315c58f0752078c31588b7113209b423487f28c5710341d7862a812f218c42a8729105e025a347c2990b0a09b452f86ff11b11a261dd858e8c931fd43f2871b0fbe025a315c89b0e6a21ac41d80968b1f0ea43b787710eaa0a641df445386e62c3a1dfc58504da297c48883be8753112c083848d0866078c2dd8389075214742f686270602114c545883d121221c450981eb83d60bbc0cf88dc88a7078c1d485ed020e1eec14c844b0c4e0c0424687d708a61f141b288dd034618aa229c1e3020e0ea431384e68753041c24681e307522b9c22944e7875a1f321d4c44b020e12340f183a90faa1d4c3eb87bb0f8a161414c8bdd0ce61c0c3bb86f3108628ac3cc825715b205fc1ea8719012213a426a8a568123112404882dd12dd114e54c8752832f110c4c584e909aa002a083c10703c6065c2dd87d107861fbc5dd845310ba125c573876b022e2252229c3bb0ed6041e0cb810708a6163c273463182e21eb2270c4e11481139e0f1849315ce139c2d6458f83c6065c229849315ce041c1e1838908960c042c782f3096e1d7a179c49305e5163e1dd880488a7041c0cb81e308a6163c2d68ae7092e120442f45ad83c616b41e185e9096e292c2f9c89708d21fc22d6c5e90eda292c3af458f8776078c2c78ae709021db22c7c1e309cf0eb42f484c3912e2654318445383c6065c08383c309ce130c05b845315ce11b424b88610fc613ec14c821511b2196c48887a90c91114e0f184c3083e0f0c2f4845301be164410b8a890cb624443088a811471114e0f183e708a611a43f9860d0f36290426b84eb1089114e39a87eb113221ac41d878b0532114a273c107032e0eec0f184c387861dbc385875b0ec21d5414c84530b59041e0f18197020e0ea42f487c514961f4a1d4c3bb0ea5041e0f181970ea6041c2498ae715310bce1b288dd06160cd44064107883e078c2f482f30aea2b9c24b8a470faa1eec3e284fb020e073c06f83a907ce1dda179c1e30f9a0dcc20f844b0bd21f543dd84fb08de0a6417985430b22279c06f88e10842073c33b88bc85e70a643ea85e917ba152c383821d0d32037c48a81cf95a2139a0cbc1e3032e073c3b883af0985073e0cb849303c6) (ReplayFast.packedGroup 6 0x104439b44df8fda10443e744cf84da0572235c29904da2d0a211c7c5077a1f3a20bc46b099d0efe2d182e6863b108c22841f3832e07c405c84df04da0efc0f980df16561a84099c13308220fe20f9c48d084a26d449284670ae616142dd81c30d4607cc18e841683870bf40e1822504460b220f9c57303b207cc37385a10d3d0efe0f88197091a137c13680b905fe1a8c1df862b01be2cac35081328c571234136805501de04ce1f081018ef22d0c3c540ef84da04f418a84ff057205a43f98679026618aa02ac2990fe618ac2a7809907c20a643bc813d0166015204cc17f11f9015614c87790e361f7c3f2828b0f360a2439f80ef013207f402a88ec81330a6c14e826d14de040437e8099060e2cc42658922877f02e4354826d077e1fc45a188968d5302e414c8bbc8d472b5c20a8ab28d4304f40598a788d1f2c1c33c41c386fa15842d084150385137e0cb858503e202e424684df01be2cac3dd86a10ae61094085868e8d430bfc35088e10d1f19dc53d868e8d43087428289e7018e1f342ba891689bf1f1426f868984e61a3a26fc48d0f7615a414c86890b0a137c3e98573084a26d434a8677122216fc27a8b890dc61a7e1c08bcc8d2b0a6434a44df8f761a6c26684de8d370a642c28a5f0e121a0434ac2b9027a1a3e1f08776821715a408546898b42168c1ee8a568ce700a40014197832e02e45c08649812215a45df45c184e21e6a0cbc1f1017217ec014826d01221cc44338837091a17043f48b4309fe22143c48627111a025c3d5817f0236222c21283d5032d046e13680290b0a297c3478709016a1a04336811a8b8300a404885c08bf717cc3e5421f8f96280404841f1817207c410f88630a8f0ef4452439d8532234447d421f83e2087c1ce8471817211c43fa8507846e13fe09e80b304d62d6211bc3e10f2907c610f839d03e210443f7839d03e2087c05c841108fe1f8c5bb871b0fbe1f942c2826d06861fcc25e84ff06b202640b9816d0dfa241c11b817507f30f843bc423784da0a7414d8b2684372d8c0fe86fd0bfe241c59441f1846e087c1ce80b903e211ac42c87e310b60a641fc41f184da07c442c87e305322d0a0f8c3b503e2086c435883b0e6a05d41f0878a83e30ed413681f10fd5086e14c83b50fd505d60b6817302e209b409e80b3057219e446486f3045a02643908b31043605d21acc20306b227aa27fc26d097a11d404c869b0c0d0fe6136802907f10e1e06080c30dd90c5609e80b312ce0ae216ac91111c216444b28504843f1f5c10f87d0846f02e442e83b51129087e1ce80b90b76087c12f827301be13842ba88c30eee0f8423f82ff148e16042f785070259087e2c2839d017216ec2fd837d0aea11fc4c382ff0896087c52385810f821eec3e785ef053215a40a3851d169a23ec58283f507ee19dc26384b90f46238448880c70b7e0c5411b421f88fe15d41be898706861f5425e87170f821f1c3e287bb13360e1c5828475053215a437886f703f62dec35d84ff0a8e087c16a84368bf7138405c44cf899e21622e1c7cd0afb0ecc3e744e18f8a137e1da87cc899f0ecc42d44cd8bae1f52247c3b5113111fe2ba823e87f30fe45a6446b877a0ed4449439d817216ec1ce8029000602443988867106e223c4448a4f08d6222c24087e905322d0c442847f11b203ac05680b502da17dc2478b371119123e25e8387160a07ec189447f8b0a00a432d88c912222abc2be446b805202442dd80030172063444685ed09261fa414c8b43156622121cec0b9100e1f2a1cdc27116290a8e21384cc830709a40c14035806a0b1a0f8c2150c89060e468833e82671bcc5cb84b3013102e63a982a30ee21d5414c80b902661d9c0c1876d0ae6258458689250ede1d442f481ff067e1da4472867707f2061c4888a8d0251060e0998767091a00a404887650eaa0a641ce876903061dbc26c8b730a9e26442fd4183805202443b283b113461d7c38482e10d02133c19f87508267060c246802901221d943aa82990b7615d4573858116e61da459d876f02661d7c17f8357161a1d440ff833f11ca19e433e818711921a6409480eb09ea05a4396413385c20fa41eb85b5091e055205cc75305461dc43b580b903e21dc4099876d090200a404887650ae616042f4876907f20e644b0876f0eaa0f5c14c87610eb61c2c1f483ed02aa1d3c215814306821404384818708d6170a05cc2a30ee21d4c01480910eca02e413583ed0e9d02e615187710ea600a404887650ed604cc3b684810ae616042f487690ece16ec1be89870eaa0a643ad870b07da1d3c0a184df0a0219dc33c88e1119202e41d44133805202443b2875505320e743b486490ece0fe41cd876f0bce04cc3a7814304d611fc558875702e213843a8439b8532268c38487070cda18941d4839b13c119263aa85bb06fa15d459d82f5148e16042f3876f09f6278436586c70cda1c141d4854b942a170a1cec02901220f7c3b242a38ea600a404887650b0a0a8c3b58755053210443b3841711c224441ce83a70b7e1db40c384f50ae604a220bc58504da2f02208c5750b0a09b41be854b17810a8e3a982a30eaa0a643a9826d00521042151c7550b0a09b40148769082e1dbc24985ed12ae2cdc3b68767073a2f02099c5e70052024409982a30eae0a0c53681710ea1060e12c826904d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec170892b0616015424b84190b0103ee03981970602125c00180b90b760c5408080fb02660a4c1b285ed11ba0da4185804f0346067c16d85370a6a128c28d84f303de0f8419e4293916e226423587d4826702e43fa87bb0fca1c6c3ef826d03e604ca07dc197092e000c05c828b05322cac3fa871d0f761f9438d87df0fe607c41b285ed175e23743cd854d0e7e013c0d186cd01f61762080c0b900e60d1c0808292868f22cc44b87f108d61f4a149c0b9062a0a4c1434315915a1cac3e842938172063428387d6831b06341368688850f1fd43dd82870fdd04062dd829917761fd43dd82870fe101ce08088410b76280404887e90172221406685fb07862b241f3866900e6232408ec0b311b1040608085bb1402024444287e9017211ac08e428784da063210fc2870171025e3cd801708b61b9a039c7890db61de2001c19700e6000c24b85b71565010e2f3897a800701cc02181970172000c2e18097043e0ecc12b88950fd60a6438f839d050618c210fc8930fda227c14c80cd043e1f0c1d44097892e16dc04b421f84ae03ac46c817101661ebc141878c800716ec5008003023b16ec10f40738086095c05c8073114a1fd414c88fb0cee19e447088c909f21f5a039c197092e010c2dd8293062a0df45598b3b0bde0bec03982e11672043c517828880e702e4021819709be051c2dd8b3b05f6280c08e84110fde0d1c06f868f00e50d1e3ef871b0fca0d1c0f9821b0d510d1e3ef871b0fca051c12b829d053607c43cd827d0ef20a160598a2b17921bf433c89070c7e0af41428664823b02e40a382570f761f443e387c105320e6c5a68b7907ee158c08e80de862b02e402182570b8628ac15d86fd028e1a0415c829905e70ecc3f542bb912611ac3f642938172010c143c6490d5d0a1603f893c833b28ac0598a32820316ec447853b0121025e52582e10b020c041868055833e2eaa021c197090e00a404880550bd2010c04b848b07be22341b284d9033a20f204bc043032e0154243802901220f7c04b40ef8fe613fc3c940978bd2292c24b8ae706020bcc4464043832e01542f48a4b090e00a404880b9012e122c1ef89d31486222c25d88850b8a13ec14c87890b5a010c09e867716b60aea04bc05507be065c02a85e91496121c01480910172222c44485c50c1a1e243d586a104fe037a02ac2850202065c14984970172121c12b809700aa03bc099405580aa2caa04bc4870b0a065c12b8293020228ac37889110dfa241c24b80b9050e025c52f872d02fe18ac55e87f101562362143c487032e0a4c080849701720a6434a872d02fe26bc4a9842707a229a2080c101050b121c238829282030a4c2438257050a040406f8287165602e40cb868f06aa1fcc23584111131040614284870b0a065c05c802904ae0c5408083470fca21e438484ff0d020d543c24101862a0a142438197052602e412b872b020206ec5b1817105121bf4340890706aa03ac3f94315850a065c1498497090e02e42dd829917761fcc3f2871b0fbe07c41b285ed0e5a083c33a42858b0a0a4c05c84870052095c0ba831501be0a1459582170d1e16f40dd82b7020e07ec39589e30b7e1bc432888e1153601a2395c7ef082211ac44a45bf842e161401484bd13c61bc4072866f122216fc303431584ae00a40ba872b012e04020bac585068e21cc38186f313c5040612b872d04fa040427f83150fde1f7c38d817482031de420881008e5b1e6c23584110f591cae12b85bb05322eec3f2871b0fbe1a6c0f886a98ef209f43cd469583761a522dfc9590b7e05b4548469b8b0a278c37e89070d0204f40f982bd16160a7410186648527121c0148091032e02e43988867106e223c34d888d0bda0a4c3f4829908d613fc4428789148609f4444821b0f550a4e24380290122223c34d888d04ae065c06f828705261a3c1aa469b8b0a121c0148091106e219c39880b904ae065c34d888909161fa414c846b023622144ca825b91160bec12d469b8b0a00a404889e3097a1bc437e88e1120e1fa414c83a9160a037446c44878bf60f7c2fd819704ae0c3c34d87d506ca0d0c243469b84ae17ec18787d7032e02e43dd86a90d361f4a354c2e1089e1a561f082888c570b844db81c912d50c3e3eb8197017218ac3ea8365092217b41a18b37061e1f340d187bb0a6e14d414c84b309ea266c2d686f08c571f5c3e885850172278c37e86810d2a1eea2b1c77704fa1e6225dc5630975065e05c81970d520f7c315872a8e530fb4394472b87da108c3948737077a13fc3c147298fda13fc3c6471f8f9a13fc3c546a98c56065c05c85470ad2024435487cb081a13fc3d946ff8952094a371c42505fd1b6e2b480908d5f1f2c01486a98b76000c3e5469f87ae295a315c19701720a642a383df0e6e1fb22bbc1ff02e2126a2a3c7bb005212ee04887e885ab0c5c332425f899612ec34b42478b421e0208ec21d04be0a4c2c28b050572131c08e421b84da2d8c0b8895d0dfa07e410d8681152507ce1368175062907c614d829d04da2d8c0b886fd04361a0448382bd16520c4a0e1c05d048e213a0cbc0b9032e218c2a381970e9207c405c85bb0be6223c24685770fea0a640f9837d0aea2acc35182ff084a26d40e180df05aa19dc53d823683e7065c05c8863076a226a0cbc0b9032e07cc20b84df0846) (q (ReplayFast.packedGroup 6 0x6c2d2880310a222043a587f7052a0a5c3a088cf037a2ebc45c41bd8dee2cc4136867b0dee087a0cbcb3111a5064623e8a088307060c14687bb0cbe0fea0c1c183032209b4409419183062efc14b829501be167c14581910b12161c1c4819703aa204c1dc874110de20fc39c88cf0cf61bdc597821a832f000c00d85e10baa174c284850d07721cec1d78893080a101c4df8077064e01e454f419183062efc14b82950322065c1dc874110de20fc39c88cf0cf61bdc58f8b2f16620ac454e8a9e832f060c409419183062efc00181830036037c2cf828b10260e240ea83b90e821cec4678ad30dee17542e983af0b52142428688930966101420389bf00ee0d8c1054183832e037c2cf828b03060a1414581bd0a72150c206828b00060a5414b82370e82196c46788e10cf61bdc54d8b2f075e064410d818d10d5086e2c485870435060e06f859f05160a140cb80df0b3e0a2c0c181bd831a13720c1c28b052a0a5c2f1840d0b3e261412d8b1f165e2cc42d483af0006060c0c887cd10d606f45a38741028a24620dec86b0379082e10588f0850b09b411bc18d1531065e20680df0b3e0a2c00183bb075e006c0c68287032e2164285828506020da411b4287851606344c64285801a001400783af0db9096e37e8907075e1d043e642378bca17542e984031301087e58f8b2f0437248c1588a9c83e70eec32e41bd90761cd44914059837e06f4010805883e3019c0f385290a4e0c141ae4191907e064442841ef899616c20cbcad30ba5064641d818d8bc626120c1c74b0e722f4c39a859f130905d61b5874482bb168437f41338b422e9a04bc273012d046e3ce82711311041e10b8aeb11e5040606b80e5817a05bc11940d78bee1d740b589b8812f09ac3eb4091847208ec0c581891391020e0b8818280e72e8433c4055898a16c2001c1970b76125c02a807306fa2acc00183df16760bec0418b3907d20f5c1f685b5134e1fea041c19700aa02e403985bb00060f7c59d82fb05ea15d4021808301220a6404b80d704d6040407283ed0f1d04061f680ee81cb15d41be80e507da1e42072c29913c213ec36586c70cda1c142a58ac881af0a6447d8b210cee02cc36183ed0f261e3c4f08790812f02e40cb80550aea01cc00183df008616ec59d82f505f607bc04140918172065c02a857500e6000c1ef80430b762cec17a82fb010616943f2871b0fbe1fbc3f887ed0fe6051c4f086cb0d02241c58580970682024204bc7df0e361f9414e809104d60b52048c3890a65020e3e387170f821f4c3e887bb0f9e1f5414c814709f611bc4f084ad0d8e19dc36a8705020e2c2c52d8353097e1492001c197092e01540398ab306fa02e42dd808305c20e5c05580030122104404b85ef114a035c590409785c20f441ee8419151e0c444d384a5033e254a048c0030b76065c02a807306fa15d405c808305c20e5c49482fb1406125c55987d7012217bc26f809701af28bc461409785322d3447d83f50cee19e41d188e10de6031c4c9823a812301542ba81970fae1614001829900e60df405c808305c20e5c49482fb092e2cdc1f08bdd0eee1c2409e827313fd000e02a807306fa065c04182e1072e02ac24b85750172000c3fa87bb106a28ac5e486fd0cf2241c11689f70466084c06f8169048e254c2248ac30aaa10a419d87790fce04f40c84083832e0154039837d017216ec0418b3b01220a6404b841109fe1e541f58bdb01ae250c461801705920bbc22d40d7812e01540488197017201cc20888ad010622940a38215053216ec24b8ab30bde2cec1be839d06b614040b481710156061c3db8397041e0c240d4409781220a642dd819700aa01cc05c808316760df43eb87cf0fa22de40a3877707360fac5ed8799012e2b6400b85650591025e05c829902b902460cb805500e602e4041837d0fea1eec3f2871b0fbe1fbc41a87ed0122086c0f988fb0ef21a3c1f58bdb01be0f6404b4091832e015403987df0e361f943dd837d0172000c1458b2b01ae07c43cd86cd01221de45ed8a2481230a6c14e81470509020e0cb849700aa01cc05c86a3166e0c5417d808305320244208850681231f5c3e9818d0999020e3f982870fe101ce02a8197092e01cc2f98ae70d5d01ce02a8575032e02e424b821f0bf600a404888670e6220dc447858500e6189c44687e90532046c12d407380aa15d40cb821f0bf600a4048888f0172151c4448083175e223202ac07300aa0f7c05c80e505320aec39487ce81f70ea44708677020e19a446482b9090603ac2328139015a02d442540e580e601541ef80fb0171015602a819700e6292c05c82db0266040419e80b900aa01cc16d81330202119c14982990b76280418a830f09fe08dc041c2150532161425e826d13c605d458286f10dfa039409c88e117621a044838607169e020c46c430f817201cc16d813302021f5c344830e85b702e43fa80fb00aa065c0398a4b05b61fbc19ec2e1136e067c20c8a5c85b7015403987bb08ce1fcc13687df0e361f9405c869b07f10aee1f683b30e3d015615d80b907660b6c14c80b900aa01cc1f6871e85b70aec3f583b301710aee039805507be1f3c0f7c3df0fda0a6439480b880ab02e402a810101f604ce14c81330766226a099c4cf16dd040645282bb0f9d03ee17987ec80ab065c0398301092e) (ReplayFast.packedGroup 6 0x19ec09740098fae011444788c3028e002444d8129819a07ca004c48d0fae230c2dd801b01fe0df415d8abf116e070c28080c7030e0e9449d85cb0b9a173c004812905fe0b841088397084e1e04060895302be089a0dcc045111e0a2c14680df04160024456817101d6233c33d865701b70aec45b40098b76006c24688d505b6036c004822309de10a445b890b03d9036e37583810182089407b892d048e09540dc80da85b7123446a85bb003603fc1be82bb116e084400489790f0101ce03982da860b17844bd841685b7051c15c86790de619dc47089930b6216ac2628539047603840c882bb0fa901ce03982bb8b760ab600d85e10bf101ce15d80730faa212443c874305590aee32b8aed0faa212443c874305350ab614d82a584e2051c576867911921bcc4f788d902d605bc05686010b56162412f891a85370a5c14a827103fa081c47b82a482370ab4022829b01be046c16d85bb057622943d7804b15a606f445142bb808a0aec1f087aa85ab2f8c4d589e28577178c2dd82bb0bc616ec55f804b05a90a6e2dd829b0f6e1fd40ed82bb85761f5a14dc04505360b6e3f483e10fd90a6e02288c305361eac1f087ae8537167c2dd829b0f9e0854182830915a60b6a184c1c3067e03744c143058e7221bc41f85bb0036051409c828b052a0a9433088cf11b61bdc02a8ad31146174c159897b0a16227c42d88a1099205c41e642b3891a16ec55f42a593de05ac184429b85360f842f185bb008a219c39888370f960a9444288c1148e2afa152c0cd17c6120c33488e1015a02d446483048537178c2dd801b05160acc0c685d309ea2afc1778ae308da124c2468a1d061e0a943e988a9042a0a6a152c48d062608541528727076a2172189c3b50f890c3e3e68899112a1c9c44b430993de05bc59341c383860cfa182c67701ae0adc0fc831285772afc5718493091a22cc45b891311590ab6156808381be046c2dd8083114a1fb43d7804b15a60b5455f408382360aec2dd801b0bc60bbc55f8ae3091a291c11f82d501061fd456f879b0f761fc43f78171156d020e146821d057219dc47089e70f9a1eb4041889485ab124c3f987b504ba087415242bb808a1eac3f4888f110e1f2c146821d03e6012c066888d054a2cdc44242ad855a16ec461821f179e1e6c3dd81ff157e0af4240848d0cf21fc428b87ee843f230c2cf821f0576229412887ae8577230c2dd801b0bc62afc177846d09021234523823f061207fc15e83450cee19f4470869905aa13d42e9828b0576244c18242bb8fae0aec3e643098f4a0ed43d6430597c6225216ac1ff122a2e4c293421f918601143d5888f16b6087a156cad30b76230c12e82ad042a0b5416dc2a5157d0b560de87b4855b06f43f942a588da124c24688b71156287414dc1710c0d09763e787d509262bfa128c1ff043f131448d41f38572070e47183a8820f05cc1974045820e000c02287d9100609ac3cb83e713b1053603b814d041a070a0e7c5c10fe9041e0f98045039e09ac1e18107008a0f0c13480030c0a095c2ee85b917ae0f6c1dc8aa4839f07cc022821f04a209740e782ef0b85073e2ee80450c9a06ec0e7842284a30114128825d84ba037a128c5dd050a01142108422846f0ef43e2421f83e6000c302804504ae177400d83e707b609441428237043e2df2128c1f307ce1d8a0f9c1f3158a1d245268b6883e70944022826d03e62a62149c17d00be07340eb81b307ca13b20f9c04504da000c00d886d07120a6c4094183870610141d14117891a24e2065c04d02fa00da022c003008a276402280031732011400187d9022e1fdc06588bb03e62b9a065c741119e19ec0c184690196011400188b910a222043a58304822f000c02281830fee1f643a088cf0cf6045c47d88a6822f011400181830fee1f6408b85d7113904be47d88a4808b04bc022818307721f3c27f87ec84a3178400181bd803617e20c8c2a5057104be57f83af0776178c24b8a47025e2162022c0450bba06440228183037a1de43a08117119e1e2c33d88fb0f1a2934023812e837b0f9c0de89b083ab05c421f41bd87320a4a0c9c215042e1f6a0c8c8130e32293454c410787721e32022c045158a1f5c3a481830fea045c526889a81c7162c0834045837a038c177804481c7060c1c48bbf07721f3c41f886f0e7211a43a080cb119e19ec59a830503a901162f18045128a0b52022c5e30686124c2858191008a094458e88cb0aaa064c43a80e3055906f60c182db05de2efc1dc87cf114220fc437873908d21d04065865b119e26c447083a703160a140de8ad285df125c57f42db85de1d8c17f85e3025e0b5635e818305b60b542348741022e00ec06588cf10d620ec44c830588ca06f2177c7630bc20bfc0978a7285b719e4464874105ab139c3e242bb83fe131415b86770cf2238437986df13cd0a761da86ac8537167c0c685e31566100409782ab05521744023845707e50a6647785a8850f2cbc59882b083070ebc0018183050e0ee40ed428780060a1c44e8003050e07cc5594287875e0a1c149c5dd07720eec4b88497148e2164097885a850f060c5b4818300060ee40ed8acf15650a1624b8ab284b7202414687ec846f0f6c17c821f8bba2f5c2dc84a314ad086e19280130b1d082e2c9859f1021060e1dd8183000621943ec83b9114e))) (q (ReplayFast.packedGroup 6 0x1f34146821d028e27ea091c5bb0bc62afc24b84e0822f2b642dd801d0576178c08b87bb0f9e073c3bb41178b161eec3ea87cf025a0a340a382b90cf21bcc4f185b108461f4425989a6808f000400480470f9a15f4177831281d316ec2f18abf15c61234218404785761c6452687cf06fa167c2dd801b008e0e5c19a80e912420fc4202834907962b5c076831f05c608da076c56104aa11640d7851481d31c6400b827d159604b419081b302fa017c12581cd0d2203d453b404785761c6452687cf06fa167c2dd801b1252291c023815101d20314013803301da01b42ac8311046d03b6062802b01da036403b8183041a1d1419883f081d3167c1be85bb00360044112809d013e03a42b08183049e07140d9821b135e10c422e8153046d03b62cf8209035e03a406280d902fa00ac0c183f106760742074c2250f0d011e00b827d15962e3200ec28515c62afc17f848d08fd000600080ab008a223c00487e9003a0a944008789008e037c0748081851a099a023c5bb0036011400b827d0102051c4438927008e117c15482ab0dde00140be814c810301141528a4f0b76006c143808081531bf42d84081808a2214066808103e5011e2cf80470ba9020613e80170b3e0a2c5da8acb0dde017c0238a37024e1022023c0170b3e09f456586ef02fa017c34883ff0806011c497404d93ce238c4e7401d808a1fa4000888f00120a940148a4f042a007406f828d04ce037411d8b070cd1007602280ab054a20043c4801d009a051c443404d808a02ac3f482a510021e2410a80b5005220dc4338017003a221c040828b05520aac47d81f30a0224bc33b8679018e061c03c820d11c22324054809101d61bbc4458169009a12040d4408184fa005c2cf85bb00362b2c377805f0102029406c81230221020600b859f04fa2b2c377817d00be1a440c18047125e101c07a893b0abe093a023c05f02fa011a024c0e103e5011e10686210196213c19b8714803b09f400b859f1182063402382a90556053422f89de8003011444782a5149e04bc44283b30012011444782a50fd2293c0978885019a11ec06f88d90cb623845f1828b0b76006c443892707fe2ed420180010b3e011409a813d0f1209f400b8acb0dde05f402f8691125e083442781750c420a4c274871480030114527888f11b2196c470821500522214066823d030e2f8c14b8295119e19ec33088db0cc618bc398886703760af407681f7076a01240408039022e231c0348001003a22243258af7031d04be02282a50fd2236446786f70cf620dc39888670b76006c156814715da0ae4145828d040e04bc06f8079111a167c2f085d50ba6101c286892e855b221c460804714990a9602287ca850f178c4204219851a07ca010c1df016609b4483863f046608b449e88530432008403f811f164d03c610b80290de21bf43378681120e0af411582030c322c9c319815b02b21844122837901e109be04180b5042e162c13680290ce219bc46786770de2268415b85a903f62d1c593837902b6188a133c26d0d1e0ae2128c0b309fe236414b88cf0cf61bdc14382bc843f013c53e4211842a09b4303816d02e60a5414b81b90cf219f44648699133e2c9a0e7c28d04ce23a45c2408393e623dc47940098106084400481cf0f361eec2bb81ed0fdd073e0e7821f0f5a0ed44b884970f49087e2ee85bb043e25c424b85dd12e22b8c2468313076a0d14489885c843f14743e6829b04a1073e2ee8045050a046c42b83bd110e2b9c52388c0801308440418009008a1e240e7811b07661e2a08dc5dd050a046a108c0830bba16ec02281ed0565046e4b8848d148e11fa06dc0450421020e004804501b61474041840d043e046c44787b703fe1f5c2bb849b115a05a424683bd10c60b844908449067613c208dc27302361e6c139811b0f4e1e843898799042a02cc27f822d1792233c33c86f7025d087e3ca82db0ee9020e0e785bb01061e6c5e78abf091a1fbc2bb87ba810704f410f8082839f16ec3ba87790f1a178c55f8ae3091a1e443bb89130f1d036e06d81cf05761ed20e7c2a5055a073c15d8743109221e413787d4864b16ec2f08ae4855b00242dd82ad0f250a9602285bb15a60a94159cabf0926125c523888d10c211fc24741bd837a1e4a152cad305650a6e2468abe834723741e881a30bb109be13780b311b2233c33d82a505362e1218ac55514210c3e15c86770cf223843798b7f0b1a16a2184cb310d25070e3ae81c285b709c408dc4c5173d0026022800902360fb43d54129828e04a208dc04500120b6c08d83ed0fd10b6e13483ed0f95046e00483ed0235094644a88991226130a08dc04500121f2c08d81ed111201cc467867b0cae084615d888c83db12344b8411b808a03fc3d9407382e203aa004c11b001201ca0e7c2bb0fe501ce3cd81cf00e5070e11680ad01ad01ce3fa8147057609443f940098236051c46180090f3201cc15c81f30cf223241d0407380121edc08d8799118601cc0e187b083730a5c14a81b883870a5c14a87a70f421c4c15d87b5097a2c6433c81b9862e04bc37e890711b203ac05a84e480e70a3406f8009023601143d5848d11aa01cc1d987ac825f2bb418b820680e7167c2dd801b06fa261c1f583d90d661e0411282230641002608d88c3081a01cc3eb81b9001222b40b880eb119e) (q (ReplayFast.packedGroup 6 0x196c33088cf11c2236c33d807b0042037c14682b504060242010c5bb003609fc1728bd70e220f4c1e283c7110e0e7c533401985060fbc30b85b88003011c00481bb0042006406f819312860004019802b0fbe1c6c3f287f50fe61fb456f87eb028e036413380b3016a02b4147829101e227ca015c28d0082162c040802b027205140a380b5015a037441f886f0e72224c45183a904de19a4470824111921bcc33b822b163e119421c4041914a04a444d4033800200842dd801b0609000602380191286037c01080010b76178c57f82ef15c60aec236848d00660a3401583e101661e540de878b0f1e162c16a40339286064c01487df0e361f943fa87f30fde2b7c3f587e30fe212f4303835913c60bdc20f817302da1bc437e86c30c221a04228837b0b7a13f446f402b88f60334041889a8033011c019881d0042000400482bb00560064535804100d601e405987950efe1c3c3c2878b0f261e3c3bc84bd019a07cc58d81b8808305fc2468abd082d006615d881d0b76006c2f18aff05de2b8c0cd846d091a06840d280190e3a1f7c38d87e50ef21fd43f987ef0fe212f420f8b11070201043738049051621d41a0805b01961b0457d401995fe12340d281a108da066c2f18ae3103a16ec00d80e7000a012443a80530032016c06580b30cd20b3c3ca81bd0f221e3c35c841f12a90126002859f07fe01242ea85d300b60184201800b0a2601da073c2f101da01062af855b141d00ae00082bb008e00cc40e859f004216ec00d8009015600ac535806b00f205fc24689af008201d43fd89b512160894062407985e6207446c88cf0cf60ae41d9878b1136049c44c406b857616ec08b8abf092e105a020c17f091a1094180841705c224ac224830b00a20cca015c0330042011c00080090056031400880408057011c0008aff034a06842f18ae30b76006c17780ab006620740108009005601245de805391b21f0c00c40498b3e0ffc2e983dd001606cc25181d08033085400c800500520a2c43a8be300f221ac41d8091112d010657f81a5034216ec00d85e3015620742cf80c5070208942b080e9094a12ac25785d303a20a2c02980410ef204f40c887f4808323642418663019a18f43c5813d020900de0be831b01ce0f64268800a8067000402380210012005c15d803307c203bc0248037082e01040be805f043d010600b806b07020b2c164804080d7005c1cb83350aca0b241638041808201ac37a40378012000402380210afe005c15d803307c203bc02485bb157e069c24b81a1034a03b413e805f006e0ba40d981cc81db0bc41c080ec8093030c02440ef84fa005c45287ed0e7620fc43787391126228c1c3889f04da085406684bd01f60a2c14a82970df6140c376801917b6216c2d884750dfa181c588890702da14fc1ac8b2681db0a7436e4033802e167c2dd801b02fe12344d788d500ea2bfc01980490152157c1bf821a81532b1c1cb404981820ecc36e4033802e15943764021808e00042dd801b0012007415d85e30042037c0c989430066051c024817f091a26bc0548075062a1ef40c180c704321de43fa80b3010501260a380d9016a03b43fa828d009103b6014858b13e61bc437e88e105861a044838a9b057216f415e822b051a0a3c3f287f30fde080c27240d9828e08b4467867b05720a3404187f4815316ec00d817f091a26bc03a831507b21ef203ac4d5145100ce0ed87ed04b6162c133808301ba2cb41d440218b76000400e85e305760df40238029003600240dd807514d6207408b80330606036405480ab1252008417a82fb10fa1fd445b8795116622b410a841f08de13fc1168295052e196c33088cf0d86236c33d845108aa0af418b851f046a2bc45028173007102a62cf837d0b76006c4c3839712420cd417183f1080a060c1e5831f12162b5c07682fb055621a42184021815624a417d80ef0322048c5e48679057a049c3ef871b0fca1fbc01084bd0151049e5e48679057a077c18b88d9052e198c467863d0dee041458f85b116620cac25e873c82471dfc38787850ef21e3c3c884bd08de0842077c7f30f261d0c43c80ef11b20a5414b8663119e18f433d810512620af206cc49700ea16ec00e85e305760df400d817f135e254c55e83f11242157449481830796027407682ab01b100ce2dd80470002007415d85e3001201d440e8117024612340194123903a2e1c5c18737024602cc1de87828247085401488d90cb6233c470867b13860ef447d8855105e06e442e403380ea167c2dd801d0bc60df400d817f135e048c494803317660bfa091c59f06fa16ec00d8987072e0fc41768405063e242c3718ad681db167c07683488067261c49482ff089e10940198561044a0b1a08bca6b03b61fb441f886f0e72228c128878c80eb0df42dd801b130e005c1f5856500ea2f6c16382c9143d01d61be85bb0036261c00b83eb0aca0f6413e801d0afe045c11f82c905fe05f4005805f00e9045e0bf88d5059a26f2026c28d0099011e00087d7008e045c14580090b761eec09187cd019a0ecc3e7825d0bc62afc1f0848d0eee1f4409e8273097a0c3a091c7190f760aac14585bb00360df400e8a4d0b9e1f3c1d180c701b202741cb83350aca1ddc1398b850cee19e447086f31326114c11d40478002011c08bc0df15b2045c09187bb0f9e) (ReplayFast.packedGroup 6 0x2362132c997074905962258164825f112c097418595c60612085c10b030909765c4818484b7112c441425185be0612121c97d030908f65d98184846f25ac0c242319496061210ec9d10309086e49f81848423257c0c241ef924a06120f1c2fb03090766287818483a310b40c241c988ee06120e3c57b0309070e2b98184837b12040c241b988f206120d7c463030906a62308184834f112c28c41a5885606120d1c425030906862258300801f112c17f400d800600043644005800a1d340018724800b003c002800d0dca0004386419f816a2b520cbc58b032d067610b82630455061641380030309066e2c485a6832f09941a74193828609ac15e418d8486240c2d44185916a00043b6418389162af20bac107165105be25e8475086d058605681e282bf07ac0cb41538b4629520a8c4750055053618381ef0611050658f8b31165e248c1588140828b03543cf413f8606197455f413d808a0004448801d113904de293852b09f60d5c5e84135891a04dc4b8813507be04ba09cc821076a1d6209bc137084e144209bc99109a6144209ac925084a1d644f6887f0b6a2642097c81910460bfc1d88b3b104104b62c88aa2825313a426a8a5481e317a42ee80e8805720a4249802a81ab135c06a402b8eb200ac40c8b75005620640788758805700ac414812906ca04b41a181a2825b20a440f875900560ebc57e88208253208c3ac802b024f0a145054123877a1d6208bc47f00a504164d688d881e320a459b805281df253411840e98ce620b201bc3b90eb100ae5d6875910161efc07788290bce00ac4a1881d002e183c37283d9006e0fac0054037905203bc2f3802b1286207400b860f0dca095c26880f080571f743ac8b4b16a216145d6802b0ff2039c15088210aea03a2015c0ef037620a42f08b51126a00ac3be801704fa183c01b86e481f710a447e40f1837624d418d40ef8f3e2d0441485e10eb22d2c5a88585175a179c3df88330ce61f7410a86ab104a12141d9882106fa00ac3be8a1711b227bc0558169054602a2076c8f711fd03a61be85671781039e33587dc81bb16841df40db95ba16ba06cc4c504f616c2066c0170ea1032e10181fb0c81028e27b831c81032cc415b82b9026e0ac203dc48d145901ae0018891008a1dca023c0b70166010640f803387da1df2018c03300220104018810f018900ce01886e50182010412b87bf015605a411988cf0dee00cc415828902fe2094023882900b712f42d840478f7e02ac020825702d208cc46786f70a3a28ac02d40338156010412b87bf02d208cc32d891111c200c437287590146027401485a5008e071c0e4827f0ff2085c019882900b62d4424985910a621f7427a82a10b8e279c1fa8973104100ce055804104ae1efc0b48233120e03043be81a10065011e055804104ae1efc0b48233120e00c437280c10efa06142468047105200ce1ca85b707be00cc55f404789b20e54220854f16e50106020882909261d640238823166e0d0c410819f11ba01361da8818808f0104023882500b61d6441484930f7e00c40b4806b002203040c2877d009a06744158b5113aa2502035c05b0eb21efc4148031015605a437281770f3e01ac5a884c900f309dc5e1406b89260ecc030cab31041016e41482bb1059011e02088290f7e00c40558169008e05fc0bc879f0dca03043be82750466233c37b805b16962afa02dc877145620aa023c041091220a2020c04102f2016c3cf80410f7e00c405581690dca0684060877d04ea08cc4838061008d016e0bf80418062010402d8184808305a43df88250eb2010440c80ab02ee1e7c3ee894f0cc2233c46d86f71716209c0ec8a4b05f620841d989ed17a220ac4198b5480b70684412804110321efc01880ab02d201340bb82330dca233c04e80a30dee1d6402d882712be292c41083b313da2f445aa882a80b702ac119866111b6241c57b804790560f7c024897110590106020805b1056011c030c0ab0f7e05a411988cf0dee05fc02a879e80b71d641de83df1045010641287bf060600c40558169034206543ee894f0cc2236c02d80c500820044026818480b714743df803101821b940bb816102be1e7c5c5882703b215cc23182fd06fa158457183ed07c217242f740418f7e1f7410a875908ea0ef441183df0081014e1da8820809b1efc01881770dca027c05080c1103a1dec2cc825307ae0fa4380404987da0e54019877c808f1efc018881d106603040bd86e4808320ac25e86068067208c3ac83b3104215d41c880ff0d961ad441185bb0a3a04fc1de88190066104c1fa8ad707460bd417d809d104e2784412848b13a617bc2da8ae9018900ce40c88210e121b2c411881b102a0d4420783530066292c5218827104a138c53f40338b7614742f785b507d20f5c52a849706160bd417d882713c220942138990805720b451586fd0eb2241c059802191b21f7200cc297152500260e1816f16510006000800900320fb4015811b00661dec1ef806b01be0ecc3f580210f1500ce2ee827f14822f5c26b83d706c20ecc4ee402b803200ac06f83ed0eee046c3dd87cd043a0132015c5dd04fe29045eb84d70d3d008614684fe8033036c02285930bba00643c4813d106e219c4b88ae308da125c2468a47034206942b5888b0fd21f2c42b8889083e09ac400821511b2)))) (q (q (ReplayFast.packedGroup 6 0x6a219bc57506fa287a199c4bd1435065e3df800305b61f6204bc097032d0cc652082ae831711940c5867685b700043a941978286246a0a4c2a1032d04ee09d814905850a8e2ca8b948067164401941c787ae071c16d410382060a8a178c49f0939062e36188e1117e062c14a8bec84770a5c11d4181920e1a0413582f30302119414b82f0865710a41118560858310dc555841f07f9057e5978b1f02bd08862c38589058106d611081b4810f149c043852485b70df41954087810e0b6a197c10705810cae0f18211120a04c41194237839208da157c7510f3e000c157419792ea065a0a6c381050d0406379810102990c860e2820e83f307f40fc82b4823b09ac08e40cd8eae1d3c0668628863f068c221431d8cce076a188c4c906210c4e1f583d917350c460b889f0861300a44fa430787da0b5e035882c815f02bc16b410183d6040212fc25f0b610c1600d85608553071c1be82a885b30b6434382c08603042c0e542ff814e1602157c0010f7101863ac8135091a207c07883af00c1032e2a688d7055e000c24687bf01e21602016c02d0195057e016815e829b00b40a64141805a0502040c02d0101097e016825e85f700b44694091805a0242179c02d06810bc6016866485df00b446342e9805a11320d5c02d03550b7e016864085b700b446242d7805a2522158c02d05610b560168b26840f00b410342cd805a17f2165c02d0d050b260168696858f00b430142c3805a1862034c02d00d10b060168692856b00b42ff4039805a00e2157c5950b2e0b9c2aa848d0b661102062c0ff018906e60dc81a313210aa60f1839e854715e40c68aa6810309cc04040918ada02420f8c1df03e104de239813681c700a407141d589820752096c569025901ce1348072853310342f74293881a0fc212ac40d06dd08ce206840a84331034204420f88360b02106c3d5058107ce1e982c083d30f4416041d388320b020e2c367058106461b282c0831b1004160414f882a0b0209fc3dd058104f61f282c0825f0f8c160412786be0b02081c5e5058103f61f082c081d3053c16040e187ce0b0206ac5ed058102b61ef82c0814f17a4160409d8bc60b02012c5df0bd60092044c17f043900b63b0881b000600044404027814e29c2012c02d00060b040358773004a009c59d81e30395009e16080270059010e1be80a1014e0844178402780062472012c02d00d6000c012826b0f92200a012c089005a000c00d806b05821dcc0a380fd10ca009445c8043092222ec05688af05c226a406a84db0a5a2e6c185831106fe06841cb83d9078a009c062809d121903561708b8f107211242aa855d085202ac5748191001a020c14580c1013e037c1278255038a0a22056c02d000603f4432801b004a22e402188bb015a1fdc25c84c7099200b400188b905821dcc0a3874b110201ac10a80e10cf22bb447d801903be0a3446380df00fe03543cb80b3127a18ec46c40e1805a000c3b988c90de60382056c02d000603f4432801b004a22e402180ad117503860cf80e8815b00b400187f70aa600b400180730f7200b4001877311b202cc3cb80e1005a000c03582c10ee6051c10c830f01be0a2c307801705522f6c3644025805a000c03580fd10ca02241608773028e21443a588810a3a17bc08588af024e080c0fd87f7042a040c012816101d6067c083816d0bfe272414b81f2804b0854237841f0cc2233c46d867b086e2bc400c802502da186401c85f5139202b4316410383f6080c0a384bf096a148c1f68797016613fc46c82970cc62a8431e86b112ee040a093c147057a19e446483ed0f2e02cc46c87f6821716d415a82e1091620e41f683e907ae1fea07ec2c1005a000c33340e9805a000c3b981610f7201ac428874b11020c24594875d02ea05a411688af092628bc05982a305ce0f643cb4089805a000c16087730112072a073c3b3027903563b984b3099212f43dc88b9002e09f4307820f06360032044c003027d00b6016802b0a3a17bc0748759030a0b04093812e80932e4440c40338542042a016c033058203a401680df07da0122037c3b30eb101263be87590166085c416822d0cb601942c887dd01ce0a84410837d0acd00b607483ed005a03a43be804907ae0512016c0e9005a1e7c1f6877d00931d6416080b3006600ac0748135104a05c426083b30466208433088db077a2bc45188b3a805b03a413f83ed005900ce074804904ea00ca024c0e907da0122032c57501ce2082024c79f04ae03a43bd802d07ae0352016c59901d20fa41eb85110e02012417281d3005a0194037806d0112089411186e481130abc126404981d20b0441683d707d214443ac877d016600ac04480fd120e01241de83b3103220841be8575072e10bc1718293044a20c409981e9126d03f64a787dc81131c042cc81691366022419c806505ae001c1cb855f01f90456106820900ed032e2c589c7031a0a6408a80ca8583208c160876884c7098c46641d18386074448580108583000c00088a6856b134c4d342b3892e25c2082c8290ede000c00088b8802300440d8801701f900d60598104800b001401a42ad800a163a154c0050a050a96002831e853b00141604293800a0b1a148c00505990a1e00282ca8507001443a4077800a01da13dc4b30aa62362137c1a303921112133c0b304f2) (q (ReplayFast.packedGroup 6 0x1d9208cc18d003104062c2880e80f3131403c40e583aa0aba06bc3d9004900b610a828d04c600b417986fc812f083401240679626208202ac05500b300243b740558ee213140ff875b0e1606ec08086790dae2be415e811900aa1bf4483865501ca07ac06b861300ce025c18b82b503c2079c02c83530a51019e02a86fd120e03943ad870b03d6035c34e86430dee1a9432a81ff020219e457c82bd02321b5c262838900ce052c15a880103c203741c681bf065207c2033c0550dfa241c072875b0e1607ac06b864f0caa07fc0808679057a1b5c2628067010a01f40e081bf02d612840d6804b80961d52080c8c90201047608a817d01c1042e001801881fb05f416940fb86fa2e92073c0a70461021e0908086811712cc262833d172d022607e881c80d700240824039800620641d88340803f022c12a401985ae1f6400f88bb13fa006423680091172006c3fb88510e9616043b9882d05320224076401f803211b42d2801f03b62afa00fc66700322194236882d0b4a002445c806b003e22bc2378038803f01ac0858abe8033047441680fb1122039c00f80190073061445d8773063a21940e389f8803f22ec3ec826b0281006607388bb0ee6047407d8891003222bc2468301157d00663fb80fb112204743b98009117220b40c580e71176051c3ec821500521d2c20f817511b2196c33088cf0d86236c33d8aed062e23ec00c82c7077a0ecc34686d3007e115422882350a3e0b04316801f007105d63ec80b302830fb401240e78ee6047441680090b4a0a64073411d81f622440ba819117a2072c012874b10a21fdc00488b90fb227f40448772810319ec37b8465165e050414b80808113047427f88cf052e0a5433d8088839703ec07e8890832303ec448801b0b02197400e8ba30ee505d605688ba81f71dcc022882c808309a402040ef95b60ad2020c275008103b607e802481bb15242a088f881ab03bc29381dd03be0e9a04cc37d0421009e2ba837d066e241448b826501ba0f1401340258e9e1df400080030f2d002628e82bb01aa00ac001874b10a21dcc0a380090f2e124c0cb87f704d602cc08e8663119e18f433d86f7004a22ec15e82b9127a01fc1034009857603b41a380d50a3a00ac00183070ee601ac0cb8803001219e446487f701d623640b480ab0306072a004c19701aa1474015800305760c1c4018773117623ec1458147057a03b41a3848510a21d2c03588d50fee006414680df0012026407d81430aaa2b2c148400983fa07e410388f7001103b606a851d00560aec001830711761dcc0a3806b10a21d2c0cb87f7100605d433c88fb057a0a2c14681f701da037c0fe8143002e0c4c40b8191051200320bac8c902c205d2076c297052a085417780ed040d05d646486f302ea08ea138c6330585035606a851d092600ac0018abe847716ac5dc8220801309c40044025804a2afa069c0d30475097e174825e82f7096410b80290b161b8207dc17b01f50cbe0598bc885471dc4022888e802b1d7c02288568017005400541f397aa0a8c0f98a54864b1f743f480450ea90c6e3b8807b0e9d0c562458608802712f4592400b8026002c00642eb8b3a242a006c00d0dd10b961a2882485b70dcc29042af888e0aba0e8c1d1055d004600882ae822b0454157423d847a0aba07dc0fb055d04a609482ae85a71a44157429d8c1e0aba03ac075055d04ce09982ae85130c6c157409981320aba13fc2e5055d06ee0dd883284fb26bc1574017802e0aba13dc2eb055d09ce5ef82ae84530f0415742098e020aba0f6c29d055d017602e82ae83cb082415741b383660aba0ebc4d7055d075626a82ae80bf017c15741b183620aba031c063055d073e27582ae839b075c157419189a20aba0bfc27f055d05f60be82ae82ef05dc157414384fa0aba081c1bb051103be0f281e7074d03860e682ae81b31d6400180a70ea62afc236817f0eae085c12c81430ed6040c3b7870b0eb6038405680d90e9e1d9424c880113ee198c33088f511b608a4077838d05a6125c3af40ef8a8a0e2c1bb8375065e03ba0bfc17f055e029c52084d701b105fe0bf80ad0ec905fe3ac8003014e05fc3af8497157d05fe3a98759014e040c3b783ad0ece2acc246876b03aa1b0448380730ea9050e3ac812f800607b43b9410382061dcc00187588207050c05680d90eca040c4ce8767032204ba0a1c0ad0eca03640818767092a04be1d6875e81b307cc097815480f71d6406c807b0ede000c192877281b31d643b2814300061dcc139870b0eb60c9416d87550ede20045ab8b5d052a2f2446782970cf2022637b814080f71d6404481ff055e05fc001877304e603643af82e105b6060c03d8755015609ea06cc759011207fc157848d02fe01d44d7815500061dcc18a830306fe12343ac800300360ec43aa87671446073c00780df034626d415285608113050c001801b04e60af41aa86790cfe1d9437986b10b62036425982af00f60224170800f0ebe0d5c20983b107ea24143b3435584e6050c15e86790de6264c5778196869f09cc385875b097a16c437e875303021d521a4c595094616e21a3c8af000620920bdc17b055d0ab65d2855f07020dfc19d82ac833b197c0ce4345808a1daa12fc2710b56162412f43438ece011444243418aea006c0018820867b05fc15743398946) (ReplayFast.packedGroup 6 0x59412682530256029448683cf02ad023601b814100f501be037806480f301940bd875880cb00dc056807a809b070c0de82ff0eb2282c01b807b008e017404c82a902620f5c0ab4047806e01ec3ac8a59003a208400d89db0099010601b802b008e010435382150fb9011e03287dd14b200dc03d87590056282c10a8079008e08ba03cc41f08de196c33086c311b6278421d82f5059e0cda032c75900f2051419887f900ca160424b887e80f300dc1eb807a803f007c0338825083e00ac237825b08a20bd4510875902f6160403c80e91446282a03cc17b006e01ec1eb8a59076620841be8ad7074a04c40ab401f806e01ec00f8067104a1efc3ac806f10420d041be8ab300561b1435c8b8b0d96241c01b807b001202cc075882b07d214443678a590b6a1584109822d04c21fe413f81b303ca051c258401f80ce209420f802b08de00dc03d800902d200c400f82cf00f20bd412d88e708a101e6004803700f600c400f8335071e02342ba8ad715660e94511813100f203a2046c06f104101e60ab8a58803f0e5c1be81a1061a0c2c510801e80cf00dc03d813505c2122c0318067171e254c0188397078e0cec0744067806e01ec09a882b09160b8455d80ab00621efc22487ff096600862d886fd120e0082031c48b006e01ec17081e900c60c2c0d080fb027e00c452a84270889018e01b807b03d2122c170812714aa109c4a980311666074c4e9406189ea0492027c0110dc900de0ba8037092e018441287bf0eb21f7405b8215014e01e4065806701ee013c0bb817d0dc9013e07a811501f203dc0a5804f00c60044372805f01fa01dc01281c50119018e07c814b0b42092452a806301c1013e027805103321b940f68011044615540b340cb8196040c2c040cb8f7e0e240788bd1020220aa03cc7bf005605c4117866111b62e2c0738231105601e45e840a78f7e02dc3fc80a7083a107c0e180e7046220ac5e888f30066196a053c7f90f7e085405b83890056029c078882b128612f406e80e2814f160455f83410b220a8416d40678eb227040a587bf0fba085424b8061104a00a41c4802b0aea2acc0788bd11056019c11e80a70abe0e141c182870266094452a40a783c6053c1cf4067897a161420f806717d61bc42d340678abe0dc42ab824f0c3e0a2c3818a5e80c31efc2468179006e018412b80670ffe06ec0ba8075014e0b7404b8a54814f112404b812880cf029c06540618f7e019c030882a80cf062c515806683171efc3ac86fd120e1d043ee4067806e123400d8bd113a62acc033417b87660d020bcc33d00561efc030882b098a06ec0b487590aa626ea0bac9470eb1040e1d7834081ff03fc08140e981fe0a4a012c0e9004904f609e8024821b0434012405f80be0092084c1090049030e0618024821f043c01240c181820092031c0630049056e1f5802481f303e401240f581ea009207bc0f7004905662dd829882af16ec11941478b76069a00cc5db0031050e2e88018825f175400c41258ba6006204ec09d0031048e0ec801882430aac00c411b8bba0062088c59b0031042e2bc8018820b167c00c40eb84f20cba065c0cb03e5010e11181d0800f001c02140e58aea0992069c56f01a500e601c801a817b0afc16c40bb88ea0cca05cc27706210196032801a8023088c00840478002011a054c06d01d501f621380e480f7048440f405d8246206202ac06d01d6233c33d84650dee19843298215000207fc19f81c10a5e0a5c03e825f05bd012e05d806d096e233c30582bf0101005e46486f3045616c40b48146801b000405c8019001a027414d400d800204143b880090ede0154006804b01bd003624680170242000405c8019020a0c6c00d859f001a18a4214832b0726252a006c001017200642cf80090ede04143b88055098a07fc00b81210636006c03688d5001a10a4195822302f22ea44f282eb06fa1d7c17382fd06ae086c23989e8801b000405c8105002e048418d801b001a05341128247015101560008105002e048418d848d067a01d413e83d902a9005e00081050ee201ec004876f0eb61c2c219806d00aa005c06f895b042e162c0ce80830de21bf405e80b10cde1a042f88aad062e05640ad8241048a05ec14782710c71005e000810500aa0cf43b883890172006418d875b0e1610cc03680290286005c14582ab05060c9408a805d042a073425985b10de21bf44708907047207ac46c80eb02ae02f42f84017800202e400c81050636015400b8143067a123403a86fb0dd209ec0aa861d0aba0c5429e40ef88ca03ba082c001025d01c60018019015a000408d876707620acc3af40018006000400c406d821601b4135802504da09641348257041601c40eb81cf07b6002a038c5dd0b7101b6135802504d2250c00b826d04ae0a8c1c48105053a1bac02f834d036605d4038806d01ea092c0888283024905d6134894304da0a8c1c4826b069a06cc0128257002e0a74375805f0239041606180c10dd500f60908197000600640228571007a19e44648073076e0154172875f0bba274a01ec197020a0a3401e410580120cfc082403d8012041414580030032037c2cf8197042a04840ff8aef004a00f42ee82f905022f541ed8349001500f60908197008a015201dc03b007a0c2438d414b828600920a3c4b3063d048600180190002))) (q (ReplayFast.packedGroup 6 0x4441284bd066a295406b87ff000e16c2008c005006e01ec173800f0386068c3df82ed003e20ac1e480d712160a943fc808301661d62002c00f03861efc00f803700f60c8c0d28027000a0bb4170838f0ac2004c12b894303760042009c213001e07243df801f1056005c009812309460062009c6690fba206400781ef03920694191831903861efc00f882b006e205439181a9035e0bf40c3816306121b94063808f044a0e8c3fc814f033a020c0748169004601d41de816b017d001e00f882b0f7e1bf4483875904ce1f72002c825059e009c00781a503861efc00f882b006e01ec015838f0ac2001c12b8089128606ec02182250366001437282e3005e2064070815103ee02ec36b86b90de6004a003c03700f6003c0d281c3004e0e3c2b0802b003e20ac41287bf0012001c11182250fba1b941718819030a00cc3ac815916aa03b437e890704cd00ce00780410309001e015801f1056209425e800f034a1fe42c585af0de223840198123001e070c3df803700f606f412e87590fba06bc1138187000e27341844033801e070c0194027801e06940e1801f10561efc01585830b42129c08887f91286085c013882513c61bc4019c1bd00661f72013c01f1056003c3df8019843a05a4322400f803e20ac01b807b005600fc412804f0072009c00c85570b0604445d28a2b1032003c378891114fe0fd456b8138804f00e401f8825006e01ec013839715760dfc52a833b15c1009e01f8825006e01ec17082e71032003c0f483c515ae2e4200cc759007e209421383230072013c00f882b0f7e00a401b807b00562054391848d0fba085401a858100a2014c37886fd0df22384483869911b208ac05a8169030601d42218819001e05ac2518473026e035410082d50122044c14f828b054e1fe400c8bd1004e0862029c02b003e20ac01f8825084e1234028804f0b61014625984c5067a110a01ac48d003601440458034807302ac027803f104a007c41587bf005612343ee88d9119e1bdc01c801b0116266a01cc03700f6015c01f88250eb2018c40c800f00720dfc494805280af00e402e803f104a00dc03d806701ad013606080c30dc900e601b807b006202ac01f882500ae109c03280c101861b9403789e505c20e4c01c804d009e00fc412801f10561efc27784b30fba2f642d4406f806e01ec01f882500ae109c01889e5006e01ec03280c1072600fc41280631032003c3ac80e500a5019601f882500ae109c01b807b00620194176839300de123403a406f807e2094213803700f600c400f882b005603fc06280a1013e123422187dd094e057418281490ff1019601f89e51049015e01b807b007e209452a82e700ae00fc412803700f604fc3ac806710fd015e01b807b006200fc41280c101861b9421489e4809f00fc41287bf003e00dc03d87ff128606ec02b80c101861b94114804e80af007c3df81bb12861ffc12b803f104a00dc03d805101ae00440ad8a54802301f42d08011029a243a028c551174a00e4076404f8446011c2d08152809b007c41585830b160cac3fc403f803e20ac3df803700f600ac004846f083e12f402684970eb21f7405c8065157e2f4401f86fd0dee1be448386bb0d32099c57b843702d20b3c027832706a6014429581a103ee0df41cb80d7021a043c52a827309520732027c02b003e20ac25e841f0f7e11bc01f86f70d7610dc1678af702da013401b807b0fba08543ac86fd120e067c13383030e461a140b082571286056c027403f80ca013424b8037157e2f443ee802b003e20ac3ac8303097a107c23787bf005220543918263033601e42a0858700de23843618057007e11540c4807f15ee10dc0b980bc80ff0b240db8637042a1b0446d890704ce067c17d80c901360ea408f80f280af00ac40a8009006e007c41587bf009a125c3ac87dd00ca2afc5e884bd04c6066c03c808709fa1fe410a846f0172107c1938353165e095c3ff804f059e10dc36086bf0d76241c19686d9033e14ac03f8057040a185432c404f80ca04140268497006e01ec55f8bd1005611bc3df801f105602e4004805103420df41cb80d70182030c027406f803e20ac03c8587006e01ec015804d092e12f43df82630ff2019455f8bd103361f7410a846f01721d64181841f0012196c35b86d500de099c57b8437064e0d4c0a58169059e14ac0fb805103420df41cb80d7021a082407040878b0e085418184bd083e11bc04386d5147e01ba043c303097a107c23780290d86114417a803f064e0d4c29286d70d7210dc1678051861a0c2c0288254807f088434583b3007d01e6015801f105612f42d3406f8cb61adc0cf80bd086d0196015846f0f7e007c41580b90fba12f420f87230b0a019427d86f10df21b0c4888699117e29fc0438a5e80cb007c1b6882a809b003c40c8433006e01ec08b8758808301043ac4047829606c400880f904a501061de8bd0803f011c0158065009a1efc01b807b026a209402081710fba01e404c806f104202941be801f011a05fc3fc40a58aae166404687f8813301e401b807b026a01945238497103208fc5c8401f80f2013401b807b026a011c41287dd005601bc410837d011a1fe400f800f047d023627d812d0e121c1c3368625086a141200fc07900de2084026803700f604d40238065005613ec046801f0aba) (q (ReplayFast.packedGroup 5 0x260078005069e003c0cb8005000e01b425e89f102d2005c1c4875b0e16005406f80cd00121d5400c875f00b61bf4340831701de041c04786e900be087a00cc35700da12f44f8816d005208544f481fb0406006c00c86f10dfa1be44708681120e1a6456d80ef045a149416180690c8e041c0da86d1012a063c16082f1083e0b4406d85890595006e10181fb00da12f40cd8b2f04761c8410382cb0562041c09d80cf061d006636086bb0d021bdc56d819b165e0ac200bc4bd032e01b403d85b10df21a644cf86f70d760b1437e89070d0227c40f5870b020e03bc3aa401593e205cc0b68029042e162c13186f10dfa19bc3408907155a0c5c11680bf012a024c0d54007800a001c009c0010ea9001e0038013013a0072009c197000e0014007802900da000410a80190eb61c2c02c8767013a006c4ed84bd030a1d7c20f846f05ee27c40b680ed0102060446786bb0d8e1bf4116816f01462cc40574007800a003c009819700da01ec022801900b212f404e870b0eb604643aa802d0096037c0828017000e009400f84f5041e025c09e801506a205541a58122802702741a1807b008a1d54385875b0032016400d84bd032e01b4016804b01be0414009401f804a0c8200bc119021604140038017025d006606c877080130414004401783ea048403b4013842a01b41b9801302da05cc00b865b119e238437b80d316622cbc58f82cd05f618d405880d10c35005e0b9816d097a085403681eb020e057c37886fd0df22384340869901a6119415a8203057a0adc042828b00c1004e25e806d0aa602a2008c1410079003e41280010ed500261118046800f04640858142800b0014007803700f6001c018826f104a00ac00f882b097a02ac00880210f7d001e004803700f600141cb837d05fa0dfc55d800f0386006409f8a55002e00ac00f882b00260044003805a8033002402e4017904a072419c8236802700dc03d8005072e03b4004837d00910046002800f0f7e007c01b807b04ae1ffc4a181bb00221ccc1cb80d70086056c2af814d0412004a008c01f0f7e250c3ff8257006e01ec06180c10dca056c06b8109178a2952004c005001e1efc00f803700f60024118801104ae02243ff8943037605640ad80d7041204140218017009a0e5a00bc1050abe0534009c253049a017c095811c802300dc03d800f000a070c00887331576004c41281b904de0ab425181950485004e01b807b000a00441cb837d1042007c41587bf005612f42d886fd120e1d643ee8267076603b2008c03700f6003c002801f10561efc01580ab006209bc41284bd0041001600287bf003e20ac01b807b0056) (ReplayFast.packedGroup 3 0x140cb800d0002000c0024001800a002c0048007001e065c000817100b207fc0098193126602a2005c00500160024003800100221d52005c0050016000402c400b800a00240cb80010eaa003c0b8800500021304039865b0cc2238446d803b087a01543b84009800a001c004807100f6011408d83b707561d7c142834280130014000877100d60014003800f032e002423a846f0ebe005403d834f032e1d54385875b00da00a425e80d702b616c400586f10dfa069409188e10d02241c121831701de02a446c8187036a041a00ac70b0eb61d5403684bd0b621bf448381eb0d020c5c054810701dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313457 : (runProg 6 (evenMask 217) (s2313457,get4 s2313457 0) p2313457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h60 h64 h84 h92 h110 h122 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313457 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1198,Z2414,Z3327⟩,⟨⟨(R u7 Z340 7),Z4130,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1536,(R u124 (R u84 Z2682 84) 124),Z3619⟩,⟨Z673,Z1817,Z2824,Z3881⟩,⟨(R u84 Z906 84),(R u121 Z2100 121),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z3967⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4071 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1251 57),(R u57 Z2493 57),Z3390⟩,⟨⟨(R u65 Z421 65),Z4148,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1566,(R u37 Z2716 37),Z3707⟩,⟨(R u7 Z725 7),(R u101 Z1899 101),Z2866,Z3908⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z2218 u108 108),(R u121 Z3149 121),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1469,(R Z2588 u122 122),Z3469⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),Z2766,Z3783⟩,⟨Z772,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57),Z3929⟩,⟨Z1102,Z2276,(R Z3234 u64 64),(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z292,Z4110,Z292,Z292⟩,Z1506,Z2641,Z3568⟩,⟨(R u44 Z550 44),Z1752,Z2794,Z3833⟩,⟨(R u65 Z847 65),Z2051,(R (R u121 Z2945 121) u122 122),(R Z3949 u76 76)⟩,⟨(R u7 Z1143 7),(R u110 Z2368 110),(R u124 Z3295 124),(R Z4037 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1209 84),Z2430,Z3335⟩,⟨⟨(R u71 Z363 71),Z4134,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1552 u90 90) u96 96),(R u84 Z2686 84),Z3644⟩,⟨(R u110 Z685 110),Z1848,Z2834,Z3886⟩,⟨Z932,Z2117,(R u57 Z3111 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4075 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1305,(R u121 Z2523 121),Z3424⟩,⟨⟨Z436,Z4153,Z436,Z436⟩,Z1594,(R u101 Z2736 101),Z3715⟩,⟨(R u71 Z742 71),(R u37 Z1912 37),(R Z2883 u64 64),Z3915⟩,⟨(R u84 Z1019 84),Z2222,(R (R Z3180 u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1493,(R Z2593 u122 122),Z3503⟩,⟨Z496,(R u101 (R u65 Z1698 65) 101),Z2771,Z3789⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57),Z3936⟩,⟨Z1120,(R u110 (R u101 Z2310 101) 110),Z3239,(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1511,Z2645,Z3574⟩,⟨(R u44 Z559 44),Z1756,Z2798,Z3854⟩,⟨Z864,Z2056,(R u57 Z3012 57),(R Z3953 u76 76)⟩,⟨(R u71 Z1163 71),(R u110 Z2372 110),(R u124 Z3302 124),(R Z4041 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1227 84),(R u44 Z2442 44),Z3351⟩,⟨⟨(R u1 Z389 1),Z4139,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1556,(R u124 Z2690 124),Z3663⟩,⟨Z699,(R Z1870 u108 108),Z2845,Z3898⟩,⟨(R u84 Z947 84),(R u110 Z2150 110),(R u57 Z3118 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1313 u58 58),Z2537,Z3439⟩,⟨⟨Z450,Z4158,Z450,Z450⟩,Z1608,Z2748,Z3762⟩,⟨(R u71 Z749 71),(R u110 (R u101 Z1933 101) 110),Z2907,Z3921⟩,⟨Z1054,(R u44 Z2228 44),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4011⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4101,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1497,Z2615,Z3524⟩,⟨Z509,Z1724,Z2783,Z3824⟩,⟨(R (R Z807 u76 76) u96 96),Z2011,(R u121 Z2937 121),(R Z3941 u76 76)⟩,⟨Z1125,(R u110 Z2356 110),Z3258,(R Z4028 u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4119,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1515,Z2650,Z3593⟩,⟨(R Z621 u5 5),Z1761,Z2803,Z3873⟩,⟨Z882,Z2064,(R u124 (R u121 Z3026 121) 124),(R Z3958 u76 76)⟩,⟨(R u71 Z1172 71),(R u110 Z2379 110),Z3317,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4067 u96 96),Z35,Z35⟩,(R u57 Z1244 57),(R u110 Z2475 110),Z3384⟩,⟨⟨(R u1 Z402 1),Z4143,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1560,Z2700,Z3677⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),Z2857,(R Z3904 u90 90)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2170,(R u121 Z3138 121),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1363 u28 28),(R Z2563 u58 58),Z3452⟩,⟨⟨Z457,Z4164,Z457,Z457⟩,(R (R Z1629 u28 28) u64 64),Z2758,Z3776⟩,⟨Z764,(R u101 Z1938 101),(R u57 Z2919 57),Z3925⟩,⟨(R Z1072 u69 69),(R u44 Z2236 44),(R Z3206 u122 122),Z4016⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4106,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1501,Z2632,Z3550⟩,⟨(R (R Z540 u76 76) u91 91),Z1734,Z2790,Z3828⟩,⟨(R u1 Z817 1),Z2030,(R u121 Z2941 121),(R (R Z3945 u76 76) u96 96)⟩,⟨Z1129,(R u110 Z2362 110),Z3262,(R Z4033 u90 90)⟩⟩,⟨⟨⟨Z334,Z4124,Z334,Z334⟩,Z1519,Z2676,Z3615⟩,⟨Z635,Z1787,Z2808,Z3877⟩,⟨(R u84 Z894 84),(R u57 Z2076 57),(R u121 Z3037 121),(R Z3963 u91 91)⟩,⟨Z1184,Z2388,Z3322,(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1202,Z2418,Z3328⟩,⟨⟨(R u7 Z342 7),Z4131,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1546,(R u84 Z2683 84),Z3620⟩,⟨(R Z675 u46 46),Z1818,Z2829,Z3882⟩,⟨Z909,(R u121 Z2102 121),Z3105,Z3968⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4072 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1279 121),(R u57 Z2499 57),Z3401⟩,⟨⟨(R u65 Z422 65),Z4149,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1568,(R u101 Z2729 101),Z3708⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),Z2875,(R Z3909 u96 96)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z2219 u108 108),(R u121 Z3150 121),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1470,(R Z2589 u122 122),Z3471⟩,⟨Z484,(R u37 (R u1 Z1677 1) 37),Z2767,Z3784⟩,⟨Z774,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57),Z3931⟩,⟨Z1104,(R u37 Z2291 37),(R Z3235 u64 64),(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z293,Z4112,Z293,Z293⟩,Z1507,Z2642,Z3569⟩,⟨Z551,Z1753,Z2795,Z3835⟩,⟨(R u65 Z851 65),Z2053,Z2999,(R Z3950 u76 76)⟩,⟨(R u7 Z1145 7),(R u110 Z2369 110),(R u124 Z3296 124),(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1215 84),Z2432,Z3337⟩,⟨⟨(R u71 Z367 71),Z4135,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1553,(R u124 Z2687 124),Z3645⟩,⟨(R u110 Z687 110),(R Z1865 u108 108),Z2837,(R Z3895 u76 76)⟩,⟨Z935,(R u44 Z2119 44),(R u57 Z3112 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4077 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2525 121),Z3427⟩,⟨⟨Z440,Z4154,Z440,Z440⟩,Z1595,(R u101 Z2738 101),Z3726⟩,⟨(R u71 Z745 71),(R u37 Z1915 37),(R Z2885 u64 64),Z3916⟩,⟨(R Z1046 u5 5),(R u44 Z2224 44),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4096,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1494,Z2594,Z3505⟩,⟨Z499,(R u101 (R u65 Z1703 65) 101),Z2773,Z3792⟩,⟨Z780,(R u101 (R u71 Z1997 71) 101),(R (R u57 Z2929 57) u58 58),Z3937⟩,⟨Z1121,(R u110 (R u101 Z2311 101) 110),Z3240,(R Z4025 u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1512,Z2646,Z3575⟩,⟨(R u44 Z561 44),Z1757,Z2799,Z3861⟩,⟨Z869,Z2057,(R u57 Z3013 57),(R Z3954 u76 76)⟩,⟨(R u71 Z1165 71),(R u110 Z2373 110),Z3304,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R (R Z2459 u46 46) u64 64),Z3375⟩,⟨⟨(R u1 Z392 1),Z4140,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1557,(R u124 (R u84 Z2691 84) 124),Z3665⟩,⟨Z705,(R u37 Z1875 37),Z2847,Z3901⟩,⟨(R u84 Z950 84),Z2152,(R u121 Z3132 121),Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1314 u28 28) u58 58),Z2541,Z3443⟩,⟨⟨Z452,Z4160,Z452,Z452⟩,Z1614,Z2753,Z3763⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),Z2908,Z3922⟩,⟨Z1058,(R u44 Z2230 44),(R u110 Z3192 110),Z4012⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,Z1498,Z2616,Z3531⟩,⟨Z512,Z1726,Z2784,Z3825⟩,⟨(R (R Z810 u76 76) u96 96),Z2025,(R u121 Z2938 121),(R (R Z3942 u76 76) u90 90)⟩,⟨Z1126,(R u110 Z2358 110),Z3259,(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4120,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1516,Z2653,Z3596⟩,⟨(R Z623 u5 5),Z1763,Z2804,Z3874⟩,⟨Z884,(R u57 Z2067 57),(R u124 (R u121 Z3027 121) 124),(R Z3959 u76 76)⟩,⟨(R u71 Z1174 71),(R u110 Z2380 110),Z3318,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4068 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1245 57),(R Z2486 u108 108),Z3385⟩,⟨⟨Z410,Z4145,Z410,Z410⟩,Z1562,(R u37 Z2710 37),Z3689⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),Z2858,(R Z3905 u91 91)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u44 Z2179 44),(R u121 Z3142 121),(R Z4000 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1364 u28 28),(R Z2565 u58 58),Z3454⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R (R Z1631 u28 28) u64 64),Z2762,Z3778⟩,⟨Z768,(R u110 (R u101 Z1939 101) 110),(R u57 Z2920 57),Z3926⟩,⟨Z1076,(R u44 Z2238 44),Z3211,(R (R Z4017 u90 90) u91 91)⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,Z1502,Z2633,Z3563⟩,⟨(R (R Z544 u76 76) u91 91),Z1749,Z2791,Z3829⟩,⟨(R u1 Z821 1),Z2031,(R u121 Z2942 121),(R Z3946 u76 76)⟩,⟨(R u7 Z1132 7),(R u110 Z2365 110),Z3263,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4125,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1520,(R u84 Z2677 84),Z3616⟩,⟨Z644,Z1799,Z2811,Z3878⟩,⟨Z897,(R u57 Z2080 57),(R u121 Z3039 121),Z3964⟩,⟨Z1191,Z2392,Z3323,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1203 u20 20),Z2420,Z3331⟩,⟨⟨(R u7 Z343 7),Z4132,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1548 u90 90) u96 96),(R u124 Z2684 124),Z3632⟩,⟨(R Z678 u46 46),Z1830,Z2832,Z3883⟩,⟨(R Z915 u90 90),(R u121 Z2106 121),(R u57 Z3106 57),Z3969⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4073 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1280 121),(R u121 Z2516 121),Z3407⟩,⟨⟨(R u65 Z424 65),Z4151,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1569,(R u101 Z2732 101),Z3710⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),(R Z3910 u96 96)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z2220 u108 108),Z3158,Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1472,(R Z2591 u122 122),Z3488⟩,⟨(R (R Z487 u76 76) u90 90),(R u37 (R u1 Z1678 1) 37),Z2768,Z3786⟩,⟨Z775,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57),Z3932⟩,⟨Z1107,(R u110 (R u101 Z2304 101) 110),(R Z3236 u64 64),(R Z4022 u90 90)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4113,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1509,Z2643,Z3570⟩,⟨(R u44 Z553 44),Z1754,Z2796,Z3837⟩,⟨(R u65 Z856 65),Z2054,(R u57 Z3010 57),(R Z3951 u76 76)⟩,⟨(R u7 Z1148 7),(R u110 Z2370 110),Z3298,(R Z4039 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1220 84),Z2435,Z3339⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,Z1554,(R u124 (R u84 Z2688 84) 124),Z3651⟩,⟨(R u110 Z696 110),(R Z1868 u108 108),Z2841,(R Z3896 u76 76)⟩,⟨(R Z938 u20 20),(R (R Z2142 u46 46) u58 58),(R u57 Z3116 57),Z3973⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4078 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2529 121),Z3433⟩,⟨⟨Z443,Z4156,Z443,Z443⟩,(R (R Z1600 u91 91) u96 96),(R u101 Z2742 101),Z3756⟩,⟨(R u71 Z746 71),(R Z1931 u46 46),Z2899,Z3918⟩,⟨(R Z1049 u5 5),(R u44 Z2225 44),(R (R Z3182 u46 46) u64 64),Z4009⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4099,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1495,Z2601,Z3519⟩,⟨Z503,(R u101 (R u65 Z1704 65) 101),Z2780,Z3820⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121),Z3938⟩,⟨Z1123,(R u101 Z2313 101),Z3245,(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1513,Z2647,Z3579⟩,⟨(R Z567 u28 28),Z1758,Z2800,Z3866⟩,⟨Z873,Z2058,(R u57 Z3014 57),(R Z3955 u76 76)⟩,⟨(R u71 Z1169 71),(R u110 Z2374 110),(R u124 Z3307 124),(R Z4043 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4065 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1239 57),(R u110 Z2464 110),Z3378⟩,⟨⟨(R u1 Z396 1),Z4141,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1558,(R u84 Z2692 84),Z3666⟩,⟨(R u7 Z707 7),(R u37 (R Z1888 u5 5) 37),Z2855,Z3902⟩,⟨(R u92 (R u84 Z998 84) 92),(R u110 Z2161 110),(R u121 Z3136 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1358,Z2560,Z3446⟩,⟨⟨Z454,Z4161,Z454,Z454⟩,(R Z1627 u28 28),Z2754,Z3764⟩,⟨Z758,(R u110 (R u101 Z1936 101) 110),Z2910,Z3923⟩,⟨Z1060,(R u44 Z2232 44),(R u110 Z3198 110),Z4013⟩⟩,⟨⟨⟨Z261,Z4103,Z261,Z261⟩,Z1499,Z2618,Z3534⟩,⟨Z515,Z1728,Z2786,Z3826⟩,⟨Z811,Z2027,(R u121 Z2939 121),(R (R Z3943 u76 76) u91 91)⟩,⟨Z1127,(R u110 Z2359 110),Z3260,(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4121,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1517,Z2659,Z3613⟩,⟨Z628,Z1765,Z2806,Z3875⟩,⟨(R Z887 u20 20),(R u57 Z2070 57),(R u124 (R u121 Z3028 121) 124),Z3961⟩,⟨(R u71 Z1175 71),Z2382,Z3319,(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4069 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1248 57),Z2488,Z3386⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1563,(R u37 Z2712 37),Z3691⟩,⟨(R u7 Z716 7),(R u101 Z1896 101),Z2859,(R Z3906 u91 91)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2183,(R u121 Z3143 121),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1365 u28 28),(R Z2566 u58 58),Z3456⟩,⟨Z460,(R (R Z1632 u28 28) u64 64),Z2764,Z3780⟩,⟨Z770,(R u101 Z1941 101),(R u57 Z2922 57),Z3927⟩,⟨Z1098,(R u44 Z2241 44),(R Z3232 u64 64),(R Z4018 u90 90)⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,Z1503,Z2636,Z3564⟩,⟨Z547,Z1750,Z2792,Z3830⟩,⟨(R u1 Z823 1),Z2033,(R u121 Z2943 121),(R Z3947 u76 76)⟩,⟨(R u7 Z1135 7),(R u110 Z2366 110),(R u124 Z3291 124),(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4128,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1534,(R u124 Z2678 124),Z3617⟩,⟨(R Z647 u69 69),Z1813,Z2813,Z3879⟩,⟨(R u84 Z902 84),(R u121 Z2093 121),(R u124 (R u92 Z3085 92) 124),(R Z3965 u96 96)⟩,⟨Z1196,Z2404,Z3324,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1205 u20 20),Z2427,Z3333⟩,⟨⟨(R u7 Z344 7),Z4133,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1549 u90 90) u96 96),Z2685,Z3635⟩,⟨(R u110 Z682 110),Z1831,Z2833,Z3884⟩,⟨Z917,Z2112,(R u57 Z3110 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4074 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1282 u90 90) u91 91),(R u121 Z2519 121),Z3412⟩,⟨⟨(R u65 Z427 65),Z4152,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1572,(R u101 Z2734 101),Z3713⟩,⟨(R u71 Z740 71),Z1905,(R Z2881 u64 64),Z3914⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z2221 u108 108),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1487,(R Z2592 u122 122),Z3501⟩,⟨Z493,(R u101 (R u65 Z1692 65) 101),Z2770,Z3787⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57),Z3935⟩,⟨Z1113,(R u110 (R u101 Z2307 101) 110),Z3237,(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1510,Z2644,Z3572⟩,⟨Z557,Z1755,Z2797,Z3841⟩,⟨Z859,Z2055,(R u57 Z3011 57),(R Z3952 u76 76)⟩,⟨(R u7 Z1149 7),(R u110 Z2371 110),(R u124 Z3301 124),(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1221 84),(R u44 Z2440 44),Z3341⟩,⟨⟨Z387,Z4138,Z387,Z387⟩,Z1555,(R u84 Z2689 84),Z3661⟩,⟨(R u110 Z697 110),(R Z1869 u108 108),Z2843,Z3897⟩,⟨(R Z940 u20 20),(R u110 Z2148 110),(R u57 Z3117 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2532 121),Z3437⟩,⟨⟨Z446,Z4157,Z446,Z446⟩,(R (R Z1604 u91 91) u96 96),(R u101 Z2745 101),Z3757⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),Z2906,Z3920⟩,⟨Z1051,(R u44 Z2227 44),(R (R Z3183 u46 46) u58 58),Z4010⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4100,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1496,Z2607,Z3521⟩,⟨Z505,Z1712,Z2781,Z3823⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121),(R Z3939 u76 76)⟩,⟨Z1124,(R u101 Z2317 101),Z3247,(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1514,Z2648,Z3589⟩,⟨Z599,Z1760,Z2802,Z3868⟩,⟨Z881,Z2061,(R u57 Z3015 57),(R Z3956 u76 76)⟩,⟨(R u71 Z1171 71),(R u110 Z2375 110),(R Z3314 u96 96),(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4066 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1242 57),Z2469,Z3382⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1559,(R u124 (R u84 Z2693 84) 124),Z3670⟩,⟨(R u7 Z710 7),(R u101 Z1889 101),Z2856,(R Z3903 u90 90)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z2167 u108 108) u122 122),(R u121 Z3137 121),Z3979⟩⟩,⟨⟨⟨Z87,Z4085,Z87,Z87⟩,(R Z1362 u28 28),(R Z2562 u58 58),Z3449⟩,⟨⟨Z456,Z4163,Z456,Z456⟩,(R (R Z1628 u28 28) u64 64),Z2755,Z3775⟩,⟨Z761,(R u101 Z1937 101),Z2911,Z3924⟩,⟨Z1067,(R u44 Z2234 44),(R u110 Z3200 110),Z4015⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4105,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1500,Z2626,Z3545⟩,⟨Z519,Z1729,Z2788,Z3827⟩,⟨(R u1 Z814 1),Z2028,(R u121 Z2940 121),(R Z3944 u76 76)⟩,⟨Z1128,(R u110 Z2361 110),Z3261,(R Z4032 u90 90)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1518,(R u124 Z2675 124),Z3614⟩,⟨Z631,Z1773,Z2807,Z3876⟩,⟨(R u84 Z891 84),(R u57 Z2074 57),(R u121 Z3036 121),(R Z3962 u90 90)⟩,⟨Z1182,Z2385,Z3321,(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4070 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1250 57),(R u57 Z2490 57),Z3388⟩,⟨⟨(R u65 Z418 65),Z4147,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1565,(R u37 Z2714 37),Z3696⟩,⟨(R u7 Z719 7),(R u101 Z1898 101),Z2863,Z3907⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z2217 u108 108),(R u121 Z3144 121),(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1366 u28 28),(R Z2567 u58 58),Z3458⟩,⟨Z462,(R u37 (R u1 Z1666 1) 37),Z2765,Z3782⟩,⟨Z771,Z1958,(R u57 Z2923 57),Z3928⟩,⟨Z1100,(R (R u44 Z2247 44) u60 60),(R Z3233 u64 64),(R (R Z4019 u90 90) u96 96)⟩⟩,⟨⟨⟨Z290,Z4109,Z290,Z290⟩,Z1504,Z2639,Z3566⟩,⟨Z548,Z1751,Z2793,Z3832⟩,⟨(R u65 Z845 65),Z2048,(R u121 Z2944 121),(R Z3948 u76 76)⟩,⟨(R u7 Z1137 7),(R u110 Z2367 110),Z3292,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4129,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1535,(R u124 Z2681 124),Z3618⟩,⟨Z652,Z1814,Z2815,Z3880⟩,⟨(R u84 Z903 84),(R u121 Z2096 121),(R u124 (R u92 Z3096 92) 124),Z3966⟩,⟨Z1197,Z2411,Z3325,Z4053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313457 ok2313457)
