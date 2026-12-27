import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1529872 : Store4 := (node (node (node (node (node (lf 1335429) (lf 123709622509781) (lf 138550679928886) (lf 1335429)) (node (lf 1319067) (lf 9003056068993060733092) (lf 1319067) (lf 1319067)) (node (lf 1499191) (lf 9224480056518695862450) (lf 1499191) (lf 1499191)) (node (lf 8560262138234951729288) (lf 3506485) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 10134659219) (lf 68725718556701) (lf 139652204838996) (lf 10134659219)) (node (lf 11208532131) (lf 860261) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029082) (lf 17114783927) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206733) (lf 3506533) (lf 15101206733) (lf 15101206733))) (node (node (lf 117108525670533) (lf 8265136760400524181660) (lf 117108525670533) (lf 117108525670533)) (node (lf 12215181474) (lf 15906676941) (lf 12215181474) (lf 12215181474)) (node (lf 1564735) (lf 16846119099) (lf 1564735) (lf 1564735)) (node (lf 8117540287063797563540) (lf 138548666662936) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10330573015638421438472) (lf 1013431976714698912) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282388627) (lf 811059) (lf 12282388627) (lf 12282388627)) (node (lf 125907840344261) (lf 1148555359906676926) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287348821) (lf 1638472) (lf 53332287348821) (lf 53332287348821)))) (node (node (node (lf 11074084997) (lf 123709622509721) (lf 126456320278586) (lf 11074084997)) (node (lf 1826971) (lf 9076870068535266394310) (lf 1826971) (lf 1826971)) (node (lf 9076653869361651925158) (lf 16443547861) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15705260236) (lf 3359035) (lf 15705260236) (lf 15705260236))) (node (node (lf 46732801155093) (lf 139103053766869) (lf 139652339056726) (lf 46732801155093)) (node (lf 12013854883) (lf 128108608659657) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504349) (lf 974953) (lf 33539064504349) (lf 33539064504349)) (node (lf 14430150867) (lf 3449251) (lf 14430150867) (lf 14430150867))) (node (node (lf 7822230220957683957892) (lf 123710025195735) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 129205167022243) (lf 17114718443) (lf 129205167022243) (lf 129205167022243)) (node (lf 17114325179) (lf 139105067049149) (lf 17114325179) (lf 17114325179)) (node (lf 9003002018649834291348) (lf 102265050841116) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 7969822190145161576596) (lf 15504023779) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 2056437) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1026932878649892996) (lf 1024097) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332287348761) (lf 1867876) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 11074183301) (lf 123709622395033) (lf 117661166649416) (lf 11074183301)) (node (lf 53328528777241) (lf 9076870068535266164902) (lf 53328528777241) (lf 53328528777241)) (node (lf 9076653868811560468630) (lf 1040503) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738501) (lf 3391829) (lf 14832738501) (lf 14832738501))) (node (node (lf 117108257235091) (lf 123709890928797) (lf 139653010145376) (lf 117108257235091)) (node (lf 125906229436549) (lf 15906726059) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685107381) (lf 17114833147) (lf 12685107381) (lf 12685107381)) (node (lf 14430134419) (lf 85772107743256) (lf 14430134419) (lf 14430134419))) (node (node (lf 14429659287) (lf 17114603743) (lf 14429659287) (lf 14429659287)) (node (lf 3959857203) (lf 1958125) (lf 3959857203) (lf 3959857203)) (node (lf 17114325175) (lf 1139548160517701820) (lf 17114325175) (lf 17114325175)) (node (lf 119311441748119) (lf 123155772080156) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 12550643867) (lf 15504007331) (lf 12550643867) (lf 12550643867)) (node (lf 1387141674136010772) (lf 2023651) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 14362935495) (lf 3408153) (lf 14362935495) (lf 14362935495)) (node (lf 6510288981) (lf 126455917625396) (lf 6510288981) (lf 6510288981)))) (node (node (node (lf 4899151881) (lf 9224371956933029675162) (lf 139651399532616) (lf 4899151881)) (node (lf 10805813401) (lf 7047274597) (lf 10805813401) (lf 10805813401)) (node (lf 101717040857240) (lf 7986798647) (lf 101717040857240) (lf 101717040857240)) (node (lf 15906480269) (lf 3359063) (lf 15906480269) (lf 15906480269))) (node (node (lf 117108525703317) (lf 139103053717709) (lf 138553901154406) (lf 117108525703317)) (node (lf 125356406513796) (lf 15906726117) (lf 125356406513796) (lf 125356406513796)) (node (lf 12685058205) (lf 17114816747) (lf 12685058205) (lf 12685058205)) (node (lf 12544200349672429731860) (lf 116558433779736) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 14429905047) (lf 1843297) (lf 14429905047) (lf 14429905047)) (node (lf 12148170915) (lf 974947) (lf 12148170915) (lf 12148170915)) (node (lf 104466222612640) (lf 140204578693311) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076770979996205891734) (lf 139648446742556) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 6936696433977169445004) (lf 13134550210374361710628) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9002857885867424759956) (lf 2056403) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 99135754527527676485877768) (lf 3457321) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 5973385241) (lf 117659958689846) (lf 5973385241) (lf 5973385241))))) (node (node (node (node (lf 1335443) (lf 119311441764553) (lf 139650191573046) (lf 1335443)) (node (lf 1319063) (lf 9003074083391570215076) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503578662) (lf 16980549861) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8560262142083443769480) (lf 3522869) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1220629) (lf 123709890978005) (lf 123159664394326) (lf 1220629)) (node (lf 11476967587) (lf 7047258185) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150619963546) (lf 16577781975) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206729) (lf 3539301) (lf 15101206729) (lf 15101206729))) (node (node (lf 117110136348821) (lf 9298167940976811344028) (lf 117110136348821) (lf 117110136348821)) (node (lf 15436406946) (lf 16980484301) (lf 15436406946) (lf 15436406946)) (node (lf 69823216705591) (lf 2072701) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003002018649834406036) (lf 139648178307096) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 88520954929301) (lf 1013431976446263456) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 679987) (lf 12550824099) (lf 12550824099)) (node (lf 125908377215173) (lf 1148553160883421374) (lf 125908377215173) (lf 125908377215173)) (node (lf 5973401685) (lf 1736788) (lf 5973401685) (lf 5973401685)))) (node (node (node (lf 13221568645) (lf 119311441666201) (lf 138550948364346) (lf 13221568645)) (node (lf 1564823) (lf 9076870068535266394278) (lf 1564823) (lf 1564823)) (node (lf 9076653869361651925142) (lf 16443547829) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027432133) (lf 3408201) (lf 14027432133) (lf 14027432133))) (node (node (lf 46732801187861) (lf 139103053766813) (lf 125359358771296) (lf 46732801187861)) (node (lf 1351717) (lf 15638257865) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 7919698008) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698586323) (lf 3416479) (lf 14698586323) (lf 14698586323))) (node (node (lf 1237015) (lf 140202833862875) (lf 1237015) (lf 1237015)) (node (lf 15704875170) (lf 17114718439) (lf 15704875170) (lf 15704875170)) (node (lf 1564855) (lf 1139548161054703836) (lf 1564855) (lf 1564855)) (node (lf 48934106587159) (lf 109961632350236) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 7969822186296669536392) (lf 15772459235) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136125476) (lf 2007251) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1026937276964839556) (lf 3482023) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 5973401673) (lf 1884262) (lf 5973401673) (lf 5973401673)))) (node (node (node (lf 13221666949) (lf 14967087323) (lf 123158724870216) (lf 13221666949)) (node (lf 1319069) (lf 9076870067985174806694) (lf 1319069) (lf 1319069)) (node (lf 12416639157) (lf 974951) (lf 12416639157) (lf 12416639157)) (node (lf 15906480325) (lf 3424597) (lf 15906480325) (lf 15906480325))) (node (node (lf 99516339626131) (lf 139103322218701) (lf 126459138850916) (lf 99516339626131)) (node (lf 98967120789636) (lf 16040943787) (lf 98967120789636) (lf 98967120789636)) (node (lf 12685107357) (lf 16980599019) (lf 12685107357) (lf 12685107357)) (node (lf 1744981) (lf 1245208) (lf 1744981) (lf 1744981))) (node (node (lf 118209782161559) (lf 140202699612375) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 1958097) (lf 3959873587) (lf 3959873587)) (node (lf 1564861) (lf 9335178535360133824700) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571270) (lf 125354795368476) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 120409073885339) (lf 1876069) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 2023635) (lf 103915996881045) (lf 103915996881045)) (node (lf 15436677319) (lf 3490073) (lf 15436677319) (lf 15436677319)) (node (lf 53332287332377) (lf 102266795671606) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 110511187370117) (lf 1810525) (lf 117661971955796) (lf 110511187370117)) (node (lf 123705863938201) (lf 7047274569) (lf 123705863938201) (lf 123705863938201)) (node (lf 94905178124558541550665770) (lf 7986667575) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1712209) (lf 3514795) (lf 1712209) (lf 1712209))) (node (node (lf 99516071190661) (lf 121510330736797) (lf 139653412798566) (lf 99516071190661)) (node (lf 1368103) (lf 16980484331) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 17114816731) (lf 16980091061) (lf 16980091061)) (node (lf 12544182333624451366932) (lf 117657945423896) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 1253401) (lf 6510321745) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 974931) (lf 12148170899) (lf 12148170899)) (node (lf 1613893) (lf 1148555360443678942) (lf 1613893) (lf 1613893)) (node (lf 9076798002144061472918) (lf 1474612) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 8117414157133615939732) (lf 130307766132901) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9002839869819446395028) (lf 2056371) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 99135754527527676485861384) (lf 3375413) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6510288969) (lf 123157516910646) (lf 6510288969) (lf 6510288969))))) (node (node (node (node (lf 10872832132) (lf 119311441764505) (lf 116560715481146) (lf 10872832132)) (node (lf 1826977) (lf 1892455) (lf 1826977) (lf 1826977)) (node (lf 11437512780695877238806) (lf 16980549845) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8560262142083443753096) (lf 3359031) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 29139004497941) (lf 139103322218715) (lf 126458199326806) (lf 29139004497941)) (node (lf 12013838499) (lf 860233) (lf 12013838499) (lf 12013838499)) (node (lf 9224218816401005428890) (lf 16577781943) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123159329734856) (lf 3482023) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 117110136283269) (lf 9298167940976408625308) (lf 117110136283269) (lf 117110136283269)) (node (lf 162734700544036) (lf 139104127590605) (lf 162734700544036) (lf 162734700544036)) (node (lf 12819325111) (lf 8389615725) (lf 12819325111) (lf 12819325111)) (node (lf 9002984002601856041108) (lf 1277980) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 6789122479188201341064) (lf 1013430876934635680) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 13651140118577370775602) (lf 12550824083) (lf 12550824083)) (node (lf 117111478853765) (lf 1040509) (lf 117111478853765) (lf 117111478853765)) (node (lf 48934106603545) (lf 1753174) (lf 48934106603545) (lf 48934106603545)))) (node (node (node (lf 11074117765) (lf 123709622493385) (lf 139650460008506) (lf 11074117765)) (node (lf 1826967) (lf 8781695141208057757862) (lf 1826967) (lf 1826967)) (node (lf 9076626847213796245654) (lf 16443416757) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832771277) (lf 3490121) (lf 14832771277) (lf 14832771277))) (node (node (lf 86321931657363) (lf 123709890928845) (lf 126458870415456) (lf 86321931657363)) (node (lf 6778429477) (lf 15638241481) (lf 6778429477) (lf 6778429477)) (node (lf 68723570860061) (lf 8389615675) (lf 68723570860061) (lf 68723570860061)) (node (lf 14295916691) (lf 3441021) (lf 14295916691) (lf 14295916691))) (node (node (lf 47832447000599) (lf 140202833862871) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 140203773485287) (lf 1466419) (lf 1466419)) (node (lf 17114325175) (lf 1139548161054703804) (lf 17114325175) (lf 17114325175)) (node (lf 103367511432038939215151126) (lf 116558702215196) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7969822190145161576584) (lf 15369789603) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136125460) (lf 2007219) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1630279) (lf 3514795) (lf 1630279) (lf 1630279)) (node (lf 5973401625) (lf 2064508) (lf 5973401625) (lf 5973401625)))) (node (node (node (lf 13221798021) (lf 16846135515) (lf 126457259802696) (lf 13221798021)) (node (lf 1319065) (lf 1908841) (lf 1319065) (lf 1319065)) (node (lf 12416639129) (lf 974935) (lf 12416639129) (lf 12416639129)) (node (lf 13758931085) (lf 3473749) (lf 13758931085) (lf 13758931085))) (node (node (lf 117110136283283) (lf 123709890863261) (lf 138553766936676) (lf 117110136283283)) (node (lf 125356406513826) (lf 9224444023324234498218) (lf 125356406513826) (lf 125356406513826)) (node (lf 16980091067) (lf 16980599003) (lf 16980091067) (lf 16980091067)) (node (lf 48933972254741) (lf 100065759117336) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 12282159251) (lf 17114587355) (lf 12282159251) (lf 12282159251)) (node (lf 12282405043) (lf 130857723298000) (lf 12282405043) (lf 12282405043)) (node (lf 1548473) (lf 1139544861982818492) (lf 1548473) (lf 1548473)) (node (lf 8191327264458147414166) (lf 126454307012636) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1286173) (lf 57731139264581) (lf 1286173) (lf 1286173)) (node (lf 6936804533563976614036) (lf 2023603) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15436792007) (lf 3375401) (lf 15436792007) (lf 15436792007)) (node (lf 5973385289) (lf 109963377180726) (lf 5973385289) (lf 5973385289)))) (node (node (node (lf 13422895236) (lf 68725987057749) (lf 126458065109076) (lf 13422895236)) (node (lf 15100813469) (lf 860263) (lf 15100813469) (lf 15100813469)) (node (lf 7010609527555859234970) (lf 17114783975) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709085556937) (lf 3391845) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 117110136316053) (lf 139103053717661) (lf 139654889193596) (lf 117110136316053)) (node (lf 6912663591) (lf 139104127639781) (lf 6912663591) (lf 6912663591)) (node (lf 16980091037) (lf 17114816699) (lf 16980091037) (lf 16980091037)) (node (lf 12544200349672429617172) (lf 123155503644696) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 10330573015638421454868) (lf 1013431976714764496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12550856883) (lf 974899) (lf 12550856883) (lf 12550856883)) (node (lf 55531042054213) (lf 1148555360443678910) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076798001593970114710) (lf 1490998) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 8117414155484147122316) (lf 9003074085041039229124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9002857884217955877012) (lf 1859763) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311039013063) (lf 3391797) (lf 119311039013063) (lf 119311039013063)) (node (lf 6510288921) (lf 125356540198966) (lf 6510288921) (lf 6510288921))))) (node (node (node (node (lf 10000343173) (lf 123709622509769) (lf 123157785346106) (lf 10000343173)) (node (lf 1564827) (lf 131407277777063) (lf 1564827) (lf 1564827)) (node (lf 7010591510958326464662) (lf 16980549813) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794253) (lf 3408183) (lf 1794253) (lf 1794253))) (node (node (lf 46731190542357) (lf 123709890977949) (lf 138552827412566) (lf 46731190542357)) (node (lf 15235063971) (lf 15638257893) (lf 15235063971) (lf 15235063971)) (node (lf 1548349) (lf 16577650871) (lf 1548349) (lf 1548349)) (node (lf 5839167571) (lf 3359091) (lf 5839167571) (lf 5839167571))) (node (node (lf 6641530511650192507012) (lf 69825498701911) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1400875) (lf 16040943847) (lf 1400875) (lf 1400875)) (node (lf 1564859) (lf 14020088513050138345532) (lf 1564859) (lf 1564859)) (node (lf 9003002017000365523092) (lf 100066027552796) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7969714099905612644488) (lf 6913040483) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 2023669) (lf 1482805) (lf 1482805)) (node (lf 125908377247941) (lf 1040481) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288983) (lf 1835104) (lf 6510288983) (lf 6510288983)))) (node (node (node (lf 13221601413) (lf 123709622493337) (lf 116561655005256) (lf 13221601413)) (node (lf 1827007) (lf 9076843046387410583718) (lf 1827007) (lf 1827007)) (node (lf 9076653869361651826838) (lf 2023543) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906513101) (lf 3539273) (lf 15906513101) (lf 15906513101))) (node (node (lf 99516071190675) (lf 139103322218709) (lf 138553498501216) (lf 99516071190675)) (node (lf 125906229436579) (lf 16040960235) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810909) (lf 8523833403) (lf 68723570810909) (lf 68723570810909)) (node (lf 14698602707) (lf 3383707) (lf 14698602707) (lf 14698602707))) (node (node (lf 12282175639) (lf 15101321431) (lf 12282175639) (lf 12282175639)) (node (lf 3691421747) (lf 16040960209) (lf 3691421747) (lf 3691421747)) (node (lf 2089151) (lf 1139548161054572732) (lf 2089151) (lf 2089151)) (node (lf 119311441748167) (lf 117658213859356) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 7969822190145161560200) (lf 15772475619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387137825643986964) (lf 2056439) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 127008023060679) (lf 3547567) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287332425) (lf 2080894) (lf 53332287332425) (lf 53332287332425)))) (node (node (node (lf 1122313) (lf 14832853147) (lf 138551887888456) (lf 1122313)) (node (lf 1843361) (lf 7047274597) (lf 1843361) (lf 1843361)) (node (lf 12416622745) (lf 974903) (lf 12416622745) (lf 12416622745)) (node (lf 15906611405) (lf 3490133) (lf 15906611405) (lf 15906611405))) (node (node (lf 99516339658901) (lf 139103322218653) (lf 139653278580836) (lf 99516339658901)) (node (lf 125355399856260) (lf 1941613) (lf 125355399856260) (lf 125355399856260)) (node (lf 139100906021045) (lf 16980598971) (lf 139100906021045) (lf 139100906021045)) (node (lf 12544200349672429731908) (lf 109961363914776) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 118209782145171) (lf 17114587351) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 1007735) (lf 12550840499) (lf 12550840499)) (node (lf 1548449) (lf 2089087) (lf 1548449) (lf 1548449)) (node (lf 9076798002144061571222) (lf 138548935098396) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 103914654638229) (lf 13134568226422340206628) (lf 103914654638229) (lf 103914654638229)) (node (lf 9002857885867424759972) (lf 2056419) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1646665) (lf 3408169) (lf 1646665) (lf 1646665)) (node (lf 48933972287513) (lf 116560447045686) (lf 48933972287513) (lf 48933972287513)))) (node (node (node (lf 13691363460) (lf 53332555767837) (lf 138552693194836) (lf 13691363460)) (node (lf 15100813465) (lf 7047258185) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150620029098) (lf 17114783959) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14027432137) (lf 3457381) (lf 14027432137) (lf 14027432137))) (node (node (lf 99516339626117) (lf 139103053652125) (lf 99516339626117) (lf 99516339626117)) (node (lf 127005875298467) (lf 16980484325) (lf 127005875298467) (lf 127005875298467)) (node (lf 1135011022429913244) (lf 16846250171) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9003002018649834406084) (lf 126454038577176) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 10330573011789929414664) (lf 1013431976714764448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388643) (lf 811091) (lf 12282388643) (lf 12282388643)) (node (lf 117111747322053) (lf 1148555360443547838) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777753) (lf 1523770) (lf 1777753) (lf 1777753))) (node (node (lf 8117414157133615890572) (lf 9003074085041039229092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9002857885867424645268) (lf 1728691) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8560262142083443769540) (lf 3473717) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 5973286937) (lf 126456051843126) (lf 5973286937) (lf 5973286937))))))
set_option maxRecDepth 524288 in
private def p1529872 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x35408980f88487058412142e384f20e8c1d0836f06da03bc171849689970e9c25a44c984ce0a6413b405f8096017a25ac1f3004e087c0dc44b182ba09e215ac2e905f2070a137c2cd04de0ad224fc443070d10fe184843e88eb10ec05f800488df0cf423743b185ea11d21cdc30905050bc617482f903890a4617682ff038d0a3614682f105210e361cd838c875f078c24f4379845a0de20ccc23f03310e2618483b086c7093412f4361864605bc14442e5875e0e2202bc057021509161d782e4844f0cfc08f4187830e09141d9418786c6089c1e2802b025e0d0c0d98187043607e4257836506560fbc223829d07d509161b1822709920d0c0d9818701ce12d408a815906ca0912113c36906ca0f9c1f78235044e0b24258424587de09141b044c9829a130a263c32700b2042a262c2fb06bd085610a821306bd12561b4843086c70d8c09183e106ca0fbc223849507d5047619f82af056204741ae44c386ca0fba08ec2f5023d032e19e8149026601c408e812105ea038c065835c83b70a9419541d5859a0d72081c1d505e6076a05dc0bb017a040c1f5412386d20f9a08ec12305f604721c8c3110721130605683e8897f033c07f4459842a085c09043f9862a0c5c1fc436387ba0d941b4821b019e0fbc1f3809708b20f940d381e306c612fc1e24363844e0b241b144bf825e00ac0764459840e116225ec317094512ee14e832a897305bc0e944b7834e06e225ac099013e061a024c011009110ee188843a896706440c6817e88b30c7c1268263031a1162220c2a503ea0caa1b1c14f04a20bba1b0c14d064209441af42ef86c60bbc1b04245867a110411a813e84870ab413e4187848a061c12144af85ba0b6c07642b384d212ba065c2b3019512c62208470895f0c74165828881db03b41d381b8895b0094256437784ce0a64062837704ed12b6030837d01d912ae14f832a89530c340e282ff01f9072609c80f48383070417581c8843b08740dc44578256115a074c0d1015a03a41be8060894f04ec252c03d01f10de617c82e904ca062c0df436b86d60de2251c2a1065512860fc832a893f0c54195449d854e09fa1cac32b05b20b6c13c83950375100e08980f687230c5c201437186e20e421bbc39d06ed126e029810a88770c4c21d4497805206ea24ac31303ea0a6c1954199827a02641a8819900fd0dce19883ee86330e6c1b9410384d20c8c0b782a9051d03fe18c80bd020503d607a82ed01fd031614c80bd0189124e229834d032212221ccc02901e102e61d78398816b02d400080b8879f04ec22f43cb82760d3a1d8c26902c60aa41404219849e01440eb417d843205f415283ca82fb0f3c1e8821902fa0f5c1b283d90762111e165831d029e09441b143d3863a053c1ae417d84320f3c1e88497040e0a541e9849302fa12540ba43d384320f3c1e88295088e0a841e98303057e0d2c17b833504fa05840c4449986060afc1a5449784320f3c1e881a3052a025c14e826304ca0f5412883d906ca0f5c223849585760b1c16a4493879e0f440d182190762086414a826f058e0a2418e83d906ca0f5c15d82d488f30ae4135827c879f0f3c1b483d6879f0f3c1988478879f08641e7847986ce0f621e7c3cf05960ec21e7c14f06ba0c741d8c29d07a9086610c830f06220c4c18b83d907aa0f1c1d883d106d20f5c0a683cd866211e21d8c219062e0f1c18a83cf06260f5418883d9061e0934165814d06c5086619581df04320f641b3836507a20f5c24a84990796126c1d881f903da0f341e78305045e06a412481bf0926057c24b449b89320f2c0d1849503be027c132822f079a078c12783ce893312540ef81f503d607fc1e683cf07620c1411781a90492027c0df849304ca062c24bc333031112560ef8495079a08bc12f825d013e068c1d881ff079512560ef81f903ea0ec424b83ca84330cac0ef8219079e079c0f681eb07a20ec41e58495092f068c04f8262892b0cac10c83cf03ce09441e84493860a08bc1a5848d8576124210cc48d07a207c41b483cd07ae095c19881a9060a0c7c1ad835f0592021c2268219069612461618188891b0c7c126848d08b3110422c448d83be0684131825d013e08b41d881f90799121e0a6848c88a70d441a782bb0586121a0e6c1a703990ea613c839388a603aa1aac3a907250d461a882e906a9123e0b1827c891b0cc41af448b849a0c7c1af44898666121e19a8188890b0c14241c23d027a0d3a0a2c145021512061d381ba88ff09a413e415186420544085447d832606441a5447b86620d2a23cc2cb06b911de0b7832303b111d6177812088e7033c0774471829a0c841ae43ab81de0e962298278873f0c5c0678102872b0e7c1d28394821f0bd4087439d87560e72237c149024111b60c18181031605aa235c1e3034e06ea234c31f03ad119e06d8465805e03e21bac38506e9118e084808b0219118611e834e88bf0cc41a64383845e070a113c235044e06221b7c36f070511760d481d286fb0df41b8c3ab06e10e9e1b6838085cb0e9c172445b808603f222cc14f06bd0e5e05680ea86db0db41cb445781a203b222ac1df06550e161d7838488a70dfc228c3a5073d113e0f8832a889b08a4225c239031111261d58390888f08941198188888b08bc1a5444387560df2220c3390676062221fc163037d) (ReplayFast.packedGroup 6 0xfe41708445029a0af40368188804b0b6c16e8025005207e4054807706d20f44074c221025e03b203bc3e7038602a401281f900520b6c16e817906260094054807701de070c0fc81b3062e06e407481d881df00a407382db05ba0fc41ea84cb01dd01de0e1802503f200a418b831506260c3c03b842d08460fec217814d06620c0c238835f059a094c0c48197058a049c23d821b095d01de0e180a9004a07e401482db05ba05e408181f9062e048c014831100ed05e6198833d02fa102c0b6c21f025203b2081c1f900520c4c1888077087102a60128103068602a413881f306d210aa054c0250206066c0fc8029062609c4054833d06720cec1b4842d0826101c152801908ae0e041c6817902d902a60cd8317062602a2138c10303360c541898271085a05ac211427186d2040a0cdc3110929040e01283150386040c0cd827106620dbc0b5842684e300940e1810303360c5c03083dc833707e4014831301ce0b6c16c82dd087210cc1f8813d0652066a0dcc1c302d6059a0cdc0ef07020dfc1b68451037213c413b4103838600940fc83150626066c17b82e906620cec21c842702d6105c1528019054e040a0cdc1c3062e066c091813d0606117c1a7819703fb0af4115818883370c4c1f5412380c21002012c1230386009419883ec82f30b040c4402583860c5c1898025083a01841fb416780c20fe2054c369015100960e1831706260094054c42d00c20fea048c167031100961b481c3062e0c4c0548025080210e4030c2cb08e100961f3830509060c5c18980e705ba07f40bc80e9082a0fc41ea8019004a024403040e98336009404882cb079a11c40a483fd07ea0fcc00c812901d1066e0b883c682f30c1418b83150626039c187817907fe10cc1f88425029a11c415081a904060d7c1c5825304720b240c4417982d60fe40b8c14d079902a60e1831506260c3c184819b02f20c5c18a8313061e05c40fe8271015105c6170842d08460fec0a6847106be0b34129818881530c2418a831302e206a4054841507aa006415f838f024e117a054c30f01510b86184823905670b1423d428b859a11c2138c31706260c4413883ff08e20afc24c82c9096a112a138c16306e1066e184831506260c3c24181798872109c0d480a984d20b2c1538301051611c4054416b82de0b2c1558270821f081c25c41038206137c0b6407785b60b741988303057e0b84087834c80270c14009402185961072009c331049a06a4100822f02d611a4009834f04be008403b804682e305c4159842482db0b2c15382b305aa05b40cd8178889302fc23143ab85960aac16a415f82be06220ecc417086a076420f438f85ba12b20e1c31107dd004e0df8013038505a60df81c308fa05a21c5c2d905ba06fc0e1802302b60eaa081c02905b60b74081436f83e610d2081c38f07160dbc224810283e702b416d82dd00520764077841708260e041b681f286fb133c1f6406180c20df40774103892e03bc0ad810288b70c3422d44a5822e12920d6c0af016206b400241c9806e0722256c0910959126e193849a899304dc07c4393815a0e4c264437586ea03121cac15d07290fc621980ad07e113760fe832a88c30c14230423b82be08ec0df404182ca01040e24197869a065c1a7407d803e01f20dcc02903710ac606c84dc851b0da42004073868201cc09042278562089a144c08b02b109c618e828d05120bdc13884710181137e16082b9031112de08a810a83c3087c01581a703c203b225ac373060a08a41a5416b835205aa18dc31b09c905ae182816a893b09a424e430b861612da121c2c1048507360f181cc88eb11d41c84371857e13ba10cc209043109be26f83da83d30ce4137405d86e212d2026c04d03d2017227ac22d031113ce0108004892704f411f835087070fb409583da83ef0c0c15f8493069a0bdc141416b84020e0a036c24b06760d7a00ec01d00d9001e034800700d9002e005816a83cb08840f241d983ee0a8c0ec410f824e086c0764107821e041a232c0db022e1192278c2b704360d42274c32509d10b7e164847080df0cc416f406b80de020c03543a5838606fc011815b074a03c2222c30508890f3618e83cc89df0a9c13484c5860609f2161c305058512061818480810b0534190808502b1123e181834c85670a9c15943d38612123a16fc2cb07a50a060ff832a820702ac14040858106021408141d982ba0b7a081c4c50215023e08181d905fe023c26344ed835206fa264c0ad09910e5e0678396858713b415d82c3089a13bc0c442df80520b7a277c335069d13b61a683510666113202ec09100b9120615f834d09260bdc13e42f5857a0b8e162818885c30dcc24c414581ba051216fc0ad05c60b8416f848101dd0b8e05682e284330bfc17a821889d7070c0b4c01302d10a4e17a82fd052602a605480c085e3088c125825e856b0bc40c882b489d304540a5804f0215139e06f80e1000913960f6832a896f03e407a80db01b20876058800483cb079425b41f383e6087201fc2a107d100ce01f80330009138e164833906b5136612684d889c307fc20744df82720f1226ec0db0009136e0a6848a89b3081c12f43cb860e0f2a26bc11309ab052c0ac44d3849a0982268c32101aa044c0a68108839b0c540e644cf857e0fa2201c0d50805133605684728747)) (q (ReplayFast.packedGroup 6 0x6760ce83e6846308c41f3409b81360f9a11bc23707cd083e10783e6845f08bc1f3409d813a0f9a106c20d07cd011e17c8333066a05e2001c0030002011a0cac33b0329079610481e481f7035408980fa850b08ec10a835c83630824180401d809e0072086c1b1006a04320cac14f032905e6182844d02f103161bf836b0189020e041815885030c1408b84a680a70c34252400789ce014c08a8006836f0a940db41b183620faa086c10d07d5023e04783ea81bf037c1f54279850a10ea092c12507d502a605483ea84ef0eac1f54271879a0faa037c06f07d509a614983ea84b713a41f5425788ee0faa0b7c16f07d5095616683ea848f0b1c1f5423b863a0faa11ac32307d5087e19283ea843b0aa41f5421985560faa061c2850185085616583ea841309a41f54175850a05d20b9c28502e5081606b813108dd080618383ce83fb0ae416a41f783ce059a0f9c36706e504ce1908486823b052408e40938266024c0a3815883df0d340f4c2290919079615683d283bb0a8426e41d9862e07e425141d5863e0d720e7c2a50501073600980d1065e09120e4c13d03ed0076003801c838707b425e405d855a1202026c05d009906fe0b28004837704e4021807e83730c0c0ef81f502e20ee200cc13500310136013804c836f07fc0b341b580fe003400f41b181820e22084c0a1014a042202bc0e100ad06b6246834c834b009c0f2419584aa0d7a0c7c2c1055a0b520c6c0d101d905ee1a7848b063e065c10a824082f3057c0df417185f20ccc19a8170802b00540024171812206fa0b6c397093e12fa06fc32501bd05ae1988484805f0c1c0174169860a05a2086c3090219059e009832a81bf037c2244111864204420aec0ad06ed01861818060828b0cc41a74137863e05e2092c31d031d048e139837c8237045c0e4410d82c604341c4410f82c612a4086c1ad038903fe1ba80fe820713ac27640ef86ca0fb2074c195003d00be19b80d7026e00bc07b80a3010f047c0438124818f11b400a8180818302bc10e4031853212fc133838708860e7426681b504f100be06b802f006102fe19b834e811f0a3c05080c080f30d3c0cb81fd069901b60b182ad02fd018615f82ad04fd017e043807880b7091c0e6402f805e00ec0024031860e132200cc3370699005e1d380f080270c4c00b831707fe004c1df806d00a60c3c21d814d096e045406f80c3020d005e00b831500260064018814d00b604540d2405b80be0eea018c031002e006418b8013061e0fe41da8401049a082404f8363030e0fdc178805a8063005c00c831700260c3c05f83f9076a0934104809f01d2098c12f82cd031a08940c44019862e0064018828d07f500c618a801900c2004c0188017061e053402984b705f605ea030c42306d2109a018c3bd06d20f0200cc017062e004c16c82d705ba0cc41948061011e059c05f82cb079a05ac0a0814907ea0fcc00c83fd015a00c407583f706f608140d48305074a0b94226811b0576031c0f440198606006205fc171002d023e093808f07b9018603083b4811f04540424031854a043a00cc2bf0245005e188801307860254188801307860c542148031041210c41058419040a10840ef8391022a014c1528019086e02b40ae80ef07420db400b825b02050066188801307860c542148391061e00c4104843106d210f41b9801880630c4400983c30722045418a842900a6001c0348031022a052c10c84c68063008c188801307860c54214839100a60c3c08a8145081a0b6c16e8431011e05bc2738419021a07ec23a8031005a10840b683d8803309a415383030032037c05f8301039e0a3a00cc269057e0dc41818373093a005400284e70031069603082fb0337013c0a8418f867207520bdc25706bd005e16d838d06da05ec0dd8017004601920bcc33b04a60d6a091c269054e0dc41b082d508fa0692088c2fb05f2042c1ac81d6821f02b40ae82d905ba0ea2081c2db02ba07bc0db40ef85b20a8c25840e986620d6a03bc1f909c101b618983150849009614f8394804306a4101823a803306c41804013861e009400981c300320c4c18b8187004205341fc83ff07ee0934111805b89ea0ce4166835a8043061c189830f00da03a4126848b05de0ce427a80208033070c0a7802503860c4c03b8019005203bc20e4019804a004c0e1831300ee03a4245833d05f20c3c077841d03f2016c00c40ef804a070c02f80e880ef0c3c03680e909160ce403b818881d30c541898447084901de04b807681530ce4145405f849a0b2c1774019849a0f54204809d08ae13641c08173082a0c6400c805f03b9016e16d82dd01d1004e012830f0026070c1898315062e016c2008439084e0534126848b00da0be419c8189012e01dc08781d880ef08041bc405b8662040c18a83e48027016c07382db05ba0c3c1898315062e070c009802903f201dc17d82e906620cf419c833b080210e4213840b0312053412682ef012e02a4269821b046a03b409483d68153063c0c5847f00b20a1c0884077862e0c5403b80a901de040e0a7848a81df0c54189830f07f210940a6847100da0b340c440a9860608cc1594013862a004c17482f906620ce419d841f084e06240488201045a06fa009c317062a004c03bc40109b6109a009c31700ee004c245814d07ed01de18a830f0836) (ReplayFast.packedGroup 6 0x12419380570212030c00a802905fa0bb406a80b5043a0da4091827c81870c4c00384ba80b301240038061015601541ed8399024e037a024c029029a01ea014c14b0052081c02483ef01d60164088404981de001c0308029064e042402b80050012005410380e102760f6c03b829502fd00a602483b3000e0184055805507ca0c540d380f3024e052c06180e700520e6419580dd01f60dec1c083df027e0db40c68497043604c40e68275026b04141f441318186039c079814b01ba03ec09f83ef04a204ca061c049076603cc0a5812700aa0f94003806107b609bc09a813b02620d541f683df075a08841968365068e0fbc15b832109a2068c08480c304ed04d602a83db04de04ec0d283ec81e7052c070c09702b1012604f84d50422027c0038061009201dc1ed80f3009e01a203bc00702cd0126003806100aa06cc14e825b01aa038402780fb009201a2003c05503be07e40f8800680c3052c03b80df00c203ee1ed8055027a0fb40c3836506d20fbc04e815305a60944130406180ee0f6c00980df01ba04fc19581db05420a741f083e90412018206ec0dd026a0fb41b283ef0642054419e808d06bd037e042815907de0d9c04b407782fa0fb406a807702a2130a03bc17d07da01dc1b283ef042a0234177407780aa0354263829d012501560dc83e3030a0f6c186811301aa131c1f2831500aa03ec01e8045006a0ecc00281ed01bd01560dc818507b6035408984c707ca0c5403b804f00aa0ecc06081bb83da04620dcc18507b605341f7836706ca025c1f6813b09ad06c604b800e830b0f8c0d883ed030a0fbc00e80bd03720ecc1b3822f013e003a05ec305020a0ab40b18239045202f20dcc3e3030a0fbc0d883ed003a0fa41508367060a08bc10681a3008e0d2c12e848d02ce06de12481ed07c9007600983e1003a04540db401d87c2004c00e81b7839e0eca00ec3e1054a004c04a8455003906c60c284c281470274118800e81230324051809103120b04141418587c606141f681b1036e06241b481a1845a0684128809704c106de19c82de83630f8c0c283ed0642053419d835f06d2092a0c2c14d06ae0cc4099827108e20b240c283e9052e00cc0d5825303ee0f920d5c305091a062411c834a80670cc401981568337078c1f2418587de0afc17084b50311057e17c8333066a057c1078188828b0cc40f7814481bf12ec06f418383460834086817500d9046601f832a800f078c1d9800707c9041e18181b082030da41f640e981a60f7a03cc003027a01e2049c3af07c901de083810b00ee087a03dc36707dd00ce125848c80030d9c000830506120d9404e8231001e0c5c21a841703d612aa007c20d03460992000c367024e024c118800108a60e0a000c231013a06ec00080e904620274021807b0522116c04481b503420982000c0430002003400782910065024e0808367024e024c16183650815024e0498231013a01c403d80430072046204dc1a301360844132417f834606120bec3070371005e135801682af0c14117834a8273081c0ab4033827200cc07e415382a60a7a0abc1a3049a055a0b8c0d503350416001849881d70c7c126835e817b11e40c44007822a027c003814b093502b613380bd019e02b4097839301d60d141bd8385048a072c082400b83460864103816f012e05fc13281830966002a0b0c1ab044610fa0adc24f0346055e04b826281e30a7413c832a81a3091c0fe40b186620f2a057c22d0143088c0c440178606131413f815b0156005c0de4003856612240588333066a02bc0c4800307b501de05080c2800704f419b800302c202ac09380d102fa0d241b9831101e205c4015838106da01dc0ed8003069201dc159837305ee059c14a8367098a06840ad846b02ae1044127826080ef077c03b81f503e20aac1db4171881e06dc0ed83b903be07ec15540f185ee0c0c12140d181d603c406881708323027c12f40b183e60a1a057c1c706e60c440c882950276058405780b10606001423284a10765071e00183e2832304ec159833506660bdc262818903220d420dcc13b0805058619a833303120bdc18182c504fe0a54141819103160584001837306220d9c19581df00ee099404f81b9076d05c6202802b0791000e19a833305ee0c0c048800309220a0a001c489047205c413d835106060ccc19a809105f2122411c81c701e60dcc09e8002841f08e40e3417186660cd404882a680070d9c181822f0006083c0b8400386660cd404882f905ee0c0c11781c70312000c162839b002202ca159c33506660b8a155c1a1033d0aa61b3822e854f0cd419982f705c61312151c2bf06a10a7e12882ee82ff05bc103817e8533068c0bf4293862e076a147c03d022e027c0468068820706a4081428d834208b412e410d841a0432145c31f049a138a0bcc179008e0aec1a5428784660d420b4c22f04ba068c15f82cf02d20bcc1ad4259808e08bc1a7419f813e0992018c0ad006105e61068178831f067c0c74047841a011a120c2590481098e13183e684c309841f3425f84be0f9a12ec25d07cd099613283e6812f025c1f3424984920f9a112c22507cd088e11183e6813f027c1f34207840e0f9a108c21107cd068e0d183e6849f093c1f3425184a20f9a125c24b07cd093612683e6834306841f3422d845a0f9a119c23307cd))) (q (q (ReplayFast.packedGroup 6 0xcc1ed801d040a0fbc077800f024e00b2019c00f024e04bc1f6802d83de02fa00ec1a9001e049c019801d005a001401a810f016e00da016c00f024e051c08f80c9015e06c200ec1a9000e003c0938053076600cc1ee806307d210fc0878217006a021c002826d0121005e17680e301ca0104002400f805a03bc00783e3002e07c40fa83e103c60f940ef815a802f001c1ee84bd07d20c0c016800707ba00741ed800f07c60c5c1958295020a0d9c03c821b0466089426783c5031200ac00b402d800e0f7400e83db019e003c1f1831707de016c1f281e3034e004c1f6802d078a00ac076821b0656011c09a402d801e0f8c02d83e503c6004c1f6800707ba0154016405b87de016c1f6837300b60fb4013800707ba003c1f1831703e20cac14e806e80b700741ed800f07c6061c009805903be07e412681910765007600783e300b60fb400e801300b20f840f183e500be04e41f7405f81de016e02d805f099d016e007805b0086080403d405f801e0f8c00383dd03b2016a008c30702760044115823f03120ccc0d640118022010e09d830700060fa400383dd03b20f8a001c04300060d3202dc3070276003c1f1800707ba0ecc08b8465007602ac06083e900b6027c0ac814100be0ddc15b801901d203fa02fc3e3000e0f7418b813b060e119401d80c107d20a84024832b03c6002c1f2405b8542001c1ee8317089d012600383dd062e11041f0403b822e0c1c09d80f501ee00ec158400f804a003c1ed804900be068c02d83b3013e0a3c131405b80be003c1ed800707ba0c5c02d83e5030606ea02dc05f0346012400783db061a06a402d83ef00d20974124817901dd01a6024805f0346016c117806589860fb2031c31703b9017e00783db06ce0fbc02b810080730f6c02281b30072116a02bc30d00ad012600783db061a08341b383ef00920fb402bc13b028901261b4820c808b0bfc1588033861a059402281c4802b025c128825e801f003c1f780150662009402483e9000e0f74037803300ae12d40d582c9097a05b40f3814103aa0f9202bc00f07de009402483e9002a01bc00383dd019e0adc1c94033866200cc0ab4015801e0fbc1f68015004a0fb41b480a3078a003c1f7805f07ca01241f4800707ba0c5c05684bc80930c240b180bd07da0da41068057055a11e402f81a3031201b4160817503c9011e14b806e802b053c00a402580920f82007c36507da003c01282a507c100961b3822f0361003e1b283ed055200941b283ed000e0f7418b832b06ce077c023800f0346055c04f825d091a06dc1d94025800e0f7418b83e1004a0caa030c295053605d41f08163041a0a6202fc2030346016e126828b051a028412e405983e2004a02bc20d02c1012e0cd801280870bd411282a2806700cc1068168806f0c3401b80fc80730f8c1ed8043061a00e41f6823d02be0d4c0e0819302ca01f404081b480730da400640378952036406d81be801b02741ed80a307c6004c0fc83b3006e045c0ac809900ea0f6c137811b022e00e400983ed060e119c07c805f014a0034002403987b6045c0ef8099011601a2016c4bd07d1008e01b83db007200c41f4802300260162011c023007200dc1ed803107d2001c1ee83e3005a07c40f181f507ca0f8405d839f070e110c025805680b301541f64057806e0f6c01c83e30392026c0c383ec8063001c1ee83e304e612f40f881e303ea00c41f2800b07c101561818078809f04f418380370132045c232811b00ca03e400480a50009012e00383dd0156030423983da8093001c1ee8025052500a6246835080230d9c05883ee80030fb400383dd025e00441e2800107dd009e0a780ea804b05dc0ef81eb03fe07ec1f283b3004e00941f6830509da0414081818b033d009e0fd822f07da0096261801d07c607ac1f281ff076607ec0ef8177049a0c7c22e8173049a009412a809f015e097a012c1a9063e09340eb813706b60ce40c4822d056a018c12f401d83ea004a008c34301ce04bc00883c4802b0da41428125067606840c4401187060042009c00707ba0c5c1b4836507de0cac14a82a1054a0a741f483e1047608540d1818f01a206540c4401181960f7a003c015003a0fbc1b283ed000e048c001848e800f004408983db0026001c08c401d829a004408983db002604541d9800700aa12840ed82a1053a0f841f480a9050a085419d818f031100560aa8011829600541f7801107c2037c1b283ed027600941ed4015802a0f6c008801c804b0a9403b4015802a05c41d9401581ce053406a81510642020c137805500220f840038061004e00541f480c100ae0a94049401580220f8400380610156009402a4011805201ec00a83b3000e018402580490642042405980110012013c04a8064809f005402783b280970124014800700c2035402583ef064202d40a8404b86ce00a200ac029009600541ed80d502a201ea00ac04b002a0f94014805506d20fb41b383ef010a0544093813d019a07841e2404b809600541f2802900aa0374061805906f60da404680b907da04cc02d83ee81bb001c10f832101e1030e0248029000e018405ac10901c200442794015809200a40038061064e015c0848005002a004400480c301ba042c05a80e1820204ec18383a2816b05bc05a821d06d206041f681d10006041a06ec00700c2) (ReplayFast.packedGroup 5 0x962004c00507ca003c09383070012045c1d9801100260fbc1b38258802700141f28009022e0ecc02b8011800e0f741f18043034e004402683c48013001c1ee800f024e004c183831701ea0c2c07c83e905620a8400480170766115403540178026003c093830b07d20a8400383dd000a0c6c1f24013860e00141f2800f024e001c1ee80130766070c1f4800306ce0fbc267820080270c1c00283e5001e049c01e803b08ca0f8c06083e905420eba005c3af07c50016002820700f6001410183e304160ecc0ef801307da001c1ee83170016011c2504005800a0fb400b84c2801b003c093812d025600341e24017802e0f8c00283ed00b2004c0fc83b3013e093401383390676098c0ce8188800b005c1f180050766002c00381d907b9002e007812700ba0fa2002c019078a003c093800707ba002c00d83df01a604a41ed83070076119405580c107d203fc00b8007046a05bc10c808f018e029c00480048037002c00b800f024e01741f4803107b6045c017400b80320f1400b83e3001e049c00383dd0036007402e848d07d20d3418383db0056130425e84cd03e20314005401d800e0f7419b837302860f7a00dc335028200641e28017001e049c00d8225003a05ec03d401d801e049c176830708b20f6c09483de8037003c093805d07d206bc19a8019078a005c1f1800707ba0d3c1e582ed05ce0f6c094802b07be04842608089099a074c062816e8033003c093800707ba006400d822b069e0d44176801d028201cc1ef814307de0b440ea401d80aa005c00e83db00620fa200dc01b0766003c093801f046e00a200fc00707ba01541f4831706ce0fbc02384dc8037005c1f180510042026400383dd00aa0fa40078127062e008c150819900ce006c00f802d00fd0086028800707ba005c00e83db003201541f483e3001e049c1508033056e00840ae818904ae0bac0cb4033862e0d44016c44f046d00860a0800f024e001c1ee82b7055e05740ea816f07de050c1ef8269044d0076007812700220ecc08b80990512013a00cc333066a06242468492802f003c0938019002e11841828333066a007200bc00f024e006401c80e707060f7c00b82e906820cfc00ec0210311005e0078127003200e4073838307be06a400b801d00e2048200ec00f024e006401c80e70706051c1ef4017801e049c01c80e705f6005c242838307bd00660078127078a00cc00e804507b604bc09483ed07be02fc0f48018803b0f14019800f024e001c1ee801d07be04b409483ed07b60a0412c83b300ba018c1f4401d878a00cc016801c8067003c186830507b604bc1f6402d866e0cf4032401d878a)) (q (ReplayFast.packedGroup 3 0x1c261800907c6083400a400780060fb400683df00120f8c00283e5001e049c00383dd062e08c41e2812f07b6035c02984e50765002600183ed000a012a001c00707ba0c5c00283e500220f8c0f1832b00120d9c01f800f024e000a004c00f024e0fbc004800b008e0fa4001c3030005002e00283e50022002a004c3ef00220f8c00283e503c6001c1ee831700120c0c1f48047065500261f7801106e600241ed800f024e117c1a78197002608ac2464013801e049c1e282410252085c10983df02920ec41af401180120f6c0078127060a00441b383ef0662117c0b5834f032e0f141148129031204741ef4011860a) (ReplayFast.packedGroup 1 0x1000601241f14003804a000600183ed06d200241f18003000a0f94007800705420fa4030810d00020f6a003c00307da))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1529872 : (runProg 5 (evenMask 217) (s1529872,get4 s1529872 0) p1529872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h88 h96 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u65 := Z2
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u69 := Z3894
  have u67 := (R (R Z3902 u22 22) u86 86)
  have u20 := (R (R (R Z3980 u22 22) u84 84) u86 86)
  have u97 := (R (R Z4004 u22 22) u86 86)
  have u103 := (R (R Z4007 u22 22) u86 86)
  have u79 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u87 87) u103 103)
  have good : Claims4 f s1529872 := ⟨⟨⟨⟨⟨(R u65 Z22 65),Z2250,Z4048,(R u65 Z22 65)⟩,⟨(R u79 (R u71 Z733 71) 79),Z2591,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1341,(R u121 Z2945 121),Z1341,Z1341⟩,⟨Z1868,Z3569,Z1868,Z1868⟩⟩,⟨⟨(R u65 Z415 65),Z2348,Z4139,(R u65 Z415 65)⟩,⟨(R u65 Z840 65),(R u60 (R u20 Z2662 20) 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1496,(R u121 Z3038 121),Z1496,Z1496⟩,⟨(R u120 Z2051 120),Z3782,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z484,Z2377,Z484,Z484⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u120 Z2791 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1553,(R u121 Z3150 121),Z1553,Z1553⟩,⟨Z2165,Z3958,Z2165,Z2165⟩⟩,⟨⟨(R Z572 u28 28),(R Z2485 u128 128),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1277 121),(R u57 Z2927 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1750,(R Z3261 u128 128),Z1750,Z1750⟩,⟨Z2224,(R (R Z4005 u22 22) u86 86),Z2224,Z2224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2256,Z4060,(R u65 Z64 65)⟩,⟨(R u79 (R u71 Z746 71) 79),Z2641,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1389,(R u121 Z2980 121),Z1389,Z1389⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3589,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z456,Z2361,Z4146,Z456⟩,⟨(R u65 Z851 65),Z2676,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1506,(R u64 (R u60 Z3057 60) 64),Z1506,Z1506⟩,⟨(R u121 Z2093 121),Z3861,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z491,Z2409,Z491,Z491⟩,⟨Z1067,(R u120 Z2834 120),Z1067,Z1067⟩,⟨(R u96 Z1583 96),Z3194,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2169,Z3964,Z2169,Z2169⟩⟩,⟨⟨Z595,(R u121 Z2516 121),Z595,Z595⟩,⟨(R Z1309 u28 28),(R u121 Z2931 121),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R Z1761 u97 97),(R u64 (R u60 Z3276 60) 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2230,(R (R Z4011 u22 22) u86 86),Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2267,Z4106,(R u65 Z69 65)⟩,⟨Z771,Z2645,Z771,Z771⟩,⟨Z1393,(R u60 (R u57 Z3000 57) 60),Z1393,Z1393⟩,⟨(R u101 Z1936 101),Z3708,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z470,Z2368,Z4152,Z470⟩,⟨Z910,(R u101 Z2736 101),Z910,Z910⟩,⟨(R u96 Z1527 96),(R u121 Z3132 121),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 Z2106 121),Z3939,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u79 Z526 79),(R u79 Z2418 79),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u57 Z1242 57),(R u120 (R u88 Z2889 88) 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u79 Z1598 79),(R Z3208 u128 128),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2200,Z3973,Z2200,Z2200⟩⟩,⟨⟨(R u79 Z628 79),(R u121 Z2529 121),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2936 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3433,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u60 Z2235 60),Z4029,(R u60 Z2235 60),(R u60 Z2235 60)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z2325,Z4113,(R u20 Z161 20)⟩,⟨(R u96 Z796 96),(R u20 Z2651 20),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R Z1444 u84 84) u124 124),(R u57 Z3014 57),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u101 Z1941 101),Z3716,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z479,Z2372,Z4160,Z479⟩,⟨(R (R Z916 u84 84) u86 86),(R u120 Z2780 120),(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R u96 Z1538 96),(R u121 Z3142 121),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R Z2140 u58 58),Z3951,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩,⟨⟨(R u79 Z538 79),Z2435,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u121 Z1270 121),(R u57 Z2920 57),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u96 Z1655 96) u128 128),Z3253,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2220,Z3979,Z2220,Z2220⟩⟩,⟨⟨Z699,(R Z2565 u58 58),Z699,Z699⟩,⟨Z1337,(R u121 Z2940 121),Z1337,Z1337⟩,⟨Z1843,Z3512,Z1843,Z1843⟩,⟨(R u60 Z2239 60),Z4042,(R u60 Z2239 60),(R u60 Z2239 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2251,Z4049,(R u65 Z31 65)⟩,⟨(R u79 (R u71 Z736 71) 79),Z2592,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1363 u28 28),(R u121 Z2977 121),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z1869,Z3570,Z1869,Z1869⟩⟩,⟨⟨Z440,Z2356,Z4140,Z440⟩,⟨(R u65 Z843 65),(R u20 Z2663 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1497,(R u121 Z3039 121),Z1497,Z1497⟩,⟨(R u120 Z2054 120),Z3783,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z485,Z2378,Z485,Z485⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u120 Z2793 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1566,Z3158,Z1566,Z1566⟩,⟨Z2166,Z3959,Z2166,Z2166⟩⟩,⟨⟨Z573,(R Z2486 u128 128),Z573,Z573⟩,⟨(R u121 Z1279 121),(R u57 Z2928 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1752,(R Z3262 u128 128),Z1752,Z1752⟩,⟨(R u60 Z2226 60),(R (R Z4008 u22 22) u86 86),(R u60 Z2226 60),(R u60 Z2226 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2258,Z4063,(R u65 Z65 65)⟩,⟨(R u79 (R u71 Z748 71) 79),Z2642,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1390,(R u121 Z2981 121),Z1390,Z1390⟩,⟨(R u101 Z1932 101),Z3653,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z459,Z2365,Z4147,Z459⟩,⟨Z864,(R u120 Z2679 120),Z864,Z864⟩,⟨Z1507,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z1507,Z1507⟩,⟨(R u121 Z2096 121),Z3875,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z493,Z2411,Z493,Z493⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R u120 Z2837 120),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z3205 u128 128),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2174,Z3968,Z2174,Z2174⟩⟩,⟨⟨Z596,(R u121 Z2519 121),Z596,Z596⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2933 121),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R Z1763 u97 97),Z3335,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u60 Z2231 60),(R (R Z4012 u22 22) u86 86),(R u60 Z2231 60),(R u60 Z2231 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z2304 101),Z4107,(R u65 Z70 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z2646,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u96 Z1421 96),(R u60 (R u57 Z3001 57) 60),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u101 Z1937 101),Z3710,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z472,Z2369,Z4153,Z472⟩,⟨(R (R Z911 u84 84) u86 86),(R u101 Z2742 101),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u96 Z1529 96),(R u121 Z3136 121),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2117,(R (R Z3941 u22 22) u86 86),Z2117,Z2117⟩⟩,⟨⟨Z529,Z2420,Z529,Z529⟩,⟨(R u57 Z1248 57),(R u120 (R u88 Z2895 88) 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u96 (R u88 Z1634 88) 96),Z3209,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩,⟨Z2217,Z3974,Z2217,Z2217⟩⟩,⟨⟨Z635,Z2541,Z635,Z635⟩,⟨Z1331,(R u121 Z2937 121),Z1331,Z1331⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3437,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2236,Z4034,Z2236,Z2236⟩⟩⟩,⟨⟨⟨Z182,Z2329,Z4132,Z182⟩,⟨Z797,(R u60 Z2655 60),Z797,Z797⟩,⟨Z1469,(R u57 Z3015 57),Z1469,Z1469⟩,⟨Z2011,Z3763,Z2011,Z2011⟩⟩,⟨⟨Z480,Z2373,Z4161,Z480⟩,⟨Z917,(R u120 Z2781 120),Z917,Z917⟩,⟨(R u96 Z1539 96),(R u121 Z3143 121),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2141 u58 58),Z3952,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩,⟨⟨Z546,(R u64 Z2449 64),Z546,Z546⟩,⟨(R u121 Z1271 121),(R u57 Z2921 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1712,(R Z3258 u128 128),Z1712,Z1712⟩,⟨Z2221,(R (R Z3999 u22 22) u86 86),Z2221,Z2221⟩⟩,⟨⟨Z701,Z2580,Z701,Z701⟩,⟨Z1338,(R u121 Z2941 121),Z1338,Z1338⟩,⟨Z1844,Z3563,Z1844,Z1844⟩,⟨(R u60 Z2240 60),Z4043,(R u60 Z2240 60),(R u60 Z2240 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2253,Z4056,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u79 (R u71 Z740 71) 79),Z2594,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1365 u28 28),(R u121 Z2978 121),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z1870,Z3572,Z1870,Z1870⟩⟩,⟨⟨Z452,Z2358,Z4142,Z452⟩,⟨(R u65 Z845 65),(R u60 (R u20 Z2667 20) 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1498,(R u121 Z3040 121),Z1498,Z1498⟩,⟨(R (R Z2059 u72 72) u103 103),Z3830,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩⟩,⟨⟨Z486,Z2381,Z486,Z486⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z2796,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u96 Z1580 96),(R u64 Z3160 64),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2167,(R (R Z3961 u22 22) u86 86),Z2167,Z2167⟩⟩,⟨⟨Z593,(R Z2487 u128 128),Z593,Z593⟩,⟨(R u121 Z1280 121),(R (R u57 Z2929 57) u58 58),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1753,(R u64 (R u60 Z3265 60) 64),Z1753,Z1753⟩,⟨Z2227,(R (R Z4009 u22 22) u86 86),Z2227,Z2227⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2260,Z4064,(R u65 Z67 65)⟩,⟨(R u79 (R u71 Z749 71) 79),Z2643,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1391,(R u121 Z2982 121),Z1391,Z1391⟩,⟨(R u101 Z1933 101),Z3658,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z467,Z2366,Z4148,Z467⟩,⟨(R u20 Z879 20),(R u120 Z2685 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1510,(R u57 Z3112 57),Z1510,Z1510⟩,⟨(R u121 Z2100 121),Z3876,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z503,Z2414,Z503,Z503⟩,⟨Z1235,Z2843,Z1235,Z1235⟩,⟨(R u96 Z1586 96),(R Z3206 u128 128),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2193,Z3971,Z2193,Z2193⟩⟩,⟨⟨Z597,(R u121 Z2523 121),Z597,Z597⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2934 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1765,Z3337,Z1765,Z1765⟩,⟨(R u60 Z2233 60),(R (R Z4015 u22 22) u86 86),(R u60 Z2233 60),(R u60 Z2233 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z2310 101),Z4109,(R u65 Z71 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z2647,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1426 96),(R u60 (R u57 Z3002 57) 60),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u101 Z1938 101),Z3712,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z476,Z2370,Z4156,Z476⟩,⟨(R (R Z912 u84 84) u86 86),Z2748,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u96 Z1530 96),(R u121 Z3137 121),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2132,Z3943,Z2132,Z2132⟩⟩,⟨⟨(R u79 Z531 79),(R u79 Z2424 79),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u121 Z1265 121),(R (R u120 Z2906 120) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z3210 u128 128),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2218,Z3975,Z2218,Z2218⟩⟩,⟨⟨Z652,Z2544,Z652,Z652⟩,⟨Z1335,(R u121 Z2938 121),Z1335,Z1335⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3508,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u60 Z2237 60),Z4038,(R u60 Z2237 60),(R u60 Z2237 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z2341,Z4135,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u96 Z800 96),(R u60 (R u20 Z2656 20) 60),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1494,(R u121 Z3036 121),Z1494,Z1494⟩,⟨Z2048,Z3776,Z2048,Z2048⟩⟩,⟨⟨Z482,Z2374,Z4167,Z482⟩,⟨(R u20 Z926 20),Z2784,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u96 Z1542 96),(R u121 Z3144 121),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2143 u58 58),Z3953,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩,⟨⟨(R Z569 u28 28),(R Z2482 u128 128),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1274 121),(R u57 Z2922 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1726,(R Z3259 u128 128),Z1726,Z1726⟩,⟨Z2222,(R (R Z4000 u22 22) u86 86),Z2222,Z2222⟩⟩,⟨⟨Z703,Z2588,Z703,Z703⟩,⟨Z1339,(R u121 Z2943 121),Z1339,Z1339⟩,⟨Z1849,Z3564,Z1849,Z1849⟩,⟨(R u60 Z2242 60),Z4044,(R u60 Z2242 60),(R u60 Z2242 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2254,Z4058,(R u65 Z63 65)⟩,⟨(R u79 (R u71 Z745 71) 79),Z2627,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1388,(R u121 Z2979 121),Z1388,Z1388⟩,⟨(R u101 Z1891 101),Z3574,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z453,Z2359,Z4145,Z453⟩,⟨(R u65 Z847 65),(R u120 Z2674 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1500,(R u121 Z3041 121),Z1500,Z1500⟩,⟨(R u57 Z2067 57),Z3833,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z487,Z2388,Z487,Z487⟩,⟨Z1023,(R u120 Z2833 120),Z1023,Z1023⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z3183 u58 58),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2168,Z3963,Z2168,Z2168⟩⟩,⟨⟨Z594,(R u57 Z2490 57),Z594,Z594⟩,⟨Z1288,(R u121 Z2930 121),Z1288,Z1288⟩,⟨Z1755,(R u64 (R u60 Z3270 60) 64),Z1755,Z1755⟩,⟨(R u60 Z2229 60),(R (R Z4010 u22 22) u86 86),(R u60 Z2229 60),(R u60 Z2229 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2262,Z4105,(R u65 Z68 65)⟩,⟨(R u79 (R u71 Z751 71) 79),Z2644,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1392,Z2999,Z1392,Z1392⟩,⟨(R u101 Z1934 101),Z3660,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z469,Z2367,Z4151,Z469⟩,⟨Z899,(R u101 Z2729 101),Z899,Z899⟩,⟨Z1519,(R u57 Z3118 57),Z1519,Z1519⟩,⟨(R u121 Z2102 121),Z3881,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u79 Z525 79),(R u79 Z2415 79),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u57 Z1239 57),(R u120 Z2888 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z3207 u128 128),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2198,Z3972,Z2198,Z2198⟩⟩,⟨⟨Z598,(R u121 Z2525 121),Z598,Z598⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2935 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1799,Z3339,Z1799,Z1799⟩,⟨Z2234,(R (R Z4016 u22 22) u86 86),Z2234,Z2234⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z2311 101),Z4112,Z141⟩,⟨(R u96 (R u79 Z794 79) 96),(R u60 Z2649 60),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1432 96),(R u60 (R u57 Z3003 57) 60),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u101 Z1939 101),Z3713,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z478,Z2371,Z4157,Z478⟩,⟨(R (R Z913 u84 84) u86 86),Z2753,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1533,(R u121 Z3138 121),Z1533,Z1533⟩,⟨(R Z2138 u58 58),Z3948,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨Z535,(R u79 Z2427 79),Z535,Z535⟩,⟨(R u121 Z1268 121),(R u57 Z2919 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z3211,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2219,Z3978,Z2219,Z2219⟩⟩,⟨⟨Z690,(R Z2563 u58 58),Z690,Z690⟩,⟨Z1336,(R u121 Z2939 121),Z1336,Z1336⟩,⟨Z1818,Z3509,Z1818,Z1818⟩,⟨Z2238,Z4041,Z2238,Z2238⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z2342,Z4138,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u96 Z803 96),(R u60 Z2661 60),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1495,(R u121 Z3037 121),Z1495,Z1495⟩,⟨(R u120 Z2049 120),Z3780,(R u120 Z2049 120),(R u120 Z2049 120)⟩⟩,⟨⟨Z483,Z2375,Z483,Z483⟩,⟨Z958,(R u120 Z2790 120),Z958,Z958⟩,⟨(R Z1551 u86 86),(R u121 Z3149 121),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2164,Z3955,Z2164,Z2164⟩⟩,⟨⟨(R Z570 u28 28),(R Z2484 u128 128),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1276 121),(R u57 Z2926 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1749,(R Z3260 u128 128),Z1749,Z1749⟩,⟨Z2223,(R (R Z4001 u22 22) u86 86),Z2223,Z2223⟩⟩,⟨⟨Z704,Z2589,Z704,Z704⟩,⟨Z1340,(R u121 Z2944 121),Z1340,Z1340⟩,⟨Z1865,Z3568,Z1865,Z1865⟩,⟨(R u60 Z2243 60),Z4045,(R u60 Z2243 60),(R u60 Z2243 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1529872 ok1529872)
