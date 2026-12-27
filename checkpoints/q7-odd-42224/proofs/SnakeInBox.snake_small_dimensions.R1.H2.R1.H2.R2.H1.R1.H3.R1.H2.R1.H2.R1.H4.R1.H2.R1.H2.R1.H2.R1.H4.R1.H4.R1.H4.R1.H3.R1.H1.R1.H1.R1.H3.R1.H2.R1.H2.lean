import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2459345 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 97318390292645) (lf 1695943) (lf 140203773452463)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 6376104027) (lf 2056315)) (node (node (lf 981886983952621714) (lf 16107724912) (lf 981886983952621714) (lf 981886983952621714)) (lf 8388976669) (lf 141302345490641) (lf 3227907)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 16175145191) (lf 3514795))) (node (node (node (lf 11074084997) (lf 13422362648) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 132506252353681) (lf 132507192107185)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 93696104730989123407855638) (lf 68725987057693) (lf 16846119099)) (node (node (lf 6375612447) (lf 14362992726) (lf 6375612447) (lf 6375612447)) (lf 96111964126363120197550110) (lf 15369789603) (lf 3178773)) (node (lf 15369412773) (lf 8486430125394151096454) (lf 1941613) (lf 3359091))) (node (node (node (lf 1368199) (lf 10469531676) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 120960574963860) (lf 811091)) (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (lf 4362543129) (lf 139103322218653) (lf 14093884496544902398014)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 1062977070777794724) (lf 3408183)) (node (lf 12282355879) (lf 12175328519692063703106) (lf 130307900350637) (lf 3383707))) (node (node (node (lf 918828892453707908) (lf 105564659515436) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 9076798001593970114710) (lf 1040503)) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (lf 8389140539) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 123708011454621) (lf 138553766936676) (lf 123708011454621) (lf 123708011454621)) (lf 140750441808032) (lf 9076870068535266164902) (lf 3293511)) (node (lf 127555161325704) (lf 14027432133) (lf 9298226494919463764140) (lf 12482723847)))) (node (node (node (node (lf 1335429) (lf 16107233392) (lf 1335429) (lf 1335429)) (lf 130303739125925) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 14026940557) (lf 12080242740) (lf 14026940557) (lf 14026940557)) (lf 1482805) (lf 14832853147) (lf 8389615675)) (node (node (lf 121506840682651) (lf 13422420040) (lf 121506840682651) (lf 121506840682651)) (lf 69823350956091) (lf 1153045214564942032) (lf 3293443)) (node (lf 55528894275589) (lf 125907571875973) (lf 15638241481) (lf 3359079))) (node (node (node (lf 13221601413) (lf 14362001432) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 14430150867) (lf 141303419347121)) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (lf 855784546461073558) (lf 105180088500219139439820828) (lf 1711436586065690716)) (node (node (lf 6375596055) (lf 15302516836) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 8634112179769926238370) (lf 3178785)) (node (lf 125905692565637) (lf 114912455614661) (lf 68726792478821) (lf 3408249))) (node (node (node (lf 9731907717) (lf 13892812828) (lf 9731907717) (lf 9731907717)) (lf 11215908654132681342992) (lf 6376054855) (lf 2056439)) (node (node (lf 117110136348821) (lf 126456320278586) (lf 117110136348821) (lf 117110136348821)) (lf 105015911211163) (lf 139103053652125) (lf 141304358887615)) (node (node (lf 18143888220177) (lf 123159664394326) (lf 18143888220177) (lf 18143888220177)) (lf 9371810785588751483038) (lf 108203214755541699262988326) (lf 3244349)) (node (lf 127005875364007) (lf 1925325) (lf 132507057823917) (lf 3506559))) (node (node (node (lf 647215) (lf 11543371820) (lf 647215) (lf 647215)) (lf 132504104607889) (lf 6510272537) (lf 8523800679)) (node (node (lf 963857191810515078) (lf 139650862661696) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959791645) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 1008911880453079184) (lf 139654889193596) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 811075) (lf 7047274597) (lf 3244363)) (node (lf 129205167038635) (lf 15906480325) (lf 69826572574823) (lf 1597447)))) (node (node (node (node (lf 1335443) (lf 10469212184) (lf 1335443) (lf 1335443)) (lf 1062946280693907620) (lf 123709085556937) (lf 62129722499121)) (node (node (lf 11879587985) (lf 123157382692916) (lf 11879587985) (lf 11879587985)) (lf 12148162708) (lf 14698569883) (lf 17114833147)) (node (node (lf 720662262378037388) (lf 123158724870216) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956079) (lf 1153045214564843680) (lf 3383707)) (node (lf 15369281699) (lf 7822338331541218279556) (lf 16040960235) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 16107044888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226795) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (lf 1107989974220062870) (lf 139103053766869) (lf 1153060609606910172)) (node (node (lf 10805829783) (lf 16107823216) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 13134550210374361710628) (lf 3211559)) (node (lf 30239724199971) (lf 936859236700815496) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 12953460911) (lf 103367511432038389123694614) (lf 2056419)) (node (node (lf 954862087049461892) (lf 12885450816) (lf 954862087049461892) (lf 954862087049461892)) (lf 1126004372998078634) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 4362592313) (lf 131407277777095) (lf 3375425)) (node (lf 15637733541) (lf 1925315) (lf 139104127590605) (lf 10469212167))) (node (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 794709) (lf 7986667575)) (node (node (lf 102814874558611) (lf 14228676692) (lf 102814874558611) (lf 102814874558611)) (lf 4362510365) (lf 9371954918371161129118) (lf 1157564759124345056)) (node (lf 11208532131) (lf 1859779) (lf 7584161893) (lf 3244369)) (node (lf 129205167022243) (lf 15906480269) (lf 132507192090855) (lf 1695751)))) (node (node (node (node (lf 1089541) (lf 12482723864) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 132505178579089) (lf 13577312604388730732592)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 68725987057755) (lf 17114816747)) (node (node (lf 990879889489035404) (lf 139651399532616) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823216705583) (lf 7181475939) (lf 3244303)) (node (lf 12148121765) (lf 56630687899719) (lf 16846282987) (lf 3408241))) (node (node (node (lf 319495) (lf 98966515908636) (lf 319495) (lf 319495)) (lf 16040583343) (lf 12544200348022960848916) (lf 1007735)) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (lf 4362543159) (lf 139103322218709) (lf 140754468831452)) (node (node (lf 12819095707) (lf 17047347326) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 1062977070778040516) (lf 3326257)) (node (lf 10847144907794593103878) (lf 1044949476249731208) (lf 132507057873125) (lf 3391869))) (node (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 999917328870719638) (lf 1859763)) (node (node (lf 47832447000599) (lf 13893107776) (lf 47832447000599) (lf 47832447000599)) (lf 9224227823600260169882) (lf 69825364451415) (lf 9445881518900173848766)) (node (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (lf 140750441922736) (lf 9076870068535266394310) (lf 3178821)) (node (lf 127555161342116) (lf 5436448837) (lf 9298240007368016167116) (lf 12080021511))) (node (node (node (lf 1433759) (lf 138550008840236) (lf 1433759) (lf 1433759)) (lf 12550840499) (lf 794697) (lf 16577781975)) (node (node (lf 120409073901723) (lf 15033983072) (lf 120409073901723) (lf 120409073901723)) (lf 8389140509) (lf 6510338129) (lf 1157563658807279808)) (node (lf 11476983971) (lf 55530236715013) (lf 132506789404901) (lf 3277149)) (node (lf 1417261) (lf 647239) (lf 132507192058031) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390292621) (lf 1827023) (lf 8855513644349823500462)) (node (node (lf 5436088337) (lf 12080144436) (lf 5436088337) (lf 5436088337)) (lf 12282388627) (lf 6376087635) (lf 8523849851)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 11658630516849915559964) (lf 141302345474257) (lf 3252619)) (node (lf 1351717) (lf 112713432342661) (lf 15638257865) (lf 3375461))) (node (node (node (lf 13221568645) (lf 647192) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 8855378520966094717072) (lf 141303419347177)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 93696104703966975552176150) (lf 68725718556749) (lf 9372081034554964132026)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 106115691405495) (lf 15772475619) (lf 3277079)) (node (lf 15369281669) (lf 8486466157489704943750) (lf 62129722712165) (lf 3391859))) (node (node (node (lf 1630343) (lf 13087506460) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 117112082825364) (lf 811059)) (node (node (lf 117110136283283) (lf 117660227125306) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 139103053717709) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 1892455) (lf 3424567)) (node (lf 15503581351) (lf 1695949) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 385041) (lf 11543273516) (lf 385041) (lf 385041)) (lf 12953460881) (lf 712789) (lf 974951)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 3959857197) (lf 123710025195679) (lf 141304358904033)) (node (node (lf 123708011454609) (lf 138553901154406) (lf 123708011454609) (lf 123708011454609)) (lf 565315) (lf 9076870067985174806694) (lf 3342663)) (node (lf 102816082665643) (lf 14832771277) (lf 9298240007367613317292) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 16912449543) (lf 1597573) (lf 1597573)) (lf 130303739125901) (lf 62128917192777) (lf 1974385)) (node (node (lf 10805715081) (lf 13893009460) (lf 10805715081) (lf 10805715081)) (lf 3557072917) (lf 14967070931) (lf 8523833451)) (node (node (lf 121506572230805) (lf 13893173320) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211759) (lf 1013431976714698912) (lf 3350935)) (node (lf 10773132750418740527108) (lf 125908377247941) (lf 16175145161) (lf 3408231))) (node (node (node (lf 11074183301) (lf 15033171992) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 14698586323) (lf 132507057660081)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 1107989974220161190) (lf 123709890978005) (lf 141304224768237)) (node (node (lf 6375858207) (lf 15435874383) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 1876069) (lf 3178789)) (node (lf 125906229436549) (lf 110514274869385) (lf 68727060930661) (lf 3424633))) (node (node (node (lf 13490004101) (lf 116558702215196) (lf 13490004101) (lf 13490004101)) (lf 11879702701) (lf 6376054807) (lf 2023651)) (node (node (lf 117110136283269) (lf 131953878499386) (lf 117110136283269) (lf 117110136283269)) (lf 138001528610971) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588483047582) (lf 108203214782563847118569510) (lf 3277117)) (node (lf 8486322024707295297670) (lf 1794255) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 13892943916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 712777) (lf 8523800663)) (node (node (lf 963870386419851398) (lf 13423370312) (lf 963870386419851398) (lf 963870386419851398)) (lf 8389091373) (lf 140202699612375) (lf 141304224686273)) (node (lf 1335331) (lf 1614019) (lf 57731273498697) (lf 3260747)) (node (lf 102816082649251) (lf 13758931085) (lf 62129856897071) (lf 1597575)))) (node (node (node (node (lf 1597587) (lf 11543085080) (lf 1597587) (lf 1597587)) (lf 1062946280693907596) (lf 132505178579145) (lf 13577312605488510992464)) (node (node (lf 14027071633) (lf 125356405981236) (lf 14027071633) (lf 14027071633)) (lf 99517749035156) (lf 16846119067) (lf 16980599019)) (node (node (lf 990879889489084564) (lf 125357748158536) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823350956063) (lf 1153045214430625952) (lf 3211529)) (node (lf 99517413499043) (lf 8412634141899923931268) (lf 15906726115) (lf 3162479))) (node (node (node (lf 1105927) (lf 16912449560) (lf 1105927) (lf 1105927)) (lf 16040452267) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 9076653868811560468630) (lf 121510733455517) (lf 140754468946156)) (node (node (lf 12819112095) (lf 16912449615) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 13134568226422339960868) (lf 3227943)) (node (lf 56628540137507) (lf 8560226109437932765320) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 126454307012636) (lf 95117487743109) (lf 95117487743109)) (lf 16174686383) (lf 118211661586583) (lf 2056403)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 1126004372998078618) (lf 69825498701915) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 4362592305) (lf 131407143526567) (lf 3440961)) (node (lf 11879637129) (lf 1925339) (lf 139104127590573) (lf 10470088732))) (node (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 6510256153) (lf 17114783975)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 8389140533) (lf 9371954918370892693662) (lf 1157564759124345024)) (node (lf 11476967587) (lf 1613893) (lf 62129454227529) (lf 3227987)) (node (lf 1053937981860438178) (lf 8707854109071898083468) (lf 140203907735787) (lf 1105999)))) (node (node (node (node (lf 4630683653) (lf 12885426200) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 132506252353737) (lf 132507192107241)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 34638441930791) (lf 68725718605909) (lf 17114816731)) (node (node (lf 1302559) (lf 14227767375) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 6778806307) (lf 3260687)) (node (lf 11611185285) (lf 98530627489893313900199942) (lf 16040943787) (lf 3441009))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (lf 8781505959783715651750) (lf 117112149942421) (lf 974899)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 3825655833) (lf 123709890928797) (lf 2089087)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 1062977070778040484) (lf 3391797)) (node (lf 11745419427) (lf 647245) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 98967589650476) (lf 112711552966797) (lf 112711552966797)) (lf 16174686381) (lf 1108007568553951382) (lf 1728691)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 4362559541) (lf 69825364418591) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (lf 140750441922720) (lf 9076870068535266394278) (lf 3195205)) (node (lf 1044931881714614408) (lf 7315529805) (lf 9298240007368016167084) (lf 12080701492))) (node (node (node (lf 1695903) (lf 139649520484396) (lf 1695903) (lf 1695903)) (lf 12148170915) (lf 794649) (lf 16577781943)) (node (node (lf 120409073868947) (lf 15301640259) (lf 120409073868947) (lf 120409073868947)) (lf 3557138461) (lf 123710025212113) (lf 3162371)) (node (lf 12013854883) (lf 55531042086981) (lf 128108608659657) (lf 3244383)) (node (lf 3288703013) (lf 778319) (lf 140203907735727) (lf 14362001415))))) (node (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (lf 130304007577771) (lf 1958095) (lf 9372026984762365821102)) (node (node (lf 5436219409) (lf 13087703092) (lf 5436219409) (lf 5436219409)) (lf 12550824099) (lf 14967087323) (lf 8389615723)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 123709890896033) (lf 3260675)) (node (lf 55528894275619) (lf 125908377215173) (lf 132506789388489) (lf 3391845))) (node (node (node (lf 10000375941) (lf 1695768) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 8855446076609906966672) (lf 132507057856721)) (node (node (lf 10403111059) (lf 12214460470) (lf 10403111059) (lf 10403111059)) (lf 93696104730989123407757334) (lf 51132995575837) (lf 2072701)) (node (node (lf 6375596059) (lf 15034081376) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 15504007331) (lf 3522841)) (node (lf 99517413499013) (lf 1646665) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 990909030104334484) (lf 679987)) (node (node (lf 99516339626117) (lf 123157785346106) (lf 99516339626117) (lf 99516339626117)) (lf 105015911276715) (lf 121510330736797) (lf 14093884494345342271550)) (node (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 9371810785588751548590) (lf 108203214782563847118798918) (lf 3473719)) (node (lf 15503646887) (lf 1679555) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 647185) (lf 13087637548) (lf 647185) (lf 647185)) (lf 16174817457) (lf 6510272585) (lf 974935)) (node (node (lf 118209782210711) (lf 131954281152576) (lf 118209782210711) (lf 118209782210711)) (lf 3959857181) (lf 140202833862871) (lf 141304358904001)) (node (node (lf 864779649745649808) (lf 139653412798566) (lf 864779649745649808) (lf 864779649745649808)) (lf 581699) (lf 1908841) (lf 3162443)) (node (lf 102815948431523) (lf 15906513101) (lf 1957999) (lf 12885426183)))) (node (node (node (node (lf 1204359) (lf 16912539772) (lf 1204359) (lf 1204359)) (lf 130303739076749) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 11879456905) (lf 116560312827956) (lf 11879456905) (lf 11879456905)) (lf 11363446580124630417428) (lf 16846151899) (lf 8523833435)) (node (node (lf 121506572230797) (lf 116561655005256) (lf 121506572230797) (lf 121506572230797)) (lf 35738356211743) (lf 1153045214564941984) (lf 3416479)) (node (lf 11611185315) (lf 117111747289221) (lf 7449960547) (lf 3424615))) (node (node (node (lf 13221666949) (lf 15301640216) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 14295916691) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161174) (lf 139103322218715) (lf 139105067180253)) (node (node (lf 86441664369572614550798358) (lf 15436734566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691372703) (lf 13134568226422340206660) (lf 3227941)) (node (lf 8412526040113556504708) (lf 128106595147913) (lf 62129722662989) (lf 3449251))) (node (node (node (lf 13490069641) (lf 117658213859356) (lf 13490069641) (lf 13490069641)) (lf 106114751783085) (lf 52232641470487) (lf 2023635)) (node (node (lf 810733704834072708) (lf 138550948364346) (lf 810733704834072708) (lf 810733704834072708)) (lf 102816351084699) (lf 9298167940976811278492) (lf 140204578824415)) (node (node (lf 35736342732817) (lf 126458199326806) (lf 35736342732817) (lf 35736342732817)) (lf 9371806279240076607646) (lf 131407277777123) (lf 3326271)) (node (lf 11879637157) (lf 1925327) (lf 139104396091565) (lf 196615))) (node (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 3691421747) (lf 712729) (lf 8523800631)) (node (node (lf 84626873552489231146975240) (lf 1597519) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8389091357) (lf 140202699579551) (lf 141304224555201)) (node (lf 2617548835) (lf 1630403) (lf 7584161895) (lf 3342667)) (node (lf 129204361715875) (lf 15906611405) (lf 69826572574767) (lf 13422362631)))) (node (node (node (node (lf 1597603) (lf 12080021528) (lf 1597603) (lf 1597603)) (lf 1062944631225090188) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 14027202705) (lf 126455917625396) (lf 14027202705) (lf 14027202705)) (lf 99517749035156) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 131954818023496) (lf 990879889489084556) (lf 990879889489084556)) (lf 34638576148511) (lf 1859683) (lf 3162383)) (node (lf 125905692565667) (lf 8412670172895966150788) (lf 16846266603) (lf 3285391))) (node (node (node (lf 73735) (lf 17046683672) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558581) (lf 139103053766813) (lf 140754468946140)) (node (node (lf 14966595743) (lf 16913129596) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 130307497681093) (lf 3309863)) (node (lf 56628540203047) (lf 1044945627757707400) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 135804116066455) (lf 2056371)) (node (node (lf 30238247673875) (lf 109964048269376) (lf 30238247673875) (lf 30238247673875)) (lf 1126004372998013082) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 87046200935750735069642768) (lf 125359358771296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238511067168) (lf 127008828350631) (lf 3522881)) (node (lf 15637733513) (lf 1053962173398220994) (lf 130307497500845) (lf 11543085063))) (node (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 696393) (lf 17114783959)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 4362444829) (lf 9371950412022486253726) (lf 1157564759124213952)) (node (lf 12013838499) (lf 55530505183301) (lf 7047258185) (lf 3391829)) (node (lf 1053944579064430763) (lf 1695823) (lf 132507192090799) (lf 1695879)))) (node (node (node (node (lf 4630814725) (lf 548888) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 123709085524113) (lf 141303419363565)) (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 93694038668630720082395158) (lf 68725987057749) (lf 17114816699)) (node (node (lf 2214846487) (lf 14228774996) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 15504023779) (lf 3293455)) (node (lf 15369347237) (lf 127008023060679) (lf 15772442795) (lf 3457393))) (node (node (node (lf 1122439) (lf 102265050841116) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 121510330671253) (lf 1007715)) (node (node (lf 83418980732527781374738436) (lf 12482895930) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362543157) (lf 139103322218701) (lf 14093884496544902529118)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 1044961022799544484) (lf 3522869)) (node (lf 12282290339) (lf 745551) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 918820095555379332) (lf 100067101294636) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766673) (lf 1108003719927611542) (lf 1126035161941164210)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 4362559533) (lf 105784551419033653416149022) (lf 141304359002353)) (node (node (lf 106113677893777) (lf 139653010145376) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231053472) (lf 8781695141208057757862) (lf 3227973)) (node (lf 127554490237064) (lf 6241755205) (lf 8855504637150434525356) (lf 12214255623))) (node (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 12148170899) (lf 598041) (lf 16577650871)) (node (node (lf 837756402579759250) (lf 15302418532) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389042221) (lf 141302345490653) (lf 3187075)) (node (lf 12013887651) (lf 97926090784102505085681668) (lf 15638257893) (lf 3318163)) (node (lf 7315267629) (lf 909391) (lf 140203773485287) (lf 14362402902))))) (node (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (lf 95119232770189) (lf 1712209) (lf 9372026984762097385646)) (node (node (lf 10805715085) (lf 109963242962996) (lf 10805715085) (lf 10805715085)) (lf 12550824083) (lf 16846135515) (lf 8389615707)) (node (node (lf 88521223397517) (lf 17047249022) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244535) (lf 141302345474209) (lf 3285391)) (node (lf 55528894341157) (lf 117111478853765) (lf 16175145189) (lf 3424613))) (node (node (node (lf 11074117765) (lf 14227767320) (lf 11074117765) (lf 11074117765)) (lf 11879702699) (lf 102157552558725185994768402) (lf 132507057856689)) (node (node (lf 12013723795) (lf 13893025846) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 68725718556701) (lf 8389501021)) (node (node (lf 4228112407) (lf 15301640271) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 15772442787) (lf 3522847)) (node (lf 125906229502117) (lf 4899528773) (lf 62129722712109) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 10469629980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446929) (lf 120960574849172) (lf 13651140118577370775602)) (node (node (lf 117108525670533) (lf 125356808634426) (lf 117108525670533) (lf 117108525670533)) (lf 105015911276699) (lf 139103053717661) (lf 141304358953151)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588751548574) (lf 108203214782563847118798886) (lf 3522871)) (node (lf 127005875298467) (lf 1794253) (lf 132507057823949) (lf 3473791))) (node (node (node (lf 647199) (lf 109962706092076) (lf 647199) (lf 647199)) (lf 16174686353) (lf 794711) (lf 974903)) (node (node (lf 819742003734659206) (lf 138551351017536) (lf 819742003734659206) (lf 819742003734659206)) (lf 8389091381) (lf 123710025162911) (lf 141304358772929)) (node (node (lf 1008894837821505680) (lf 138554572243056) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 680003) (lf 62129454243941) (lf 3195211)) (node (lf 129204227498147) (lf 14832738501) (lf 69826572574827) (lf 12886007872)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 792728653582860428) (lf 101553310987325458780586000) (lf 62129856716849)) (node (node (lf 14026940553) (lf 117659824472116) (lf 14026940553) (lf 14026940553)) (lf 12148162724) (lf 14967070875) (lf 8523833403)) (node (node (lf 121506572181645) (lf 117661166649416) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956087) (lf 9445746397716005126304) (lf 3547567)) (node (lf 12148056227) (lf 125908377182341) (lf 109412288176133265261609002) (lf 3457383))) (node (node (node (lf 13221798021) (lf 15435874328) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 1107986125593821334) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 10805829787) (lf 16107044943) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 13134568226422340206628) (lf 3309861)) (node (lf 1368103) (lf 1044949476249747652) (lf 62129722662957) (lf 3473785))) (node (node (node (lf 900799099506311300) (lf 123155772080156) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030849709) (lf 52232641372183) (lf 2023603)) (node (node (lf 954848892909928580) (lf 139650460008506) (lf 954848892909928580) (lf 954848892909928580)) (lf 855786745484361882) (lf 9298154428528259072156) (lf 140203773386943)) (node (node (lf 53330676293661) (lf 131955757547606) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 128108608643271) (lf 3350935)) (node (lf 11208532105) (lf 1794243) (lf 132507057627309) (lf 1105944))) (node (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 6510256201) (lf 7986798647)) (node (node (lf 102815008792731) (lf 1695939) (lf 102815008792731) (lf 102815008792731)) (lf 4362510381) (lf 8265145767599913156766) (lf 141303419248833)) (node (lf 2885984291) (lf 1728707) (lf 7047274569) (lf 3211601)) (node (lf 129205167055019) (lf 14832738445) (lf 110621361574202983892762670) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 12214255640) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693858444) (lf 123709085556881) (lf 13577312605488242360368)) (node (node (lf 7674638256168252833928) (lf 131953475846196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148048020) (lf 1810525) (lf 16980598971)) (node (node (lf 990878240020267148) (lf 138551887888456) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216705591) (lf 6913040483) (lf 3211535)) (node (lf 125906229436579) (lf 1630279) (lf 15906726059) (lf 3375473))) (node (node (node (lf 188423) (lf 94568469331996) (lf 188423) (lf 188423)) (lf 16040452263) (lf 6241820741) (lf 9445818463007429755056)) (node (node (lf 29138736029701) (lf 105565599039546) (lf 29138736029701) (lf 29138736029701)) (lf 3825655861) (lf 123709890928845) (lf 139105000063196)) (node (node (lf 10671579287) (lf 17046683727) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 130307497435301) (lf 3178801)) (node (lf 10846928735012479320070) (lf 1044949476249747592) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 12953460909) (lf 1108007568553951430) (lf 1859795)) (node (node (lf 30238650343447) (lf 12885549120) (lf 30238650343447) (lf 30238650343447)) (lf 1126002723126591642) (lf 69825498701855) (lf 9445881521099197104318)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 106115624206496) (lf 131407143297191) (lf 3547567)) (node (lf 96768164659336) (lf 1679437) (lf 139104127393965) (lf 11543830572))) (node (node (node (lf 1433735) (lf 131952938975276) (lf 1433735) (lf 1433735)) (lf 12282405043) (lf 696345) (lf 17114783927)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 8389140525) (lf 1843297) (lf 1157564758318907584)) (node (lf 15235063971) (lf 55531042054213) (lf 7584161865) (lf 3490135)) (node (lf 1053944579064422562) (lf 663631) (lf 140203907735783) (lf 14227767303)))) (node (node (node (node (lf 10000343173) (lf 1597464) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 132505178546321) (lf 132507192107217)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 93696104730989123407855654) (lf 68725987057741) (lf 16846250171)) (node (node (lf 4228128799) (lf 14362001487) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 15772459235) (lf 3326223)) (node (lf 12148056197) (lf 7896134315035445444742) (lf 9224444023324234498218) (lf 3482023))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (lf 62125695688749) (lf 120960574963908) (lf 1007667)) (node (node (lf 99516339626131) (lf 13893058618) (lf 99516339626131) (lf 99516339626131)) (lf 3825639449) (lf 123709890863261) (lf 14093884496544902529086)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 1062975421309026468) (lf 3359031)) (node (lf 15503515811) (lf 876623) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607917) (lf 1108007568553853078) (lf 2023543)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362559517) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 123705863938193) (lf 131956697071716) (lf 123705863938193) (lf 123705863938193)) (lf 1153027620231053472) (lf 9076843046387410583718) (lf 3227975)) (node (lf 127555161342088) (lf 7315628109) (lf 9298240007368015970476) (lf 12214919222))) (node (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 1794139) (lf 206716105719864)) (node (node (lf 981871590655615122) (lf 15436636262) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389042205) (lf 123710025212065) (lf 3195139)) (node (lf 15235113123) (lf 117111747322053) (lf 132506789404873) (lf 3342687)) (node (lf 7315234853) (lf 1712335) (lf 131407411994799) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2459345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd61cc8af38a2e1512578c65308812bbe064829095db04ec0804aeb8bae2b4a574c65515cf06841474ae5834e0a52571c3eb0a7d2b8607182ae916b199c45a47698ed20f0256fc5170a5911ce2398834959b02945664add833a14ea4b2c66312c92b6e32885890a752b663488aa188ee20d252ac691120e24e452a86930ca62a8256bc1bd05552b5612b82168ef30e2c29f476b8ef21c1e1e087070ed52b4e02d821695a3194c54e4acf845e05e40fb4acd826e04024c4c6510a3e26243584389871214f2565c1e904292b2655881a303ba14ec29e83e900460e42563c51d0cf20e742bd855e958b00dc01c82a2957312c455c4ac384fe0c8c1694ac181422afe24480fe957b068c0ee4721826a024403f40bd800602f437d87b30e412ace3298ab295770e2c21f4ab98856111255bc51d070a15ec29e4ab3887e1a4c34a838b07a92ac60d1838f0a7926664cc8a99908a11f4408499995322a544cc4aab8b7618b24ccc84f0aca21244218999155e21341ce86791562215420d83af15662aac1ea8ab58be2148c2ac4aab86fe2aaa559c4df085e115a558c679073a15942b88851155610a44d68385087e13ec1d74aaf88da2042556c42b087d266642785651092210c3e988530ada15a442a88510836266442683a308c60ebc1c2884a9333213c2b688550ad221442b2884910862664555c84b155311dc4084aa784a601fa4ccc429070a10fc4cc8aa58b722a8e28f85389543262c54e4a9995322a544274a358d2228d254cca990cfd2a7e2c58636953b0dfc21f4a9b84d2095403f4a99952e216432f86630cca214c42684e5102211f423b884510960e744d64a978cc219fa3b2c091045a01fa37ec6fd0eca0f0254ac47b10212a4e28b852e9523091c2068618951f0e8c2c1839e951b0b4c24786da95171644302823904660b42362c39d1466195c2af46c38276123c27846398d8a18e43614a898c7618fc3604a8792861ba449e4a858bf6094c31a4a8384ae299a540c66d062e0a82506c6e9141929fe537807f066f03bc19b82d294df078c5374a6983c629a253ec26503c129ee1c2853894f302841484a778bd2184a53ac6510d6d29ce33e82ac93af1b844eb4a71873a11823b3c767078129be19a82d094db0cec19e807e94d7139433a86d494d303bc03f4a67831a075a532c1e505ad298e2638a618852110252fc6970d3a25a2510c325144129760978a4585a60b5c0998a4494b7092c03f4a5986720ab252bc6570881270605f829092f71f3c40f89c112f60a3a52ac6930d2a0f524edc84f10ae216441b86df13b5294e17782db10bd2946198833300fd27960ef817103c11e264f28788949f0c8c1564a4d85e620ca525c1e50421292617782f310f1291e1438285002d2916118807e9487064c14a4a418ba614ea51fc193051d28f62e2853a9477066412d81e094730fa41f386b0946f1a443584a358bee1b4a519c39d0cf21172386c70d144928c6325853a93b71a444ed4a2f855a28b632482d29457118c4144a29870a14f239dc66704da0adc39d828c944f09b415b828c944b145c2b4853094470cbc33b86d294430c9c03f4a1d8382287419582b18c9e0ac250fc22b026601fa50ec32b0551286e1ff8401076d2866128807e942f1e643c2c7bb0f0928560c7828e94270ca41694a1184f60a3a507c471127d28362e686b2941710ac220470d8f0a1c343d489fa8eab15c43aa499d931e0d523aac3550eaa267433f4a098ae219fa503c39d0abd2816502825704b62392502c86104ca21da4d2c9a50f09280e12b819903ad28062e986b293ff066443949fd84f20a3a4fdc5690cfd23c6478801693f3106c1db49f78ada19fa4fac657087d27ce3fc891d00fd22e61c2858907691e1e3d687868fc722e43f1801693e31b7c46f49ef83420a5a4f6c2650c6927ae32c853c93d3149c32e49e7827603fa4f2c7c10f2d278e18b86c093c301ac1e087170f6a1d9a4efc2ab055e04f407449dd897611024edc6b30d6a170c4c549d9898e1ad24ebc6910d65275625c844093a710a422e49d193961e5a4e7c27d01860a423c6c7ad0f1927361c784448e8f1c3c3a349cb8f821efa4e4c78d0f5a1f124e3c6970cb927163d687aa938714742be855a938309f413d8016937f04dc05280e6937b17a430a49bb89a21af24dcc42908b526de26386b68e871f143d68742936b09dc0e282ab0abe158429182390c0926ce09c8494936317241308217011218da4d7c70f0e7926b621484568f431e8432349ab81920a524d4c82108da243a4d3c4970d511c7e02a82168e1701ac385871e8e771cec4d2c70d0f5219fa4d1c179039526860ad816300fd267e13281d88e231cfc38887a70cfd267638787b0933717240d3853a933312ac25b83d48f731eec3dc499783420a4a4cac18303b1264e3e0878893231f0439f498f8f561eb43a94703800601ac37f87b50e2d1c0600187030e0126363878754931712c426183d48eeb1eec3ba4989895a12f41ea498780de01c41a1498580060f0438087a50ed1260e3dc87bb0f511cde38a87b30e6d26060cc828e92ff0b24109497d82be056403f497b831e067c00b49798b0207140ef497787a2005a2f5c1b50bd6151a4bac46708f2243a4b9c46708f620a24b8c43f070a24424b7c46708f2243c49d896d870a10fa4b5c2b9102d) (ReplayFast.packedGroup 6 0xdbe1b78016878b0f1400b436b86d6005a1b8c371002d1d363a7874c8e731d3c39c406b8efa01aa001c77d00051d863be87608e0b1e5438243678f4a0d9a399c7a50e651cb63d2872c8ebf1e943af47678f6a1d9a37fc7b50dfd1d6e3da875a8eaf1ecc3c9412d8eae04b2323c7bb0c8d1c9e3c087768e3b1e7c3ce47198f3e1e3a2c7c7c10b1d191e3d186468b1f1e442c743678ee60d9a096c727025901ae38e806a8e131c6403540038e12000a382c70500051b2636485910c3a1812591cb3b16911c0e01b87029593002c5644a7f84fe29fa4edc84313b52a2e2028a8a951b1a845464a5d80f629724b7c47112dd26261b889888d8b19e43624a2f84fe28ba565c66313ed27ee33189fa8bd719bc2f54a938b162c8a547c5c315952a062b48a9294df0db45474a4384fe29ba2f7c27b1485109e1388a80836f00e40db41b9807206e21b3c367084d13761fe85ee86fb0fec26e404786c60df201ac035008d0e6e01d839a881f0fdc20740df806e037a58bc405165d0f4619c83d08ecb10143b2472188061c82560c27b147d0e461b58390809f00f4027442387fe108a212c3ff084903a601f80e881cf00fc07340eb807e03aa4d1c22f1345180e2028602839701040e544f1880613c21c9c36b0725181620286048c0f1014303452986e214a227ac40309e913be20184ee89e7100c27943a386da0e8a1cfc36d073d1826202860887430db41d04a6984662caa4dfc03d162d1efe0858ac08d87100c36147ad807e26fa3d5c6e716c11e8619786e506bd1cfe2f4873d8a2e151a10cc21916f50cae33c839d0ab10b5616a806a84332d0426784350512086415f8b6506ae2094534832a84332dc410c43d18cee1a7436d421984322d04267843505121cf41ab832b86560cb41e88b4e8e7b08645a0832306ad08665b8821916e91bfe37f800287a3015408a81190142040406883d30012066c5d74219967a2d042678435051229a41ae86e70dde22d41e8821911421e845d6819b031a081c00b80f1059d0f4621a867f08ee207c41887a10ae22e3a10cc26d051210d42678b4114d207e435287a70f561ec43e087ad0eae1cfc3cd873d158a2c941b8836b078a004c1e8800b11da207c483890101a202e43df81190226289c02a80ef030601fc10c81e3042216842ec8bb51766159429e4bb58bca17a411d81c311fd2ece30a86131763021439b4baf83ee083a5d2c04903ad2c961448b250f4129a65d28a208f7f1efc39f831f054204a458f41e783ce084250fc091143d296e12c8a5a948f038c15647a18f4229a45234ba580aa2e945d6c119022a00ac07880d096bb190c1464a6980b62d72523ca690232045410780f501e2165c06883d5003e0f9404b47a184222b4c10b81e503d2016400b83d5148e03c435082d284c31f043d0424f84c2093c03f4bab83ca0b425aec0590416291c16782d101ea2d72534c11514d2083a5d4c69f05a10d1e12c807e868b0d1c03c8344974f272c3d34ba5822a0b241074ba389a2115a5d0c46308ee20a25cfc67d01ca0ab25cec6550da92e6e1f683ef04252e6601f8041101e19dc1594b978caa0aaa5cac27f17271a7c0f482d0972317cc36949838d062a5c4c186a8971f06744164b878d3e16442cb8b870da52e360bd865c97170bfc5c4c2e710792e1e32782d0970b0ca436b4b8388ea22ea267c4cf170311d4394c47710411c5603587150f661ca25bfc67913852df62e4819d0a81133e17e8b41167a2d8c2678b7b88ee0bfc4084b7988ee205a267c257099e2dde23b87ce899f10d43528b71099e2dd623b8b7385ce20625b8c4771049133e2578161099e28841ab4b6f8336083a267c41d009a133a22fc5fd0da5116622c864d08bd1c6e33c839d08bd0b563ca871a859f0b5432a82ce96db168435448b58cc222d25b5c48709120b4a5b4c6650cce22aa5b3c743163d2d5602a811096932d245aa44cf812e0fbc02a84ce96cb0adc15f8816872b0dac1ca4b6388ee204a5b0c32906b92d7e08184ce96bb1a7c1ea4b5b804614f25acc1af03b12d5e0e082aa96ab18d431b83ed0b220f525a9c5e50d7d2596330896496a3160c2ac49bb8bca26ea5a7c32d065601fa5a6c6530da12d2e33388ae96930dac1b683ae968f098c50c4b458cee1b5c36a84050caa166415581c50c051b6619f834100fd1b5e36c86490dad2d0e23a8820968311dc40d4b3f88ea235259ec471166d2cee20283ff0c692ce601181d6966f11dc4154b358b0a14e255ec04b15792cce0698b3189a2116a597c51d0a3e1822596c67d0cb92cae2cd81f2965306340f2820e964f07940c04b25830606340cd8a27002e02bc07881129647099c590c04d03bd2c7e34186c08df71ecc37d80028ebb1e943ae4b1d8436185258dc7ab0f5a1e6a58cc5cb0d612c5e045801f009d1db617988e887831db41e04b1588f62572589c5910c692c4613c8294961f168435b4b0d84da0a8a585c64d087d2c2634f8ac2960f196c14a4b058cae158a581c2931603196c221470381ae03543814aff84da0a3256fc37715bd2bf606c867105412bee0de89de95670974126807e8e6f092439b806a94ab1a4452a498b8d2224e4349890715b2251c4c58ab29233246423e88348e4b0fa421f470f8e1e1c9257cc691106a295656c894708fa295448c47178e2e01aa57bc47b1069)) (q (ReplayFast.packedGroup 6 0x8b631b862d045a1822652c5af0c29315e34a84b10d692f465e8885e8f131e242a24a199946315c5a7815714320d62651c15d1943098c1b04c9d8186032c3f14c8f993a2f442e18c8e993f1a5435a4c9d8d661ae43498c8e993709ec57d4c8f917e12c46474c99832a06a44bb4c97917e16fc2e88bce991b0a4c581827d04f6323264ac51d0abd324e06984d11459324632d8440991f130c5e74a3d8b0e28f2646c38f06d5322e17982e110fd309e1708c26990708bc6414c8983120a32643cc850f6a2eae1428baa990b0a1c07882d2990705e40f94aa784ce2a9a640c26d061e0a8263fca170a5931f60cc89fc98f709dc1554a4f84fe293a63cc39b0ebe1da263bc13101cd31d620d83b898e710fc2208c71805a0e4a5a8c64f0cb22d42637c8ed07ce2bc2636c28105060daa389c0470eb61c4a635c38518ce14f2634c4e51359319e32b84429853194c22b49d18d7a27443094c2785e60bdc17c887f10be20f461381a503261f8c614827d0521319633584d50d79318e12f8360933714844cd4c6183561e0262fc83b018a1e9262ec0e3086228ca62dc0bf0529316613b829298af2d3c1ad471f84ba1c7a62ac0c5017e1f4a13ac2750a36191a629c5190a590c5613880d7062931462f986990da130ee0d782aa92570ff41fc85150a3a30ec4954c4f8fa221044f044db8ed21d7c4f084db0735309e147829704fa09ec6134c4d834e0a3a625c2e105ce2202624c3170d7d311e23e890c8ed7179c35f44a98ed612a2622c84f017e03143dd4c4384fa1e92620c3f707fa184a47dc51d0af614ea401c92711f6200c4f04a718cf229c261fc271054130f6290853e9877198c2a24315862a0a8261cc277065e0aaa61bc935002a002c00987b4903f247440f4bd38d2a1a4c412800b17a530d62e286b0985f1a4c34a8be097cb30bc5f24c3397c2172c4724c318b9a175c6164c2f8b8a1744616c931002a002c009801697cb257c49485cb002a002c5f24c2b90b6175c2e18be2985302fc613c0c50fc52f4e41286930d2a2f4a612c0bf018a1eca611c2770521308637086ed12b927c64f888e8983f0dbc1b8865c983b1bfc3984c1b8dda1bac4ac4c1992461ba4497431b8ba61ada090c68f02520c6a08fc11f02421b0260bc3fd07f61af218cc68f063217b435f4a7594ea14fa60ac5ad0ed1304e18486c098230c245fb4c0f860a0d5a606c5e90cd21af2068c0a101a1302e2d185190a5d0c6e18d86c0966b0e0459a4c09870215ec29c4c0793a21852602c6930b7e1ada40fc00b103d300e1b0835b065a2aca5f0c8d917c12f360058bcc86270c441898708980317442df8be391162f8a5ffc5910c052ff604f80e897f7229c00a800b00261e9250bca170c292fe60088009019d2fde3478bee97eb09dc1474bf38ab2157c11b860497e308b43014bef8cd217a435f4bed8a2e15225e7c00b179d2fae09c814109292fa62e686b897b7134c26b89e0960b2c142304bcb923a2f6c5e54be790d621dc2e58bd980162f625f2c0130f212f8e00a801300161e7a5f0c0150026002c3d147438e861afa5e8c8bf17b62f425efc88d15821f4c4e0c27d13812f76268839708b12f6e35a86b90d261a542eb800a97b3004c00a878097af0e742ac8bd58cae115a5e9c01500261eca5e8c6b50d721a4c34a85d7179f005400987e2979b0054009879297971ad435c86930d2a175c40fc015103d2f261218618978f16842974bc5978a20dc16e883c978b0b7c17a885e978719b414f4bc18ce617f42ac4bbf80aa083a5dec5fd0a46167a5ddc25706ad2ee61c7802f0bb2085a5dbc1e5175200525dac2871726004a5d9c92508f62092597cb2f12492ebe485847912492eb63d9846d0f392e3e4568b7b88f6205a5bac7bb08f61eca4a4c973129211b44154b498d421252597c46712412cae451847d102d2c9635080fb09be12524d4c9a908d611f4414491194de20ac23e891094df11ec52ec479104128b622c845b0cf20e82509c51f0cb9276e1438285079d26d607a86a11585268e4838b9b04260fac222490787da0fa422249058d422194169490184fe0ce434e82d091ff012404b48fd8d3a284a47cc24d04ba23c247ac64f145923c6510807f01de0b3a477c28505ad23b6329844291d7196c22248d384da0a82450c26d053d221614382d68abb1574325856090cb03ec1e74843923a07940f4800b103f004c3e947f98cb60a143f9c36b08891fae014805c8fd323640f4800b11b207940f480130f451f9e33d89b48fb721244ed47d780ea297200bc809002d1eee40087ba8f6b20343da47b38f9e1eca3d2c7df0f491e8e3f387a28f3f1f6c3cf47d38ff223c23cec7fd0f391e5640387948f271f4c3c94791900a1e423c7c80f0f1d1e063eb87808efb1fbc3be4773880229ba1eac7f507a91d3e3f98772806700cc3a7436d80860db2364c2390d911f0602089a2874710041d1439f88020e7a1d0c40107411dde3fa877687370fe41b2839a87ab1fac1ea4015802a0f52005c00b07a9004e00983d4802f240400b47bb91f2005a3dac905002d1ece40f80168f4b228400b47a391a6005a3cfc885002d1e7647a80168f2b23fc00b47939086005a3c8c8fd002d1e3e48380168f03219400b477d91d6005a3bbc8ef002d1dce47680168e9f1fa400b43cf879e005a1b6c36d002d) (ReplayFast.packedGroup 6 0xa426c4c13d0556060411883489b0f307c4bb83cf0d451c562e385b9186d055638a8154964f0a14292818d164d361621489ad196e04fc69e800701cd31be6378cfa990319b46404d5d8b9e16f461b4d4d81ea045a699c1e90b7a17c42cf4b4981ea2d2226dc4b10d610d961b284da97730e345dc44d586ca1352627c00f189d2e7633b8b9c920b003448249d588522752662c69d0d321a6c5e745e3880210142ae45db8bb60f242f14cc18cf234ca26dc3fb09b52ee60148bb886eb0d8c1ba467187fa3312228c67108a113561fd84d4997b195c6ae40e1801a038256ec57915b91bee1b186fa993700246604c4f8022326a5dbc847189d2b261428bb6957b2af45644bcd8afa2f3257dc00f15f519ae2b3866a974b199c65e4b9d86822e723fcc2870ff1079e2e081e6920b1a844824adf84b22e922b5c56b15bd0e561ca8a1a9a271b946894d398cee34e262dc27d18b5302628e8c08966b171c59a4b2588622c925f3cc2117cd1f5e03787d695c319f45704ce38cfa353262ac57f19c530c60648c549843170c61849f1984227c25dec69917792fa63758be89783148c5e04bd990d62f625e7c8bf179d33ee34f8cfa8c8b09e432247eb87d61faa3b9c0430ee50e8e02183a28743010c1d041e7832a079a6c1c11902260164078878e9aeb24e40058d749b0300ac2214d7f83d20b5a6bec385088535ee2e186b29af3096c3184d77997610fa6bac939002a004c3c74d738b861ae21f9c053000e00bc010820104120b4c04b83f3021203fa68dc32505ae05cc0f9490581f60a1c008800707a6241468d82d69ae3071433d8c949adf098c6834d6d8ba6085a69dc32304fe0aaa5d2c19b1749346633e8d04940f160c33d81c5073a281c2af826304a234ea63cc0e30862116a503c1c50b06346450344d589aa134c63c4abd8b122af268cc6590c9607142c18d189ad7160c2ad4d698b1214e2551c3850b122a8a6b3c0c701821e7a6b2c38f0a7e29d428f84b10986002a64ac57d1929358e2df86b29a7719646b049df9a76277a1cfc043073d35865a78b9f00fd0776046804f03b9357e13f81c1066a0aaa6aec43f088200b404f83709ab7132435c4d598556196c22b4d57830e16bc6874d5594c231c421f4d53857e0aec43e4d5186b20d6c1288cdc9987002400f8cc3005a078429e82290a3a072a6a7c525037e156a5f6c56b17d92bee0088afa9a9b10c4071846093d703c408b4379803e008c4f5829286eb0dd41bc8984827b0abc09e82aa9a9720cc40a82f31035352614180e88f131e243094d47984e0bdc6a2cc7d10252c1e2168b071a87063c0cf836e9a8311bc4134d3f8db60a9c2304d3d888611041f383929a7700fc02082ae9a73070419f82aa9a6f076401081de95f70a0457d4ad785022b5a69ac1c5055d349e693889905c621e2693c2e705d6216a682c0a51a09346668c82ab03be01345a74b0984fe0c8c15682ab038206f4693825704c601fc4788137161207ca699c39d065626ec22b4d31831e067c3c74a1584f62852697c0c51a5934ae34b827905a5317e41d89c11a5609ec3d28c5f1a5b067c14b4d2b907627041478291031e317a694c8db048621b2693ccdd06ad34961ce83b49a471f0c690c7b90d51347e18b8bf69a3b110421f80c306d5346e11881f29a3300f402081de9a2f0c8c1ac4d158b2e07ca689c3310bf61b4a688c5ab1a1f145c2b3852e8e7f19a439f40e185062d3c070807e9a1b101420186d09a1716443044d098a2e159c2a3439587860ffc2008395075d038607082ac9a0f01340f04d05826e03a2681c281038e0aba1cac02307293406140836c811b076404681dc817702ec05a882699ff0bfc17888e695c30a0c5704bcd8a3a068c0c8836d0abd0ac64248bcc85530ac41544cfd8dd627b2639c4b918e5158633c8583073a158267dc6970d4230da67cc231046a060267bc5d313ad2d362008403080a19d45a6846095c70fc457144338866028424a4cf58026002c0664cef870e2c0a320c6410a5933966778ce499e702bc1b9844699db19cc6764cef99de0bfc4664cef85e222dc376881908ee33bc4604cf18be6288a5aec43f08820dcc0578b5d0a6133be17d8c8f991e217a3acc46711851bee37d8759008d33b630083310da533ae33c89ac99d319d422b4ce7838a19ec1554ce599ae231251ac6dd0ce628d2380c1850e0133760ae8cdc99c717c4291832a99c317c4291855a99bf073c1d94cdd82ae01fa56ec51d0b922b7266dc32f0cee0d6c1ac8b9d0ec9336645d847d1031335e23d881899ab17dc33986d102821b4a669c58b0c693346038804e999f04fc0734ccd89ca115c22c86530862039c09e86d48c8b09ec13e87e288a3036457e864508a1332e06489dc98ff16ac63f4cc981922c1c4ee4c0797de17a460347438cda157c2ac81af0bca1d0c4504b9d826204d45ce4cc786e61112662c5ed0bce2782661c01f00560772660c19b00b2085c107859703ed32fe214896c95eb159c33485e915e51cfe2b3873e8cd719ac2f48af4997b0ae433f4cbb86e614b25cecb9d055932e635b86510a7532de22e8457027e32d604f80e699672fbc31e8544995b1a2c6564c15862209041aa45a38b463052658c497195f10a421f4bdb8bd22fbc31c868b17b532b634689e09957034c22c4ca989621102653c68d0d79))) (q (q (ReplayFast.packedGroup 6 0xe9a250c32f0dad0e9e20283ff0c6a0f2c1e683c305ce37a45e7417b84b610141ff86350b16242c2c0892d03a2159425081af00fa100c45381cb056e05ec1d388a1060a1b5c49c8b0506b223621d3c5170e821d143c287190a5a0e9c5f6471584b610141ff86350b02074403e8bf5142a072a344c921123a127633e89ac872b24c403985c9079630846ae86230d12222c24e87a91476229c0cc84a1125210042028395142224b40df8b3b0aea242c50d8b5100961c541494b3b9bca19fa508c07d0a8628440e54a3b833209dc0de8a3b072a0a4c00f871581861dda344c93100e60f2c6108d5d17661bbc38a44a18cc6199c250449d8f7216841e583cd0786066463e88bf0d121aa417682e1056223643778297124a032424e891c8e2b0bcc46c409b81360a8a039c93100e61c5449a89a58dd22eca38ac623079a0f0c35285e114f210041ff882508ee37e2250c92d038a229a039c93107fe101403988d904ca05f66ee863480e724c4250886b00e60f2c1e6817d12522f9417b871482fb21ac1e683c30a5617840be82ef111507362b489a482fb0f2c1e683c302fa2cec0e682dd051e09e45e7417d869e1604496817d1bd92e1615a826d061e2f0a250c86b12620f341e18cfd126a17846e6858704ca2e1437784a09bf7161c0d0899e894310041ff81d90a6e12826fcc91d1bef0e141d74cfd9262376c496807307960f345f2817d19fa37b2686c6910dba34326fac46d104937c633b8d0c9bdb22fc16e88d899fb0ffc2028cfd1bbb162c53ccdf3121505f62d0807b0d2e29e4445827905ae05f437586b50f7e0a420beca79111609e4147818f02f929e62b48df0934b2694540417d91b21a5c28b86630ad205f4445827905ae0a3c0cf8a790eed05f60c382bd134a14ba039c931079601f41e6807318422f9c5f281f3190605f40b98ddc9bc712e448e4ddd9bba16846f685651be2378a6f9c47d104937c6331818715021e143d4867f1bdf0afc4124ded87fe101467e88d90b42198c2b481790cfe1ea43c28a81030e378e147888a9bb311b44904179857a28544454073926201f41e683c3126a01cc43581f30bc205cc0bf81791b9b0bdc46c4ceb96e224720bcc179170b161c1328b3a82f3188c3778925175e28a46e64073926208140bc8b3b1bc601ca250c3af175d01ce49a820900e6236425085c9072905e649a89310b9224a4102820900e633ac2a185a10c4637646f488a702f22e1446c4dd781961dda5c2c66f0aca24c42c5890b0cfe1ea43c2856b123a128617984a104f2222a0bcc5a1041208142e486230a8637646f488a70cde1f042b2820b07960f341e18b8512721a0c2c58dd7111619fc3d487b90d520bfc0bc82b102c22eba5c2c403080a2e126f5c27301aa0a8a6f4c403080a09fc1e889391bd2345c46c4de992522c1633485650b16242c33f87a90f0a15ac5824dd98c4608146ec8d171baa23626ecc209114e1f0415c82b71bb223626f2c2bb104933ae498892d1bca33ac4944de7838a178a6f2c3cd0b9215e464185e299d724b44988401080614ac2c08395104a11b467589209bc71bbc5d94de1822a046407880c50eed377e06984010806116449080d910490e5648e8475072a242a582c91d09430f2c1e683c305e60be444589ab056107d633c8b0482f3125c1e583cd07fe100c1e1835d0a1e0b24492811509420ac2039c07d079a07dc0fa800902e605e410280729bbb24b46edc5810bc537666eb888a8e2309c43888db09baf267c14b8a030b16188c4df8c6280e701cc0eb81d90b16013a6eac2c11049374e1948dd18dc21b5a6e6c4711239371e3768bb2965311dc48e4b1b8dc23432532c56d0cc60adc4d28d5694b708e43034a17994628846a848ef8192111a31dcb1b0c290a9650b8d0e841b0a9400781e5041a18ec5948a1f031a296c10a80ef1b9918ee0f2820d1b8e0b3a152c00f001229940f2820d002a371c477429d854a18ec14e4dcf899e236a6e4c20d1652003c0f2820d1b920a1452d80ef059e0b5c50f8cfb1b9b0fb408a4ba39326272c57a8c0d072e2e8a6e5c99113963204599cb330d8137260f2820d031a0852564c2f3113d0836007800914ca016c1068ac8964f06fc593434783ca003c0048a65068e2b24167805b1b8f03bc52dc00f14b62ca26e2c213041e16840c1852e9b871a5c4ec4dc18976142a3bcc1950baa1de21a3c00f041a370450f822b1b8604e41a34dc383ca003c0048a65022a23bc26280149b7b17046de420d83ca003c0048a65050a016c02a8015144229b429388ef0d3e04e453f834b19f208e4106859e9b830794007800914ca0a140c68b29177e016c00a852711de33e409c807e9b7f064c4d54dbd8baa00526ddc5ab0a6536e61bf84c5087d36de1c380c7088536d635983ed0d6936ce0898117010e017a6d8c317178536be2e986950d6d299607a86a113b629921c8c589072136b619282ce942f17a450b4ad989822b6435a4dab8caa344a6d4c63507ca18ba6d3c8b50cfd369607a81149b4709941ab4da184ca0d726cfc059042d310e13d8c429b3b09e41484d9b864a07bc1684d9984ca36625c8c699172136666cc836102c22e3a6ccc6ef171d365e132836091df1a7c4774d958b7214ea6c9c1e3041d364635080f505a52ea62cb8ba89b1f057402881189b1b16ec3594d8b84f6) (ReplayFast.packedGroup 6 0x24940a9882482f30e5413c83c319f601f403d83cd02f20a440f987bf05ad0c361ca893519d60c3425c8bb2861b33ac53c831102f623643358b1b072a24d418686b6862301cc2b68571125a178c494430d8b420c444928a79074a19ac675843502f6236403987af0e3a1ea43c28a910626185430c822508120c343fa8928861b168446c8b1b060a0af40398395126a182c3f883f50806101435a86f7147e1b6c4538673061a24b438b81cd0a2e1d6c0c480470a590c4e1a988d8862329e43358ceb02f6236415e80730f5e1c743d38993072a24d43f883f507fe100c3fa850912521b7c2b88939061e0c444538a1b125a07342f481851a1218540db82470e660c4a58dc395126a1a4434b8939061222fa335c17b11b20af43d389910cd6229c1368ddf054119ae0398395126a1ec44c6817b11b20af4177886b19d60bc442484c707860b6c45f8cfb063624a42b886b70b42370c3d7871d0f521e143d389cb1326182c3f883ff080610141e889390dee19ac1d28dc102861d5460a8247143624b45f785e915ea145c345868d0c72184c29683d906c9286e2c18de68cd72f94490840508060f4449c8395126a131c1e18cfb063624a43d3899300e61004485866b125a071433d85630cae31ca250c6df127105ee3d38991072a24d4201840509420c140bd89390d22374c1978b1b117e229c33a827112422094344c2bb15f905ee25083050f4e272c039807d00f61aec0bd88bf069a2fdc4968de70b0629e20bdc4a10d7637d4490817b11160c143d389910802100c19188a7056e32ac469417b872a01f403d83cd078628540bd834d19f609e44fe8c7d0522067c68d80a10eed05ee50a84010806338c611817b17e912861ca89350942371c4128649072a24d435a8bb308ee378a250c395094222fc1e18cfb17da01ec34487ad01ce029c1694689904a3764200840308b112862508bed114e1e9c4e58991072a24d40398401080610141388b3b104a0aec57e82a11242034c23081f50ca624b436d8bf7127112865f687a7132206bc4538395079a0f0c41282bb143622fc67d84a112420364151826b04da0b44445898119051286250868894370e5449a827116760a7a344c395080201ec20183c319f60b4c32d828701ce1182250c40108061eb422c43958d1224e46e688d90802269437383951bea1282344c8251652209434487f508fa242a3fac40107fe16246fb468980e6182c35d86a50fea1bc46e688d907fe100c49485ab0ae21a244458825057e260c17f849710920584285499584ae0862344c40100f6100c412847708da1a2448e8921139e039c22c47f596e224746fa8921132a24a43fa888b0d0601cc6e688d91436229c15b8cdf0cf224b468c87a713962fbc18282fd17620d6266fc401080626b250dcdf517ca24823fac4290d761a943fa840107960f3420181a113fa1a8c50d88a70cfa338c13b865d05261484065837094370a643fa81a1080201ec2018459196a32324cac9951436222a4cacdf5124226545f288a69763095c435499580e615c42d58df5124210a433086831b9a1fc41fa82b70cfe1e9c3d782fd05ce26444c989cb0e3a22fc4ca892d0bd2145c5f786130c2a17ac18f8bb0932b09b414c840100f6100c33c846101a61eb407388d30546029c18281af132a0b4a2f1c57d0bc610041ff838519be2ada397c0030e5e062a6e6cc2705e60bdc4458d9f98fa21aa6bcc571174934662b68a9699fb15f42f14bc3818a016408b4b4d9a360b4a0fac401080610140fa4b3b8806101418283171ba224e2597c2ab1a320aa251fc403080a1a4433b86da934b2cbc33a8a3e926310b41b74715834228f2039cbb3134a24d420283ff00e624c438a862d0dde236459d82f710d528fe4928401080628fa59dc9310e2a01cc1ff84051af128fe5978471135a24724d2c715126210141ff8073134a18b238acb3b147e24d45a68dd507fe01cc20289310dd218cc11e87150aca0f2c1e683c3178633f449c867f0f6226346cf8bcf1b631a5c3594d9f87960f341ff840307860c241aa814305be143c26082b097870ffc039840512621ba4319823d0e2a0f2c1e684030786229c5e1867f0f6226341aa81430a1e130415882f505be21ac5e78697141934360cc8b1099fb19dc6864ccd84f201f403d83cd05a20b4c0f987bf02e60a5251fcb3b147e0bcc4454bed8d1220925f2c401080612725a6cb4d126128fe59d82f7147e21aa5e1c403080a0c1418789390dc61b5a5d7c1a7162128fe1e683cb07862cec1708bcf04f20be451f82b096a32f542b14a3f852202fc0628a3f0eed2d362c58bae967701cc49883ff080a23642c582650c661bbc5d74b058336367a51dc19b004a085a50dca1b139e28546eb4a1b939e0a5c50a819f0eed28460cc8296932b100420286510c92158a3a2c2711b611d060648c228d131004201846d08ee1a22153c4010806101432f86610cc6199c3328939125a229c49086d71be22d3432882a70ac51c5632f86611a1a24e2250c921074f19d4666439588061014250417d897214220bdc02b0eed01ce498807302f6376c49686630b9224a412d85a102fa188c1ca899503990e5612d81d9033237bc445417d84b60ffc202817c82f724c403985c912520f2c6108d5d04b616841ff8405072a18d42c081d1125a1c54445817b1bde)) (q (ReplayFast.packedGroup 6 0x13a46a44a5f838a0cbc5cb86d48ee7158c3b9855a948b11f448b466b88ee311a2a8c583073a2f542af4383870615443318b4a8aa319841c18965129a2c5432f82991636198c47186c305b61b7c464833914d50e0e1c185510cce19aa2a8c661070622d458a86df0cce227c5a782f111522b6441d4383962a198432f829914be0f2c58d8c5d082e0ce413f8b990705105e144841718960bcc45b44179a4a239a1c1c3cd07fe0e0c68d84e505121b6c2fe86010eb6105c62582f30432291445b441787fe0f3447382db119a09fc64387e705a60164024825901ea025c20b8c36870710a455984e5135a10a41c181c5145a038c07285510db60cfc36c875b04b22b7c6e0836d011e299a2a8c4bb0c02154403f875b04b237041ca808f06da06340ed4c5d8cca23741798c5c94bf0a6458a86610cbe1a9452f8b1b0dbe31745a78a6b0672346456c8cab995635861788a6d85b620f252fc6a509ee203c47482f105de0b6c42c8a6d10f6233c52f8b270fce057c12c8055022a03d4078878f033623fc54784171ae92a9e3708691154d354600680050f292c5658a847b1a6711dc49e4b1b8512194432986910d3a2c6c4738c4b116d349616d88cc9a37236c17989449a33236c66ec2db118132ae45b82e5107d31763328cdd11b92f760698bdc926b24d40208d3a982b16fc29f494d8cc619944a64bc18cb207142af8d3719552e3e65b8442962b198c60a8667171e252458a86cd8cbe24441c1c1c5085231741ce85830ac22acc22b855f178213ac36686590a4a307c1c1800a9a1311ec46f4d018afa14745588ceb0cb9337633286630cbe2da44a68951038a337267ec4c3186533d667a895f0aea245267ac5770ae2244a675c1c519563252671c43502f205ea66ec69105b6230c19c827f19ba0b4a66fcc030a79337668282b2962b198458a4cdb885236e2667c4b11ae93336218865c99570a0c6804c9b9272110a1d3c39d074d31ce172885698e3002c00980150f3930ce009800b002a1eea60ac47b12ad300e1c7838b17db0f545f2c013002a0daa5dac013002a002c3ca4bb38986174451b4bb18dc227625cdc5210cb92dc61c585d50a810fd626283f494b309fc52c4b4f8dbe1a4425c86b4968f12e465f4b3b813e03324efc1c713bd2c2634e8b08965300543be4b1b85e60b6c33588cd14be2c2613f865c959323942dd8c32956700fc021845c954f336c5114a9b807e01041544a7f95f2276253cc93d0982212a536c95d09822162528c6b50b8612d440f4a4584b21f9a51fc51d033a14f251cc0a9092928862148d8508b9287e1c787929437333c22b4a19898e1adc1a9843f0bae0e4a50bc4bb197d01ce0398a16841b01cc1064a0780e6281a4dec073168d26960398dbc934301cc6e4434780e60d1a4c4c0731ac925f60398d50927301cc67a493580e62c22070c07301c124b60398d60925301cc50c492580e63372490c073180524760398aa6801701cc005401380e6004a485c073176923e60398ab291e301cc47c48d980e623c200ac073002922fe0398b4e914f01cc50f46d980e61b62445c07314d921ae0398a50849f01cc127484980e62a6a412c07313111fd603989a08fe301cc52247e780e629fa3bbc07314411db603987e680ff01cc03f475b80e625f2361c96305e6238a1c1c04b07063492335cac91165178e2e18d74894321ec226c2fd12d11016088811909120402201c6c308b5100602d820f173600ac08c43ff9492239c17e886087eb031c1c68446879b33fc42b82f3107d0f2e3b689688787131c0bc81e9106d0e560cd81db0046007c22343118afa0c421a9c43f005a1102189c43f088228e463843118a3a2f3455e81dc812b023c04a81de861b123432e42a78a461a7c699426187a612c40bd41f5870a111a0bec86d063624fa0bdc94510ae13142598c3682f3131c25884c3056101f613f82ae80e701cc1ca8935054e19842f1407399d601cc1ca8935176601f437686df11b224e46f9890b0622375454b407d872a24d41ff840302f901ee13b8ae680e705ec46c830d111605e41a988bf05ba21ac039823d00f60b7c424407b833201f462d8c9b15821dda039c30d11161ec44c6817b11b205e418988a706a622fc16e886b03320e5449a830705721e9c1e5807b06aa0b7c0a1884918b6040408980c9104a24740a9892500e6128456c407393220ae41838271053e06bc15080d300e6272c200840518221a3c49686c103ea248422682610a2a2604327856286a70c4c1ca8935079601f403d83c319f609e435b86b506a6066458883cd06960b441698bab0416028407f81051bc10f361ca83f512690d4e2d08395126a09e41e180730f5e1c7430583cd0bba0d4c2f1c93907eb1b7c4d2435380e623644358243072a0f0c67d807d00f60f3435d834b05a2320c67e892d0ada26f2189c395126a01cc30583cd078609dc4c08313117e33ec35b828f03421772189c8d904ee26041a94179861a222c0bd88d902f222fc189835385ba21aa189c30d11160c4c32a8980862705ec186888b02f222fc46c87a713962644039840100fa01ec201840506a61964135864f04ee229c1a182b9060e0a7c36d81af1272158c1894353861a26044454313982224b20bcc7b1131a23646cf807304860e5449a83c319f607e4666830502f20d5417a88490982) (ReplayFast.packedGroup 6 0x32cc31f868d0542113c1be4e4f88ee20c2725c2f31c9539362be851d0a75384e4178e131059392e23b8d4682a3054412383549c1f0b8440c4de99bd2383a71ac1991c690da610683689c9317542e08be29c8f17346d84e458ba22f62721c01300162ca2720c6930d2a0ac26f7c6970d661ad46da85bb1a0f12b45354a0d8b9a283435c84bd17a532962608e1c98eb06945884369822604640788059002d0d8e1b183690a592ff6106811902260164078879e96a703c45a9811297af1a846424b53895e12fc512cdef0d3e004a03ec2c100f927e62c5891d12a607040ec49538b162474683807e904b06f40ec46418cf22f5a21cc641087101f603e896a8edb090c6524351834227f21a4c58b13f10abe0cb81ab002d01f659e86bb069e0af440a8e4110660d44417876d0cf609dc0e2813d055e0aac03e86e90b02254c722891d17fa34dc6ce834900e2013c20d8e4886a3390441982bd102a09dc59e8e4710621ba41a8882d034217144128a3c86a32cf47208833057a205413b8e4710621ba41a886bb069e15a428b84751042162c20d8ba10cfa01f472281af037a070472183b718ea0e5c1b985490f161e343c287c5144a14b40c185a11c722d4c3164e4980fa0aac09e891d00fe08e431a4e47857a20544c0881306a215b47238ae71059391e12185af180e0a9434781831c711db623a88210b061db41ce8ba09c87012c0268e430f65391633e8277027a2b8448e8e2703b1390e03f84e718f1390615e8d479a8e205271fc8191066367434b8d2b00560b4405081730f6538f60cf87929c7706640c7819f0f0135166a288189c7327f416088189c6f0b044194e35852e38ce1068c249c3f132470f4e31833e063c00b4e2f942a0a5c148819f033238b613e878097a31ad434b8bd09c5709dc4c04e298b961ae2713c18f033e1eca056c67d0159389650a8c249c4708842a34e218bae2f8270fc5d10d6d387634b86b49be71a5c6f94e1b8b8607a41084da5896a369270cc51f0a75385e26489a18bae1ada442c6970d4a268435b85d70b8629ac07a811500b2082c44287b29c2b1a5c35289a1063606a426484b51bde1eca709c67b038a270a708cb3d1279383e5aa811900b21eca1eec68d09a61b020aac3dd02a9383623d8c46996717a44c989cb1965382e0c681bf03b538260d78ac6982b147c60a4ca9885632a2703c57d0a7938162e181e9151e084412c805c9bcf309c14b89cf142a067c3da4c279b3a309a201c2930342100a5e4c4c71bcd15ce2b985af08162f22579c56915e536266c482969c070ff41fd86389c03066c0ed4dff8496364a599c99113962ccc4694dfd8a4e32b2649cc930d810d1e1a3865b0ca610ac216836f05a20fd40f4800a87871a5c32d842b085a37d41e181e90d6e175c1584df585a237d416b4df997b230144394dcb861e372a6fbc525195b0a144e3429d94660e7414e46718ce232b435f4df5827203fa6f9c6b51b6a1acc25a8df18b76207a6f7c28701e235fc00941a98d2e0c6c25a84c900b206a4547800a9497064c5254ded80de017a14ec0d305392d460d28294853b19e414e82a1035e18fc54486bf09a217945a84cfd896233f26f4c0ef0225379e34b8c8a9bcb00a41c94ceb850e33aa1efc133069505561ef85328107020c0aa4de384f2271a6f0c5d31b61377e1878309113937761bb8a2499d710c46754d3d9a7a00bc2214ddb83361e3a1d6c3ad074137665d38c0c9bab162c6ea4dd788ce223a03ec03f008201d403b8a9b00fa0d22598cb311819375620f83b688cb119449d4dd3870a16141d74dd1898e2bc435b4dcd82f2212a6e4ccfb0fe1371e0c681d70496096403f4dc18382075a6dec18f033e1eea6dcc18f033e1e8a6cfc18f033e1f4a6c4c18f033e1e723f9c36f0fe536163478c129acb0e644224b55801a03c45aa807e96a71a3c5a94d5185e220da6a4c405027204423b0c7610e69322e64586b49a0701643e94c8b8d6e173437b4c878cf6340a524ca4911320bdc42d4b6994a621fc16e885a969f322c20b889894c710ac5a444038526067c69e40ad850610c407184030159297e0e282770a4a063c6c4494d8a4a25321d9c021005e0eca4efc0c914c51b3600889de8aa3030c0658c1e87070e0c331882f0cce0e0c40b865f16d21b3464384e50aa21b9c52f455187061fd41c1865f038a1b346438b6909ca15444108b4f1a4b11d44134ceb81e202b2643c665070620a2366c6670d9a0e0c40b4b4b96961b5262ec479121922d632c81c5116a33aa366c3830d9a311e59e88268d9b0e0c5b486650d9a20a25dec4c314d7002c00a8a6a97331a6434d8014972f170429f4b698cc20e0c41a43a78d360e9a22fc69908bd2d2e276807e96371a746424b15871e06a429f4ad98886008c69e4abd8d3613ac3684a41833a2902559c3810a7929ae00987b294cf002c00980150f2125e60f48bbc92cb21c42e18c3292a724744bc494d838e157a48cca13180522d62be8abc915f1a5460147f5949a206a1d3c4eb0da90e0e32f8b150706198c33388b50dce0e9c4a688af09ca0cbc36a86d715ae195434c8d510fe90e9e333865f070622d458a86e71232139452f83a716552466373865f14ce2da245ac6650706198440788b512ca254c50389188feb34e449686030fea098c3d04a67838a0cbc52f82a90556)))) (q (q (q (ReplayFast.packedGroup 6 0x34be69789c1142a1f4a6f4c59705ad19c632986930d2a19c26eec69319f9372e1388afc9b2b09e44d54d35833e032c1494d2b8a2e32ea683c5c70a7132e63508c02992708346188bae98bf06bc39f4a41948211025c2c0c702312cf61b98cae964b030406387ba9537272c4c8868f1926109a544c9cf01961ed2539c3531a39290e065879293bb12ec4ee8a41887e0d4c060836a93cb09e457748fb8196030c00b4885852e0a3c13d8c308fcf083461847758a3e36523b0c6970d6d1d6e34b831a8ea7162c48e89e48ea300bc1b5468d8ca61a7c3508671980610fa31dc0c1018e1eca306c5cb17a514a635a86b90ca61c945e944a5898a12cc512444985c20bdc40c8baf10250dee6ce80c31c4d0dde06484c70882196c14842d58196030c3d942478ade15a4489403b807600e42a441b781de0452000c4770001051633d8d34824b29cc33e828f0522285454d80e30056307a090c59d02fe14a208ec69704f20b44695811d051e0a4450a8a9b005602844bb411d9c56320c154411b982a00b414a40dd8016005460f40018cc201f406e80010ea21d4c4c889c50cfe04946bc856d08ea20645d0882d104220bc70487448107317c43e40019ca2037408f8813000215b42b8882f06ca20b2000c0dd103206dc40b807d1ca21f9c59e84f70236204408f88130f9a130454b87a70f5e26444e5871d0e8a109c18c8c11035e04844178365105a00041238355023a168435b86510c92020a08fc2dd1031037609286bb00fa2cf43058e510236204426080dd0ea6271433f8d7908ea2e842b2856d105a20844178c05073a147433c8bf281bb046c408812500fa2cf472887e709ee047c4098e15105a35e42b887a70f5226444e587851c6a20544698b85035e05141238241000204a406e86c10c7220a431e85e50bd21834417852d0ac20ddc4104001939615c441187cd00d61c2c16a87350efe1c8c22481b90002118c06f414580fa2cf472887e70236204408f88851025020e3e680830c2e17942ad85831685047e3058e510236204459e84c10f9a049435d807d0fce1a5c27b824305de0d5440a82790d6e1684545811f152e1e9c3d7871d0c2a272c2f6811c823f15942b685710aee20bc41688210a3a0cac515411d952e1e9c3d789910e3a04740418618823b047408f863f0541046e1458e5100fa1aec08d8753138a19fc0a2814d85e220520a2c5710ada159423a86970c1609e45d08821105e20b40d0851d11f62a2c1954125836e205a091c9cb132204940918a890541046e17882f51ca21a5c08181b7167a205c40a8813023609042f681991622113c683831b0d6e20b42d08d790ae218ea08dce51102a0bd440981b7102e1a5c3f38b3d028a08f4123837b0332046c70d8d0706361adc41685d71af215c453587a708ea20845158b2509be10bc0738a3308b220bc1cb8cb2828b394440a827905ea204c34b8103036e1f9c59e807d0d760d3c1aa8145029a0dec0cc824b1622113c68386b70bae081453582d705a203e41a5444f951e00947024449932217a42278bee86f7394434b81b70fce2cf440b87cd103a2054409827903320a5470d80af1a0e0c6c35b882d0b42175c6bc857114d61e9c3d4847f13961dd43c2837b0ce10d962be84a4836f06dc40c82db05ba3952145c2df103106de3058e51167a1aec72b8811098206dc2b2856d0ae232e4709882d066a301430241b78c16394472b8811167a130434b82990fce01f435d8a97148239643d387b1102a08f412382410486272c4d7881314860c6c41681b7105e071414583650c7e0a345d084750306208470d86050ac10a2e35f85e505150d960578de90f9e1d6a145c475104215845d041b7952e1ea43c287b1135e1e9c4e589930bd2145c5f78cb30e7e18e4345868d036e0a2c2978ddd0b5a0d920dbc63f051a06142248475036e1d841cd42b5856a372a1f9c3c707e537a61068de88d9b19ec3664bb18d222ec21f1c3e307ca1ae2338ce030ce12cce1c18b329b970e0c6e543f380de0fca152c56705491c46336871086cb00ec1b2408387ee020a6f7c6e91bdd28363748a0c9c0b0f247024cb38cd232ca52fc67b14bd340633d8d009b0708346c14cc38346330a6f9cdc31be5371e0078dc68d9b0a043664bc18c9e2f020e6c6630399381e28e8e06866f09fc19b4dd5809a375245ac64f11692c2633b8b08947f15f451f4daf896a36ba640c2b519011de62908778997b00fc65e48d38706234a450c383114131e633e8c789c1b13dc7064b4f869e2d3a67ec4b919f92af633a8abc94b319dc52c445f8ce6117a4a6c67b1299098621a82609abb17346ae4dbf84f636fa6f2c3eb1bc9310e13b8c429cb3204403e867f0f622634520881505de204c59e888589820d540a18884948338946ce44a58a3a290221cc475110d0dee252837b0871395e17882f51cab205471588129c7f38ac40a47e7861e205c3f3830910311f9e72a87e71ca132e613f8697102220bc709882d098232140e2867b15162f3465c47e7860a0c2471f82ef04fe1a5c4088813190a36445d58b950f6629ac002819b0bae1f9c12c8ad29bf337e470f88729cab0c3c40b82f10612394440c8309060a38fa1edc6150c2e0f6c2074e3f84fe38fc40a4d07897a341a729c03f01ca01fa71fc6a51c7e27f2728c4771c97392c419444f8c72) (ReplayFast.packedGroup 6 0x15a428b8667039a19fc3d387a913221e14296801d184206d25e0c28701e23a62576c48f15d90a8e2c08bc119cd049e07a81171b9201644ed40df85460a7c09380de84d709ac4174e5584fa030c2014c77813e31da5f2c38706fe2f92710c0ff059d31ce6a58b8b18e5352e44c82ed107135266a98b6510292d9e5b3886099932374236881a99733a4c4094c8195f21ad21eac3d5002a002c009836b06de10fa1c9c6530d2a1a4c222890700160e4a54dc317153531263478c4896cf170c7104ac988560d4a52fc0a105a51dc60998d488ebb07e45028b048d0b1a7c65c45a98d0a16a435445298eba1dc2246c69d05a2166c36942b5883e18d2135cdef04d60af415c8815102e09dc564429d8d3e1972145c20d102509ae6f7848d056a09ac33d87cf051626a4214829d1d36395440a82db10310a766f782b5091a12e414589a908520d4c13589d50cf60d3c35d8811053a00442928cad14be033214ecdef08521f3c68e814c851737bc24682b5097214a4526828b05391b361b98aac8a53160c135894d073a1b3215ac34f1066352c6f78b67091909ae6f7848d102e14a43d3826b135219e42148c8110661a0c15a88151d360be44084c818f9e198440b830f04d626a46f7848d0a521e9c2148a9b103219e44ea8df71caa0a7616a814d102109ae6f7848d069e09ac40a82ef0fea0bc416d88130972204440c8b27051718ec526426b902e37bc29487a70cc20c3c14e8829051620cc64082f704d609c4409881911e62c9c16a428b9bde123425c828b05aa2932145cdef091a09ec0c78e7510263324593828b102139d66f782f51356204238ac6790852197413d8a728a53205c24686611bde19fc29488150e2a20cc5b3c2f705f2204c4088199199129362208a0d888e10a4216838717591c566f78565091a1f3c25c8e09141a20b438a8931106215dc4104a0d891a35e450645298cc219fc2b28817091a37bc3e78b671352293425c85291263147455b896d156206444984c81861e19844c889cb0542112c58f4bc9826a39d2294c82d1af220c4374852896cf12346f7867916ce0e7441085770aea20c441682f310661ba425c8e8318692d9e6f78429102e0c3c33089d3196e26b406989d509a232045b38832891b123440a8def0d760b6c40c82f117922042246c9111bde1aec3e789490cf210a41ce8a33135a04fc278848d090a29cc704827b0cb93ade5de86b4959328545644eb588ce20a25e4c34f05de1fd45e488129d0711d43388826977b12c45de4dbb8eee2ea26dcc0511a9136b649281e31b5935ae3398d6a9a131ecc655c27d0525321e0cb827b05252b2616a8290815b10b474180ac8fd315c46dd46c983e20b42229c8df02ef11ec40d41718fd2206c6dc888102e20ffc5648d0882eb0e0c2b882bf0cfd05c66dc8881005602bc0c187e910c20ffc17182fb116e20fc34b80c1098e276440d87a30d6e06440b8817302ee05d42d088e105a21b242b882bf0e76073444f88e30cf6158c3668c8708a619723f4cdb9110200ac0c687a30142028c06083cd19561a5c16b82090d6e12c426187e89d6702840518d7e9d630f1c1e985dc9d5f1a7c6fa4ead878e0f4c2f04ac991ca1ba425c86b90d6a1a545644db9818636e2152c5af05493aae23688dc9d5312e421f4d599326272c39f8af517de30340d78397060a13446ac4ea7818e03043d14ea581862c426e3c1bd1b8d3a7e34b869502013a1e7438bf4815b02b44a44ded8226046474f80271bd93a8e3ca85690f213a8623d882e81d304c40744e9f885a10ac0804e9d8342161c0f041298252234a14ec9cb132210a414e4e9b8852332a74cce770fe13a5e23689509d2b11b44a74e9388da21ba748c271060e1a22747c46d10993a3623b8e8b928a0bdc4364e8988da24ea528ce1714a21aca743c9cf1c7535362598d4c806301640188bb903d2083a70cc5c11c31291e1418a469d0b16ac49f4e83897229ca683cc031a0d3a062598c2c81bb1a4433b827f0672387c6028d91190a0372380c1890e0139fe06280bf0f1d39ce1388688824b21fc44e88c31ce61a2208ec27f05a6049408e4e7d9cf6354442d4e7b85ea0bbc41c4e79934a14fa73bc117010e044a610c2730e5d2f9e6108be70b7621da73ac48b09e92a7e20f8a9e9ce709b4137889c9ce338ec147460385a22ea4641441985a603bc16881e300fe36446ae824f08320fcc569459b8b3608cc3014e6f87aa004c06e4d0590ae12fc4ad411d9a0a0472736c6910d3a2332735cd9100151fee48f87fa9cd3067c62c49e7891e279a62dc19918b52d460628b5091e7066414a47fb91e61fec4f04e678b36320a60bcc170d0624ca732c1bb0301398e0c782949bd31a7c6f44d7f8d3e35fa6e4c1170226016c02a8dc893d727ac02d8a249c970be47254e61841a1e52719c7a71396305a224c34f1066352c22482f905ee0b8440888131c66206272fc5b914d537be6f788269cbb22541ce888e9c970bc444c460d8d6a183435c4d4790660bcc6a34def9c96311c0008a0d906237bc506881905ba204a72dc00d000a1eca72cc2f11021395e235893a836b0a7c15081b503661c0a72acdf713b9394633e89c69c6b16846b44e15870a16240d0853d18d6192c32885210aa12fb61a9843f06fe2fb2709c017032621da704c6570a4a29ca702c5e90ed9)) (q (ReplayFast.packedGroup 6 0x29ca4fcc00513f10d1e0028346960f001458347f3800a1fca553c005154d1546002855080e700140394875800a21d262ac0051b0d25f6002897c983f00146a14c09800a3472496c005125924a60028928924b00144924bff800a31b2490c00512412fce0028c98923b001448e4bf1800a32325e6c005183d2196002886493b700144ed48f9800a23e23fcc0050ff10dae002836a86e300141b843cf800a0f3a4bbc00512ed0dbe002836e91e3001447843c5800a0f1246cc00511b128b60028a2c8433001410c48bf800a22fa453c005114d1b6600286d891170014445486b800a21aa127c005049d1d960028764909300144244721800a1c823f8c0050fe11dde002877680ff001403f49cd920e30b42ec8b6b139926f600289bc976b241c6164b978b3618223d5c1610f552dfe4ac8b7788f620c25bac1bf0ab92d2e74289429163227c41d8d9911612d1e32a828e964f1ecc4eec9dd158e1ed24eec00508ee1f4c4ee879f06de2dd466582f90f25277614484770fa627745ba4add99fa0f524eec00506d60dbc4ee80cd0885286e50d845c958f00143d9836b06de11dc5ba8ea90fa51e562fd83310dad150e2a187948c0f150c303441f8a86107a498c54317e104862a181208b37150c2cd46c392621b0a55bce4d0d851c5638a86c2891b150c2464ab59ad61b0a151c2a30d8529c62a18bfe94d32dfc3614a3f9c121b0a51acab50d85190632086c29467353c3614145828a1b0a503cce70d8527ce6b886c286cb0d9436149c39c0e1b0a4bcce0b0d85258e6fb86c2875b150c1d6495793861b0a45ac8b50d8525364bc86c288bf117c36148e39a021b0a464ca3f0d8522564a686c28ee71dcc361471b8e361b0a188c3110d8521d650386c2854f0a9c361480f94e21b0a406cb270d85202666086c28ac315843614807979a1b0a402cced0d8508b62a1822c90032b7436147438e861b0a195c32b0d851ff65f986c28fdf315436147df99c21b0a3e7ca350d851f0666a86c28d8b3024361467b956e1b0a33ccac70d8519ce51986c28393072436141c383861b0a2abc5570d8506fe0df86c2838f071c361439d873a1b0a2fcc5f90d85180630086c28bfb17f436145f18be21b0a2ffc5ff0d85149629286c2838b071436146098ce61b0a2fbc6790d8516062c086c28afb15f436145838b061b0a2bfc67b0d8515ee2bd86c28af315fc361456f8a861f020e5c5430395158e2b186c28abb1574361455b8ab61b0a2afc55f0d8515662ac86c28aab17dc361454f8a9e1b0a2a9c5550d8515362a686c28a47154c361451d8a461b0a1d1c51d0d850e862a183a28693150c30440b78a860e8203bc5790d8501b6194869d1d79010e13c88fc8083095c1ae403f834e147c5cb403d839a0074296400f816e3222006c6e10d6900160078005001a2dd403b806d008220343ef8667008600f40078005007e003472d8bad08fa10a44e984590fde28cc33a84d10d86203c34188750cfe1e9c4e58c0d0692202203bc00f000a0034471406d8fbe0aec3e74041801e001400688e300821fbc23e87ce808301b403b880510ea010203bc00f000a00345a38bac8083010403687a90f0a003c002800d175a12e4021803f0852274c6578a330c920dcc361851700eb2c3c296406d801e00140068b7480831f7c333807700ea01b40218041007a003c002803f001a19fc2b2880113e615bc3dd846708f21ff43f786c5076a0e14751456f80da01dc03a87df0cce19fc40089f30086010443a87ef0ade15d42358807100a1ff433c8c9490eb1594021803d076a0e141a488050ae22022400c5650086010401e803f08c611c423a87fd10021fbc1db86c508361b0c2b688088fbf1f7c44a8875001e001400688c911c72ddc3e948c9808600fc4e948958cfa21d60078005001a2eb2092c125103101260248e0090a70284576482f8d3a1b4c36a882f14d20b44167828713cd20be008828513ce0b4a3cac2390c111b0e3ca88951d42255c4b186c3105e238c3ca889510a60b6c464485392c620bc4718795112a3b2443a8b4b05e2214a5a5cea112ae12e43b085d70b862ed435288071696049a764c82f11c61e541778894957f320c597482f92c63a844ab8795112a2afc36184b9105d2afe4b18795112a3a844ab86ed0d85296e33b8691065e1b8436a460787a637d432c859f14b6181c1678079157d3b1e191827f05a13b160cd8dfe9d873a0c07a8db29cc304146d64d0b86c20d6c12e8776905f1e5444a86b51c3a1ae441788c90bae0b8c43a4b4b818e0304730425584d20574492877704a909a61ad836104d21dda54fc67510d62d2a20fc41f00e2162c31a8d0b153d3b064928dad03c6041c1094ebf860a0a825a6c6dd146d1a1e2c28a7a89331a1c24c86a893c71a3c4f149418836374a417c6950d262ed23dfc2791b3a27f419387bf1bd22d323cac82f0f2a250275ec6750da5095612a83588f2b273c50a87951d77067c75cc0cb052d089e100822703e539e634b811c96a70d841ad832d137910ee215843b1cf1258e41789408d87258c17e82ff05ce1b0c43a88531192058425d820d170a1e540608b52970b01645c24e9b9b5a045274cc4771bdd20be23b882e9d0730141c78ab90015171e2dc85c7001526964d28c3c9cf3195c2168e7906dd326e2558c9a9ceb09ec0c789aa9843) (ReplayFast.packedGroup 6 0x1c96427820d01321ddc0ae834f188a2c94448821912791b361d1865c840723c447c820301de3262279c09906022bbc427430b8aaa1b42120c24106160d5204cc099112228542798e108bdb170c567820e89e7273c3dd8dbd1d7102664ad8e110d9a02642f68d1d09621a5435b88df10e21c94305842b09621a541e983c70706177447b82fb05c61ad433f884f118a27c437087b10f5e26d453189af0e3a22b41368923015e2c941468521050a32b40ff8d910bd20c9c2fb84f2924712c41e38ec291ef10ac258857712e11c96258869518361ad22f6c09910e21b34708895b12ba22b446f89a318361c9467e8c3311ee25541c585ed088e2c944b248f7830e15c44918cf30e751c9645689110e4a299447b4725929210a448887251159268e53a869313451c961ce85f70e4a2e3a53accfd05c6387446249a393b2259617d884e92bb21c446f89490cfa0bec427893505c623124acccfd17d91c9646f872512b21a4c1b9892312aa16fc17d89b7109d248e15b81870ae216bc29987850f522a5c17d89f114fe213a47bc955115f16fc55147258b021c923ffc19118291c9637582650b7617c431745ed8ba2064461e41f78dd62c6204cce1112b61b346a18cfd11be34044ac882b01321ffc4aa88af0d6a27c40fb884f0bda1c9445648af92b61a4434b895d118a07dc172884e8fff174c53a88af06351c9641581750f4e264c17288c50d2e09fc1918ac3140e317c59745ed905602d446f8d0112b20afc67e81f907061ffc47b892304da17b42b689f70bd22dfc39d87a70f5e23144c8871d0eb61d844aa85a10312153430a8613010a2ed22f6ccfd05ca23143b085d7186624442c187248a9b0c742f68b1d114107de4ad8e110d9a237c68089590132350c67e825715d630cc34a842b1b5e26dc4aa85a10ae205d43d4878503ee35da298c5250a6107de4ad8e110d9a350c46f8d0104ae02645758c331b5e255415f8695136e16844ac857102ea1ec44d787a90f0a07dc0c281890f4e272c4c8842b19fa0e0c3ff88f70a2a145c2a688c506321cc4456853114811cc63a284270372035460e45318afe0a0432e41f78a5e25942994099857e38444ad86cd1a8633f446f8d0104ae25641c187ff11ee060c0ce819b031a25543dd8571013210b433f87a70f621ea45e38991139626bc3c2884f17622c944ae844506e61c3429885330a9a190c28d85a1118a003c35b83190dfe1a543988c330372268c02d874503ee045c4568acd14392f1e05a82bf0f621ea44d7878505ca0a344628643178e1d826a1c8df1a02095c4ac86930b8626dc4278d4303d2386c7638183033a22b44aa85710e7602d44154d438b861a4c4db884f05ca231268ec2bf1055340637585cd17d23774359496586e6190c55c80af05191b36708895b0d9a25942e682f105b6213c4628ce78d2e26da392c42b096225241a98ca90ce617dc1ce809f196e22543dd46cd9c22256c36682f1109e1c944b2854d92b61a5c4db84c7101a385c2e18b25024e30ca102c54d0c12197454682d305a2148c30080f9040a012403f46cd9a021b341a786f70d2226dc67340dd898e0372366cd010d5e1b344b2c2ef10e11b362d08383057a25644fb87a90f0a15b40fc85d30bae25544b285170d9a14b2685c90102422c22680c2db118a370c673c2f1109d32563bb82d2985b21ac36a4bb5836a0c7c39b41ff83fe07ec30a4b7f8bd20e0c15b8c4916a72e9c4fb49cd86ae0b4c07789bc8e4b0b6c46243f5838601fa1b4c20d1982005c060836884530d6c1148131012201fa0f5c28503d63992028c8cb07ea0142157c01103ca08346fa405191ca01444b389cd055e225c392801705fe0bf442a820d10ed1c964e682af112e3254008842d176a10b42ed8967185a177c35082d704161c942558b7e8e4b32645a945db87da1c92157c28f139e0abc70981f90bb50fd61fa88ca976b005c43280a11769325664a8ce699db10a42fb865c99cf259c4e68de90b2e16541e98ce701e221544e78ce099cf259c4e680171bea083443b85db05fa225c0cb89aa939b0a14143801687eb3254472405191ca0fd402889cd192b20c4580c47b12b2306c25c8e1c939b27341c7802f0052176c12b820e939b259c673889719da001c4e68ac909762dfa564c8eb1b1e32524e6c3d316023aba028c3f511ca2b240288ce7112e27344b38ced818e2d4e17f8854939b0b3c67689cd0cb623ac48384891859273616886531399014667388970eee2d4c42a80c700a2363c6a683ed1859339e004800704f223ec14a82af034a176a564cd011c3a2ddc60d43f599ce165c68086970012001c56483c70bae07cc03c823107ea03fc169865b06a52b262cb8d01159230b2680c4c3096230b2673c59719ce34041f68e809a03031c2cb844719db0e3c1f485d899cf21544b38ce7060221da673c20913fa338617f889696a70bfc4b34005800a2d4a66ac0051cc1332e0028d0a84ab001412a4269800a09a254fc005153d33060028ec08877001421d4c99800a3a6a5e0c00517811b0e00286c2992b00146dd4127800a049a646c0051b591c56002871497cb00145f24a9b800a2a6a056c00501591d460028750932b00144ca4419800a106206ec00501b932260028dc898db001470a4a41800a290251fc005147d1d4e002875292a700144a94a73800a))) (q (q (ReplayFast.packedGroup 6 0x114628680930a1100065f988d7163a2254000892f1832114425c891b178e24dc33a84e518a1114658e8bf311ae225422884e5126e2f1c58e889508a2137c0008c19125e10a441188470f9325645b685bb0d61114658e8001183224bc5f9889508a21a1c444850d0a12024c20d80b708b204c43e489df02c91f2658e8001125e3064284841b0f91246e58e84bd187900062288b1d112a182c00089370d2219d436f84e50daa1b4411c8a71146e12e44b8400188a22fcc46b8b1d112a1a1c4448001123610a425c8a1514e52fce58e86ed128230e44844a17897a1ae2189c4b90a12106c2e2861f0626193436849d5883618da452c4e50ff5211e23e89088f9711e425c47c9908e24223a3c2c110451c9e6cb815b02c6208c42482bb06b222fc452445188a211764a0890888a311444ea888888a311442c1845c88a32fcc46b83fb07f217dc304857f123e24dc45282b9142e0c3c3e587c90e8e1c9c2288822966f119c25c445d88ba225648f846d104511765f988d718822cdc48d86bb073a10a422e89ad027e208c62380cb018620ac44a89dc988f32a422084f10971311629281bf0abd31064b889370d22208c23d84b9147e1c54236891e987b12b45da4bf397e62c7461ccc1d12e130ce27286d0983b2db460dc4b90d692fce58e86ec8cdf01fc42485f90c6906d633781b4932b0d3c4ca4bed878e341a091c66d02450f0e0fc83c291bf04cc46f4b7d8cda31224f1c66d13c51e56372879494c712cc5314a79858631ca37cc58716f91bc625c8a7888a71bac229407d8cc201f227bc4f70de11bd627b86f482cf13dc0b3416989ee05a2266c4f70999132e27b84ca8def13dc37b451189ee1be2212c4f7084913c627b84f089df13dc27740998a220262285c50b0131143e28780988a1b143404c45098a120262289c5130131058e0b1809882b3056404c415b82b6026226fc4df013112be2578098895b12b404c45078a0e0262255c4ab0131140e28180988a0b141404c44218842026220ec41d0131106e20d809889ff13fc04c44fb89f60262273c4e701311406280809889d313a404c44e389c60262270c4e101311396272809889fb13f404c4415882a026225bc4b7013112fe25f8098897b12f404c441188220262371c6e3013112ee25d809882bf057c04c44c189820262377c6ef013112e625c80988dd31ba404c46df8dbe0262373c6e7013105860b080988ddb1bb404c4aab8be22aaa229c6dd0dd2114a362c5d10d891b0e2c186c2978f3a6448d4bb5802a004c005874e964b21d44b949d5964a1a1c4a089090b06208c23b846d1236247c25c85f7073a10a44ea89d306a620ac04f88950e9d2db632986930d2a25622afc5f7073a157a59bc47710452c661c18c410f3627145da4a93833a2ada4b8ca931045250623e8822917b0fec1fe83f70d0627423d5c9371396305a3c4c5ab0a2e1e22343c7ab01321a1c23c89088d0f1eac04c8b19166e2db428b89270a2a0ff41fb83850d0e24bc2b68acb0f5e1c7471a86128d0f1a1c2e285c912660bf443447ab96da145c49382890f5624bc45e8585128122f64b88937016e2424235891f0cea31a4423c47512351eae59b8971126e2db428b892707fa0fdc1c1856d0f56235c4fb87af0e3a185c121886905e60b6c4998e6d0dbe28023d5c971126e1b9c5b685170f5621a417e82e305f624cc45e8ca5108d1eae493825719ee24cc17f82e7108e1eac45e497196da18f41c18b3712e224bc71989f692e32db428b8971124d2db61c18b6d124e15a453a89930f4e2ed659b867e96db25c449783830ada29d44c987a710460afc47b4b37857e208a4a0c94110452c9604c8b1d88f6208a58cc471123525c64b88822942f0c3c701497192e211f44848587051225065498a17070a250425b8caf07412a4e23b891a942f0e144a08aa5074210a465f8a17193529d61fc83fd0a8928be6948942929b170c4a645e3936e385c2f14347841a0d1c52049a39b6a1ad42e18cce933f131c5204911850a1e8a229c453013211ec488438d818e194c67d84c5071a1112488ce59188e02644b98911133e20cc2638cdb17a60bbc6458812933f0bcc229497188f602624b2c2bf057a206a491c01100120332478c659071e23ac29f849716d923160658c7491233acc5f98e18909f23c4107472582ae249447c8d928403080447843d984b2092c03f40998e4a213c04c83d905da23123ddc25706b10f661ec87bb18fa224246fc131025e28ba415c5f7073a32da3ddc725109e0bfc04c472587b2248c46f8257020620ac46287bb0e4a0d5a3ddc3d9041a249464680f1020e3b143dd495d833a17242c38211046618ba415c82b07b225744488a11019234ca4aec2e70131248e491882a92ab39dc3f88112927b09fc19c86770919248e1ec89230332224417980989247248c04c8477127a0bcc44880991b2a0b84462492381320be442748718afe34ea294c1af133d13ce0c781bf0b02267a207c609038e30e21ecc923112225546de827d166e24f42798870808f0f640238529081d256e2f2856292ab248c448887101320bac4fe88c4871316241c448098b062022151c1c504ca2a4c45f82a2929314841b8492381320bf443848f7870627da456c6090aaa1b4a392c84f0eee05741938325041a0154392811116aa0b243dd819b177d) (ReplayFast.packedGroup 6 0xb8446049718b1627524aac67509ca1b524a0c04d03b524de27486cf1267247431a492f99960d640b187768ea715fc3a9492b841a09e461888d713d62d443e94927841a044c08c80f11a05247e341891b96a62fba484c6f10d69235e35080f512a922f625684bd0be12296256881e912b1a7c350881e8cdf1bbc0b1815b0cdd200e3ba8cde8ff710ac255896c8f5710a42fb839d08ae15e43d5430b8c120c2a38cc0ff1bea01e468a47138bee10a448d400d8d22003201ac71300691c5651f8714891712dc2558bfa88df16cc4c1446588ca11bc24588db0d261a542f887190ca21fec59f446f931611bc245880303423a644464001800230822d1c0010b4522260008984836b00040da473780021cda1bac00106e921a60008bda904700044f044a9800212a237ec0010df91c1e00087068ecf00043b343c180020f02385c0010e151c5e000871680d70004035476980021da2384c0010e111c0e00087029007262c245869705b63a644604721882a144a232c4650e411fee1c08d688f9727cc0e28ae1073d1d4e0e289568e43122c38c846f0d2a1a4c328881f0026005400587511ad211d43be44658ea611bc0d18191078a1c643a7848b13161a5c32887cb08ca14e41c08c5c88cb15f42c4858703a21c844868ae108c91f2e38c84710e9d1d4e0d0846e8e9f1bb450b471988de1a5438c81a118011c6634a86930ba2174c5ec869705c6325a237cb4708de1a543498be30ca2300429f8381110e122c23a888c88df1c6424586970ca21d4c2e88ae30a7e0e041f386b90dda2b543a782e310da11bc43347538d2a1a4c34b8651002600540058bcf06d60b8c29f85d317b11d3e5c188c08e4f1e9c54b4719968e122c4c587191d321c9c15e888c8e33122c34a869317c2174456d87188e4f194451e848b1316198434a86930d2e3a6440f88c11286174455b8b5318211c8644688c111522dfc4a14719967e236a361c90d0d5b11f441346878582209a2f8cbe10927004c00a800b164d122e2f884930d261a546018651091614e2338c103019917c63e5867089271a4c34a8c030ca617c422284c30026005400584928be3194434986951806122c29f8687032217c2343c6930d2a004c26186708be3194434986951806122c29f802b092716243be448b8d5a19c2186c48b0619124624884930cb911762c3899a87fb19d41fdc4e508ad0fe60d089fe87ef056c03f43bf883a058c04c43bd84ee063c0de8ad7027a22fc4de804d03ad0eee390850880d313a436b4067873a0eba032c41b075d00064b88b1d000224cc1df83bd077601a4033806507f60ff41fb83f908ba1b9c3778937125e1a0c3308c170d86284c4e887c7111216842d985ab0e3221a4401892b189a069c13e827b0a7e0e3c3a7445d91ae0004499845d05e6222222ec3bf00ca01a403383bb077a00044998c270192208a1fcc3f908ba22244a086870d86242449785790f56225222ec45d124e000449987270aca284c2ba8569125e242420d87530be218d4132825b11ae0bdc43447538ff6106c1fc87530c6a247412984e3114a2f941dc47538ff6106c1fc85f9114a0ee45f284850916138c3a98a72914b0fe402683ab00fe229409a8bb5096e144a3fdc41b07f237541d783b706fe1fec2fc85f100fe138c5da47fb8c6a074c2ae47ab8836137c1ce87ef17ca0eba393c3f90f5622f4497889509ca24dc39387fa917b0fe43d580011266117449385ab117a24dc272889488bb0fe422e892f14261eac4a08909112a0e1445286c3111200044998429197e139422184b7126e032c0618bb5117a1d3c28f85a1032e14fa22ec3f908ba0e142c28aa5114a2ed425b89f516692296242848b087d1fee0008c17174e2a5a3d5c3bf077a0eec034806700ca198433288a5126d0fe61fc845c8e8f06843ba43f98e8e0fe451b841b070a16142848aa509562ed23a3c9270e8e145c00083bf077a0eec034806700ca198c2b48a750f1a1f1460b89370f56242423580b70ff610a467447ab80021d1c33189270ad2145c53a878d0f8a305c49b83f9146e106c284809909562ed42f986d7114e334a3a3c00112660fe451b87470af2106c2848099092e12ac5da8b230fde17c4453891f0c5a1b5c33285a1126e1a0c6918c168e8f0fe451b83bf077a0eec034806700ca1d1c32f86610cca24dc3fd8c510aaa2af45da47479212249c1fc8575000228dc1df83bd077601a4033806508d61fec2fb8a7109561d1c5da87a718a21eaa538c4291aa91d1e1fc8a3709562ed46288937152e1c9e3a3872711ad28de20a84b70a110fe61fc88949427284c2b88926942715b43618889108e15dc4844847834219ea361c00112660efc1de83bb00d2019c03289410d0e24244238b190ae2200c361867b097606745db830110d1211e4a089090d0e000449983bf077a0eec034806700ca16842d588030f1315ec1d18a7a87f328dc444892f000224cc1df83bd077601a403380650f12193c32f85f70cea15b449b83f9117a200c2d98c4d10d11e264978a37111210a41df83bd077601a40338065135a211c53880b70cc60fe44018cbf070a12dc2558443176a032c061851f0e9e09ec0cb8a130b2a14fa1fcc00112660ff41fc83f70f1129c61ce845c946f10a44a08687121217dc48dc39d08ad211e2b68577073a2422411c2f9176d)) (q (ReplayFast.packedGroup 6 0x97402982168403083410083c907a607a4512878f00b2066c42742018402080c2398cd507ca35d435080f51932015402c840193b632521f2c20d00b6045407880ef0f1e00ac200801f042e078c1f2809700fd11ce100820d1b06323408380f11bb61c92100c20107da35d42578a1308e6251a100c2010e3e1ddc12b89fa84030d3c264820119820d5a509c4c5096635d24fdc20d15a6085c108805903d21e3c5eb8d7493472be44d186b293eb0e0c58649d18cb609f450d499d88a61bda264c8e9064e23e43bb820d09920f241e981e9144a376c5df44c9841a23a43bb8055064a249419388f909920b2407880f50f1e10046ba44c9841a23a40888c991cfe226c4e88d75098a13244ce49d19b4a12cc4cec969099e251a49ec323165e2b0a49bc589145124c66f0875b0dee12e2496c01114e5229600289e08f9f19f445f8b5712591f065508947139e28546988eb90f1d1e863778c628d5b16040e287de8c6712e435840658b1601922fac04319ba2232203c4d1080e1422034c93100d226f2185c2eb118109560af807e8087010c361417388ca358a0b4c77705a1010e02181a11149054e17b89448153138418540438c6602a435280431d16236a021c63310da010c054830105d6212c12a88c0815325140a980430c1638342fa894702d202a446d8693117a05ca2fac5810d221f3c18587c109c224dc48e85f482d3182c0b44543895a12f440f452982b6139c04c441f883613941df879507ee02620a9c8270086054c20f854311b614a415d88a904ee1e8469c8b9d00fe38340b145298a86236c20f80430d5a24342c5893f0ad2145c331867f0f4e264c49e86370c6a16842f281cd0a8e060c29445439c1a054c35d88270c663a3457c80430c1602a220fc827008618cc436826511b63a3416e82f513a223020a9c8270d5a2434021893f128e099c50988a90576107c11e826511b60c3c4fa89fb02a6267220fce0d00861ab448689470b16106c4fa89710c6a236c2c8854313c1099e133841e9427251c70689f511b622fc4f049f58086182c319886d069e0bdc4a28173117a1a4c054493d8d5a24340218e0d083524262c58a848faf162c1328b2282d302a4349869502d21d3c40f4343810206d209dc4bd0d61010e49f863310da250c4fa88c1127a22a43338043128e04ec46d8a2f061e0ae46f782f70eaa251417a8153044f1a5c484413b8c6621b4039884b00e20c0431989450d2e36c43df86b480e309e41ac835b137a1f5c097869f059e27f450a82268087250c13c85710c6621b42d78a1300e2236c021832906860d6409d89bc80e3250c34e88a904f218cc4368243174a1ebc38e82f500e21854425834305a617946c8813b1d7a13ba509c69d0c6621b44ff88db142601c644582f500e2212a509c955068927fe19489e0927b27d4460893d0646345c1ad88df137924f64a188db0c6628bc4fa88c104f224fc2b8886d0b5e24f44a38def05822a5c3d7871d0c2a17a46ce89fd028a027c6cf493d84f20ce449e8a0693eb18cc4368d2f05d2212a002c8bf02c600124f0c35906b6056c4de49878cc6281a493c3331379221632c8ae68c6731f44608885128a18cc12b8885128a31f4460836105da212c7068160910b221435986b90d261a5440f8e0d0979221644289450bae170c40f86950d6a383425648a595ce196413e827b07121f4a442cc7d11820bb4425819911091dc633e8d58868b0d1449d45d9878e0f4c2ec463385c2236a163c6830f4e272c23d8305064e1ddc35f84210bca0b1a202c92b10950d16236882686871a7436a82d1172e1b5a163c24f0c650b1623d8dee83e7056c0b1807e82e725146f7817302d211b4335847b1276106c0d4c4df0a1105ce0b986b1128905ce4a286950d7205a62e58df0821703d40b98d908153250c54386b30d6a36d42dd88a480e301bc0388279069e0d2c34e816901ea1a74454866705720c141a78103104e02a4085892b10da0bdc4a289e10c5e250c51781530eaa24fc6028e1f103d05a6087886d05de223416b807102d222340d482d682e7043c43682dd11820bdc4a2869705de223413c82d702e606a60f88c311b3905ce087886d05ba230417b89450d2e0bbc446827905ae08c40b4c1f302e60a3a087c34f02d208340d4888d05e6346c34b82c51afe0b5c1a181e3068a0b1c02c810f00aa016c3e9807f1086050421943458d2e0b144fa87f0858f36941638114858b1a5c1068287058a385c3e9805903362a3c107881f114e36921a1cd7f191212d4163c4c9103d06a60b4820d04f230c44794169869e230468c82e1111a25140b480c517bd05a61a785ef18b61f4c5e1805916a212d42648771022209dc40f8343114e170c118821281530d3c0b480a901e2230468c82dd13fe22320b4c16910da0b7417788c1111a0b1c6cf829482d30d3c0b487d30bde083468c888c82d3284c4a281391d3e0d3c02c81a9080a0d144c3810902d21b7c35a41a980b2251441388a90cce0ae4182810305920b1c07a81a9127e23cc44689270de213240a9881f14a2170c2298213128608f43aa492780b2249c4538b6e94270b8446082f3111a09e417b89ff91e621b24face0d02bd278636e8df28c5f1b7c48445f5882a108403f881f0bea16ec31749d5884202624e8cdf31095266e0b0835c9317173c2de881e930b) (q (ReplayFast.packedGroup 6 0xdfc14a89e51bd90f062d486a90b6e0f023b3c6df17651d3629082850cb91b361d1853d0a7e01dc2ef46038f5a28b22d8c27b1c5913762968c530a2e13722d2c4b709562f6204dc2730135152e30a896f0c25151e20d809887f30fe455b43f788ca1ad21b3ce3b10b508be377835b045e0d62031cb6300c508a61148358845f056c424417f9d8e09fc492822f127901a6037804e80c7018c59d885a80c701a403184d910f62d24191885f0d1e0c141b38383055a246c0bf8876855b07142c18ad480c72d24144886d069e018c43b82ad10f2114c502892910260d7c074847b09720fdc5868a1c89b32e9c43343db8dde25c21ccc429168d0c8637781610976284a156c063178621dc5a4834f140a204c23d846d163a21bc33e8d5e82ff2d245a9800480c701a443d8b4906ce0e0c36687a70f621ebc4e589af0e3a05fc43c806310e615c42d582e710be0f943418b49069e1f54110c91f0bd2303409589b480c701a443d838316920d9c36687b1135e05fc43c86830f5e1c743d389cb132621b41a7829910c61f5445a86030a8e15fc33e891f0bd23034437812b18ca136415689b50b6216941e087670e9a1dbc1908063044208742a5839907b526d630a8613043a25be04287368c0721e413f8bc28a8f22d41c1836710f61b343d389931446281c2f482ab035e180c2a585470a2a1974214886f0732219c1c28d688c070b9c301885e916b15b4146c57f038a0a32366c67f13ee15c42bf81c510e60a3645a82aa82ff21b4034887b14462d245e78535150e0d9c43d8a23051a05fc0c183830b3a25bc3c0838f0d9a196413f853f10be2cd41728ab9018e20da366c38306ce1b324b7c2830d9b197436685150ada17a44fb87a7132630ec2a3459d85022e6a0bfca2302fe0a36326867d051914d63768c1a851b21bc5a48b370d6a25bc376417f94462d24146883705ca217c13f8ac305a2167435b8c05166a320c24882b302fe32f2146c52b16920d9c26389b71c3e37e421589b510be09bc14680af088a3a0c29a8bff092236ca5e7c86d00d22f3c43d459d84fe0b4425c84c309622f642ce865d150f10a45434bcf90262f3c33e8e92979f2d241b388730ae22a5c3d389931446182c56b8bcf0cb60a0c13f878110be0b9441b84c7018e26dc47589070052177408c811707a6055c0804a2386ce19543248a2308ca21cc2b88a970f4e264c5e7ca0718be0aaa511c8790c922d24156885f126a296a034c069179e1a4466282ad8512349a034cbcf0caa0f245118b49065e2d4c69c8a070dce01a41564bd78dc236d25e7cb530cee2d2419786e70daa13a44de8358978f26f41564a5b85fe20da511c86d14b62d245e38a2317b12f1e372869919e1288e5118289178e1a745e74bc7969219dc1978d1316a61b944aa81f3096e2f1a5e7cd2710bd2f1e5098bd710dd296e33b8b49065e1b9434d86d517e61382511cb490dca182c3488a5b144617cc5e38bcf17e713ac5434bcf97ce2f6426186b0978f1a445e78632974b114c6f9473d835e1cf40e24b4996c621b44098bc710c22e94144847b08da21bc214867d18022fcc26f8b49161a116a600c47b051212ec73e4bf397e6204c236886f0cfa2d8c4368429178e21845d282f310f237f45208d5097e72d8c436881308da21bc214847d10ce11ec5ec8be5096e10fa5efc1a30f012f6e5b1886c97af11ac4334bcf89c22f9a5e3cba505122da44304bc385ce217a5dfc653176b10a4216864d04ee307c1498afb0aa12e9e23e8812974b216c5b18b3b967621b2506c4b9141a29ca5cec9ab106d2e5e0cb8c609707160c6224b718a4224da5b7c57f05392cee50a8b3b18452d5e25c8b5388f6204a5a3c39d0ce62d1c4d6429d8a3a0a725a8c42d183d2d1e09f84f09677273c06587809673030406383c4966b16fc7224aad82c212ec6578a7107c2144a45cc4b115590d9e15f8812813b027406c8366855b1b9c15641cf839e22e2590c4bb0a252c7637782ad83e60d7a074c65b0c9a10b421480e905592c661ab835909ee07ca49cc58916e238643fd893918d50fde3768b1907ee0d7a58cc1630dda0d7a586c3531676110257fc27f1a762b8e59788f4826f04dc24a4adb805e2ce256ac32d117e26f4590459f8a3a167a569c49109292a862e885bf00252a3e1b9870c87a31a7419c827f05a20b4c4f383d08db7092c6e043d18b3619dc36d83d10d322b3a013c02711fd2a1e233886e94eb11e43764a69890a13ba016c02d17fd297e2358c7094a311ac3ce47738a3a16446768772947f0bbc50b42059a1608121fec42907f928f6216836e9453107403f4a1794520b6c465887705e2215451e820d0d2e1a944db84c7142e049c06080c7158d1c6e2af871b035e034c4fa4a3d9c9e250a514c2f312cd285e1778be69427106c28949fb902a0b9c41946478dde36822c6c68b0b1a191a452c4b90dda2bc435a463b815e2bfa145c81910220a2c31d487181963a0a38cc013002a1c62427c113004a04523c7c0a314bd0e260d183888e4b030c06583c488e72b04239471f88a6391a2aec93108a63782264c6ed1149001613280050dde0d62002c6ef000912861758351107911ce4e78793034a3ae21f2c1c510e1080635282e705fe1284467820110b109762be81630cde056c20d807f0bf2070c2ae8a69073d080e13e8ccc80a7) (ReplayFast.packedGroup 6 0x1c9c5bd85a908f62f4a2d4c0350dd626dc2ee85971d8e16a43acc2e319ad1c9e26386c88e3706445b845b580e6131c2da86c9997e25ca2dac66705321bac0398bb106ee131c01a84670b6a225c4af894f056e061c6578a8f073116d601a807306ee2ec42d384670cce1bac26385b51bae252c15b81870ae216bc532867f0e76160c3d480af0f0a0b8c2a2875906e61a5c4db844511d61774326842d15162b245198bcc8b6b0a641cc85b50cf311ec41645b594ca16a623d881486ef0ddc03945a780e6336c6648cdb12e61dba039c8db006a169c02180731119169e2d488da89ab17a41cd87630ebe135453b8615010a1024385831f10d113562d385b509aa329c3b445a99c1a1bb226cc03509b2236c33c85a882ff05fc191827f139919e653a807380e60b8c46045b18f522a5a2d4cd2f1119169633e859c8727131c1fb86b90726276226cc47909b115160c385328a03387c6028be089b31364277c47d1035136626381030dda058429a82270ca61a4c34a83d507c7131c35c83e3120e0fc428780c108ab2bb408a43f98d3e12ec0b080c7022604646c780ef005201fc4758d9a86cf1a7c14286c8806b136401a8cb880db106c3eb40678da21b4c19984ee806b00d45ed4063856e2ccc393403580ce018c01a89d90d261a5466d8bd8806b018c1b382891a4e217c2808063006a218440983670512349c42f80670eee057423d841d1641018e033883700c616c442d82ff10f22d4c60e4063906e10a4031885f05ca218c42d4063906e018c34b86a10d3e21e45ec8ad108aa1692031c83707f2019c01a886100c6217433382b705fe21e470e86b31b6a12c459a8be717b221cc2c88593175228240368ced060a1e9c055887a8a0310a42808d911b6e336c5ec869f190a0b440f887808a030a141438db70f011156238886d05fe0fe6433885a80cf2d4c03340ab8ada272c4c885e90cce246c31f8cb305422f7431c4067806a218437686e70dde21e443d887700ce160c2f48565006a018c42e86670faa162443985ab01562a5c48f87af063e0c74096c71d0a95019e01a88610dde21dc373887b00c6217433380670bd215b422a85a9025a0e5c28a854513261e9c1fc445580ce00d443086ed10f21bbc43b86e710f6115428084590c92193c031885d0cce02ac48f8305062e217c3d682d288ab1924327856d0bd200d4031885d0cce1f541cb845501562a5c48f87a70f5e0c1418b831f063a264c38e885f0a962bd416985a110e628c457388b510b602846758a5a8157018c055885c825b019c01a88610dda21e437788770dce21ec031885d0b520e5c055806310ba15b42f480350cce1f5454b891f0f4e1ebc18f831d13261c742a58af50b4204b443945a980ce14044d68bda8a0300d443086ef10ee15b4373887b0dda21e4341806310ba134460687c5138a0fe654b80ab8576204a033c03510c21bb443c86ef0dce17dc1ce806710b616a441b82ed10be09e41fc855f06561ff4733859907a60b5c6fa80ab014a19ca1fcc06710b60e742fb86510cae115c27e871517b5019e01a88610dda1b9c37783f9073a17dc43d88790d0621dc031885d0cce0adc54b87a70f5226444e587850cf2145432b83a308ae21cc28085ab1976019a33cc32b13761c6a1fcc39d0bee21dc43c803510c215c443983a30cf20cac3fe81c31cce16441fc885b1a4e0bfc42f883711b221c620e804d076d051e2728955077e21aa091c147063e048a437cc1f051d219e2d889cf1ce10d9e42d85b106ce26aa431c703142a273c3c04399885220ac65483988edf1bb460e45b18cb616c4381c3870196110a344c07906623af453486d68b6f07cc286851309d228a21ccc5f70731135e65e880887af10a42fb8b328483144c365850a806b00d41a783ff17b609042db876f10bd090641b803505f221e2096ca7b17b500d65b1886d125200d443b8b530dd1048e06b812309ae04b201ac86d0b6e217c34b80350482216c1eb86b7166a17445d3890510e2219c5cb8b710f010f5e49484b10972130c3578bd908f22a8c433424185e214ac2db885f0d2e20dc2638df9174e10ac4b68866806b182c436893d12de17745d38867006a216c178883719b632e201ac86d125224f4357896f0c1617741f485b710be09e401a8837173a03245a88444806b16dc42f827910da24f44b78ba70c1617741eb85a100c621744398d790f521e143d8870f131a1e9c4c885710d2e0ae443189c10482204c4fb81510d1214bc2968183003a00d414a80af0e4a03b40b587028d13018c42e85150c86145c3448ced10dd27de031885d10da24a4187887b13cb11ec36f49c18296204a4b7c93d125216dc42f896f10b60bc441b89c10cb60a144cf49c180c6217415c88731af21ec42db885f125224f44b7885b05e220dc13685930d5e1ea43c289af0f4e26442b88ba91bd20c1409c89c1138e10a44378afd1025270649485b710be018c42e82b9069e1934363834b16ba267c0c181ea92df0f4c3578279175237a409c896f125a03fc71d8d9492df10b460f89ab01fd24f62db885f16ae1d82494c5b710be1a5c5a98c1a914f229c04c45b785862da45298bc517b603245d3886706ce16dc14a48b583222f7a1b3c85b13820d9a3b7c9e510b516de581827b04fa0e1c3c045a990b605845b1886d019212ec2238c910882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c6f786bb069e1db401a84d309df1bdc2778db10d6a164c5de44d38972216c4d085a10b8617c429683731171112e135856d06f62a5c3d389cb132218fc2f48661061e02ac1508639089620a21bdc68f103237bc1a7896509a60dec40a48778cc20ae4187891a90e70bdc436c2e105f200d41458d0d10311126214842d147a0e7c4038b7087ef112435d834f0dee37bc1fb81731779219e6f7834f12ca0ae440a8817176a25b453985a5135117262e4803490c726c401a471993ae1a5c19486e117ae20bc5c38e1d0c9e23d4258871890c307e421a834f00e6375c17d885f88ce213242ec28f02e20a4242dc4b90d6d087e30c821f0c2521263318af2906f0b0440a425f84be0d723e1c485013110063508161095e03d408a884f00aa10023cfc42b12d91da66d78034832b065401a4607802a002c009836c8bff1b9c34d84e10ed116ce23b882c8b6314941b8457b88ca28020cec19d0069158e2b184bd1a09158e61b84c1056114a62d9861489af106c371850887f304b440a43a9912615d444343678e9e1dbc25c8a70825b11ec236847708fa223c4468887025a12e465f8893106e0c8444d83a90dda1ba4440889705822a5c3d3899307f20d9c1cb8af51cb90fe633e85f710fa0c3c05543a988f611b44478477111a11f4443812d0642226c25c8cbf112620dc657837316da1ac42d083a906ce19f42fb8d530a2e14b43c285b08353106c0d487c887532db425c86b10b42223c190889b197e224c41b8caf06e610a41cb8e5d0752145c284852d09be1e0c3e4899315ea225a1b3c4b9195e29845b6842908ae274c65b84df161a00b44ac89e9133d0c8625c8caf0cea139436f89ad038f0ea4284412d88fa221c23b888d08da223c23d87cb110204b444d86e7028e1a6434d8be3096e2b42096c8990d061f2c4408477111a11b4447842908fa221c23d812d10fe352c69384bb0642058465f8897112616ac1b385f70ce60e7422b84e709be2b3408a811300aa016c6b3882b00fe2f8c29281c70bfe158a1b3c88d085217a41b389cb17462df433e887c86cf145c2b887830f2e2122096c6bb113211dc446846d111e10a423e888708f604b444983850ff625b422184bb096e20e45f183010d3e00d44488e4903d23acc2c286070af504b644c86830f96220423b888d08da223c214847d110e11ec41b8529112e16ac0968301107212ec0b083670ce621d441587ad02250d9e0b084bb0cc217a426b86bd17de13441828a630a1610445f1869f06ce0fe4642879e89af1f0c3e387850e3a07ec30a412d9132225c2d5847b08da223c23b888d08fa221c41b87cb110200d426b85170bd204b43e187c70f0a1c74424ca810a5a1854309801d010a011a096c8970bd200d44408257113216ac34186610d761af45f7812b060a04b433e8d5f163104b635d87d910fa354c6d3831d025a1eba26bc5ab0d06198435d84290ce621d44068d531b4e260c3d384971396135a294c6ef08360c84294883910920c0449780348f971f2c5a748378ad2216a3e5c8371c9620e43e58a4890b71eac2b888968f9711f444384770f96223241bc477111a11ec25d8e4b10711f2e1068d6717fa2bc45e08447070e2772188c7cb038a0c42409c4e9178d1f5623b88148f03097c01a41f7898607da203c6830f7a1e6c3e286a90c261af424b840682df05bc0c547738db20aaa3b4c3bf18591d6650a877282ff05fc42b8a790b4f2044175803508e616d22b0c2bf102105fe0bf883b0b4e26643d389cb132209c4333860b0ac2216434886e10eb220e450a800d13ae36d43b48773939e38f475c87928ed31da43b98359060a21ac14f8163011606bc2658a031d611dce12b89bd1d62132c0ad476986b6249c1b0475982fe20ec2d389990f4e272c2b0885910221b8434882e3006a16a42dac477109516a635a8d7b02f1169e15d88108ac305fc41d8aaf109a0c5c138866717ee2df42f28811057626643d38991053e06bc2b0850188fa21120bfc17f10210fbe23c884482ff11ec264412185ca339207fc4c904fe0c8c34b8ec7158605fc597812107de320c1e483d30b7e301428f84cb01fe2a8c4ba41218d2e3b1c1f284c9024213ba07fc32304fe1a5c561817f0cfa2e7c523849101fd13be13f8e0d12e610a472843ef8636095c0ce8d6d07de09fc1918ac302fe386c5b58357025e004c07f44d98c661a4c34a85f089a738e440a44699066209c40a881107c7131c47741fd89a6329a0fdc1fd03f62a021c9c2251c450dde23284c1063509560ac8254850313bc46a40bd83422fc204dc27d12ed01ce03984d90136235405e86ed02c214d46e183930ca61a4c34a80c701820f8c59440bd88f6208204dc073098e169c04d89d90d261a541ea409b8b4e01cc263803501361dbc5b686e9136e239405e88e10bba0a040648e7514190a062b885a11102061c140844706e614cc3c287a902ea206a140c1870ae216840578ea70e76259444f81cd050215fc0e38772817b2db43b784c70ff6140204dc073098e0ddc2d4888108a6267436488e500e6169c61789b70b420e0c46887e5098e040c01a88e10bba15c40c385930b22165c2da82b714ca1cec50480af0f4e1ea455a8a6113221e140d788dd0e4e14bc04d801b0a3611a405e45b5913e24043ac45a986ee169c03985b50b511c9e2b885448b53) (ReplayFast.packedGroup 6 0x9ec61289ee83fb053409e8ae700cd05360a6813d83fa20b40a28eb5027a32fc7064205873a1ff20fec0e1001a1ad441a86eb03fa20c2033c82d00ce081437586e1106207f441a420584f203846da86b314d635ec3df8ba883fb07f409e4067905a206413380e11b6a29ac35985930b22051406e883500ce09ac50a820484cf1b8406e8834840b1ecc0708db514d61acc2c88819028a037441a86d30d1221ac133811f0409099e4928c251b710536258814c840b1ad46da84ca83fb0e940a28075103608140fe8249805619f44b942058d76051412482051d6909262bf802a840b0e6470641fd8ae2051440b84670cda0d3c3e6881d03be28245b281d71c19077e28b85e90cda1e9c3d7899313961c7457a85eb03fa0e6c26a87630ebe1ce42d186130c2a1034124413d94ba051206ec0e1027a00d40a680530dd6037441841d7823e205209ec1451c1a07e41a7843500e613ba06ec1450056205c75a8429062e1a3c2b880dd023f28544e782d501d3389c14b40e181c2209c0a2813d14b90386238814481bb018c40a408d9322272c3a286bf035e256a029cd7b1d6d00ae0a28e0d028a00ac52e8145115e2ef4364402b81ba206c07f8819028a20b408f88350d1e08144108053117e2b5c592802b035e070407087b300960e1c046883104ca1bac2c5835f03c203a46c0408d8e7e25cc3c684291ca61f14598402b917e2b5c63d82ab0552205432d82830f66012c1c3897305c6110c729803500561b6a029c2051042037440d8263009a014c0e2858303bd014e06e881b023e0814410826710620134131806f01fe206441a868f028a20b404689731ab204f43c1879703ae16842d780351b8e1adc25884f118f21ecc0cd805283af17a42b88a810c26060c27c81d70d7a272439e42678dd6099c151420588f2051208fc0dd154e206a06ec075106a1a4408f88150896206419c827f01ba0bbc01a82d3172a2eac0a68bbd0ec22684535842b151a21941028490829b18340a240dd8896206403a8835028a053440880dd1c19053608f814c8c732ef4306c471104d112e08f82db1029047e03a88351c5600d408f8691067204720a2c44b07c62be441a86b30d6a306c0a288270b22183436884e51741183633a8a2a8a4722fc1ac43e388960f8c03a881b13c2148c25e84c1028a2f4c4088d7b0d6600d43df82e91031148e22583e30d6a387432a881913020a4401a8e2509df0ba4408444b8dbe1bb441a83f780ea206a1f1c3e310290a36156828c87c70f8c35c83e30d6a38745e988190bae0b8c01a43e3897a13040a28bd3102235ec17d80348767106c2bc866e86f71a4437486b4834f06845594145895a12f45354095834e00d2046c08d012a20841c1881504ee19944148661106a198c0a288330d2233b46924145828a198441a833910320cbc170881a828b0e0c40a8277130d02361c1881504ee198c5038383102a198c13b81450cc220d436c8383102a197c331866510520dec1d980e307c6153c04643e38cca20a432f837b17a90236713808c8767195c32885530a4634fa1bdc6630a4a194404a88210706205413b86651052198441a865f09ca0dec3d98e690aa235021bdc383102a09dc33288290cc6038c0a2426b8d22080a04ac65f0cc60e0c40a8661106a1994414839d04ee07145c185830ee60254570808d07661eca0decb1b067a2d520a7c5bb0b9617c2056c6e9186901d66f7837b10620fdc03a881508a602b425c82db1c3a2062056c3f706f620c403a881508a637bc23c8821027a02b45de86b10b9a0bbc01a413d8d262f4c5de8ad0815b01d440a83f706f620c42298d8c80eb0fdc1bd883104d637bc330807506e601941f18429195e204422184c309722ef416a8bd308f216ec13d87ff031e2084416813d0ad219fc4c7814e80eb0fdc6f786bb00ea130c25c8bbd17a625cc23c842910421c0c0de82b9102e310c33e865d0a4e0b540568ac6837b09ac6f7837b10620fdc03a8bbd0b7612e423c8821154620b42b4897308521c0c263881109862f4c330870d0cfe060c3d8898d029e0b546558ac6829f37bc214814f04f6149c32e867d102e0c3c16f82f506aa206401a823d149501d61fb837b106209ac6f78661089625cc23c8429195e2084539838506fe09ec0c7882d17a6145c2b4813d0cfe1ea43c28074827b0ae440b867d037a04f44fc444b87ee0dec41886e90c1900fe01f803487ef20cc1fb8dee80cb26a41d0897300c90dee6f7837b10660fde179887310290dee1bd826b0ada182c6f7844b10320c245fb87c70f8a1c744e284ef105a0fdc23284b910ce2a5a18dc31b006913be2b685e90cc20d3c3b68d79123600d440b89651c7d112e1bd860b04d637bc35d834f0d2e21dc40b84ef06f609ac225882d10ee205c28b86970ada37bc1a78639048600d42698e2b0f0a20543d482bd152d18e634b885b0b4209fc28b856d0bd218546038799060a1e1416882d31752134c55f444b8c160d3c6f786bb126200d412183f706f609ac43b881704fe12e434b856d10b630142d085d1180e17c4182879f05a626a405b848f09390dee135856d0bd2182c6f786bb069e1a04341868f106620641bd8a970f5e1c74225882d07ee24c401a82430c2a168442d444b8896205c135856d06f62a5c3d7871d0f521e1434188330d1e206431e86810bd2)) (q (ReplayFast.packedGroup 6 0xa744e38ce313111c7e38f8a6c931314543b085a11aed261e4ba88391552212c2ae875b119237324c0c0f917062a62153c4050d4a0a9c671876092ff23ec406897892fb198418c49798186032c4ee82d492eb2aa43ac884a92df10a4339495f933222b6160881090cb0ca434e86e703e61b544328b60905f0ca4373882e90cb13a42ee45b5915a117c34d82b0862317dc07ccaaf1099012607c886507b2012403f428d851a0c42225c25b12e1111613b844a881b2e2c17e82ff0932103415886a10d16111443289db05a5111600382ff12be2e2c17e8499081a0ac435088110512066c4b781f303c61fd416882cf12b600a432d8489088a16d24b7c2ff1529257e17f82fd0f020d74408847b0ddd07f620286b30caa197a0cac19503f9257613e80c30ebd256e01280cc8d5b15fc35648b1869e09b445842698eee058c134494d846a0d7a49ecb170c6124e6419893588ee2512120c4bb04aa0902498c82108ee24323e2c183042d1dd6235884c893f161c3ba424f870e12e421f410d84f21f1443d810d01de093c24f492f84ee205a495c779115124a65bc88a8924f16cc49f49258196030c62a41a58196069467748cb8b82232c14a48d78af63732465c1a5147908ae118822b041d21ce34988728e33235c46543eb947a110a10ac1e51be9014e329843f14e60f5435183e907d6079410a403580a600d20dec1bd0069134e269803483f307e438c425f84be00d2200c401006924867248034921707e4758407383f201ca366c1f90d990dde1bb8034920f24e401a45a98b5200d2482cc93006923ee686803491f324ac01a48f3931600d23f3c7e7006923be4d0803488e711cc01a48e9962a00d246cc9a30069043e0878034919727ac01a455d8aba00d238fc71f00690b1e16380349193253401a48c5918a00d222ec45d00690abe15780348bc7178c01a48b583f228ba1ecc3d90069225e4ae80348f771eec01a4891952600d2442c8c900690126024803490f72e4c01a443b887600d243ccac1006921de4bc8034901b203401a48739af600d2153c2a700690106020803490cf2e1401a484395d600d2417c1f9105d204e0fc8eac824f049c01a48019b8e00d23ffc8f30069106620c8034806300c401a47f59bfe00d2252c4a500691f1e70c80348df31be401a47c59afe00d23dfcb050069113e22780348eb71d6c01a47a19bc200d21b2c36500691e7e70b80348f1b386c01a43c3878600d23bcce2b00691dce512803487ff07e41ff476d900200d23b5ca190069083610680348ec72ebc01a475f95ca00d23aeca3b00690e561ca80348e73357401a46db9b7e00d20f3c1e700691b666b980348d93371401a468b975600d21f9c3f300691a2656f80348cdf1de401a466d83f2241232fc9810069183649080348bdf318c01a45ed908600d22f0c90b0069177e5dd80348bbb23e401a45d797d200d22eacbcb0069174e5dc80348b9f07e45e24219843200d2127c24f006917365ca80348b872a0c01a45c18bde00d22deca030069015602a80348417082c01a4207840e00d2126c24d0069092e125803480c307e403041e983d200d22d1c1f90bbd15ee2e180348a4f170401a450f83f21782104c209006913e60fc85dc80b3016401a41e583ca00d212bc2570069085610a80348427084c01a405b80b600d202bc057006913be2ea803489ab175c01a41ad83f206b2108c2110069085e10b8034893f25fc01a44998b7a00d2206c5cf006910162e680348797174c01a419b833600d20c6c18d0069064e0c98034834b069401a425984b200d212dc25b006906660cc803484530c8c69d8229149d0da633a8c3280a31a5c16840179062014442a801712ce0f2c6704343949600d202fc30506861dda00bc369002e017c58088e480bf28fc23b805f112d005e2028017112d1016465805105ca215200bc405069e232c028885505d20bb42068035140a259c13e827b1422066400b801f004a28ec2f68a0288971b9c1978d3910262d12206c05110aa0ba417280351302225a202c8e5147e225c41883cb88ee017e4a18a15139e23ec1e54051906201444728a3f08ee101444b4051881a20c4028896716ee058437684c112fa328c1b08257137a11f409c8141122a0454427850f0822017a028c83108f60584727894309760d3c17e8035140a2e1402882e711950da623b894280a30d3c1618051089612941b4444b841a1d7400b440d912e20c423b84059286032423d84bb14c23a521f3c99500690f2e7188296844b31f401a41ed8af600d20ddc527037607b40c041e383c600d2111c223044a2282094c12b0251083e107803480570adc23d83cb106625cc40b867d00550f2e17f82e70d4a0adc23d87f512e6205c40c88110cfa24d21cdc68b0ed50806352820107950d1e202803484d709ac01a433988f625cc706881513be20ca190c8570932127c5db42ab885219d4272845a8547204406c884c84d712ec1a342678f4200d2101c043111907f64d28034835312e421481a8829b11dc23e814d11ba23a446a832111b5053652a8477183624ec4a381470cd504f62558be080cf03840a2814d027a019c0fe85d107ce3ad4442853f0406065c0d587b283fb053409e806701c2051453585bf0a3e3ad410181fd0852197413d87b3035626220fec14d027a019c0a284cb03fa) (ReplayFast.packedGroup 6 0x5e600082650cea1b9405689990f4e2644554884b060a0ca4435832f107a20ec1388667053e06bc0bc84eb0d9e090c134829d816e274a134c00104ca16046d487df0561090e2c582b482f319d44dc40fb815a26643d3899100022aa442581791076199c07d8305065220f413882a101a60aac15140fb902203ec2728e8e84431b9420d89090fae16da07dc0010dca022442880ad13321e9c4c98aa910961e5436b81f30bca155442480fb109a151c6b24179800205e433b832f163a36ac69c417984ca000207dc3fd083e02da044c08910ae2aa442580fb02f211940008535155e213465f83ee81f7022442b8aa9109603ec457884481f7022442b84650b7e2aa4425800108f2033637686328113000454a80fb019a215437787810b92067444b808881f31b9c5b040cd81f61a94554884b019a090c41e40cd81f6033414e8a95015a000407c85a10442067412b821103c607cc5b0804110b20c1448f422181f21684066860b01f60a7454a86a5015a00043738859123e0c140ce82570422078c58c40f9819a15b407d829d152a02b44cc87af0e3a1e9c4e58001069e1f4407c86e7044103e6066856d01f60a7405689990f5e1c743d389cb00020d3c3e880f904432164341822081f32a54000869d0652255407c41fb815a26643d389cb00020c141948b1f10b103de3778269045d033618388590d060e8c554884b01ee07ec0668ced01f1033605689990f521ee4554884b04f609f40668793035623c20fdc83917120bf407b8aa910960e3c32d842b085a07ec1578a1e871f0c1c42c868307460c44554884b015a26643d487b90e9a19741438793155e23a41c7884d0b42269c65740f7860e0e8c1888a951552212c32a865315d220e45c4869f0d421a1407b82b1096e32bc4b6839f0afa1ff2183c311152a2aa44258001054e20f45c4883905d611ca153c6e7105e1a744028864853b00041c186610cc6199c41c88591076103c0668c228113095c10b86f90b0e1fac431853b01121b9449e424388e629e20fdcaa91096195c215842d032a1e4c47484ef0a4e0ac207dc2fd094220e207bcaa910960c441d18077053a2fb415840cd9552212c0618a42815b2aa44258561012b1d6441c4001907e22b441f809510a2033442c8001015a0bdc42b8a95054e15a43d7871d1c0a215437480fb0f4e272c3318aa9109603dc3608681183503de15380cd10b22a5407b8143107e02544288001015a0bdc42b85690f5e1c7470288550dd22aa437884d10a1903de41f80ad0f62263407b835501f7033442c883f061e20ec182800105ee215c2e78e791cf503de04a8851000202b43d4878503f60a9a066ca95000220fc55482f710ae1a4431740ad92be20fa000c0ad10ae025442880010b5621542d080cd1552212c41f82e1107a066412d8b11068625e2000c0cd1552212c41f80ad10ae22b4144809510a20a9c42087d1039a0b840c1883d162220444bc816b03ca03dc42c869d12021a2c41d83051116020400040f79552212c41f80ad10ae22b404a8851054e26643d487b90a2e15a43c2852d06e61a0c3548497195e03e2056ca95107e22b44cc87a713960a9c554884b0d4a1f6c07b840510aa02b4608883c81ef1a9454a8aa910961f6c378883f115a26643d389cb054e1d8435c883d0dd2304442a40cd907e20e417980cc815b2aa446b86970c5e02b2066c83910ae20fc066871f10a903365548857107e0af44cc860b05b620f446b8697015a2a5431740ad9552212c3d48785012a214415385170ad21bdc2694095815a02541e580cd079a20e2066c0ad012a0f2c42b883f05c2089441e4095815a025441e80cd044a20e2066c095107a20fc066883b057226643d889af01ee02bc0568aa91096289c0c182f3079a1d6c21e8c1519c5025604a883f019a20ec15c89990f4e264407b80ad054e198c13883070542067407d82db107103ee554884b019625e4151843b04f614843378b990cea197204ac83f019a20ec15c89990f4e02b4554884b054e198c42c80fb04862abc41c884d012a10a429f8225070a2a6c41e40cd81ee02b441f8aa910960a9c0668859048620e4456897913321e9c4e58225107a304422e8854848702b441f8aa910960b6c41e855d079903ee07b883f1552212c28f852112f220e416d8243107a1d841e640cd81ee02b441f8aa91096033432b851f0a4225e441c82db107a03ec3c9835304870bcc67140fb813e2962066caa9109623a407d883905b620f4584842d019903ee33b809512f209dc21d866f1732197207bc243015a0674554884b102211ec483850080af0a1c16882d303c603ec07b807f0bc20f6402b8216848702b4554884b107e1d8c41e82e110ae17043af83cb12ba1e4c32c88e8815b2a5441f80ad05ee215a056c83f054e2aa423286f1015a21542b682430ece21642f488ad13321ebc38e8b0f0c291d9e15384651552212c1e187670b7e0ac43fd8845016e0ff43ba43c38dbe18ca153c83f12ea39ec1e1883f12ea20e4554884b05b620f41798857130e0a9c428857110a90f0e4ba8839079a25d441c83c30cb6260441f8aa910960b6c41e82870f26232446b899d0de20d4a46bcaa91b62235c70e48c985b620f43528aa910962324671835287870c4441f897510720af44cc87a90f0a2aa442582f3079a35841b283c310a2))) (q (q (ReplayFast.packedGroup 6 0x86c11386e9045a0f242dd84d9054e08b42dd86e908960a72116c29d0836086c11386e90be2172c2c5822c854f09ac46d82a385de223214ec2270dd20a742f888bd1c510a7610d80ad0dd20f242dd84d904e23a6459f427191b619ac6f7426b815a11dc1f1424391c23a6449f4227843602b437482270b761a4c06683e3048619aa134c6e9083615e4555424384ca25c2115c4b90a85087610e881e844f08ac113874e84571ba4132822712e2390c56e8475103d089e2e580150016004c563421d88ea390a10dc22b043612f45a6421b844e090c348822b07860dec10d8675043a118c40f421b8d22089c121822b0786207c00580150026086a121c22b095a2d32115c5cb044e1a44374822b04860c4c26b84ad0a860054005801308c6086c33a879c8487139427080150016004c638836f08c6256440f422b8b96089c11584e509c231c42358e4284571a4437483130cd60512113c6e90d223632111c5f511b5087625684bd18e1086e1b7836d08c60fec3ce41fb878a25dc1e781030f6a158c0fd85f0840322046e788e683f71bb470e40218cb200845ad41f987b2066c10741d183361fd20d8c0c9000106562528718831310a46be417f870a1fec0ca40a9815202b20b3c3930256152a091c417005e0f3207fc001147a2902017c4bb041a09ac5208a3d018e0164433844704aa00bc1154031818e00c207dc57b092502b641a8477015a2bdc3e0889b128e03fc25c88d913e20bc416d80fb0002233c34b85e30856290207fc7c1113611343e0889b00e70bbc03940fb8f82226c16d88cf05e20bbc106800080e70bec039800081f327cc2be81c5074615fc4718ab1089102b63e0889b040225a2052c4bb0001025623284c7063502260f6899d06ed021e1d98a12810305840004063897a23ba014c83312a2372c46640019552212c04a8811010e2154000808902fe20f44288571015a26643d487850f6226bc014800f0312190c136852f107616ac07f88568053021c42a8001011205fc41e88510ae202b44cc87a713222aa4425884100520c1419483230102216441d8aaf04da017c42683110852018c34086830a6a215a014c0f900520292040c08710aa03e4000808902fe20f41c188510ae202b44cc87af0e3a1e9c4e589910f620d3c554884b10821f44182832906461ddc42c883b01022abc091839b07ba09b402f88a111a6213406980d5085219cc422840b01f616b441181b1111103e60438855000202240bf883d0512214405689990f521e14554884b1aae0bf41f2885703f21a5c29a81d110c102960438855000202240bf883d10a215c40568aa91096095c16788f503c607a40f280a50caa0a1c3c9847b0a6a219442b85d310b216ac557898319622132052c001010e2154044817f107a0b3c0f488510ae202b4554884b11fa0b4c42c86970d42215c15885ab1306125c56885008053021c42a8001011205fc41e8851015a26643d4878500520f9413f80ff1aae2cbc12b81c11632296405283d08053021c42a8001011205fc41e82891552212c07c86550cb60a1c14282cd0f26059c29a885705fa095c0cd820f12b600a422141679076021c42a8001011205fc41e828910a22aa4425816714ca0bf442b886103f207461cc83ee82cf021c42a8001011205fc41e8285050e1e4c1668aa91096095c0cd8211041e0fc44ad802911d61224158878d099903e641d808710aa0004044817f107a0e0c42880ad13321ea43c281670c920c446ab82d103c611ec0438855000202240bf883d04ae21442b880ad13321e9c4c985170bd61ebc38e834f1552212c3e8853503e6215c07c85ab10b2247c2f48179863e152a0b3c7ad010e2154000808902fe20f4554847b02ce0bf442b86ed044d059e0438855000202240bf883d10a202b44cc87a90f0a1e9c4c98aa91096095c0b38859155e2134214845b13a6123c4f383970bc2028457a84b7114a19cc223885706e637941f487c50fd1059e04380010dce123415341298446185410d821d114103ee2a687370c31027637781f304bd021e00082690f0203ec1218179107a25d441c809d025220ec00283e50b9a368c57f88df0382059c1a480870126103410b81d10c6104a654a8aa910962abc426842912ea20e404e800104d21e041218179107a022405689990f6226bc377864703e610340f189710422060c31d8d3c813b03ec42c824302f220f433080010eee07ec268809d0dde058c4ea409d82f220f40008777010202b44cc87a713220c8c41d80fb10b2090c33081fb02521f4434189cb060a1afc11187090e16234c30588b10d4a022442887a90f722aa442083dd07821a9c4088321013a1632134c24305fa25d441c417982f2090e00088570dd62aa442582430d661ad42dd8ce28487000442b86eb1552212c3498e4119c638a20bcc2e70b4e20e207dc0fb10be19d400086e51552212c0bc82690cc6090c14e884517220a8c1588271082601e403787d715a22a7a151c675074d09a60bc800104ca19d437285550b022af41348da9038a16d441d8667053b02b44cc87a7132200041828329065e20f461f883a848711e407d41798cea2aa4425842901a6116c00086e50cea034c0bc8b9104ca2aa442584eb09da0ac413882430aaa16046d442718b162f942098a850772013403f42438cea034c554829d1095) (ReplayFast.packedGroup 6 0x1ee437788bb0d520c042d082c7013901c623d866b005a12ec00080110956390c02989171352051c0298917005e235423d866b005a12ec00089a9016e26b451084ff09fa0bfc1fc82a7122a08a413382e9117500be23d866b00a6245c01684bb03dd00b60298917135219ac03883f90192000401682f911a900b633589a9002201c41fc8a71085229cc0cb802d16560aec029891708f600bc38a82a7122a025424f8e42812b137c301849480e3014c48b80110cd611ec17988d505fe0b9c17e800111760584200820d10ce1dcc3be402d805a26a433e8053122e0044335842900e20fe40648a71087e16740008685048101c60298917005a26a4335842900e2244c2d2843f0d0a0c4a038c9a9002219ac2958a70805b26a433e80110cd610a423d8a7114c20d4c21f8a73148200b43be83f9161a000463c89d309be02dc721891916de0ad445d82db11a9014e23d866b1352004425c8a7100a610a41a98a6100e22b1c04f8a2d09be301472140718972298450a892280a719ac4d4847713be025403983f8802326a4335842908f612dc00888d500e228b4029891714c20d4c21f809f07c22b1c28580eb0cfa26b405b896311760b6c16f82dd07f21b6c00040538022235433589a908f612dc02980c905e60fe2064c0c914c1014e00881ef11a9004633589a9085211ec25b83c9078e0034098891703920fe45398a610192000413d8011122e0c0417681931176014c10a41c9896e0bfc17382fd000222ec0b0805b041a2ce408c41318cd626a4214847b060e176c1b3407188f626a427280ad0cc213443358429060e12dc1e382c100e2245c0988cf50bb619fc3d389cb1b0a1d8445d407188f626a433584b705e60fe453080c903dd00be324866b085211f401780b7062232dc5108001088611943428241122d00be324866b085211ec0178071196e26b45108af10886137c2328c0309760a74000402f8c9219ac214847d08f61bb448b802f0002072465b89ad09fa2bc2017c4bb15e203241fc82e711760bf40174311801a02b4335847b09762bc406483f9057e1a04324847d016e26b42688311155a1194346891706270b9c45d43118dde24546ec88f6839311f423d80710dde24543768917001a19ac21481c912260c1c18884ab028e390a188c47b0cd611f400680710dda1bbc48a81c91226245c3468240856b11f423d80710dda0ad448b4307896e2aea0e4c917015a14ac2b885ab13060bfc18082ed092e0fe445d8af114e21c9434f86a10326014a038c66b085211f423d81c9096e176c21f838b07c22ab4000807106ce245a038c47b0cd612dc28981f307920f1c00686a50d460c9417f807107f10ac617f83f8839319ac23e82b115e229c434684651176245c0e4800101920b9c1fc41c9856202dc2fb866b085211f423d82b51c86137c22d84510a12143421181f30bf20c1c3288a7101d601dc0e4855a860f11ec26f85f70cd610a422d81030e2a2c3215ac47d0cd602dc0a3c51d05da051c34f88ba856302dc23e847b0cd612ac72184bb000212e414ec47d122e1474335814708fa245c34f824185da22ea0a3c2ff05da0fe445d827919d9003623e847b0dce003427281470cd60ff405b8241053a12ac25b8e42853b1b9c228850d10d607cc30086d684831a642fe8368828f11ec00684e50cea0a743738477028e17fc32986910d32115c07e8607096e2514101822185ce230207ec50908220f5440f400d88f611b40d489a9001a1dbc4a8400d801a0fe4236829d05ce230a006c9a9035211ec373846d001a0cc412085b709722542006c46d135206a423d86e7001a12ac25b84b918e208844a8400d835226a414e847b0dce16dc03c800d0d3613842158a0b092a24b406480fc801b00344d481a905622f92006c46d001a254423d86e7135216dc0d48b0b087e194c4028d13054e253a158c46d001a254423d86e7135206a4110c45f054e0882120c46d053a230c4d481a908f621ac198841d04820bb400042218442253a020c1e303e60102155c0c301961e72153c28905620a2415582b5054d0aae144847b05560a9e15380ac85571a9435d8c23139e032c3928977079e0db451e8bad07aa19f415584fd08ad0ad614482b10d0615b4331847b056a246c18289e1139e0c1c539865b10dd0c1e24b850708de177a15ac46d08fa0aec45588a308521c0c4e787a485630fe413d82b115de0002158c30110f10aae06180cb06da10a465b827704522492153c3f908ee11ec3738203054e10a433a83fd016e051c38185ff0d322f946578443096e030c5cc836c854f15b4236847b0c160a7446182ab15961ea43c282eb054e252c2d581cd0a2e14b4176818306e600040648b02855711b423d82bb088a22aa153c9a9034a25740bf8bac853b11ec37389fe828f1b9c0a34271815e02d4135c0a514c107be17c8000813b1e0412f809d0bc2266c0f7815b1c4109a62558a0a84a701cc446422789c626ca10dc3171ce506a623b8e88829f1ba409884ad193d04c63748227029e06a425c86b881d704c463b8a6101d506a611381a90dd2086c2f8841504a6160431b4253844e086c2f888bd0dd2094c20a83bb0e41086e113821b015a06a4134826b04e108b65198b750bee0e7a0d4c21b0dd20a7420d822d0972284c3e4850903522f22116c22d0dd2010c23b8144845b)) (q (ReplayFast.packedGroup 6 0x131c5e8899d07061e7c249842b195203040638b270ed6134c28a863d0a2e14c44048ddf024901e601882ef05e2000416d82f31cda01e42bd84d5092612d4045808d08f6051a048c20d024e030406383ce811b000440c828b024d022e012847700920512042c6930af601e64db80250092130474c86b900df1b7c056403185e20004177834f082e08341798939086a023408587b500b20e34018817b03d2021403c806f01de0cdc167811111160f7a042c2ef069e105c1798939086a0bc4018817b03d20004106808d02161ed402c81f880630bbc1788001069e105c10682f31272023408587b500b2219c08b812f021a022c049809103f20834046810b0f6a0e3402c8d4d03d20b341648c37010a0fcc018410d841a24e4046810b0f6a016408b8867025e074403f410b850e0652046c0c701821ed2042c41910f639aa035c6ed193d00e61e48bec806f00dc01c89f50fb9018e16481f880a315c40b5880d0a2e343c01e872e809311c40124047857a20da012c04702a6209c0238025015a0bbc4f28202808f209c0238945004a02b4024847b0dbe080c028888b05e20004378808d0db2057c02a8da5103d014601280ad0dbe1a444aa81a88093251401280ad069e27941114047808e261435282f304060d3c288888d004a02b413c869d00920b440f78d910bda12fc47c404985e6223401280ad11160cec19e82f9000223e43f3820d02be015425784bf037a17b40fc87d2808f0bcc1018025015a11ec3714025804a0bcc02382f70049011e1a780250d4a1aec10186f30c161bd40868984804b0094151802505ea34bc0004025869e25140e4814f002e009408d806b118219843fb80510002018c085888d00921de40cc88fb00ea22a4102844f029624fc40f87550ae235e423f80850c1e18443d387a91322272c3c286bf073618fc31e829f054214bc29680d502da00741ba8046821701440f8406380d623044a281c90d2e018a028c06b118225140e484c111f22234103805100b6210c3fa83d904aa06da028c06b118225140e4834f098223e4446810f021608342f685f10af60142085c06b02162302087c1c9128a046c330814f002e01ac4608697098205f42b8867f0f62263447c888d021e083413f82870f3e1adc45481fb0af60c3c02c881f06aa050c6d2408d89aa356a024c94500d6230434b8305061e04744544025823625141a7808d1bde05446f7847b0236023409c8def00d623040f5888d11f61f9c5fc89450ef222a411e81990f1a24fc34b834f029e005c03188bd0ae235e440f87610f5e168438e86130bd211b449d85f709be10bc6f18433092a033c3d6802508c207442a78553009107ae0f5811b011a251435d834f133a043c0f8c2f10001043e4a2806b118207c4103823d042a210c40f80f5021e042c16789db03c6095442742078d2e06340cd8b27050e0bc400080f105ae078c10382550229085634b857b0d6d07c60f8894483d7251410182c503d607c617886f083d725140358e1d1181054645a847b029d04e611e894500d623041a7813902a222d40e4814e82a31aec3d0875b033a1e344ce88bc827301ac46083511119046e1608dee811b251409c808d127e15c400b8e0d029d023609c8565128a01ac46086970d760d3c08d83cb0b8a17442df8017103e15b42bb83a3121a0e2404689db1276054423388bd03e222340d0866d15160a5406787d31b2207ac519834b0c9a089a0f8c945023601cc1e5415187461d4c2bf8605092208cc19a82d88237251409c811b111a07240a780170ada01cc1b2411b928a01ac460834f0ec2383408d41399c1a251403588c10d2e19841a7814f002e07c4446867f0f5e1c7430c86170b4217942f482ef02a222f435b40518d2e014416b813905e20f6400087bf01e22c9a0f8c34f128a053c00b806b118207c41a8893e8237068402188bd097a1abc08d851f182a14ec0038390840b06843ad8905089e22f20f8c6970cc219fc3d7871d0c3216842d786b7033223ec45e84c1089d05460f4859e823709e445e84ad09823abc0f887d30356046a035c07505ba0b7c0008687069e0b0c68c888d04460c2434789450cc21aec3fb8779033222a4102893f042a005c37b891b1af21e9c3d887a91322272c4c683151d221d14609831902a21c2c035877f0e6a0df40dc848304e9085619c814e840b1aec23283770ed2387c37b849f0be1072623d8074832f0b0403a410d802e080c37180ad0cc2053c4a28683111a04342d0861d0c461724479893f1bde0b040cb87bd138a19fc33581a90ad2137c32041978d520be424b8346821b005c0a78945111a07bc47c84af097e043424941938dc602b20b0c7fb070a106c2c28dd3154a181c5f68657060d051e35d86df14fd04c627280ac823301cc2298ba505b6323a075c477127d03262208c91119502f608c8000810f1bbc043409f8e82000204ec30d18f102362fb820480e312d4000405389660002017c5bd04ae2b3c107402d8c9a195c347808c80232084006c47b0cd6014c48b802d09760004158801108f619ac01684ab1c86003428f802f11aa014c48b81a1017a127c21e89150a7a0a9c2be400d80a6245c01788d5001a02b4341866108f619ac01684bb000200442558e43092e26a421480710bee19f41238b2b05fe0aec1fc8a97054e1e9c3d489151536) (ReplayFast.packedGroup 6 0xd82003c027015209943778d49021a001c2cb859309320fb4052814300c225dc13d818f03a606040dd862503aa2c740f980970132050403f413d848208cc03f410d8152039e2c5841b0dde27b2003c10d0b16009c0548065016e04343138623000e009c1b0815b09fe039c22c89a8821b00240328027021a1bbc13286351a6e14144a681ca821b009c054c10d12d6206a032c02700ca1bbc054819280cb01942ca802700fa04f4315850506c202a209ec5810c6a0994054c10d07ed01f62c081b7015a0a8c27d8141126501962c083ed00ca064c19c80a9040a002c00985b080cb01940a783ed0a1e096c2c08027027a07640e1807d034707cc133413f832204fc255848b056e2f8a0c8c8b3056e226209fc333056e133c454413d804e06646a44047867e011c09e4065829e01940d081a30a6e064409f86ef04ca09741b0413f867e011c0b883ea80cb0fb42c085b9074608142e48027029e04fc0f081d9037e08a4377810d0d9a008c1b58065002508a62c081e1029e18d420d82278d9a008c0e9420583260ce405481b7066d04fe2dc8581004e0fb4132891d0c5201f414e81b7067202b203ec10d00ca2fec15c8be080cb12ac088807d1035009e1f6814f004e0194356820504b618843a9850e80cb053c002802707da01942dc85f109562fd419f40658cc604fc0a78005004e0fb42d08497055215a403285f10a1e121c255825b022208a42f2861b0c3a07640e0873d057a1e2c0bd8785054e15ac11389f9126108a6088834102322d02032c5170ad2053c11489650b4216542c8859307f209dc1a086830d521ef43c3852d068e0dcc0888065177e2cb21a0c19306810aa641682c111c1074e31a81e10842013a09fc00507da13f424284fb0be21ab42c8834b0c6a24740a0813f09ce0aa41d081d3076e0d221a5c0050b160d264d4800d07ee04c2114ce3711cd08162c081c503b106b6377820506be2c7427f819783f20a7a013c00507da053c1a484ab014a17c424c8027032e039618088e6804f05ec0c985b90b2a164424c82a3015a08a411384fb09fe04c403f891d02ca2bec01381ad04ee03921a4c3ed029e044419f81990342143c2ca8591068e064c0bd80ad02622e821a3c07d16810d060bd80ac867f011c100433d8b1637ec2878e2f137e16f219dc0150016004c5d64339836e19440d38195066f181c2ac43338872080a09bc13f026d0cc62928b8c862325bc1888712865f1a5c09042f3806204b216bc1e505e60c4a104c17d026226e208bc1310a1903ee02a800081470e1c051838511c20dcc6f48be5022e242c4098e1d08a603ea08bc0a305ae045c10481e50f463a94440881b065e33fa051c7f90146244208bc2d70626082c3d180c1022d0cbe35b8e1d0b42114c472857102ea1ea43c285450a5a2d9c28a851713b633b4755432989a2034c407432580aa02f2190c0c714790c6e06080c70f450c660528446862b0ed41d7804d08490c4e0f2813901ea0b5a162c42912de1c4c415813f19520b12188c13f05890c3607887a28613013420e8055012d074607780f101ea0f6409c87a3009601640e8807f02be107404b42f38ca20602118c16d05ae0b4c118856f04aa01fc1ec894082cb247466941358836284c2c58509026a022448e8b1317c9040e08184ca822b040c0b240cf8206033a030c10300c10176081805c800304540004117822e0002089c1130001057e0af800085e3130400042e9895e00020abc1570001015602a800080b3016400040c7818e0002062c0c500010416082800082bb057400042dd898e0002060c0c1000102fe05f800080b7016c00042db898a000207ac0f500010426084800081df03bc0004107820e0002079c0f3000103c6078800085b31aec37b42cd8d7613da164c6bb06990b1e35d86f2858b1aec27842bd8d760d2215ac6bb0c090abe35d84f4815b1b4405642a78daa02b2151c6d301590a7e36b80ac853b13a405642838dce02b213ac5fd0159098619d80ac84ab0cf40564241866602b2119c331015908a619f80ac844f0d04056422389d602b210ac6010159083619480ac840f1b1c0564205865e02b20fdc6cb015907e62fd80ac83e317cc05641ef8aaa02b20f5c6dd015906f637080ac836f182405641a78d3602b20cac699015905f633a80ac82f719dc056416d8d3a02b201ec51700790236130808c813b0a0c04e414d88da0532091c3ff024505ae334891a82b32c1c20141538b5e1c9a0a8c64f13a1052e34186be828f198c3864143885a395209cc285055d04be13283da824f161c3a34125947a3022035c4ad00d504760658e68823709dc503410d85820432006c47d0019046674c80248223009446d40938126239a087c589034d043615d889e8217195442e40fb90ba2202072cbb5189e15442014093829e005a048c2550001022627080ac810b19f407284e708b501e626188ee80630bbc17982f1000200c404584c700f21a5c67380910f3e03ea03cc079015a0d3c01882f100020a2404584c705de0b6c5e8899d00ea11dc08c8a170112011c04288c70ae205d43d887a9135e1e1404986950d56124c02d8653098e37445ae843f0182060c1f0821707b2056422a850a81270bbc03c80ad051200c404582f1000201d423b8119142e0d3c04482db118e05d43d487850f4e272c4c88571010a)))) (q (q (q (ReplayFast.packedGroup 6 0x224c14282e7118d0a163bb8285059603ea156c8e1010203344b0818f07ce224a142c05501f602f407a80f1018e04e43c840cd831e224c066803111c1082e1828bf7055903ae1428312819b033433c86ec800303d407d80010eee082c16740cd819a063c449882d08ee01ca066c82d019a15ec26a8a6718ae03aa164c39d02b1033649382c90d2619e406642c98b6624fc1648a6709861ac4329843f06fe003441642d18d2a136a164c2c90d2a1ac42588a0e85931a5425686b08553099408642a382da0a7c16882a70b3606da14ec279039d016e16d805b0179046e156811a81df3254077807e80d30b242c1806884d718340ab815d0bba148a133c15d00fd09361ac835b049a07ca0c7c5b3127e273c50a818f1d721e42130c1631941040e485810284bb02144fc418f833e063c3c84247860a0c3c0d5424382da095412141cf82da09840e741fd83d607f2121c0ef05a506ae0b681aa848309ec13e836b06da09dc32d864f171e2eb211ac29d137908a609882a6843f196c1a7847702220bcc13e827b164e1c0c006418b8caa1adc2d0857b002e14b42998c5306c617c428d818b08fe1cac3ab86fd0812087c26e8612839f078c168400792c2001c1d189170b1208a2003c917000e25840e78832846315c42b6857712c2245c419823108da25440e7c39d039e24d2119c43107120dba0e7c1cf0cf508c62b6857112c20e8c2b28577122e08a62af8006844f11c44a2421d84fe07045718d5e8403285454441f980aa01643bb868b0f6a0a1c0788c94832f065c0f0c03107f1072e0d88440832f065c03ac00d00e906ae0d588fa832f072c0cb41d588f60fda0e5c1c90232060425c8a0d1922398a0ddc1b104d503260d880a5019106b63298cfb096e2a720d5c68b12f1065e08c8de7030328544bc406d831e2092023c47b1065001e74b8832800b053c0118047000a1ce400388e702320bd4052400780da053c0a0800587da011c00380230b42125c34186a90f7a271454b8005001a397c00680110aea20b20b2c00d07ed001600280a5000e008c2d084970d061aa43de89c5152e058403681650ad20be447041658f560be40a1c8dd08da0fda036c41b008e1bbc3eb4005800e008c2d084970d061aa43de89c5152e011c1f681430dde01b41f68023008e001c2d084970d061aa43de89c5152e050c002821d0b72126417e83a88287044423a84630286046446a41438aca106c0a1811904862f8446e85690fdd050e2dc8180808f008c25580470dde02660138110808f12ac023807d80ca1b0a023c2e90956053c023820305fe2512023c023095604640a7802708ee20cc26781331029009623b80248047053c0cb84ab05d2011c0c9816500fa065c24284ab029e008c20d8201028602620cbc1650c42186c03e841b03262c8a0b2c19700fa106c0c986350836064c0b2829d114e0a7a0cbc58b00f9050e0f98233028506062e38607002a004c1b583ae80fb2e041f6807d0b7206ac0c0881f0c0e065a0c0c3ed00fa16e40d581810326121c25580ad1cad060603e85b907da187c0fc81ef016e2e040c081ab921a12ac72141818b720fb40c0881f032f056452f418183261214255811103e6026203ec07d126201f40068d24815b04c40be80ac80fb12ac1f6807d0932181c00580150026390c0ac8a5080fb053c1f6850f0b22165403e80b713520566098817d135901f60c9807c82871bbc27f819703e504fe13b8b2c800b001401180070b42125c0a1813f048e260a0a1c14f02830034419413f8dde09942c381a11d3a0de40e940058b020012099c02301cd01963358b42800b0014377802307da053c13280e7021a18d45af850507a617bc0a1850f044e0782002c023000a09f406180e702b1001600280650c9e13cc69a897680cb00142c985950b72008c03285810ab6039c1cf8429066225dc0658ad91a7a29f2032c0050b0228d2002c00507da12ac00a800b00260dbc303833b0bee286a011c14f0c3a01940218023004e07e41f685910c42050424384850c3e186c23a8ba1027e24c40be82a70266050c4a9402788ee0fda011c591029e0fb4013850f037606b42c8814f07da009c28780650c3a18840a082e9039606040d582bd0d9a008c74e41ad8b22053c1f680270a1e019430e862102820ba40e58181001206b20e5c14f07da1644013850f034209f414741bb846e37ea0d6c591029e0fb4013850f0c4206b40fc81ef039637ea0c0c0cf190e0f3a0a0c5f116be0432032c591029e0fb4013850f0c3612ac0058013129206844014027804e0014032413f88ea02642428b231c8501960a785910c3a0fb42f884ab05d2010c5a0804785f224e2013c6210b22187430d83ed029e050c0138237034617c424484ab00862d0449c8477023207bc23a82e1039624c440c827b0461009e0a181d8800f0fb40a78027000e186c30e85910c42187c023814303b208dc0a780a9028207cc08687c316bd011e0138d48800f0fb40a7800700ca011c073802700ca053c1f68007008e0d3c09f814f0dde011a0a1c1a10a1e0662032c00700ca009c1f6814f01521bbc132814303e6141431a8587067a143c11a87ba8287039c13286ef029e0d7c133850f0b0e06846fd81d3046a00240e541418956122c15d8a6a800f009c1f6814f07a602a43778265021a001c5af410d8102) (ReplayFast.packedGroup 6 0x414006813f0602047c086811101d202940d88d8b1499043623b8105827e047c08286ef04ca0c04086413f802e047c0088197012603a40b6813f026600340a64133823e1bbc0a780e90022106c073812f0266204c2c88a130a122f940ad8caf055d05b623b814d823e090a09fc0430dd6251209ac2011b39047e23d80e908e2047c413402d8f4e0e744e58991062e278c213802d065104161fb801081d30fe417d80e907f1040e10e804881d30bf4074403b862200ec38940fd885217dc1ce83110cda286a074c0170022065c074814f0486239c3778081029e11dc4a280a5041d03a62388073008d036e0ea80108077014c2478112804705f40d38223054d0046011847b002200ec0118e0d1c5e285416a40d9904e06c47174011804611ec0084013820e0b3a008c0130022034e17f88148023004c01d801102da209c40a825716e608341ab820d02ae0574082409b85ce0a2a009c0230076004c04d8e2f0402089a04dc03b0022008c23d80670c9e197a009c09b0026040c41940b181621bea00ac1b70a3a09d42ad4013807600440de8af910e616a403c8c570016004c00a8a3d06d619c4221409b9c1a008a038c0d301b225bc4a8406d81a603644b7888e8093055c133403b8092008c01d8301008d00ee011803b08f6014623888270362273c074404995f2004401d81bd1b6a1acc011805109f2012407e847b023d01460de8af90d6616ec23d81bd15f218e435a4049942a01241488d2d0135012605f80c512ed00ee011803b07f20bf4023403b80460fe4015c47100e5006601581cc802304d400882f5003100460118177019a00ec00c802300920a2402880171c1a0b740d881811b16020c6bc87af0e3a15cc00881b11499014657c81eb0d6a36d435980710b7617c2024c06d003100f6032811080770064011813505ee011a00cc13f026a006400b81fd03c1006609a8023003207843bc8b7a803304d40118019027e2be416f8031009201e40f0814d0be212c462b86b70b42335c06685711af21ebc38e802315221ea43c28363085612c40cc87a71326264433382b905322be44bf8247035623147528b1104f2145c01d803d17d6081c0fd8bcd196a01444dc8273036a0a8406d8828829b06640bd814d103105ee1e988c51d4a04e44bb414d843e0a3a00cc135003200c423b821f04b2044200cc13f026a008c3058af90d4a03340c9843505ba01e42b88d790f521ebc3c2871d029a00c40bd846904fa09ec1b9836b0032062a0c9c1350092008a0b6c471004504fe011847b106604d40118049006221b440a41359036040e23d802281fb36d435981030d69008e01180fd0506098409e8af905060d6c0b6829f09fe1ad208ac283027e08d408a40d181f6034405e40ad815a033207ec02303260a0c09a883308da25440be8131054e069c0ca80fc826b008c0c98283027a04d44a8846d048504d60988135106507c60be8228839f095c08a41938326008c14181cf060209320e7c28301020d6a0cfc2fd07f1064e011813d050609820c7c05501f6214c05e416d86b60d640ad8764827f0a0c0b681cf054e193c15140fd986e11dc07e84b7128903f607e800c826b0efc006411581020d72080c1010bb2085a011c13f00462be4037c06f183501b617783f8804704fc0368031004609a444c81811165008e036802305ea008c09f806d031e00c41348899043e033405281b1033e005c0c98255122e04542c5841b088e07c409a862c84ab11f40c7419f836216bc2b88d790f521e146c582950306067c2998a3d198d008e036818f006209a444c821f027e003412a8193004509560bd819905be1ffc4668979035605b40f2813904aa17641ec821084d301b40c7813f05ee0be410f803104b305ec1fc41818302308a0e5c0a50395063e419806d05ee01b4419813f031e20540e3c2f90191063e018806c82f706c43ff413f80da044409f847705ee090a09fc13f00d905360188814827f044423b824300620be4170881500ca20640c7815f04b20c22011c25b0836008c4b8413785fe2202036c06d027e04dc03780e4826f04dc0a684b9050233240988159038e32ba0a6c13f01ca01b209fc14d00de04fa0a6c137014a320409fc06d11ce04dc052881b05fa22040d88a611d55042e23b8110815b15c400b406d80da239c042c06f029a206a036c13704d2066405680a9023a31645df817b0186042c0ac8085027e1e8c1ec85b100da0eb440040ad853a09a409b80cd10360ab4056417b823a31640bd8c4f01861e8a156c571055a19fc5658665001a0b2446e42ad8b56066414488d10fca1e9c3d489910f0a0bb445b816d118a3a943bc87a3113e0144345866704e6035475f429d84d2032409b40ad91ca064c0568eaa84d304dc44086a50245063e13c818e826f2d04088411584d2124c5f284b7088d008e011873901121422056c131041210a451b80ad0be2069c25581370a1a114408a40ad832a07c4056428585da22da121c14510650416082807e81d705b4075418f853a090c03f40cd819a25840c7889305fe0a120f9c3230bbe08740f94285850a063c44980cd05fa2582107ca130019073e040820d0c8d042618285de820b05b434581e3039e0b3c1438109020e04144758751041d0a1633c818f112600c447080810bbe0ab449f80a5019a25844708081031e)) (q (ReplayFast.packedGroup 6 0x1040c1814701621cea020c76f04ae08440f2804100e231bc02b87b500960e1c1d88503088d01c63ae87b5035a1e3a022c46d01562542016c02f002203342b88a970f621c3c4d787a7132201843b781351132240c40580030cc2095c2c18071101a234c18f831d005a029404080db01bd00b64fa81af04da003c05a8a27030606140ed802d008a05240764061802201d403080e3801a090a06fc0bd00b633ec0fc40db8182031c3da40b991321bb425c8c5718561ae2030c0610167000c0cc8e2f051e032c1204093833238bc0d889fd142a0bb464e4061800601846a483f912ca0afc0f98b7280c300bc0668571002216ac35280031306125c1fc82ff00c21f9420b8073101a0c6c049809102be092c0e18c91088e2bc456d836b01e21fc2049c0bd022601641864061802200bc33080cd05fe28243d389910b5615c44c184970006020403081f3006e01cc4068093012f02f4089805901e21fca049c2e705fe000c006828a811f030406387a480e70334008866114121ebc38e87a71396264c2b885ab0d06000c28b85e9123e059c606406185ce3362028c0810bbe071445f80550d12063c05e850b0182023c2e187e2805f0144008802f0006005c0a783f700e6018405480931d56071c043c08707ed024e00883f70006053c04981c7010d024e00880cd0f5615a454b87a90f0a145c214800304b6053c091888103321c0c06482ed116e3a943d183430b42001459e852c80c3000c03080310ef20fe2030c01700a200bc00880730286000c214806103320972030c01107ee053c030808780621f2a030c0cd0f5615a428b867d0b16106c00886610006096c440896505fe19fc05287a705ce264c4e588b704fe018418285cd010e0e5c2a481af05660e54071836d031a0b5a030c0110cc21a0c001814b0d821794268850b012207040304087935a0ebc26f8be480e70044017816480c30cd40f1823a80bb25e43d1402f802e1bbc0018011005e04bc07380050932021c15e82390f7500be00b800300c200bc0068814805f1bbc717819901ee05342f7826110f2032c0618725137e25dc02e802e80c3014400b86ef001a000c17f82e7014a073c040881905160c943bb4051802e00440cb8093029e20cc522814f00061bbc20d812f000a1ce428484df1d2d01361008e2e806735bc3e7402b80fe078c1674019837e170a001c019006600ac0018479009900ce015847d1a4900ae01980190056000c026c30103622c1c0e540338032000c23d830100a100ae00c802b002203a430580ad000600cc026890d104e01cc08d88a905760c041758a9711821e9c13c89cb0102160c33081a90bee0e740868061181d01ce0268827002203a430580cd000600cc34181051326272c18082eb03522bd46068bef010223043b8839709a20c1413c845906ae1eb447a8060809b0044074860b000600cc032800306020bac040804d0b06020423b8ba1103217dc1ce827900c20d5c438877680c3098c4de825109ce30a4077404d8022000c34180e90c1602b406685af0bd2145c08289cb17de0c141ab823d0a5231fc3cc84371a4100ce3528471059a010a015c0db0022000c01583f700660bdc180846d03762372019c099002100ae008800307ee0bf40964019833e000e001802b003100b638b87090dfe1ccc0dc8dea805711e4001c02d00e600ac00180b3122e22cc13b824308ee251408e8bbf08da072c4a8867d0f9e0ef40b18263083a01345398097096e0182016c02b000603a4008860b015a198405989170066251409a88cd0d1e0c5c12182bb08da19fc0b5802d12a102ce039802b00061bb401980430ede047a039c02b000600440cb8073113e09dc121847710ba0442039c0030022065c47388d5005603a430580ad0cc203342d78299048602a433f87a90f0a00cc08884b916da3aac033ccaf1a561c52019c01b0057011c015800301b625cc23d80670cfa205a015c04701b6000c2338a1508e200ac099893a8057285401587f70fda10a44e78703006500ae0398183051e193c015407380e605b4057c47b103901ce2fb802b88f6019a001c00308f2006623e824280070fe400c8003005603340c380e90b5e02bc0598243057e0734171807307ca2332059c011032e01cc47340af80e622ca015c019003711dc1214003819a061c07480110c1602b4330873b056e02bc33f87a90f0a0bec0a98373000601cc18c894480070334074860b015a061c2d780110cc20adc33f87a90f0a14bc28d873b02a6006c3d389910f5e1c74094836304da2b1453280b90166118c00187050e6a1c8c0dc80de8033006444389170e5201ca00cc02b027e0fe40748011019a16bc0c3801908e2119c07e807310ea254207ec8b311520b14455402b81fa221c015891681fb00442338299032e03a430580ad019a11c40ad80fd0fb2220c44c888f058a077c6a48a9682db03a4008860b015a03342d781cd054a343c11f82450f061e1c4c989cb0f361cfc53b829b081221a207ec01108ce0a6407480cd0b5e061c00c82e300e6254407e88cc82b7094c4a2413f8022065c4408011032e00ac4734133939e0aac6c4411f942a273c75d877c821b1a0c58f86bf09a217943204105819a03a42b380110bd21e0c3cb81ff1a2103a600b8105001a047c09f86ef01d20a2408681330405053637782a8827f) (ReplayFast.packedGroup 6 0x162958003800a00740014005800a07240084003800a38340178003000a006423d8248800700bc5b280050022198400180cd0032006c07088170f9a00d42338453105220c40568a0908f220840ef82c48033006400d82ff106500be0178e0d000900be00d81d6805b209c15d88a88053273c71d8879051e0a5c16a80cb0576310a00cc0190022006c1fb401d815e001200cc019003711ec002400f8eee0c9c007401382ae05742ee877700fe078c00982128033001400e8249003a00440018019000a209c743826b059a27ec40c828b064600a4081801a803b00740018019002200b4352882701c2205c16e80790bae1adc418857b14d603640468b7f102900b6008801d0cd2033428b8003069e006401687cd106615a406c8d49102a095c33f807305ce1ea4418881905161e14014801b02ae057403f877703c60b3c08386c88053095c1e984990d3e07a401482110426066c02a87b3050e05a200ec003000a0044066801d0d4a00b416e80e100f21adc233857b105229ac2fb80dd011900b600c8826803b000c00c80d9104e20cc40a809b000a119c4148019104e00b452e401b8036016c00e8112805b0014008803b0622160c0ab815d00a6295c1fa855e804f031c06087b2803b03d4535401b85b6014c535401988e20012007c05501f6018c0684005801e006c413800f0036000c00282bf057624ac4464005801e006c08880410006033400c804d003a15d4056890d005e0014097401d8036003c413801d003201344468003022207cc45480270022251402080810fee04644c18497005e250c039802d101a1794028800d0352160c41586570655014605e811300b203c43e9402f84ae0204377802f0842015447f80d0809b000c1124019801e006c00e894511820064173888c8033003c00d8827004e00744a281110006095c02080810fee004408c814d1c5e06644a180ad017e03141ab8073130616c43e981bf092e09ec00c8cf903b2013403440278036003c00e8945022216845a5812f0cd50076020800f0036044400186ed05e2175200dc011004e007402080810036000c1f383f8803b00440138041003a01160a68016803b007400180410ef20112026c00304ae38bc0cc85df017e22fc1968055020203ea022c0030512020c15d8e2f017e03144bd401d8022003c08c801b003a11d423b87cd104201cc08d401d8022003c08c801b019a01042b885ab13060a240088683019a000c2b885ab152e1e9c24d84a30f521e1400e830305860114041401d819a0d8c00180110e921d2c39687070a32302c62985e70b1e00740b74045819a15c4008800308ea11dc3e688191042095c0cc80730e22160c5ac4041808a003c0208945009a0bfc446404d808a003c020894500060bb411288c080830104001800f008a095c0a786ed099202b410188a901761cec172818311821e34197822b0d6901160208003008a006c253805108ee0134001825700221a0c33080cd0b56118c35488290f6e272c02b830506ae058c1128819062e205c49787ce80af1a0c5f78583021901460078064809b005c025c22f034608e4073404588ee034c00d40418022003c04c402f8eee097a014c69f0271003e0148061005e000c0078041008a012c0648c4b10fd012e17c8284808b00441fb8003008a0b041128880808b004430586a5058e03342d585710cc2000c54b8983138a125c20385e9101a01140d28124808b1a9404388808083003c35280290245003e01780cd0ae2004401483f700c2000c0cb88e709722db400788810ef2069435b80a9113e04942d08b67152e22e43d387a906e626443c2852d00ce145c46e880d043622da007c061005200440cb88e716da12e43f288d1005e03342b883f700060a244b281750f4e1ec43d48991139626bc3c28041116e0484137897d001e1adc2d08b67085632a445c8b5d06360dcc0c2852d0a2e1cc4298889e80832db425c876116ce10ac65488b9049e028c0e880a10ce100a60018029008a010474383f900960afc5b9404b805e03342d58571069e000c00882e713060bfc3f0849700e60142020c045005201840178041009603340088661069e000c50487a70126264440a887f0fb221f4213807300d90106022802f019a00a42d585710022000c12b834f00c210d45b282e713060bfc40c87e1113a125c039802d0b0617940268041149901362c18b7510ee28cc1d58b0a809702cc6a44045808a000c014809307f1011600181f3058600bc06680290b5615c40088661069e018421a8b651412260c3d382ff092e2644040803700e6160c4068097051601042f2808f005b0334008866114121ebc38e87a7132216ac2b88003025205e401640418182031c1b8836b06da2c2c2ac402d84da03342d585710022198450487a90f0a0d8c3d389cb13220bfc4c182a1163e0e6c23680d501ae12041be84a90ef61c040aa4029805e0334008800304ae01841218041017205d43d389cb0ede00b40148121119a082c0408356805b000c0f9802c80831dbc02640298486004406682bf02ea1e9c4c8876f1166233418b8b7f0d1e0f5c014402d848600bc066857100220d3c03083a5086a000c3b781351016240c0c888b311322a5c13687a70f621ebc4c88993135e1c74007802d0a2e17a457a873f0bd6017c1cb81b3008a0c7c2a585a10b5a))) (q (q (ReplayFast.packedGroup 6 0x2400e80010076034444c803905f600440818058801300ac0048027003a0a0c0218ba108ee04c41df813d004607c4328819501de29aa013c0090056000401b8017000e009c23b802d021e0bac40c402d9c5e197c32c827d018e033a013c02d004e00ca003c0050ada2a5c3d389cb060206645fa800705da11dc6a240079152001c08788c0806f007400280c90126039c01ac237057900ce5d0834480570024009c04d01ba004c32586510cb21544149401d92e60074023402784ee00e40268032803b3834004800388521c0c08380c30006004e02680cc80130ac4000c0130001001e68f80048003001c0008833126a029405780dd01b5000600383f905fa002417e80051a920204025801715961e9c3d7899113961c741f38000803700ec0528105088e0c8421f4001800a00dc040804b002e15b4331834f00c61a0c2f4891f0d7a04ac00085a113690006007810304ae00e41088059007608842f682e90001004e03d8039009a013c03c865900e1002601c8257020607646b781c1117e01242ef4007800e3832000c00f112a006c325865900020022007c103007201b4015400181ea00041698013001d006e0818039014601c402f80410002207a00cc64b0013194432c80571cdd001e06e847b12e6009c0834005800a0064002801d003600240888007174100760048099000b00d400e800480cb0354034813a800f2e0c0034005803600140a280fb08ee002412940558dda035417886b4807b1bb407b4015818a1912002c01d0012001401e82ff002900f600487d511190066004803c800b251423a8004802b0054004806500121b0a00ac01b00aa005400c80091272002408884771c1e206a00cc01907fe002408880eb1742001e0db80b302620e740038456803300243ea8110802b006c02a801501220e941a78283000a006403183f900ce133c08b8ba080cf002418540638506095c0e783090279015602a800901310156004801b010201541fc8929017a018c1d2800505fa0f9a031c2b7001202cc4a288c1104e1a0c18b846d127617dc1ce874280ab006c1d28055033e001202ac081069e0024078825700da01d4002805501c2086440f405585d20002027c0790106285413e808706d500ae0208058802b06dc10a8014803b02f403c8a150106013413e808706d602b200dc0091c19000607a800102ba055c3bb802a802b070c05d401180da01d461b40098012013c00d8011002a0bf4419401580aa007400480b3038a02f407c8103002a069c02d404f81aa03e200ec009003a004600d8009006215fc01a81c501a602f400880b901f202342cc8171009e018c476404f8afe02cc06c8061009e0e7a02ac0350011013e04e809a803b00d41fb40098012007406a80ab00dd007600e8833148a00741d2800480130024055804f001a0512027c4b901b2034405f807307a90076352801b05fa0072017c055002d007608180ab001200bc05881b7016602f403b81dd00e206fc0338a3d06d600741cf855704120ce4053865c803b02f40db80b3003a01fc2ac402f8156002405881b7016602f403b81dd009e06fc0d3842b005e12ac0448a39079d02ae4b98a6f085220ac0834009803600241ff83f70206004203fc0bd016602d4038859100ce168a027c0710146026a004c01b001222cc0278967046220cc03f81830e7611ec1388e9680ff0044419404f8012013a029c1190019013e023811902810046058800c8013002417e801a8013004403f8103003620cc004804f05ca233405980bd00ee03a43da80ab050e33b474b400981620022027c0b1016602f403b804f0f69002600480bd04ae028c029407f8206006c00880cb016602f403b825701d2028c029836b05fe013a029c0bd045a21dc66882b4809f030407480bd0146026c12b80b300ee014c079811302ae0574027807f0386076a065c03b01d10176065805c80b7026c2f8806d00b50176061805c8007252400140078466000a002c005000d046e18380028233058400140218042000a08ac49f0005043e1a88002821b265c00140f981f2000a083c189000504160bf8002820706740014101915e000a07ec3cb000503ee1b2800281ef07b400140f19122000a077c10f000503b63d08002807f00fc00140e9910a000a070c9210005037e550800281bb1c6c00140d98f12000a06bc17300050356232800281a71d4c00140d18ff6000a066c937000503260938002818f0e2400140bf8d8a000a05ec57d000502ee4ab8002817327cc00140b5956e000a059c3a3000502c633d8002815f07d400140ad9386000a055c685000502a674e800281471f1c00140a198da000a03dc07b0005026e6018002812f32fc00140939bf6000a047c1e7000502364038002810f330c001408393de000a03ccae7000501de558800280eb149c00140738b7e000a038c53d000501b6277800280d3174400140678716000a031c5370005018629c800280bf14ec001405b8a7e000a02cc5410005015e28f800280ab161c00140518b8a000a026c1a1000501061c0800280770e1400140398b12000a01ac0030afe0a3200dc0350036000c4238003074615f455881a103ba06fc16a8d08806b006c40a402f834e0224255842b15a5007600181b7074601dc01c81ef146a081200dc003025a211c0064019841a0452008c76d0005) (ReplayFast.packedGroup 4 0x400383f705e6067c00282dd002b003400080dd063602ba003c001013200041fb800700360032005c04d03620a5a004c00107ee042c00083f700a6001e00081d4800b000444c803111cd00060028009048600040064005800e002c00282770602197a003c0050016000404f807c800b0014000800900210016003800101c6119c23c80050016000405b890f02a201e2003c017002a00045958301000a002c0878669000238bc43c8007062e0072003c00b1032327415d8006802f00240058001002e1bbc026802f022a024c13280a90032074c00f80210219006601a8004802b002400c80810016008c1758083002a01e2011c005001619a40008109003b247c014807c803300240224011800a02dc4d4815900f9002e00089a907f2002400582fb00aa000417e81408017002c004803d07f2000417f8140801700241fc803d0002095c005814104ae0204000834f04321b0a005c005016e10a4052811b06a603fc04783d509be26b424e86490129002653780018002035400480550dda0194008801900d61acc06b80df0016033c0414019800200240a28011007a11dc12940118ede0002004ce0d0076000401c800912e6040401c803b012e12c426186070629002606a86eb00a207dc03082d1003100060048833126a004c0048833126a)) (q (ReplayFast.packedGroup 3 0x40cc803b01a2041401f805d18ce016a006c0010026001c40d800d0002003c01d80d1007e2f82009c0010012220417d8012802b000400280848027000440d810b0002001c00280150026239a00ac0d513e203f43194013800204dc004c0011036001c08580a50029001e0008176800b00041fb810b00020fdc00380050012004c006400985e6000417d8880800b00041fb8005043e0094004800b81420032004c00107ee0bcc002c00107ee0014085800100260a02002c00107ee042c0008881000e002417288b70016001406a80fd01da0b6442d400b8002220417f80078002001c1fb800b0215001e00083f70216) (q (ReplayFast.packedGroup 1 0xbdc007400b8002087c0058006800729bc003847b00063ad2004c08b004a351a003c1e1000300040068009000e0054072400d8002206c006810a801f) (ReplayFast.packedGroup 0 0x200240038001000a000c00582430022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459345 : (runProg 6 (evenMask 217) (s2459345,get4 s2459345 0) p2459345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h76 h84 h92 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459345 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1103,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,(R u121 Z1276 121),(R u37 Z2278 37),Z3105⟩,⟨⟨(R Z651 u69 69),Z4096,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1520 30),Z2469,Z3321⟩,⟨Z859,Z1750,(R u84 Z2680 84),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3948 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),Z2057,Z2889⟩,⟨⟨(R u65 Z418 65),Z4037,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1364,Z2345,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z714 7),Z4117,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1574,(R u121 Z2523 121),Z3412⟩,⟨(R u84 Z905 84),Z1814,Z2753,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,(R (R Z2166 u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z473,Z4056,Z473,Z473⟩,(R u60 Z1413 60),Z2371,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z751 71),Z4135,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,(R Z2593 u122 122),Z3574⟩,⟨(R u84 Z948 84),(R u37 (R Z1888 u5 5) 37),Z2786,Z3881⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,Z2222,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,(R u30 Z1504 30),Z2411,Z3294⟩,⟨⟨Z800,Z4156,Z800,Z800⟩,(R (R Z1658 u92 92) u94 94),Z2645,Z3649⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1932 101),Z2804,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1109,Z2025,Z2858⟩,⟨⟨(R u71 Z364 71),Z4023,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1288,(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,Z1557,(R Z2482 u108 108),Z3325⟩,⟨Z884,Z1754,(R u84 Z2689 84),Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3952 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),(R u121 Z2093 121),Z2900⟩,⟨⟨(R u65 Z430 65),Z4041,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1388 u92 92),Z2351,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4121,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1583,Z2537,Z3469⟩,⟨Z909,Z1845,Z2758,Z3859⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3970,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1203 u20 20),(R u44 Z2175 44),(R u121 Z2935 121)⟩,⟨⟨Z485,Z4060,Z485,Z485⟩,Z1487,Z2375,Z3246⟩,⟨⟨Z769,Z4140,Z769,Z769⟩,Z1603,Z2618,Z3601⟩,⟨Z961,(R u101 Z1892 101),Z2792,Z3885⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4006,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1228,(R u44 Z2230 44),(R u57 Z3010 57)⟩,⟨⟨(R Z541 u76 76),Z4078,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u30 Z1508 30),Z2418,Z3304⟩,⟨⟨(R Z809 u76 76),Z4167,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u37 (R u1 Z1678 1) 37),(R u60 Z2649 60),Z3665⟩,⟨Z1058,(R u101 Z1937 101),Z2811,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3939 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1124 u94 94),Z2048,Z2875⟩,⟨⟨(R u71 Z368 71),Z4027,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨⟨(R Z699 u94 94),Z4107,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1562,(R Z2486 u108 108),Z3341⟩,⟨(R u84 Z894 84),Z1760,(R u101 Z2729 101),Z3801⟩⟩,⟨⟨⟨Z87,(R Z3956 u76 76),Z87,Z87⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z2908⟩,⟨⟨Z443,Z4046,Z443,Z443⟩,(R Z1392 u92 92),Z2361,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z736 71),Z4125,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,(R Z2565 u58 58),Z3500⟩,⟨Z928,(R Z1866 u108 108),Z2767,Z3864⟩⟩,⟨⟨⟨Z284,Z3974,Z284,Z284⟩,(R u84 Z1213 84),Z2196,(R u121 Z2939 121)⟩,⟨⟨(R Z490 u76 76),Z4065,(R Z490 u76 76),(R Z490 u76 76)⟩,(R Z1495 u94 94),Z2382,Z3258⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,(R u30 Z1607 30),Z2626,Z3614⟩,⟨(R u84 Z1000 84),(R u101 Z1899 101),Z2796,Z3897⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4010,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),(R u60 (R u44 Z2235 44) 60),(R u57 Z3015 57)⟩,⟨⟨Z631,Z4086,Z631,Z631⟩,(R u30 Z1512 30),Z2432,(R Z3311 u124 124)⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),(R u60 Z2658 60),Z3691⟩,⟨Z1067,(R u101 Z1941 101),Z2833,Z3918⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3944 u76 76),Z35,Z35⟩,Z1129,Z2053,(R Z2885 u64 64)⟩,⟨⟨Z387,Z4032,Z387,Z387⟩,Z1341,Z2332,(R u121 Z3142 121)⟩,⟨⟨(R Z704 u94 94),Z4113,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1568,(R u57 Z2493 57),Z3385⟩,⟨(R u84 Z901 84),Z1773,(R u101 Z2740 101),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R Z2142 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z456,Z4052,Z456,Z456⟩,(R u60 Z1401 60),Z2367,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z745 71),Z4131,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,(R Z2588 u122 122),Z3551⟩,⟨(R Z940 u20 20),(R Z1870 u108 108),Z2780,Z3874⟩⟩,⟨⟨⟨Z290,Z3979,Z290,Z290⟩,(R u84 Z1220 84),(R Z2218 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,Z1499,Z2394,Z3262⟩,⟨⟨Z788,Z4149,Z788,Z788⟩,(R (R Z1654 u92 92) u94 94),Z2641,Z3632⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 Z1906 37),Z2800,Z3903⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4015,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1268 121),(R u60 (R u44 Z2240 44) 60),(R u121 Z3039 121)⟩,⟨⟨Z641,Z4090,Z641,Z641⟩,(R u30 Z1516 30),(R u44 Z2440 44),(R Z3316 u124 124)⟩,⟨(R u65 Z849 65),Z1728,Z2674,Z3746⟩,⟨Z1076,(R u37 (R u7 Z1971 7) 37),Z2839,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R u101 (R u71 Z1999 71) 101),Z2855⟩,⟨⟨(R u7 Z343 7),Z4020,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,(R u30 Z1521 30),Z2475,Z3322⟩,⟨Z864,Z1751,(R u84 Z2683 84),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3949 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),Z2060,Z2896⟩,⟨⟨(R u65 Z421 65),Z4038,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1365,Z2346,Z3155⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1580,(R u121 Z2525 121),Z3427⟩,⟨(R u84 Z906 84),Z1817,Z2754,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1197,(R (R Z2167 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z476,Z4057,Z476,Z476⟩,Z1447,Z2372,(R Z3235 u64 64)⟩,⟨⟨Z758,Z4136,Z758,Z758⟩,Z1600,Z2594,Z3575⟩,⟨(R u84 Z950 84),(R u101 Z1889 101),Z2788,Z3882⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4003,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1225 84),(R u60 (R u44 Z2226 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,(R u30 Z1505 30),Z2412,Z3298⟩,⟨⟨Z804,Z4160,Z804,Z804⟩,(R u37 (R u1 Z1666 1) 37),Z2646,Z3651⟩,⟨Z1051,(R u101 Z1933 101),Z2805,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1112,Z2028,Z2859⟩,⟨⟨(R u71 Z365 71),Z4024,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1305 30),(R u101 Z2313 101),(R u57 Z3116 57)⟩,⟨⟨Z685,Z4104,Z685,Z685⟩,Z1558,(R Z2483 u108 108),Z3328⟩,⟨(R Z885 u20 20),Z1755,(R u84 Z2692 84),Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3953 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),(R u121 Z2096 121),Z2901⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1389 u92 92),Z2356,Z3186⟩,⟨⟨(R u7 Z725 7),Z4122,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1584,Z2541,Z3488⟩,⟨Z910,Z1848,Z2764,Z3860⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3971,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1209 84),(R u44 Z2177 44),(R u121 Z2936 121)⟩,⟨⟨Z486,Z4061,Z486,Z486⟩,Z1489,Z2377,Z3247⟩,⟨⟨Z770,Z4141,Z770,Z770⟩,Z1604,Z2619,Z3602⟩,⟨Z969,(R u101 Z1895 101),Z2793,Z3886⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4007,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1235,(R u60 (R u44 Z2231 44) 60),(R u57 Z3011 57)⟩,⟨⟨(R Z544 u76 76),Z4080,(R Z544 u76 76),(R Z544 u76 76)⟩,(R u30 Z1509 30),Z2420,Z3305⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),Z2650,Z3666⟩,⟨Z1060,(R u101 Z1938 101),Z2813,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3941 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1126 u94 94),Z2049,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4028,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2322 101),(R u121 Z3136 121)⟩,⟨⟨(R Z701 u94 94),Z4108,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1563,(R Z2487 u108 108),Z3352⟩,⟨Z895,Z1761,(R u101 Z2732 101),Z3818⟩⟩,⟨⟨⟨Z88,(R Z3958 u76 76),Z88,Z88⟩,(R u71 Z1171 71),(R u121 Z2109 121),Z2909⟩,⟨⟨Z450,Z4048,Z450,Z450⟩,Z1393,Z2362,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z739 71),Z4128,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,(R Z2567 u58 58),Z3501⟩,⟨Z932,Z1867,Z2768,Z3866⟩⟩,⟨⟨⟨Z285,Z3975,Z285,Z285⟩,(R u84 Z1215 84),Z2211,(R u121 Z2940 121)⟩,⟨⟨Z493,Z4066,Z493,Z493⟩,(R Z1496 u94 94),Z2385,Z3259⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,(R u30 Z1608 30),Z2633,Z3616⟩,⟨(R u84 Z1002 84),(R u101 Z1901 101),Z2797,Z3898⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4011,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1251 57),(R u44 Z2236 44),(R u121 Z3036 121)⟩,⟨⟨Z632,Z4087,Z632,Z632⟩,(R u30 Z1513 30),Z2433,(R Z3312 u124 124)⟩,⟨(R u65 Z843 65),Z1712,Z2659,Z3701⟩,⟨(R Z1072 u69 69),Z1957,Z2834,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3945 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1135 7),Z2054,Z2886⟩,⟨⟨(R u1 Z389 1),Z4033,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1346,Z2335,(R u121 Z3143 121)⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,Z1569,(R u57 Z2497 57),Z3386⟩,⟨(R u84 Z902 84),Z1787,(R u101 Z2742 101),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3963,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1177,Z2152,(R u57 Z2922 57)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,(R u60 Z1404 60),Z2368,Z3211⟩,⟨⟨(R u71 Z746 71),Z4132,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,(R Z2589 u122 122),Z3564⟩,⟨(R u84 Z944 84),(R u37 Z1873 37),Z2781,Z3875⟩⟩,⟨⟨⟨Z293,Z3999,Z293,Z293⟩,(R u84 Z1221 84),(R Z2219 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z509,Z4070,Z509,Z509⟩,(R u30 Z1501 30),Z2401,Z3263⟩,⟨⟨Z794,Z4151,Z794,Z794⟩,(R (R Z1655 u92 92) u94 94),Z2642,Z3633⟩,⟨(R u84 Z1019 84),(R u37 Z1908 37),Z2801,Z3904⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4016,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1270 121),(R u60 (R u44 Z2242 44) 60),(R u121 Z3040 121)⟩,⟨⟨Z644,Z4091,Z644,Z644⟩,(R u30 Z1517 30),Z2463,Z3317⟩,⟨(R u65 Z851 65),Z1729,Z2676,Z3753⟩,⟨(R u30 Z1087 30),(R u37 (R u7 Z1973 7) 37),Z2841,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1106,(R u101 (R u71 Z2000 71) 101),Z2856⟩,⟨⟨(R u7 Z344 7),Z4021,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,Z1553,Z2476,Z3323⟩,⟨Z873,Z1752,Z2685,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3950 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1149 7),Z2061,Z2897⟩,⟨⟨(R u65 Z424 65),Z4039,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1366,Z2347,Z3158⟩,⟨⟨(R u7 Z720 7),Z4119,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1581,(R u121 Z2529 121),Z3439⟩,⟨Z907,Z1818,Z2755,Z3854⟩⟩,⟨⟨⟨Z141,Z3968,Z141,Z141⟩,Z1198,(R Z2168 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z483,Z4058,Z483,Z483⟩,Z1484,Z2373,(R Z3236 u64 64)⟩,⟨⟨Z761,Z4138,Z761,Z761⟩,Z1601,Z2615,Z3577⟩,⟨(R u84 Z952 84),(R u101 Z1890 101),Z2790,Z3883⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4004,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1226 84),(R u44 Z2228 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z538,Z4075,Z538,Z538⟩,(R u30 Z1506 30),Z2414,Z3299⟩,⟨⟨(R Z805 u76 76),Z4161,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u37 (R u1 Z1672 1) 37),Z2647,Z3661⟩,⟨Z1054,(R u101 Z1934 101),Z2806,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1121,Z2031,Z2863⟩,⟨⟨(R u71 Z366 71),Z4025,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1312 u58 58),(R u101 Z2316 101),(R u57 Z3117 57)⟩,⟨⟨Z687,Z4105,Z687,Z687⟩,Z1559,(R Z2484 u108 108),Z3331⟩,⟨(R u84 Z891 84),Z1756,(R u37 Z2712 37),Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3954 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),(R u121 Z2100 121),Z2906⟩,⟨⟨Z436,Z4043,Z436,Z436⟩,(R Z1390 u92 92),Z2358,Z3192⟩,⟨⟨Z728,Z4123,Z728,Z728⟩,Z1585,(R Z2562 u58 58),Z3491⟩,⟨Z915,Z1854,Z2765,Z3861⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3972,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1210,Z2183,(R u121 Z2937 121)⟩,⟨⟨(R Z487 u76 76),Z4063,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1490,Z2379,Z3251⟩,⟨⟨Z772,Z4142,Z772,Z772⟩,Z1605,Z2621,Z3612⟩,⟨(R u84 Z997 84),(R u101 Z1896 101),Z2794,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2233 44) 60),(R u57 Z3012 57)⟩,⟨⟨Z567,Z4083,Z567,Z567⟩,(R u30 Z1510 30),Z2427,Z3306⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R u60 Z2652 60),Z3670⟩,⟨Z1062,(R u101 Z1939 101),Z2815,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3942 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1127 u94 94),Z2051,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4029,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1339 u94 94) u122 122),Z2325,(R u121 Z3137 121)⟩,⟨⟨(R Z702 u94 94),Z4110,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1565,Z2488,Z3382⟩,⟨Z897,Z1763,(R u101 Z2734 101),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3959 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2117,Z2910⟩,⟨⟨Z452,Z4049,Z452,Z452⟩,Z1395,Z2365,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z740 71),Z4129,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2573,Z3505⟩,⟨Z935,(R Z1868 u108 108),Z2769,Z3868⟩⟩,⟨⟨⟨Z287,Z3976,Z287,Z287⟩,Z1217,Z2216,(R u121 Z2941 121)⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,(R Z1497 u94 94),Z2388,Z3260⟩,⟨⟨Z780,Z4147,Z780,Z780⟩,(R Z1631 u64 64),Z2636,Z3619⟩,⟨(R u84 Z1006 84),(R u101 (R Z1904 u69 69) 101),Z2798,Z3901⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),(R u60 (R u44 Z2237 44) 60),(R u121 Z3037 121)⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,(R u30 Z1514 30),Z2434,(R Z3313 u124 124)⟩,⟨(R u65 Z845 65),Z1724,(R u60 Z2661 60),Z3708⟩,⟨(R Z1073 u69 69),Z1958,Z2836,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3946 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1137 7),Z2055,Z2887⟩,⟨⟨(R u1 Z402 1),Z4034,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1362,Z2341,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z710 7),Z4115,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1571,(R u121 Z2516 121),Z3388⟩,⟨(R u84 Z903 84),Z1799,(R u101 Z2745 101),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,Z2161,(R u57 Z2923 57)⟩,⟨⟨Z462,Z4054,Z462,Z462⟩,(R u60 Z1407 60),Z2369,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z748 71),Z4133,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1595,(R Z2591 u122 122),Z3570⟩,⟨(R u84 Z945 84),(R u37 Z1879 37),Z2783,Z3876⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4000,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1222,(R Z2220 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R u30 Z1502 30),Z2404,Z3292⟩,⟨⟨Z798,Z4152,Z798,Z798⟩,(R Z1656 u94 94),Z2643,Z3635⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z1910 37),Z2802,Z3905⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4017,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1271 121),(R u60 (R u44 Z2243 44) 60),(R u121 Z3041 121)⟩,⟨⟨(R Z646 u69 69),Z4092,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u30 Z1518 30),Z2464,Z3318⟩,⟨(R u65 Z854 65),Z1734,(R u84 Z2677 84),Z3756⟩,⟨(R u30 Z1091 30),(R u37 (R u7 Z1974 7) 37),Z2843,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1108,Z2011,Z2857⟩,⟨⟨(R u71 Z362 71),Z4022,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1280 121),(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨⟨Z680,Z4102,Z680,Z680⟩,Z1554,Z2477,Z3324⟩,⟨Z882,Z1753,(R u84 Z2686 84),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3951 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1158 71),Z2086,Z2898⟩,⟨⟨(R u65 Z427 65),Z4040,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1384,Z2348,(R u30 Z3178 30)⟩,⟨⟨(R u7 Z722 7),Z4120,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1582,(R u121 Z2532 121),Z3467⟩,⟨Z908,(R u44 Z1820 44),Z2757,Z3858⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3969,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1202,(R (R Z2169 u108 108) u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z484,Z4059,Z484,Z484⟩,Z1485,Z2374,Z3244⟩,⟨⟨Z765,Z4139,Z765,Z765⟩,Z1602,Z2616,Z3579⟩,⟨Z958,(R u101 Z1891 101),Z2791,Z3884⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4005,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1227 84),(R u60 (R u44 Z2229 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z540 u76 76),Z4077,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u30 Z1507 30),Z2415,Z3300⟩,⟨⟨(R Z806 u76 76),Z4163,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2648,Z3663⟩,⟨Z1056,(R u101 Z1936 101),Z2808,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1123 u94 94),Z2033,Z2869⟩,⟨⟨(R u71 Z367 71),Z4026,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2317 101),(R u57 Z3118 57)⟩,⟨⟨Z696,Z4106,Z696,Z696⟩,Z1560,Z2485,Z3339⟩,⟨(R u84 Z892 84),Z1758,Z2722,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3955 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),(R u121 Z2102 121),Z2907⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,(R Z1391 u92 92),Z2359,Z3198⟩,⟨⟨(R u71 Z733 71),Z4124,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1586,(R Z2563 u58 58),Z3495⟩,⟨Z917,(R Z1865 u108 108),Z2766,Z3862⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3973,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1212,Z2188,(R u121 Z2938 121)⟩,⟨⟨(R Z488 u76 76),Z4064,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1494 u94 94),Z2380,Z3257⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,Z1606,Z2623,Z3613⟩,⟨(R u84 Z999 84),(R u101 Z1898 101),Z2795,(R Z3896 u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1242 57),(R u44 Z2234 44),(R u57 Z3014 57)⟩,⟨⟨Z628,Z4084,Z628,Z628⟩,(R u30 Z1511 30),Z2430,Z3310⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),(R u60 Z2655 60),Z3690⟩,⟨Z1064,(R u101 Z1940 101),Z2832,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3943 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1128 u94 94),Z2052,(R Z2884 u64 64)⟩,⟨⟨Z386,Z4030,Z386,Z386⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2329,(R u121 Z3138 121)⟩,⟨⟨(R Z703 u94 94),Z4112,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1566,(R u57 Z2490 57),Z3384⟩,⟨Z899,Z1765,(R u101 Z2736 101),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R u44 Z2128 44),Z2911⟩,⟨⟨Z454,Z4050,Z454,Z454⟩,(R u60 Z1398 60),Z2366,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z742 71),Z4130,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,Z2586,Z3545⟩,⟨(R Z938 u20 20),(R Z1869 u108 108),Z2770,Z3873⟩⟩,⟨⟨⟨Z289,Z3978,Z289,Z289⟩,(R u84 Z1219 84),(R Z2217 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z499,Z4068,Z499,Z499⟩,(R Z1498 u94 94),Z2392,Z3261⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,(R (R Z1653 u92 92) u94 94),Z2639,Z3620⟩,⟨(R (R u84 Z1017 84) u92 92),Z1905,Z2799,Z3902⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4013,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1265 121),(R u60 (R u44 Z2239 44) 60),(R u121 Z3038 121)⟩,⟨⟨Z637,Z4089,Z637,Z637⟩,(R u30 Z1515 30),Z2435,(R Z3315 u124 124)⟩,⟨(R u65 Z847 65),Z1726,(R u60 Z2664 60),Z3722⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),Z2837,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3947 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2056,Z2888⟩,⟨⟨(R u65 Z415 65),Z4035,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1363,Z2343,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z713 7),Z4116,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1572,(R u121 Z2519 121),Z3390⟩,⟨(R u84 Z904 84),Z1813,Z2748,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3965,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1186,(R (R Z2164 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R u60 Z1410 60),Z2370,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z749 71),Z4134,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1597,(R Z2592 u122 122),Z3572⟩,⟨(R u84 Z947 84),(R u37 Z1880 37),Z2784,Z3880⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1223,(R Z2221 u108 108),Z2999⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,(R u30 Z1503 30),Z2409,Z3293⟩,⟨⟨Z799,Z4154,Z799,Z799⟩,(R Z1657 u92 92),Z2644,Z3645⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z1913 37),Z2803,Z3906⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4018,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1274 121),Z2276,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4094,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1519 30),Z2465,Z3319⟩,⟨(R u65 Z856 65),Z1749,Z2679,Z3757⟩,⟨(R u30 Z1094 30),(R u101 (R u71 Z1988 71) 101),Z2845,Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459345 ok2459345)
