import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2197786 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 127558718357668) (lf 98966247473176)) (node (lf 84672462880915) (lf 12685058221) (lf 132507192058031) (lf 131952938975276)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 3547567) (lf 15033983072)) (node (lf 8412490009117514285188) (lf 136903762043081) (lf 3391829) (lf 8412490009117514285188))) (node (node (lf 13221666949) (lf 12685058213) (lf 66528037642341) (lf 92369446043676)) (node (lf 117110136283283) (lf 1441187619047702576) (lf 991287) (lf 131953475846196)) (node (lf 35736342749209) (lf 15906480269) (lf 3424537) (lf 13422805064)) (node (lf 10920940892388331929608) (lf 6241869851) (lf 3539301) (lf 10920940892388331929608))) (node (node (lf 1155085) (lf 16711606441) (lf 132506789404841) (lf 136349911810076)) (node (lf 84023517546408279781031942) (lf 55530505183301) (lf 2105533) (lf 136351656640566)) (node (lf 123705863938193) (lf 101553310987325458780586000) (lf 3440941) (lf 136353669906516)) (node (lf 90673421184014633310388236) (lf 1008927826794610844) (lf 3219847) (lf 90673421184014633310388236))) (node (node (lf 1695919) (lf 1414164371881812010) (lf 62129722662989) (lf 126455112319016)) (node (lf 7969714099905612644488) (lf 8412670170696942895236) (lf 17248821441) (lf 13087801408)) (node (lf 55528894308389) (lf 120960776315076) (lf 3522881) (lf 15301853284)) (node (lf 16040452263) (lf 141302345441441) (lf 1597575) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 128108608413863) (lf 10201096216)) (node (lf 46730922074131) (lf 1564735) (lf 13577312605488510992432) (lf 12080070708)) (node (lf 2214846487) (lf 1679555) (lf 3162383) (lf 16643981379)) (node (lf 30239724216359) (lf 136904298930389) (lf 3539285) (lf 30239724216359))) (node (node (lf 319495) (lf 103366241058964) (lf 66527500738601) (lf 10469457948)) (node (lf 99516339626117) (lf 17248559295) (lf 843863) (lf 105565330604086)) (node (lf 53328528777233) (lf 778319) (lf 3195163) (lf 15302516836)) (node (lf 15637749925) (lf 51133398294557) (lf 3457393) (lf 15637749925))) (node (node (lf 9887797112474236461060) (lf 16711688373) (lf 136905372803301) (lf 100066832859176)) (node (lf 118209782210711) (lf 117111747322053) (lf 17248919773) (lf 1597498)) (node (lf 2617548835) (lf 132506252353741) (lf 3424565) (lf 126458199326806)) (node (lf 8707655931444491223180) (lf 69825498701855) (lf 10200743943) (lf 8707655931444491223180))) (node (node (lf 5436088337) (lf 35738222026805) (lf 132507057823917) (lf 98967589650476)) (node (lf 50031738724379) (lf 98531217821735768159698950) (lf 3162371) (lf 116561118134336)) (node (lf 125905424130211) (lf 1761367) (lf 3424585) (lf 136355548954736)) (node (lf 62125695688745) (lf 9445746397716005126304) (lf 14228185172) (lf 62125695688745)))) (node (node (node (lf 4630585349) (lf 8855301943827497287824) (lf 127558852591782) (lf 116558433779736)) (node (lf 46731190542357) (lf 69823350956091) (lf 9445818464107210014928) (lf 109963242962996)) (node (lf 10805829787) (lf 5167947789) (lf 3326223) (lf 13893173320)) (node (lf 127005875298467) (lf 136903762026649) (lf 3440993) (lf 127005875298467))) (node (node (lf 1368199) (lf 12953510069) (lf 62129453998121) (lf 109961632350236)) (node (lf 7822122132367603810436) (lf 17248559265) (lf 25233924200) (lf 12214460470)) (node (lf 53330676293657) (lf 1827023) (lf 3178785) (lf 16644694136)) (node (lf 32438613270563) (lf 123709890928845) (lf 3252619) (lf 32438613270563))) (node (node (lf 774704907479523460) (lf 16711688361) (lf 136904835899561) (lf 13087604776)) (node (lf 1261021641035644936) (lf 125907571875973) (lf 8523604031) (lf 14227767354)) (node (lf 11476983971) (lf 8855446076609906933904) (lf 3359035) (lf 125359358771296)) (node (lf 1433647) (lf 1843297) (lf 11543830572) (lf 1433647))) (node (node (lf 11879456905) (lf 33539064504349) (lf 15906676909) (lf 13087637548)) (node (lf 1286173) (lf 1646665) (lf 3252619) (lf 126456722931776)) (node (lf 125905692598437) (lf 122060220711062) (lf 3162443) (lf 125905692598437)) (node (lf 62125695672361) (lf 1603340847951945796) (lf 16107233392) (lf 62125695672361)))) (node (node (node (lf 10000375941) (lf 169328817643556) (lf 66527500755045) (lf 126454038577176)) (node (lf 46732801187861) (lf 105565935485086) (lf 9445818463007429755056) (lf 117659824472116)) (node (lf 14966579355) (lf 14832738501) (lf 3227927) (lf 125357748158536)) (node (lf 26940786647049) (lf 136903761928345) (lf 3391845) (lf 26940786647049))) (node (node (lf 22541666230281) (lf 12953510057) (lf 128108608659657) (lf 123155772080156)) (node (lf 30238247673875) (lf 1614019) (lf 16712016089) (lf 123157516910646)) (node (lf 123705863954589) (lf 62128917192777) (lf 3424553) (lf 123159530176596)) (node (lf 11678351531) (lf 15101304989) (lf 3473785) (lf 11678351531))) (node (node (lf 1695889) (lf 1116998272919437480) (lf 136904835670185) (lf 116559507521576)) (node (lf 88520954912905) (lf 125908377182341) (lf 17249018081) (lf 15435874362)) (node (lf 55528088969251) (lf 186923151433748) (lf 3408193) (lf 15033417824)) (node (lf 12819243183) (lf 12986944728738600452128) (lf 12214919222) (lf 12819243183))) (node (node (lf 1234000593027235859) (lf 35738221912093) (lf 1957999) (lf 117659287601196)) (node (lf 85837127663781805736230924) (lf 12101532530700077006856) (lf 3416479) (lf 13423370312)) (node (lf 125906229502117) (lf 119311441764505) (lf 3178833) (lf 125906229502117)) (node (lf 62126769446929) (lf 130307766132901) (lf 1106046) (lf 62126769446929))))) (node (node (node (node (lf 1204357) (lf 132503030833321) (lf 129757741613220) (lf 100065759117336)) (node (lf 1220629) (lf 12685058205) (lf 131957436039342) (lf 136350985551916)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 3383707) (lf 15302418532)) (node (lf 8412526037914533249156) (lf 119311441666201) (lf 3424597) (lf 8412526037914533249156))) (node (node (lf 13221798021) (lf 12685058197) (lf 62129454227529) (lf 94568469331996)) (node (lf 99516339658901) (lf 1441187619047702560) (lf 1040487) (lf 136351522422836)) (node (lf 53328528793625) (lf 8707854109071898083468) (lf 3473689) (lf 14228774996)) (node (lf 10920940892388331913224) (lf 6376087579) (lf 3285391) (lf 10920940892388331913224))) (node (node (lf 24740957921293) (lf 16711606425) (lf 136904835915977) (lf 10470015004)) (node (lf 118209782161559) (lf 55531042054213) (lf 1941725) (lf 12214845494)) (node (lf 7084274890716363292816) (lf 101553901283135817486237712) (lf 3457325) (lf 14228111444)) (node (lf 90673421238059478307602444) (lf 1826911) (lf 3416479) (lf 90673421238059478307602444))) (node (node (lf 927837191354318982) (lf 1414164371881811994) (lf 62129722662957) (lf 131952670539816)) (node (lf 1269787) (lf 8412670172895966150788) (lf 141303956250849) (lf 109964048269376)) (node (lf 55528894341157) (lf 120960776315028) (lf 3547567) (lf 131956831289446)) (node (lf 16040583343) (lf 141302345375905) (lf 13422878792) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 132504104607889) (lf 130857454854342) (lf 109961363914776)) (node (lf 46732801122323) (lf 35738356244535) (lf 13577312605488242360368) (lf 105565196386356)) (node (lf 4228128799) (lf 13826097346) (lf 3211535) (lf 16644595832)) (node (lf 56628540153895) (lf 123709622493337) (lf 3178845) (lf 56628540153895))) (node (node (lf 581639) (lf 1499191) (lf 57731139051561) (lf 105563585773596)) (node (lf 117108525670533) (lf 12953559217) (lf 843831) (lf 12214362166)) (node (lf 53330676293661) (lf 909391) (lf 3277083) (lf 15436734566)) (node (lf 15637815465) (lf 53332555767885) (lf 3482023) (lf 15637815465))) (node (node (lf 112711552868493) (lf 12148088985) (lf 132506789388489) (lf 11274764328)) (node (lf 6715326495144419672198) (lf 125907840344261) (lf 140753327849660) (lf 13422362682)) (node (lf 2885984291) (lf 132506252353737) (lf 3473717) (lf 131955757547606)) (node (lf 8707709976289488486540) (lf 123710025162911) (lf 10470088732) (lf 8707709976289488486540))) (node (node (lf 82209907429036952849055752) (lf 35738222026797) (lf 16175177933) (lf 100067101294636)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 3187075) (lf 117660629778496)) (node (lf 99517413499043) (lf 122060287959238) (lf 3457353) (lf 16107159664)) (node (lf 62126769446959) (lf 9445746396616225063072) (lf 15033491552) (lf 62126769446959)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 29138736029701) (lf 69823350956087) (lf 9445818464107210014896) (lf 12080242740)) (node (lf 14966595743) (lf 14027432133) (lf 3490065) (lf 116561655005256)) (node (lf 127005875364007) (lf 136904298930377) (lf 3490145) (lf 127005875364007))) (node (node (lf 1630343) (lf 12282405033) (lf 66527500509225) (lf 13892812828)) (node (lf 7822230218758660702340) (lf 141300197630113) (lf 141303956185305) (lf 13893025846)) (node (lf 53330676293649) (lf 1958095) (lf 3211559) (lf 1032271)) (node (lf 58827831877675) (lf 15101305045) (lf 3408249) (lf 58827831877675))) (node (node (lf 9961593105864873607174) (lf 16711688345) (lf 128108474212521) (lf 109962437656616)) (node (lf 1261025489527685128) (lf 125908377247941) (lf 69826438225983) (lf 14362001466)) (node (lf 93469629776035) (lf 1744981) (lf 3391803) (lf 126458870415456)) (node (lf 4228243495) (lf 53332689952801) (lf 12080021511) (lf 4228243495))) (node (node (lf 11879587985) (lf 33539064438813) (lf 130307497500845) (lf 109962706092076)) (node (lf 18143888236565) (lf 12101532530700077023300) (lf 3260675) (lf 131954281152576)) (node (lf 125906229469349) (lf 123709622509781) (lf 3195211) (lf 125906229469349)) (node (lf 62126769446957) (lf 1603340847951945764) (lf 16643981319) (lf 62126769446957)))) (node (node (node (lf 11074117765) (lf 169328817643540) (lf 57731273498665) (lf 131951596797976)) (node (lf 117108257235091) (lf 1581121) (lf 1040505) (lf 123157382692916)) (node (lf 14966579351) (lf 15906480325) (lf 3277079) (lf 126457259802696)) (node (lf 57727649128457) (lf 9150593986187843240088) (lf 3424613) (lf 57727649128457))) (node (node (lf 40134926082057) (lf 12953510041) (lf 128108608659625) (lf 125354795368476)) (node (lf 30238650343447) (lf 1630403) (lf 140754200363224) (lf 125356540198966)) (node (lf 88521223381137) (lf 53331750363153) (lf 3457321) (lf 125358553464916)) (node (lf 11678343330) (lf 14832804045) (lf 3506553) (lf 11678343330))) (node (node (lf 1302663) (lf 1116992775226982552) (lf 9150666052578913616040) (lf 117659019165736)) (node (lf 10805780629) (lf 8412670172896167502018) (lf 17249018049) (lf 16107044922)) (node (lf 29140078370853) (lf 186922681532436) (lf 3440961) (lf 126459138850916)) (node (lf 16040468655) (lf 1585320401457250336) (lf 475143) (lf 16040468655))) (node (node (lf 10134659219) (lf 12953559221) (lf 69826572574827) (lf 123156845821996)) (node (lf 103914654638229) (lf 8560262142083443769540) (lf 3449251) (lf 14227767363)) (node (lf 125905692565637) (lf 123709622509769) (lf 3293521) (lf 125905692565637)) (node (lf 97318524526761) (lf 128108474179749) (lf 85772107743256) (lf 97318524526761))))) (node (node (node (node (lf 1335429) (lf 132504104607917) (lf 61029808136231) (lf 10201022488)) (node (lf 15944596496403) (lf 12684992669) (lf 131407076245678) (lf 11543756844)) (node (lf 8117414155484147122316) (lf 8560262142083443753096) (lf 3178761) (lf 15436636262)) (node (lf 1368103) (lf 136903762043033) (lf 3473749) (lf 1368103))) (node (node (lf 73735) (lf 12148056213) (lf 62129454227497) (lf 98966515908636)) (node (lf 117108525703317) (lf 1441187619047604256) (lf 1040471) (lf 12080627764)) (node (lf 35736342732825) (lf 663631) (lf 3490073) (lf 14362992726)) (node (lf 11879653543) (lf 1810525) (lf 3408241) (lf 11879653543))) (node (node (lf 24740957888517) (lf 12953493673) (lf 136904835915945) (lf 94569274638376)) (node (lf 100615985488019) (lf 55530236715013) (lf 1941693) (lf 12885426234)) (node (lf 8265006124671624741008) (lf 123709085556937) (lf 3375413) (lf 123159664394326)) (node (lf 103915728511141) (lf 69825498701915) (lf 3359103) (lf 103915728511141))) (node (node (lf 1187857) (lf 1414163272302936090) (lf 16175177957) (lf 136350717116456)) (node (lf 32437673631771) (lf 1630279) (lf 141303956119745) (lf 12885549120)) (node (lf 55528357404677) (lf 118761551593620) (lf 3342663) (lf 136354877866086)) (node (lf 1450033) (lf 9445746397716005191888) (lf 1695879) (lf 1450033)))) (node (node (node (lf 1597603) (lf 7084346957107568115856) (lf 130857454854310) (lf 10201194520)) (node (lf 15944596496389) (lf 35738356244527) (lf 13577312604388730732592) (lf 12080144436)) (node (lf 2080595991) (lf 1679437) (lf 3244303) (lf 1032259)) (node (lf 88859811120685952352403462) (lf 136903762026697) (lf 3318163) (lf 88859811120685952352403462))) (node (node (lf 1122439) (lf 12282290327) (lf 66528037642313) (lf 10469531676)) (node (lf 117110136348821) (lf 12953559201) (lf 712759) (lf 13087719478)) (node (lf 35736342700049) (lf 1712335) (lf 3391773) (lf 16107823216)) (node (lf 1400875) (lf 53332555767837) (lf 3506545) (lf 1400875))) (node (node (lf 112710479093893) (lf 16711590057) (lf 132506789388457) (lf 105564391079976)) (node (lf 1253401) (lf 112713432342661) (lf 8523735135) (lf 647226)) (node (lf 11208532131) (lf 132505178546321) (lf 3506485) (lf 136353804124246)) (node (lf 8707709974640019669132) (lf 123160269275294) (lf 11274616839) (lf 8707709974640019669132))) (node (node (lf 11879456909) (lf 35738222026781) (lf 16175177901) (lf 11543199788)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 3195139) (lf 123158187999296)) (node (lf 125905692565667) (lf 122060287959190) (lf 3490121) (lf 16644030584)) (node (lf 35737416605737) (lf 1876069) (lf 15301927012) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 33538661720085) (lf 130857387475110) (lf 123155503644696)) (node (lf 46730922074117) (lf 69823350956079) (lf 9445818464107209818288) (lf 13893009460)) (node (lf 10671579287) (lf 14832771277) (lf 3490067) (lf 117661166649416)) (node (lf 6715398561535624495238) (lf 123709622395033) (lf 3514795) (lf 6715398561535624495238))) (node (node (lf 1122313) (lf 12282405017) (lf 132506789404901) (lf 116558702215196)) (node (lf 1237015) (lf 9445602264933595480224) (lf 17249018089) (lf 116560447045686)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 3309863) (lf 1695870)) (node (lf 58827831894059) (lf 123709890928797) (lf 3424633) (lf 58827831894059))) (node (node (lf 1302673) (lf 16711491737) (lf 136905372803273) (lf 11274936360)) (node (lf 1261025489527668744) (lf 117111747289221) (lf 1720444884026638398) (lf 15033172026)) (node (lf 1351717) (lf 51132995510293) (lf 3350935) (lf 131956428636256)) (node (lf 7449468967) (lf 1585320401457348688) (lf 12080701492) (lf 7449468967))) (node (node (lf 14027202705) (lf 35738221977645) (lf 15906480301) (lf 13892943916)) (node (lf 18143888236557) (lf 12101532526851584983048) (lf 3326211) (lf 136352327729216)) (node (lf 125905424130181) (lf 119311441764553) (lf 3244363) (lf 125905424130181)) (node (lf 35737416572945) (lf 1603338648727093284) (lf 16644104312) (lf 35737416572945)))) (node (node (node (lf 13221601413) (lf 169328347742228) (lf 62129454243881) (lf 136349643374616)) (node (lf 99516339626131) (lf 35738221944865) (lf 991335) (lf 125356405981236)) (node (lf 14966841503) (lf 13758931085) (lf 3326231) (lf 131954818023496)) (node (lf 10920940892388331929636) (lf 9150562459341049888920) (lf 3457381) (lf 10920940892388331929636))) (node (node (lf 79791760605864921497911300) (lf 16711688375) (lf 136905372803303) (lf 126454307012636)) (node (lf 47830836387863) (lf 1613893) (lf 2105581) (lf 126456051843126)) (node (lf 106113677893785) (lf 62127843385361) (lf 3522857) (lf 126458065109076)) (node (lf 59926672416805) (lf 14832803997) (lf 3539321) (lf 59926672416805))) (node (node (lf 1433735) (lf 1116998272919339160) (lf 1941613) (lf 123156577386536)) (node (lf 14563877013) (lf 7822338331541218279556) (lf 17248952545) (lf 16643981370)) (node (lf 55528357437477) (lf 1531274456545656852) (lf 3473729) (lf 131956697071716)) (node (lf 11745452199) (lf 1585320401323032608) (lf 1105978) (lf 11745452199))) (node (node (lf 10403094675) (lf 12953559213) (lf 69826572574823) (lf 125355869110316)) (node (lf 103914386137229) (lf 7969930299079227113608) (lf 3482023) (lf 14228676692)) (node (lf 125906229436549) (lf 136904298930391) (lf 3342673) (lf 125906229436549)) (node (lf 132504104607919) (lf 129757943210180) (lf 92369177608216) (lf 132504104607919))))) (node (node (node (node (lf 1597573) (lf 132504104607913) (lf 131407277777063) (lf 105563317338136)) (node (lf 29138736029715) (lf 864795044384964764) (lf 1974385) (lf 100067638165556)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 3178765) (lf 16107724912)) (node (lf 30239321546787) (lf 123709622493385) (lf 3490133) (lf 30239321546787))) (node (node (lf 188423) (lf 103915996881045) (lf 66527500738633) (lf 100066027552796)) (node (lf 117110136316053) (lf 1441187618913386528) (lf 1040439) (lf 12214288438)) (node (lf 53328528777241) (lf 647239) (lf 3522841) (lf 15034081376)) (node (lf 15637749927) (lf 53332555817045) (lf 3441009) (lf 15637749927))) (node (node (lf 42334217805837) (lf 12953493657) (lf 128108608430249) (lf 98967321215016)) (node (lf 118209782145171) (lf 55531042021381) (lf 1810621) (lf 548922)) (node (lf 1335331) (lf 132505178579145) (lf 3391797) (lf 125358687682646)) (node (lf 8707709976289488486564) (lf 69825498701911) (lf 3383707) (lf 8707709976289488486564))) (node (node (lf 3288473609) (lf 1548349) (lf 132507057823949) (lf 11275321384)) (node (lf 32437539397651) (lf 56630687899719) (lf 1157561459784024256) (lf 13893107776)) (node (lf 95119098552483) (lf 120960574849172) (lf 3408201) (lf 15436071014)) (node (lf 35737416622121) (lf 9445746397716005191840) (lf 14227767303) (lf 35737416622121)))) (node (node (node (lf 873787397950718084) (lf 8855234388183685070992) (lf 1071984270166769830) (lf 13892780056)) (node (lf 29139004497941) (lf 35738356244511) (lf 141303419363505) (lf 13087703092)) (node (lf 6375596055) (lf 6241787981) (lf 3260687) (lf 1597566)) (node (lf 127005875314855) (lf 119311307448473) (lf 3408225) (lf 127005875314855))) (node (node (lf 1237127) (lf 104465886920854) (lf 66528037642281) (lf 13087506460)) (node (lf 6641530511650192507012) (lf 17248559281) (lf 2039929) (lf 109963377180726)) (node (lf 53328528744465) (lf 1695943) (lf 3490077) (lf 16643981391)) (node (lf 32438747504683) (lf 12839352759550854397980) (lf 3539313) (lf 32438747504683))) (node (node (lf 112711552966797) (lf 16711590041) (lf 136904835899593) (lf 11274838056)) (node (lf 1261025489527685140) (lf 125908377215173) (lf 8523735103) (lf 1695802)) (node (lf 11476967587) (lf 132506252353681) (lf 3522869) (lf 14362329174)) (node (lf 8707709976289488437388) (lf 122609909481630) (lf 11275395112) (lf 8707709976289488437388))) (node (node (lf 10805715081) (lf 33539064504365) (lf 15906676941) (lf 105564659515436)) (node (lf 10604470418) (lf 8486430125394151096454) (lf 3227907) (lf 125357211287616)) (node (lf 125906229436579) (lf 118761685827734) (lf 3539273) (lf 125906229436579)) (node (lf 26941055115281) (lf 59930162274341) (lf 15436144742) (lf 26941055115281)))) (node (node (node (lf 13221568645) (lf 1387141674136010772) (lf 1908841) (lf 125354526933016)) (node (lf 46732801155093) (lf 69823350956063) (lf 9445818464106941382832) (lf 116560312827956)) (node (lf 12819095707) (lf 15906513101) (lf 3211543) (lf 123158724870216)) (node (lf 1384489) (lf 136904298930329) (lf 3539297) (lf 1384489))) (node (node (lf 22541666164741) (lf 16711606453) (lf 136904835916005) (lf 117658213859356)) (node (lf 17044108140563) (lf 581699) (lf 17249018073) (lf 117659958689846)) (node (lf 88521357631641) (lf 62128917192781) (lf 3408169) (lf 117661971955796)) (node (lf 96218878664867) (lf 15101305037) (lf 3449251) (lf 96218878664867))) (node (node (lf 1433745) (lf 864791196094234776) (lf 136905372803241) (lf 13892911144)) (node (lf 10268893333) (lf 125907840311429) (lf 17249018097) (lf 15301640250)) (node (lf 29139809902627) (lf 186923151433796) (lf 3375425) (lf 136354475212896)) (node (lf 11879702699) (lf 1585320401457348640) (lf 12214255623) (lf 11879702699))) (node (node (lf 1812127763) (lf 35738221977629) (lf 1080994217999302828) (lf 116559775957036)) (node (lf 85837127663781805736280084) (lf 12101532530700077023240) (lf 3350935) (lf 12885934144)) (node (lf 99517413499013) (lf 136903762043093) (lf 3342667) (lf 99517413499013)) (node (lf 62126769446953) (lf 13134568226422339960868) (lf 1032199) (lf 62126769446953)))) (node (node (node (lf 11074183301) (lf 1387141674136010772) (lf 57731273269289) (lf 10201579544)) (node (lf 117108525670547) (lf 11806208975238779502624) (lf 991319) (lf 126455917625396)) (node (lf 1318945) (lf 15906611405) (lf 3408153) (lf 136352864600136)) (node (lf 10920940888539839889416) (lf 9150593986187708924056) (lf 3506533) (lf 10920940888539839889416))) (node (node (lf 6198790635083801870468) (lf 12282306713) (lf 132506789404873) (lf 131951865233436)) (node (lf 47832447000599) (lf 46734412161093) (lf 2105565) (lf 131953610063926)) (node (lf 123705863938201) (lf 62128917192721) (lf 3391789) (lf 131955623329876)) (node (lf 90673421238059478307651620) (lf 14832738461) (lf 3187075) (lf 90673421238059478307651620))) (node (node (lf 1433759) (lf 1116998272785121432) (lf 62129722712165) (lf 125355600674856)) (node (lf 14563942553) (lf 8412634141899923931268) (lf 17248952513) (lf 1032250)) (node (lf 29139809902597) (lf 119311307415701) (lf 3506497) (lf 136354743648356)) (node (lf 12819226795) (lf 141302345490593) (lf 12886007872) (lf 12819226795))) (node (node (lf 10403111059) (lf 12953559197) (lf 69826572574767) (lf 126455380754476)) (node (lf 8117288054694580748428) (lf 8560226109437932765320) (lf 3514795) (lf 14362001475)) (node (lf 6641602578041397330052) (lf 123709622509721) (lf 3375445) (lf 6641602578041397330052)) (node (lf 106114751766697) (lf 129757943210148) (lf 94568200896536) (lf 106114751766697))))))
set_option maxRecDepth 524288 in
private def p2197786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120a3efc7df1051224636f83ff02aa223e414888d8a8e222e27c85b3096101d625086c30e421c3c39a8773061609fc03a88890ed610b41a884cb09c212c43ac85b30b720ce427c84fd0a8e16642b5888b0ec20ffc1fe8155063a08740418097020e04f430f488b85860bcc1fa82e502c210440c786669113137c413407584fe1c8438787350ee6105c1a884cb09be01d21a8c6df0e1e1cd4185845d097a11bc23a88770ec21a141618163103e0fc203ac41704fe1284361870f0e6a1dcc257830b0996138425885b309f2151c2c080750472116a03ac6df0e6a10ec33388410d0a013c03a8323057a0fec1ad81cf01060acc083407586a2015c03a814e910f1a94321849d0ece127c3a780990dbe09c438787350616086c41b85470a9a105c27c84ff0b66161c1ac835b075a0af43ac888708de0ff2443c4170ec2208c21087210ed60d1c1bd82eb05f522163b0888385960ff2440c04f020a073407181ad04c921fe145887d847e1b0a43dc27f027a132c1908106872b0e54404487987fa1d8243bc7350e1e099c138826f0c861a143b984750995082e387873504160c2a43ac46f07fd21ce1668019064521c624e84a10ece20ac361486f8d0a09bc41bc837096121b6117885490d70b4c20148698dbe213638787350ee6020c1118225015a028c26587430c3e213437b84db10cf08c4432c8550ed9213638787350ee6132c18581310eb2137426c876b0eda213425885b30b6a13e427d85810ab6217c201876106b60b0c39083450646013c342886383e6218613582a090bf0af41ad484d882e1084426484b8e1e1cd43b984cb0dbe0c2c425876d046e092425b86c30dee0a2c42d855b09f6148425580cf109f1d9c05a87ea90971c3c39a86df0616213c258884b0b6a02d427d855b09421b0c11886f710b60a24117819110bb12743b3485b85460a9413581e50d0a216602781ce90a3213c42580b5019a214442bc6f70462215625086c290a70b241ba836090a31b7c42784b10b6a13ec2ad84af032e0a6c136825d108e0a8c0f281ed05121a1411781c703ba05440dd41c180f6045425f870f0e6a0c2c112822301ae187c05a80830bf208cc118822d046e199c37b876d109e070400780a910a10706041861f109e054c0d681c110a3190c092884a8383213c04184b1109616cc08f813109f2040c3ac853f009e0c7426e868508061dac0f681c10ec1213e20b8429109b0ffc3b04115822a03ba0e0c041009e1a140ae84630381212e25880cf0b7621262ca8524908f12c42da84fb0ab60a9c15081250516187c11a86c2908b0a7c421c7870a4121061378792907f07b41508289051608bc36142f788620ce417b483d8ef6132a41dc2eb0872104241cc41707e120de3ba821a8a63106c0c5819c883f062c20f819e89d7209c18c830a826b025c10f406980d206740d181d300a6142427585310af204d401d834080c7044c0398062906b05ec0b6800e8f9310e43e4479d8f3a0d82419c40b0822078424148318c6620be317830a8f430bac3d0420b8f02082a416c49b0c85082e164836083fb082c0fe80628ae313ac2b883069057030c3f5482984d2086219fc1f9067e1232413c4cb08d60c2a08cc119079904de09b8062904b025c10d48238962109c24d876090430fd440fc7850431207621984b090371a8c0b0875e8b0716dc2c145738ae60c1a40cc0ad0ff914be27f852e902f09a43f648158d4e09bc335481382ce054a408c5570a061544131480f85261b7a406c47d0915202e22a84ba90130d141f5480784d21812402c27504d219b2401c2690c5120062b2835a8fff02943fec3bd06c51fee1fa87f98b3a13f42a5821e8fef09f43e945c382f21f1a296c5c30a591f4623684ca8407080c3e8414387ca0fac08981428feb09dc3f847f389b212ea3f8c21f0fd31fa42a347ef89fa16e23f6c28b053d1fae175836e8f131e2415347e989f2156415347e788ca0ffa3f2c54f04391f8e20c83f48fc308743efc78507e91f7627f854c8fb7136437647d989fa152a2a1c5ab0a851f5e2e185988fab0f7427d85908fa71e0426547d188da12623e7c2eb082114a60b887c68a2f145c2e085288f9b170c29f47cb828215623e4c2cf08011f1e23883fe8f8b0b2c20146fd8dfa003a364c2cf07f9166e2db859a8bbb1b242ee800e8f871a2c26d86a28f830e641c1874c8f7f081c24b47bd886e12ea3ddc31909951ee602983070a1617042b947b7857a0d921dac3b506c51ed622484ba8f670c6c26547b187121ebe1d983628f5b157c2c9c5950b250c7e18f830a8f5704ac15147a981c6098a2e2c5c70b891e9e23e84888f4b049415347a382de05f400747a1831e10423cfc4bd07fa1e76169830a8f370b4c1fe479982620a922a7c5010a9d1e5e2a387958b86147a2b2c78d0a9914160aa83fe807b014c01e85090b7e1412288c56509ef014c27b85108f27056c10c479182c608623bfc77f06b11e3e09882a28f1b13fc2c3414f839e072c0a781ba869f0d3c1f4478b800600240c047898b6a1e1e2db855a89e3000402984ed0b82142a277c00109e213ba3c2c54b0f0716ac2ce45618a0215823c0c3bb06151dfe2ac877d8b8616023bdc3b706151de604182288eef13ec2a447758b6605062e185468273050409c80628ee70efc1854771859e0d823b7c1f30541) (ReplayFast.packedGroup 6 0x86c0418099012e190c30f804f039a073c08381d7040204da132c5490f0e058c34281550a8a153428184ff0aa2161c13286430132223a44ec0750eda012c26b876b0dbe1c3c39a830b0d4a14a409d876108461dee16188208097228437b86df0e1e1cd418586a500ea1db4294813b0ec2012c04c80970c86187c3b984cb050a1a140b182190a8e13e42ac82550486199c36181ed05160a82078c76b087a1d9a025c8a10dee1b7c387873506161a9403a876d0a5204ec3b0821b0a9613f42ce804b0c861dcc26582850d0a058c07884bb082e1dec39084550ed6225e23183f28ef71a1407884bb082e058c10d83518a9613f42ce834585860fd2078c1630436153427f85870a9613f42ce854709f2156428f889d0eb203c41a883990702187c3a78131019e02fc36182410cce07b43f840f1913a1d6420b83f505861c8445283990262187a025c6df0e1e1cd418586a500ea1db4294821b0a9a13fc2c388a102761d8407888a30eb21dec41e82870dee086c2a684ff0b0e228c3ac854b09fa167444f84bb082e012c39082c3112e049430f8255068a199a44bc21b0a9613f42ce854709f2156445386670482225a453c2c3082e0d160b083f4809712ec20b80f10a9613f42ce854709f2156437b834508aa11643d0876b0cce07dc0b083f5102e0af436183230486012c0a148a588aa11643b5866703ee0a9a450c6df0e1e1cd418586a500ea1db429484db10f6190c04c821b0a9a16542c388a1074a0d62450c0750eda1b7c387873506161a94294813b0ec2136c43d86430132086c2a685950b0e152c27e859d027a132c15688a10eb2228e1d6835891431a1444f83eb101212ec1a487210ed60b0c2318838913f12e41c9835186a21c8244ec3930e420b0c1ad488f875a2226161835c90f71dcc13f84ca8a5309a443b817189b61bda09dc13b00ea1db4352870f0e6a0c2c10c85450a8e140c27c85510ab205c432187730a52020c04b861f10f6222437b487b89b621ea444c88904aa199a444c6df111e11243b581f711120a82447c70f0e6a0c2c36f83fd063a223c44dc11f0486225e361828b0545223e38787350ee61b7c07f80e304c62226121828b0d8514a635286df027608642a384f90ab201d43b6888f0eb2222426d84d70dee1dac294866703ee0a843f88887851604c4443452980ea1db444484d70ed6136c37b86a50dbe04ec10c854709f2156422885290d0a07cc1508895851609043614889911e1d64387873502e2190c3b986a50dbe04ec10c854709f2156403a876d0616132c13f82850dee1a14444866704820954361861f05161e3a444c54709f214dc0f6888907fa22541658720912b153427f858706a1224609888789113105c21b8895033a1d9c0988888911f05c432186a50276086403a876d0e6a1c3c26c883d112209fc37b41718d4a04ec10c854d09fe161c2a384f90a6e01d43b687350e1e02640b886f709b6225c3ac877b110a04f4390868506a2105c224843708a21dac3b3866703e2223a44bc54d09fe161c2a384f90a3e0eb444b844f08a21c84333889904a6187a44cc12710f105c63528099027608642a384f90ab201d43b6889909ae13641c1876b0eb207dc0f9812b0cce1a1444a817107fd226604c854d09fe161c4488759075a04ac44a889787fa0af41ae4895889211443b5866703ee1fc2448c54d09fe161c2a384f90a6e22143908351082e112421b84510ed61d9c33381f7111f068c0ce803b1113062c443c61f04861b0a1a8c35106b522161c98881889e12ea09dc0750eda1a9436f870f0e6a0c2c0aa83ff08061124228831d06260c643b5866702b61a1409e86f704d207dc09d821b0a8a151c28184f90aa21564132864307061e841534879807603523d0c11f024a04ac30f8759072e0faa1c1c4d9054e04ac3ac413b8106026404b86430c3e0a140e681cf020e075c09d8210827b09f426d84ca80eb1a94387873506161b7c443877300ea0e0c37b827f0f4216cc27c854710e204f40aa81ff0f8b1f143b0413d843208741378083012e1a1430f804f027a041a0ffc15502c605843428667009e07fc0e748718dbe1c3c39a887906151e86387873511121dac24f874f0962105c21787a10ccd0e0e352870f0e6a0c2c36f838308d611bc23a876b0ec21a142108163111d1dd63ba8828870701d438787350d4a127c3a7830b0706151c27c85b310e2199c258841708522212438c7a1088e21723d0c49d09421d9c3d086c284cb0a1402781cd039e06b40f28265054e038c08f810287071b7c134849f0e9e086c04b861f070621c2229c1550f26058c333876108a60ffa03ac85d110e01d43524879897a11bc23a88770ec21e4434248338e6a0d4417982e510650d4615e82c310f107ee142888080eb1c8438787350ee612bc36f830b0bf2128436180750dee09a4448841706a222543b082c30fbe05540b181610d0a199c142804f0882132c0e784e703f620dc09c8083020d225620b8269086a10ec3b5866703ee207441b85b30b6a020c27c84fb0a8e156c42082a70d0a047c142804f020d2246387873506161b7c448842708661d84333846f07fe0ff40aa82bd1052153427f823f0b0e187c449c09706b5224638787350ee60c2c36f835111221d8416187df02aa058c0b086850cce0a14027818f0996073c206848f03f6)) (q (ReplayFast.packedGroup 6 0x211e13681f7108d217e450866701c21bdc36f826d00ea1c84025870f0e6a217c18548af915e1d3a42fc46f0596217c1fe8417108d22be02588ad093e1db2456c237027522ae3c4876c8eff135c26c876b0eb207dc1d6877f054d228602588a1049a1db2454c34709310e5608f8125072a187a453c12b0f131e24258486989ba20f242dc86910b5219e12488669147024445148a580ae053a070c04b01c2219a18ac317062a132a2c0c53b09fa16e425844c384621b0a03ac4c30e1e1cd418580750ec211bc02586df0b021db426d84d70dee1dac453817902e61a1433381ed1149229e25a83fe914b10c40aa81790d0a09ac11b824f0d86187c145803b05421e1e3c381a290c716dc29c458189861c3c39a830b00ea1d84237804b0b021bdc26f84e10ed61d642168339096216e427e853b0ad60914333886302aa05e434281f1034600ec44ec2470c3d218e122866708060af412382f90076187a2c0c4c309821c3c39a830b00ea1d84237804b0dbe1604333817307fe100c226889d063a08cc0d5876b0b6a1b0c0e784fb05161a142ad88628b03130c260870f0e6a0c2c03a876108de012c36f881d0b6a13ec2ad885f0b0208d4361828b054209b413586430d0a028c447c1790451217e0f281ed0d0a05e40e787bb863a100a2c0c61f00760a6c0cb84af00ea1d84219881d0b7213f429d825d0b6613e42c0870f0e6a0c2c23781a302aa100c452885e89ff07b40d144c38e1e1cd418580750ec211bc02586df09861db427f827b05060a0437b86430f761a123f1c1ed0fc51fb621a83fe8fc71e2440e47bb84ce08841ff87e30c3e04943dd8667113a113411985b50ed61b0c27d81f30ab61fb23ddc4170f751f8e20b824b0f76199a27fc4c30eda1c3c39a830b00ea1d84237804b0dbe132c41e877306321d6432183fd0806105c0bc81730d0a199c13984b10b7613fc29285870c3e091c37b87bb83da211a2c3c0911131130e03a876100961c3c39a830b098610dc3b3823709561b0a261c46f07fe0ff411087ba80eb012c03a84270856161c3b6407580ea1f8c3b682c300961c3c39a830b0dbe020c1268667046e093c12486c30c3e1bdc145803b0122130c32187730506132c11484d709b205543b5875903ee04c4419c1a3054a1e1e3c3853880eb1f8c3b6804b00ea161e126866680eb01d43f1876d0586012c387873506161b7c0ae868508ea08dc12782490d86187c37b828b0076161c26b84d90ed61d640fb8795867204c417c82a50a931e1c2b440758fc61db4161804b111e13e429b807504f60a0437b824d0d0a093c33381ed0c3e00ec0d140758586223c27c85a50ace14dc3f1876d0096229c3338795049e092403a861f0dee00ec2a447958fc61db43ca82c3097a136c26b84d90dee1dac3ac81f706720674245883305e610143b348a7849a012a3f1c2c307da208c2d984f90b020d6c1f688230b7213f42b5853b0b6613e42cc84a10d86228433387950586012c4528155046a1f8c30f87670076067c17a818505ca1042452c04b010608a411a82830c3e024432148a1914a012a445c26d11411e5616187950eda222c45384f90b662272453c04b05021a1420b888f02ba199c452c23310a915d62ba8306837b105c119824b08821b0c30f8767024a1f8c3f681bd07e1228609282a29117222c3b68417009608a40aa889f896216cc44ac4f9111d222e3b684171116225244ec4170961226e02b8298912b020c2c0835a911f16641fa4795896a1e52443c13110e307dc01d81a3108b03543d0c53b0b56148a3cac0e10dee105c161804b0e1e1cd418586df046e093c12686c30c3e199c145803b0986161c04886430ee60a0c26545878076152413382830502190c342812503da211406a45498e6a1c3c41e84cb0eb20e94098888901aa15063ca85808987117423584750ed61a140f9815d03460fdc229c7d70a6d0386124804a80eb0b0c22e83f70b3a13f42c2835a809701d43b686a50e1e1cd4185804b08ba11ac25e846f08ea21c43b587610d0a152c0b184fd0b3a038437b80f50e42045425d8381047a08063a7813b895a1b0a08ac41707e503d6161842307ed0386352804b10e2152427d85410a8e13e42ac85370a8a140c2a8870f0e6a0c2c237876108ea1a140b1846b0ed60c8418b84c3097a131422e86df00ea1db429481f3038603d4070807f054e047c3d0811481eb098c14f80e301ea047c08ac1030c850386144828b112a1b0c333822f084a035e0c2819c80971b7c387873506161a9403a876d0a5204ec3b088a10dee012c26084d709b21dac3ac81150e42080427c85370ab2035c070821b0a8a140c2a88399054e221c150439983ca07dc0f986670d0a225413082a3035a04ac0e5804f0c85038604180970c3e0e6412a889b0cce03840b081f7084a099601a81a284030454390804b097e228437b86df0e1e1cd418586a500ea1db429485470aa620a410d815508a6020c04c81fb8d0a07ec32140d7816a1a9436f80750eda1c3c39a830b0a52228437b804b09b21d6428f8559040201fc26b876b097e130436f82551136035c333810103ee0e0c32142018c3e025c09bc131019d045603a876d009613643ac84bf0982228437b86df0e1e1cd418586a50a5204ec3b08137113901fe03f8114826f1cd42fc815502c60584342866704ca) (q (ReplayFast.packedGroup 6 0x21dc12c8721009a01d425885b509f6156c43f82a284970964390804d0e6a1c3c02587430f020c2c053836306ce0e4418d876d0fa6099c13d82810dee1a143f1824b0ccd0966025874303830e3c10540e186f2072a03ac04b0e861c3c39a830b084e07041698760809b047c39a870f00961d0c3c0830b009a199c03a876d04aa094430f86f7026203843ac40758e1e1cd4185804b0e86096c02686670f0201d41b1828904b10ad6098875883f7151c2a9821b0432023c0aa816303f50a2602682890ccd01d638787350626047c3c0835f07d61d6403a861f0513128443e425b809a199c39a870f00961d0c3c08361023a096630f807503be1d62107c08304ce088c10d86a483831c3c39a830b082e10b4213876b0ec211ac1fe407582621bdc11c8854809b1cd4387804b0e861e0418586df009a1b0c03a861f038208c411e86a50eda21dc107836106ce020c0ef8759024e190c43d846b08de1dac3b08421106d083e08f87350e1e012c3a1878106160c6c43d8643024e1d6405181df86e6072e24f874e83831b7c38787350616012c3a18781023e013436180750c3e065c37b81250262190c3ac80a30712097c056828306ce0c6c3e940758476090c11a811d0dee1db435282c905a61c843b081610eea208a026c197023e1cd4387804b0e861e04185822b009a187c03a87590382190c09586f704a612843b641c18e1e1cd4025874306161e0408e831b0fa60294141887b06c60e4412c411d86c203741b340758716028a026c11f0e6a1c3c02587430f020c2c066804d098a01d43218125024e1bdc3ac827b04b603861c480a387d60c4c1b04075850621ec12b404d819a047c39a870f00961d0c3c0830b0fa60c54413832108ea0c6c1b0836700ea190c056809f0206095c077805500be045c0264075823e1cd409281270dee1d641b983e9079e015402f811d009b083c15a404b8e1e1cd418586df0096038437b88a10cce028c3b681c1046e1b0c14581cb0c861dcc02684cb104e11bc23a876b0ec21a140fb826b02ba22dc150404d8bf21c3c025804d038208a40e586430152027400786df01c21bdc051876d046e1b0c145824f0c3e020c450866700ea1c8425e884d109612b43a741cb8dbe038437b804b01461db402681c1046e1b0c127861f0452020c450866700ea1c8413688ad024a1d3c1c081cb0efe12ea0e5c44311610706051876d00ea1c8402584c1046e22b4361874f09560e043b38101888612ea051c8a10cce038437b80750e42012c38787350616220c08080a304ce0a0c26382810c861a140f688a70eb20e543c440a3908e012c02682290202220c450866701c21bdc387873506160c3436f85f70e66190c3b980a30996209c30f845d08de11d43b588bb0ec21a140fb85b50b72057413584fb09fa1e2445b85a70a7604c409082a100d21232080c8831142199c07084af009a01d4390804b0e1e1cd418585f9097a13041148101108e12c432185b50b72027405180a909f613f4007825d0ab614ec0e081cb051208bc0c28151033a0774342815d0f89077602781cc8397012c026822901c21bdc38787350616216c36f4101809a130425e88a10cce038437b870f0e6a0c2c0f281ed0d0a21644238642809b228433380e10dee012c38787350616213c3b98283044a01340f281f703da1dac342846b104e135c027876d020a053c0e5807f03ba077c436404d8096089442782830e1e1cd43b980e10dee0c2c36f85f9009a09ac342847502d605dc02784cb001e041408380ed023e0404152855b09f616d446088bb0eda13640a2805700e6053a080c84f0e1e1cd43b9804b0506089418580e10dee1b7c026826b0d0a013c082807f02aa2284333828905161b0c11b822f0eda06144418580809b038437b853f009a047c153404d8a7e012c112884f05061c3c39a877302aa228433380e10dee0c2c36f810702020c8418e804f009a01fc34282a1107e0a2c0c2814d0d86060411b83fd0eda105c2c0c58103391fbe3f7853a8a7f012c112884f05061c3c39a877302aa038437b830b0ab2156c27c84fb0a7e16d4460861f1156047c09881070eb20104027885f107a1a143b5876108c6070a455c04b01c21bdc36f88ab05161b0c11b88ae9157155c28185510096089442782830e1e1cd43b9830b0dbe22ac342804f0f520412460c04b117b093c11a8864907b012c427828300ea1c843878735061611bc165883d07fa136420b84b10ed922ae025884f05061c3c39a877301c21bdc03a8721061622f43b0846f0596132c1fe8417096a22aa45ec55b09f616d42ac84f90b3205544508667117a1dac45fc425112d22f6025884f05061c3c39a8773104e135c3b688bb910612c245bc463084a22d62ac84f90b320fca427c04b0442213a457c76d11061e22427c0e10dee1b7c32180750e42012c45788470eda0e0445a8759116e187c04882370d860a2c445855b09f61484255884f026d22e627e853a916f093c02548b580ea1c8402584d9097608dc22188b38d8622c625587669107228433380750e421c3c39a830b082e10a43b0846f1105217e2358868908f228433380e10dee1b7c136807500961c3c39a830b061a17dc399885f0ec210a4423876b08d621a425887590b6a0eb409588a709f607d40f3855b0b220a8c1ee828f0686014c2bc85bf0a11) (ReplayFast.packedGroup 6 0x1d64093804b0e8608dc12684b70d86199c105828b0e420a8c421889881fb16dc29040e180961d0c03a80a70c3e02b4321804d098212f436f80510106089407e8721104616d42de85b70ac6156c29380e10cce214444c8125014b02943ac40e1848a08cc07040fd80961d0c02684bf0e1e1cd418588530395038637b86c30516222a052c4e10ded01d602587430e1e1cd418586a503720b2439081670eda01d416a80510ec21b7c041804d098212f405284b101c220dc2d980af04d213e437b854703fe0872052c04b0e86059c3b686df01060294321827101f9059e02684d70ed613643ac84db0dee1b7c3878735061614a40dc831d00961d0c16a8083098212f42fc821b0a8a151c28184f90aa215640ef861f014a026c321800f070607940f981f70d0a199c0b381ce83bf04c41cc82a68373013439a870f00961d0c3c08361037212dc3b641b98e6a1c3c02887610dbe020c02684c1097a0c2c07e827104d2190c37b81ff09be1dac210888d043903f639a870f00961d0c3c0830b106e01d424f872110a61d3a028c04d097a1cd4387804b0e861e0418586df0bf21e7c169879d0806105c1b384b301061db402886a501c220d443740e18106027c3218271106d014605087a2809b1cd4387804b0e861e040288759009a1d840fd879c809b01443ac87350e1e012c3a18781009a0d8c3d881de809b1c3c39a804b0e8603f43e9804d00a21d640708781061617e40dc820b06c2028c16a831301f602bc1f2807b02260f3c1b782ef04061db425d82ad088a10240a18257113608ba101c04b0e86020c0dc820b0e6a1c3c185804d0e421a9436f887700ea20da0dcc0510eb2012c0fd874281fb1c3c39a830b00a21d6402587430f02080a026c7350e1e012c3a1878106161b7c02682670fa611d418d868506ce09cc0568642809b01443ac80e10e6a1c3c02587430f020c2c2fc804d0ed611ac1a4886904f60a0c14080fd06c20d8c051814305aa0284113805700e6003c0dc8499092a054c203848481fb012c3a180510eb21c3c39a830b009a1dac235886901fa077a026c0510eb21cd4387804b0e861e04185804d0fa6080e18d836103f70e240efc1df0ed904ee2808526809b01443ac804d00961d0c13d82810dee1a140f980fd0eda10843c440fd84461ec2028c0510eda080c33380fd049a1a9207ec0510eda080c33380fd08a21d84222876708ae1dac22c87210672038430f813b009a1cd4387804b0e861e0418586df10ee08243e9824b057a083c1b183770e9e0b9c179856709f207ea107c24104a2083c36186f70a8e0a2c27c85590545092e387873500961d0c028876d0406199c07e84450ece1e041b0837709521d3a10bc50b00a5082639a870f00961d0c3c0830b08ba11d418d868506ce058c04187f907e5080e09d80510eda038430f804d0e6a1c3c02587430f020c2c36f820308d611bc23a831b0ed61d84342836106ce05741c680830e4221c401d86f704921a9443b8206840704ec028876d01c2187c026804b0e861c3c39a830b0dbe1f4c133820305920b4c39087610076082410b86a504f60a0437b868503da05740d1853909f6156c14f828b046e1b0a10bc0830e1e1cd402587430fa6099c070861f0f020c2c36f8161011e07ec32184f910f60a1429b86f709fe1a12101c70f0e6a012c3a187d300a21db4070861f009a1e041b08367071a1c8401d8202841300ec13382070d4a09ec14182810dee190c34281ed113205743d081a2840f058410b879701a9080e04182670446035435281bd8a4a1f7410d413b80a21db402587430e1e1cd4185841709760e3439080fd0cce10ac3b0846f0f3503f6028876d00961d0c25d83770e9e090409d40f186261262028c7350e1e012c3a18781061603c43b080fd0d4a06f420b84290842109c333876b0e4211ac41382c9068e0a0c1408367064621cc24c820900a106f607e86a50e6a1c3c02587430f020c2c36f81bd06ce02b432182030fa6209c23a876b0d0a09cc42b81f3114d080e387804b0e8603f435287350f0206f41118366837b03f435280f10ec2013402587430e1e1cd418586df057a0b2418d83130e421f4c133827b05060a0437b86430d0a229c3f1882303ca07cc33385b30b6a1dac27c84fb093216642ad81bc81fb03c43b080e10c3e1cd4387804b0e861e0418586df10ee03f4164831b0e4201d4125808303f613e42d9882281fb084c07887610e6a1c3c02587430f020c2c1b380830496105c2148421084e199c3b5872108d6209c1a383230406126407e8207050d092e36f870f0e6a0c2c43b883681e31cd4387804b0e861e04185846f05a60ff43e983670806105c1338083044e20dc35240e18e6a1c3c02587430f020c2c07886f704a61db4125876105a60382125c70f0e6a0c2c025874301e21bdc144868504b21c84129876d0f0201d436f824b0d4a21dc0b1825a81c303841b0428988ea1fda12dc2190a9613f42ce849f07ea1d3c15e837906c103c636f824b0d4a013402587430536096c33383150ec2058414488290eda151c1c8824309f212ec3618559102e12ac0fb80f0862b092c39a870f00961d0c3c0830b0bf211bc16987d306ce100c052809b106a0a1a144c24b0d4a0964390825b0cce1b7c0b088290a8e13e42d9881c84b709543b686df0e1e1cd4185824b0d4a)))) (q (q (ReplayFast.packedGroup 6 0x136415281310f351e861c0883b045a1faa3cfc2370d211e6e11b869a8d8707dc26c86b90d8604c414882a50ab6157c07e85010b26128c1aa86bd0d5e1e6c3cec4a50d6d1e6e22184d705d617b620585ed08211e0615e83f48ef30bac41d840b0bdb0784241428f8c0a180c3bc8781051e184c1a2c4a50099035e06b8410851f0a3c11e8606851f1e04147861b0bda185c21088290a961e0c3cd84bb082e11541a2860a8f370e04385860a8f2b13d41d383ab04b517b623284490e1e132c02683ff07fa0a4401185ed007e0714078428f84d21e040fb828f084220a40a0855905420a4430f44c788ba131a147c28f0f131864251861e898f11e4244428f83ee09a430685c90c121ef421b837d07021854305843106721dcc2ae854b05420a9c41481fb051a0a3c099815702be131a3c0c4db09ae181c30f861b04d20a440fb82a10bda15640a084a3105218640aa84210eff10dc3e347798c0608dc3004775897a0ff23b9c4fb09fa1234245845d08f20ff4205841f857a0b941794189812e08742a588b90076107c04b821d0a9a152c42484ff117204bc01d843110f2067c17b812303120ada387c38111011c2e21583448b53001c2d4470780760342382c27d0b551c0e39884cb08d61662380c27d0fa1166600385988b6f1cc42db46fd88ba132a37cc7310d0609f42dbc5d10b6d1b861e283c90f7104be01c812f01a91ab601d843103451a3e398822910b20034054404383de010c0e146718eaa158c3a945478ba2151a328c097104a210410e82670cea0584265867d08de144e00385128a3b002c28e462f8d2a132c2358623801a002c00385288bff003400580070a7117e62e88475001a002c29445f7899611d437385d1001a042a054c0a9013a14f22f8c1410ab2203c15045ab8d9e16aa2f6c2690bfe16fc2ac81410f2517ae22185e9870212ea2f2c03b03ee10c43ca45e389f6148a2d5c5d10b55178625381de89f30b9401d842b09f117462658475000d173e280859306a9172e09883548a27002c006851286ab00ec218833910f20be41aa83dc8b8f07b41358811054117060aa87788b7f07b44304327824e0eb419385868b6f132c23a85988b6b1fac38f45b1894e1b7a2d5c4cb08ea16a6006800b0bb90c1e18383d68b4700ec17b4547899611d40068546878f09cc04881ed024a0a9c2ad855f01fa164c06a803b0d5e0e4c1c086b90d6e0eb41e383d68173062405c43c7878e012a2cec2490d511666006800b0a79061e26d87da8173061c05c459582ba0fca2c6c15d04051606253804c8af7092434445118122136c26c84d70dc61bb437983ad024e2264193c33901fa02ea15bc3270a220ada2bbc4bb1102105c22a86bb0d7e057444b4573888618f22b5c56b0c4609ac314456d886e10041ff831b007d15ae13682790cd915a601d82a7108603522b1c4d7067710f425d406b80860cec035455582ba068a2a9c1af04c1154631081610c75151e00585268217002c29c4069821601a2007c5f1001d14fe2f5853e8a7b17d429e453b8bb214ea29cc5df0a7114a62ea85288a4f17a437e45258bde149a290c5cb0a4914762f685208a3317e428e45158b9e1462289c5d10a290c2e2f1851285df179418542bb80660aea176c32f05d90ba619782ee856f0c9c15b82e886171784185400d801a0c2a003c0070615002e005830a801f1c1c007453f8e02003a29ec70b001d14ee356800e8a731b8400745298d1e003a293c705001d1496317800e8a431c0c007451d8e1e003a28cc651001d1456338800e8a271be400742bb8576003a184c309001d0ae615c800e89eb155427a450f8aaa1472286c58d0af500062d180008a1716c428c45098b8215ca276c5c109d9014e2df80528a07158c29e45018b6e15a203cc59500f101ae2ca806a89ff16542b644fd8b5616a227dc5ab0ad501e628a807880d7144c03540538a12014a279c50d00a50006279800089eb13d40004069864a01a218fc35f063d13ae21888868173009c05c442d886221c20e5c42d0395106615c84ea807b009401e40a38762028a1a1c3810fd5063620c83f2805300a40c64341864a0d0a174c02b05d10b7619283408183009c06040638662018a01fc2b905b900b6016803e819700bc0654195806206521e6c33107990b6e15c82da85bf0ae416f42e185720b82241c33309050bb615d82ec890b0ccc24242ef85760bba009c02d002504661988118880f101c02944ed89da000227cc2c305e913c62e3855089d3040c03e8106898f022c27844218bfa058430b441382c21d72203c5a30a1d0f3e24d88548733058433e43838daa1b7c1e386d2863f0e0c18f42e385720b8a1cac21d014e06721c8c333065e104a18fc31f09310e3e24d885c8717058c0ad865e87070ae415d82fa86bf0ccc1968496862b112c1fe4307816a0f0c1b642e78b7e13a400040d98872102a009c06f0026036401f429f843615941ac428b86c61d0a144c1bb0391096e2bb83068497025c0de420f82c210940d1420b81a6082642182a68407106c298845307e507fe26c804c837b06f406a41fb84d2086a0efc04b0e85072e19c84b10faa16d205dc59107b902e605d80b909e106e60b0821c82cf0ce417c40e1826a029e3ec853a80eb020c02580750e8602b405386430c3e03843b686df009a136c37b826d09b2) (ReplayFast.packedGroup 6 0x18ec2a88455026a0d443184633812e112422784710db61c74265826900760a1431981bc8cf3025c33c883f024a14842658267050a01342a88629052204d43e582a08cf3112423886db09960c141428633824a18fa288c10b012e14443f481e503da18cc33683990cfa07ec2a584bb0f061c2c33983810cf21f46252804a8c67144404b8633104609dc3e886cf0db61b5c2368161093204d42a685a910920d1c43c86ca8fa309dc04b81fb028215643e882a2904714842658267050a01342a88629052205c409a4633824a148426582850ff218fc3198499069220ba290c52108da11d439685d10016003400747e98216144404b883f026204943f486d70c521b540b08823097620141c981350d96152c01d842b1172068a1ccc15b07311486142846d0c7d144628881e503da20dc23884cb04ce0ffc1fe8155026a05042ac85210d9e1b6c07885a8906f1a0433a846509320ff418985128a4311c42658285009a0ffc148817b02da0a8c44585210ff218fc319800b06921262288c0970a2204943f486db0c52119441188050cda0ff40ad82bd101b04d42b4c54d0f1a224a07ac10b012e07dc07a84170ad220fc0988125101a176c36b862902c2208c402866d026a118c2a581411172150c3c184fd0ab2070c41c848d05420c440344569882e07dc04b844f101a1b2c01d88370b56208c1338629024a15a207ac1f70216025c41e883f0262049440686d50dae18a40b08823097620143368393026a118c365854b0f0603d241fc3050aee1b5c2d5816104ce1fc241ec1f70216025c2888131024a203436a862909760e4c365803b0862208c41bc8050cda056c09a8835814e068a411c2850b5520360fb87e9812e07ec13481410ab2208a288c3050aee16ac23882670a0a1fc2182c1fb04d21fa2085c09709b6136426b810b0ed61b6c3798755056b0a440fd8269026205c63e582a28217136c04b82b502e21aa4362810b082e0c143778161043a152c3c183f505861b8c2218834860b136c0b8843710690326064836e8217136c18281f10cde05c404b810b0dde0584212821d0a961e0c1fa82c30f36136c371817107021ec441a4305896a05c426d80970a221bbc0b08425043a152c45c878309fa083c1fa803500760af4371879b07020c0418282eb066a2034378451182e2136c288879b894a1baa085c18709b6042c3cd82670c5620942b2c56511451e6e142810a8a2305c426d80970f361444337826f049600ec37187a1106b128c3784511830e136c04b810b04ce0a14412862b0a9a14441d683439092164c1c08307860e033a085c47109b61b9c1a1862b0a220ff41ff8023059605b4085479b82e2061c26d81270c561e6c10d884104ce0d0c337479b8a96128c37887a10dc613a621883390ee50d0e373847107fa0ffc011816d0a72002c02784e8856b136404b81f7056a1b5436f834309d7129436943c78262099c142879a868704c40fb809706860f1c36b816109d61b2c408c4430d87128c36c43c7882e113c21b86cb0db211f42e74343812e07dc098857706860f1c36b4577900a19b40ad87f0852b0a5414b84f28687025c0fb81310aee00d40b084eb0d960e04212821d0a9a152c424878309fa04dc1fa80b5057a0d0c18286d9066a20322bbc845041d0f1e367847107fa0ffc2d48155059613ac36542b583f609a40a0855905420a9c14882b480cb178414786c30aee0f1c3448687106a1a8403287d28fef106c1f947e3912a14da032c62f04ce019420b845508921a4434e803b102219a414286250fee188c34d83490fc50196317826709760df41c0869b0d2204c401d80650d3a10ac3fb8625050a19a4408c1ed02ba1e1c40847f781220eb441b858680cb0a6c31782670d261a342e98465009a0ff41ff862305220c3418982a3092212642ab8479038a076c27885c509aa19a4106826107920f1403281af03661ee21e3c7f7051e08dc1e348378a3e1df444443c78d4e1afc40b826705020a0c335862703da0f1a40bc4cb0b3b11ac3ee45778d8617842bb859d102e20d611e868a902f15dc3fbc2370b3b167434345778fb60a3c2bb87f7102d209e23786238d2a188a411c7d10541205e02682370f451fde0fb87f704ce08dc408855b0a021a9414884a30d3e17ac348803b0862172c34d837d07d61ef419a869d05860be2408c2a105221a92407c4a300951fe609881250c711fde0fb84cb08ba013414882370bf219a42df84a30aba1a7c27e85eb0d2210c42e5848d0d360cd43f1c37d07d517e634a85f9099515de3438577068a1ada2bbc1f70fc6099c14082830cd6189c1e3c3c7024a024415385590ab61f5c07e857710f21aba3f1c4cb08ba013414887dd08ea11bc33586bb0b7e057425185590d7a1f5c2f580f50d5d1f76359800d000e002c29d45cb83ee04c42e582a48d87178426b86c30d7e08dc35046c38bc21b0c3edc6a70fb308dc344479b854e18a42ac877d1145173e19c848b0b5e169c2d6813b0b9d1b0e26d85e10d861aa411b87c2819303241e6836a8d870a3c361879b046e1f4a3eac43707fd1f4e35287a3894a1a623cdc79b046e1e8a3e8c29100951e8e352879f89461a7a3cdc1f709b21e6c3d185cb0f3e1f1622187c48f471e8c14882370d49172e2af85930ab6140407e85ca8f8b0e043d8c2eb045b1044116836e8f47)) (q (ReplayFast.packedGroup 6 0x1c7c032875f084a118c0ae848d038601041fb40798dba011c3988599009a1b0426585b708ba11bc341875f00f205742128291116a16fa023c6c1008e01e611886f480cb0b2c21c83fc80ab105c21883fd05961c7a023c6c10dba1cc430e874100aa1da426e87570eda0a44032868303da01e42ac855b0abe14b407e88630a02164c252874d008e190414184bd0b3201fc3af815d013a042c0c880b7082e10fc0d1803b0e3d02de07f841109f21c7a04ec0a90452041c00d818080ff17d403f843508960ba41cf80c880ff0ffc1fe816f063a02a4083404784d604c404883ad0b0e04dc09780f701f20f7407280e7008e0d04060850f0af9019609886dd0e6211b42cc80650c8209b404883ad111615642af852d0efa164c036c0f906ba0f74020c041057a0cd4191406585021cc42cc804f020e040c11280a9013a01fc07781dd022e054411740558d821b74032875f084a0154341807908c6057445a405580ca1d7c21281f7090e187414d86dd0e820a0402a864104da049404882a70aae156c2e280fd10c621e438f804b097a139c148810b00da02dc20a847909aa12941e1874d06f60daa036c185032606440ce81bb02aa071c0e6806d042103fe20880b785d6017e252874c80ab121c14d82810e6212f42cc804f020e040c112809d01de1a3c02f805504210196243861d05361b743a080650d0601e42ad80fd016e05540bc81af05061904092809110f21c7c21c80fe835f105c30e81f70ab6140443180fd090e1cc43a08229010612f402584030b32128c15e82cb0eca1c7c01d82f5034203441728185016a08bc20a81e3090505e63a0861d016e05540bc40ff81fe1d920bcc4bd07fd02de0fb80790ab6218c356871f016e10e440787648217128c3b240ff89461db205bc1f700f2156c43186ad0e3e1cc425e83fd0596166203cc5bf00d30a443b640658e620a040bc84710452100c2cc8021063a07340e781d703760844004805501de040c05840458bc2011436886110d6a08dc34b80b700ca08f437440658da21a5c308826900d21cfc03c873b00ca058407ac7cb0431019607a867700ca16fa07ac7230a8e0a1431a804d01c70a44445407985361b44391844908ca132c02683ff07fa0a4401180790cee0a1c0bf85c70012003407180b3063a03fa03cc0230e4607140b684990a4e0c4c00540698d2e09a42f381f701ea19dc0ad80790e76109423187930a96050445c85430f0613f42ac81c307ee123415382a1062204c4092806880f307dc07a867702b601e435687130e1e0d1439b407984d201e207ac7230a8e0a1431a808f024a0c12078c4a30e7902de26d84d909ae1ba439c87430e7e09a40fb813109460a9c39e8559028202dc0aa815b02c219dc3bf873a816f20a4374407991721574150806585220132022c5e1051e019408580f5016e1444022807901e2056c1cc84490d0103c620b809701e21b6c22a84490d961b5c16187e081e303c422a85f681e319442a580f10f0618cc385819b847a1aea078c4490bed01e6362866f0de621040ad84550892152c37187e90ddd01162888097042619e40d7815b026a15342a5878d0f0603c40d9823d0d56175c35886a70d7e1aec40b870b04fe19cc31383a9008a117402183f30836066c35e85630726081c09386b8808b08f440b85ff055622a2021c15b026a152c2a1854d0086070c0df8047008a01e20d9c15b026a152c3c186ef0e1612ec3398381068a1baa024c1c3037e01240d985710a0d03c62b4823d0d7e205c23283fd0bfe0aac07845698de61194265828707fe0ff42ff8023063a0c4c0bf8491093200240ed820d0166015407780fe8a23025c28885690f361bbc379816108aa0874371854b0fd31e0c385479b8e0217de11e86be8ad31124238813d0de502de14780f50ad21fa41478097021603d42b480b7073208742a5878311721e6c1cc84170bee08f433588970d750ea61d48358904708f435e45f78bee1bba05bc10b0ad202dc3f4c1f10cf102de05b815b0cf102de3cd8437089e105c04b80b70d961b64356853710c605042d3821f04ce1e9a05bc651016e152a3d3c4cb08ba1e9c026479b8cf2056c0f881af026a152c45c86ad0ce6013425d83810f3a08f43cd41af8cf209bc40a823d0d8902de45c86ad0ce501e604b81b1035e06cc2ba825b09de13dc07380b700f119e6337823d0cd519ce3718633847a1aba2ffc7dd047a177e37385fe8ad3042c28885df0ad2099c142827d0dce1bbc3158161104a15342a5878d0f06228c376870b0dc60e4c40485fe8bef083c01d86e308861bc4251804c8bbf025c227843708e2132c09e8267050a177c31586e30de20ba401d8327104a1bb42a688490952034437580b506fa0dba288c5110ad2099c142827d0dde18ac0b084bb104a15342a5878d0f061c2c371839311461bb22b4c4cb0bee11d411e87dc8a2311c4265826707fa0af414ec569104903d6085809701ea144414e88050c660e6409a854b0f0619e40f686810cfa115438586728cf3201404b8633073204d40a085590a9622e420b81a3054200ec02582910db611543654633882e112422786db0d021c740fd81ed02b600ec41a429d812e19e4319829d104609dc02681710db61b5c22a81610d96148609a879710f105c60fd829102e10a7620b8125053a148426582850c7e) (q (ReplayFast.packedGroup 6 0x4ec44c4395826207dc01d83390862035429180fd09fa156c2c8848b054a134c1ed435d8d960d3e1c984ba868f13640f543458d9e0afc43585a885af1b3c16b432988ca10641fe432588fa1b7a104c4d906460a0c31482810cda09ec3628267110a1b2c1278605041209343254209824a07b410481d486471b3c15f83158b520edc265431183ee1ab2183c37706d60dbc08d83cc857f1b3c15f43058f0e0a9a16ec2d30b510b5e1dd85a8857f11bc2d442af889a1f9a155c4fd0ab90aa61bb836a851f138c25d843d08aa0ba2146c1610fe9096e0b08394849705843f04217843a1534108c8490b260c1a103c36106c6008416f41fd87620d241f5408d806e023406a41ef82ba07c4231820283c31b2c22186d8832b104420581e1032907ae1be84ba83bb150406841d789c60d2c1c983ea83ab0244092887883a7139444241c7818e1faa0e2c4fb0b09070e0fb87a4837f0bac06441b38d22110c34f41af8e2e0bac3a2410f8106223a084c109021e0f5a0c0c0c101a505e621c83fe8293068c0a481a0805300a40d0406588c2117c1f7825b09ea02241ad40118022019424d874282e30a440fb8269054104d624d804c825b04d4096413783de068a007c46d08ea003a09ac46508de003e396800d000e003a096c75d0e5211ac00680070a3902f623680bc82471a04232867c8243099c13e813502b619b208bc4710805042e13687aa801f002c0074103852216fa07fc03b033d03e61d383d6804b009c01280d281b3126c02540bd88e21d72059c1e9091612340ea83ef03390276192832907b501f617580d880db10e43bc406580ca012a033c4df0ed5019624d80108083025c0fd4011808200443324055894e192201ec657007900460088649094e199a023c097008709a40b840118c96004411b8646802319642fe823d0c9a010c0088662808b0b0c44940118cb217f404b80450022194c0fd854d0f1a0d6c15e82c30cbe112423283fc807b001c006800b0a29004604b81fb028215642a6878d109209a432a82f108aa12ec1c083930cb61974098813706b60c1412582a3017a0044033828d0079010e04b823d0c9a011432785cd0caa011c32980430cba01541f383c30cce025c0fd81410ab215343c685450b8a13c4134829102e20a8426a8263024204b40f5829f08f60e8410b835b057e142202ac37d0cb612943334047812e08f43268045008e12ec22186610946199a021c09704d2010a023c3810fa2196a022c26909b21974021c07d0ccd01062f080450dba01043b680430ed20154351861d0e82025c03681e50e06099c10d81410ab2011c37a829103da222c34182850c81011e04b826704361da439887010d06056c023875700ca1d7c23285990692126421a810a80db010c3b480550d4618743a080970e06099c10d81410ab201b437a8291054101b630e8741012e099c10d854b11721da42fa87310e021a0c0ad80470eae01943af84650b320d2403c83e907d61c7c1ce803b0796068c0fe8417093101962a587830ed21c2c38f834b07d60dec02f404784fe190404b82670aca086a021c61d0e821a8c04b8043008e1bd2021c76d00aa18743a0804300da1a8c04b809d04ce09f410d86830a96056c45c86ad0e3e02cc3af80690e621664032810a8167086c2a5878302b622fa04ec6a30996117404b87310b6e1a0c328859902b609bc2a5830d08de22e42a184fd0ebe083c35681bf084a00e40d887a7091a027416e850d0a69010e02a804300db07c437c40438e821874351809700da0154265845d0e82187424386a3012e1cbc2f987090b6e01a434186510ebe206c23b826f0a9a152c212830d10921e3445c8543034604bc08b80370086012202ac61d0e821a8c04b80550ed2137c26e86f50eae0ad43b6407d826205c202ac6a30c3a1d0404b80470dea13843ab805500db099c13f821b0c8215341d6878d06b101563a0861d0d821a8c04b80470dea13843ab876d0e6212f42cc80f9024608742a6852f0f1a164c02a81e503e21a0c03e864104e2049c1d6806c80fb2164027817b02da041c081807d0a7901563a0861d0d46048c02a8097016603fa091c15502b6100c341831d055e073a07fc21d072a15340c2884901fd02ce30e87410d46025c093864102460554201831d05ae041c081807d0165048e10e854b094622e43b286ad00ca1c7a07cc30d0d46025c39785f30e121d7c40d8425043a15342a588490f1a164c3c1812f07ea045c0bc82bd04b603e40f881e911461a0c37084f70c82013c0918323066a0f6a07cc21d0a9a2124097854b09fa15142e28395030a03e407fc0cf016a03fa0bcc45f07e5045e1d3835881ff0aa411740f9824613dc0e9847f01ef122c1e984d4816f11ec22f8488813b08742a584fd09120e540ea802880d31cc42378598808f09a40fb81fb0282156403482a080831b74398861d0e82011c02087690e06099c13d828105061bd4341864103da049404882a70aae15642ad85c50efa03f443188790e3e0134262859905220d1c03c875f02ba02740ce8185021610fc07f409d882e106c24884990eca11e4240820d09aa0f0c1a7807f91461d5a03cc2cb0629010602386dd0e6218743a0804d0b3201e4133827b05020a0c26286f50d0619040fb829109460494048888b0eca15642ad855d0f9a1f5c07e84fd10f2) (ReplayFast.packedGroup 6 0x724302813103721b6c36784a30db210f42b183250dae119419480db0faa0ff415e83430d960d1416e86d0868b025c2904343871a0d143684325864a1b2c2f584ea864b06e436d8563039218140c586d106ee13aa191c44907fa0c4c24c849103b6121218bc4550bd10c560b087f685af160435341c983721b6c1f386d90ac60e1412181c90da50826208814d0329067e06786c504ce09dc40286290412067a16ac7ad054906e60dc82c58c96090412d42bf867210c4245428d8f96086a0dcc1b904b716c4353424b871a0402104c6cf08ea16a20f7c5ab0cd906e606786c503ee02fc36a81b9082e109420e8431046e12ec36b86d90d961a2412180db071a18143688131012e1fc42bb826704ee11c40cf862883c31df41ac41b98372078422e80cf0d8a07dc05f86d5026207bc2d785a70b5a158409d85010b260a9c13382d70996067c36883a50c520d541eb80910d960d0c1c141ef819e1b1405f86d5026207840fb81ef04ce0a9c2ac855b0aba0504431850104121b5c125823709761a2412d86cb071a1b443c983c70cd9096e19c803b09161dcc0d082f7080a1b62125c44f086e1b2c36c83390076122c0d0840505ed082613384630cda0a0414286890c520584047821e83df033c36280bf0daa04c40f0845d03ee0b5c265819f0da2012c31483c101220c9c18c86cb102208dc1fe8689051a1b5a0f0c0cf0d8a07dc05f86d503c208dc25d86890486181409881ef0d9617a41c686d1012e15dc1e385ab074a0d642c1859107060f5a0f0c1b9019e1b140fb80bf0daa07bc365844f08861b5c36c81e10b4a1f5c1f981610fb107be09881f7067200ec24685af0ac204ec28182a701aa0c4411b82150d11078619284888373090c30240cf819e07843694121843e1e5c44c40cf819e094c30240cf8242033a0cfc6cf033e132a090c121047a1a9a090c1210af5067e1df85a882430484041808f012e18a4368818986ee1ff2090c121017e1b540c484ab0db1062620b86c70d9a10dc21e84430dae1b6c36581b902c20ce401d854d0a96212427f88b901a204bc17c819f058a02e2090c4db017e1b5436785db047a1a9c124868902421b6425d825304a2181432581e10da60e041bb86cb0da2025c0c586d701b608740c4854d0db62124194858704fe18a20f0c23d039312b435341bb81b61b5a090c23d07a5045626d84ba81b705540ad87d508e219b2067c2510c9502fe06d86d1019e136436785a9076e1c1433680bf09960c8c23586d70db6094c1288249047a181432586890d4e07bc36c818b0d960e4c08040bf8d9e16a406d86d1019e09ec344827f0c52026426c83b70e0a19b41298251047a0ab4302864b0d4e04840ad854d0a96212445c811506fa0e4c36986cb017e1c1a08ac3eb10120d2436586db03e21ab206dc0cf09b21b3c1c483b301b616a418a82ad0145033e26c8115019e1b441c484ba819f045426c84bb072e0e4c30286cb03761a9c12082370c961a2406786d7031710ac0e440cf822a13640dd86a7046e1a24120864b09760e4c36583970c0a033c3628465064611c436d82670cda07cc3c9815b03150726161824a8377045426c81eb095a1b4a0c5c0a70d59045606782bf019e117436286d703761b440e4826703c20a0414286890c5202640c5864b02c2087c3c28114831711140c586d883c3072413381bb0da21b5c067845d0d8a19b40f085a10a9e1e44344824d0506093c11b864b0c521814353815d03da0244092820306ba1b620f0c66d082e20e416186cb08b2165432541c9839206ec36886d70972105c067845d0d8a136436785ab0cda012c2d4846b062e1b6c1f581f3023e08242ac855d0fae13f441c87a705860782104c2a7054a09d414987da83931b3c1d841bb8972033c1d980db8d9e0d8418d85a8819f13643678209062a033c368838907660d8c1b084bb0b52088c16a831d0626028c06d80fb028602bc143805700e600240dd81c90352060a067c4d9062a082436b86c5019e096c344824d05020a0c12782370c9619b431486050d4e05740f68091024a0d7436c81ef0a621b6c29b84550fae1c2c365435d888610f4365842d0db5096e20b84d9062a099c0c586d90886111421e86cb0c961b6c161816103ee092c30282430d4e17c410c424b812e092a0c5c18b0c9609041e9418b882e099c0b0818b0db611543bd86ca831707dc12d86050486062c353862903de0a14336425b82c2099c04b821f0a961ddc3c1855b07e6118c3368285038618a20c5c24f04861a2435380990316096a067c6d709b20c541ae84d903d61b4c06783e90c09033e16183fb0c520244092835b0b1204ec0ea80cf0c9602fc12086a687f7099c14182850d1219b40b1880c862b1b3c18a43b1876e16a21a2c15504ce08844068688841313641a286d10412192c22881eb0fa21b4a1a2c4d907120ecc1a2836107f612ea104c4d90646099c1d886db08920ffc1fe8155057a0824344841b04862034302441b832e095c1f4c39709750ec61d8860509b20e5c3de86d907cf090c1e9c4ab0d4d0ec626c86c50762221436543b1819a0d4c0cb84d90646099c1d8862905060ee414286890cda025c0ad842d023e00421d8c03b086207dc048812503aa10b428f852302aa050445c87d503421b640c588250fb50ea622783fc85af0b5c265439d8b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c1488269041a020c04385570ab6157c0c484f101fa164c131802507ae0e8c00083c90a5603aa029c1310936014c0d280f4861f0ddc2b142fd8d6a0ef431342ab8a9a1ddc2c9855b07ae0a8626882a481eb03d415342978eca1d3438f883b0ebd07d63b2874d0d821d0438f8375037d06063cb821c80a7126c02981a50301079e3a083bd0c81060609882190a9a1ddc2c9855b0f1e134404ec3d7061e0f6a029c1f503ee079c09884a5094e0a8410c854d0eee21242c9855b004a02743c7829709a20a5402983db0a1615e41a088790076021c0c042a1893606920c4c7090dfe18b40c486fa841b0a4410642939126087415e831e80b3111422084e6801f016439887350946129c395800f0d65083613482a283f30834152413384ea1dba030c13303f20a9a007c00f0cae063c2228390801f003c030401380260bf20ddc11f0251069e098818d808e113a0b1c13103ee10c401d81bb0195003e0c68695046e0a84393800f05561c92007c00f034e1b9c0c68695065e0cc4154872302c60e041c287110c1e172c39a8293046e1aca150c32f06620a84392837d06d50a860c68695046e0aaa0d3c18d04921a520c6c32f06620a841b5832f06620a841548723034e1b9c129860f0e6a0e04388818b0e520634251872a85431c9415082ab895a1aca150c1a7047a1b9a0d3c7350946069a106c2ab0915069e25781a704070a4422741a78e56063439484af034a058400781f701ea0a820c6c43703190696134844e801f018439684d700c2003c396832d0666124421e872b034a12a439241a580c212e40b1c32f06620daa096c019039d003e00780618e62016624d8734801f04b40b1845d0e5a003c33a8059087a018411b872b095e1a5418a85a10a9e21042274061887a1cac33a86cf00c21a5413784f680c319d403081ed04921b9a030c6b30b1a19d202cc4d70cea05740cb845d00c201641968333092e0794106823d0d660634101872a82c7003c32b84bd02c61cb40d381a506bd063619783330815058e33a872d09f21cac096816309561aca0b1c6cf07621b9c13584f90e5611740b182330d2a090410c8731031a152a0b1c16304661a521d8c45d065a0ccc1d884170d9e091434a816304de207c1f944f988820e4227bc161103e0c5227ac39306fa0bb2279c73b012e185a276c1db0905104e33184130d4113ae35081f70c8d11ce0b6847310d5139632e81f70ea9134e24384890846197a262c47500191226244842508621c62244c75d08561c72162c241047a090c37682370536097c21b869b058a09a436a42c58d36185425e86c90e72025c1624485812e0d62217c42f09621fbc356418d8f06063223fc18b0d7511de1df87dc88d70a4c14886a6880f101c28d80c088cf057c0ab84ee88ab10ac2aa43558b1216841ad85c107e90cae0b18684858b10e416242b78862173a059c4250165085619582148253065c008406b825201aa0b4c43b02d101c622a8070851f00cc14740db89c6036a03cc46700f100ae01582b6824711941aa40bd817a048a230c4df0e01117e33a851288af1cc42cc42e980660ba2227c0bf0db910b639a8007085911360538218864705f419183fc888f020c3db442d8e6a00340058518883f09a405f438d831e0e3220ec0ab013e14a201ec3bb0079106e1bb8357083e0d821abc37701910bb601982ec838b07141ab440f84fe0efc2654371818e0dc20e4c12b075a0722202c12b0bf50fee23c840e87d3136c26b86f287cf0bac18043d386c60d8405082b8839307241eb43c784f61b7414886f485c7119420c8402836b15d40da84f2835f0dcc3d74017802e0b8a0c1c1af0c2a1ce432e818b0ea105d60018009030505a60ba8169057610421e0c18f088a10421dac1f705410ec626f87be840f0dcc1d9820686430c843dd427384e6098a1cbc66b02b6192212dc08304b50e3622387ce87070ecc1b1836101060af43fd435d874a0d9a1aac43507f90abe0b982ae86470c8c01f434f86ee0d8a1a2c4e503d50c7e0aa840083af0b941b740718726138c1a582fb0606005c016806f00e20c7c0eb434389c607aa044c089012a13b2192c0ad07690b761c6880a85af10940b0819c858b05e41fe8155057a200410f425b857a0d9a10ac47f08f61ee20f0c2a31086034a0e2c1c505f107260f0858e81c30384188417b8436020c1b140db88aa0d3a06bc16d02f61772065c33907b502fe36f80bf05ad01ee1b7836b023601ec06540cf851a1e3a05fc0bf019e1b1406d84d70db6035c25b86df0daa090411b82430c961a2430283950106025c04786d10ffa18a20ddc5970b2215840e482a681af1b7c16e80d70d96036c25a84d70db6107421286d90dae1de410a40d7842a1b2c06d84b7096a1b7c06786c501ae0a4c35381bb0f621b620ddc4a30dbd035e06786c501b6135c36d86cb042a0b140fb86df017e1b5412d82430c0a1e642ad88630d86033c36280db09ae1b6c0fb84b505d606ec06b42dd8c96090416bc4a70d4d085627586de837708dc34482410c9605840dd41c990c603f406a8215034506e62b780830fc9067e25f83628243023c09040db839218140dc86db019e1b1405f86d501b6115c12682410d121a9c0cf804d09760a4c3c78559028212b441286d306ee1b4206dc04d05ae08dc344819f0c96033c36280bf0daa) (ReplayFast.packedGroup 6 0x208c0c48049040a08f4133827d04fe1afc35783970c4e10f41a181210d71081600784db031208f435f86af0d6a10f4194847e838b1d74198871c8313136c2f58049847a1ada016c053094a128c24d86f50eca1d343a08097005a1d5c024868302b608742a6854b0f1a22e43c188a3090a224c32083a5057a09fc0c4875f031a1da426f87028313048c3b481f10d5a01b438f40c1887217b2024c0490936128c3b280530dea084c13e80c102aa206c238840302f2073c00e8321007d030624d80530dea1d0413e8097019a08742a6878d090a0e942db82b1025100b624d80530dea138401680c10d0500b624d80530dea138404b84a50e9a128c3b2815b043a15342a581c50f1a1e0c0f8802d0ed21d7c19681228093126c3a0809700a61bd40f280490eae0624341815b043a07160ad849b00a61bd427084a70d8212943a684a30eca15342a5878d11721e0c016875f03321ab44498769057a048a0ccc75f0e9a1d9438f829706f610e40c881c70a7a01a416883fc805b065c066818b0e3e00b43b4818d88c610942ca418989c2030613e807d8b6e01de1db84568093126c3a0809709461d9402986f5032e0334109844f00921a0c102876900ee12142c4854f043a055440d847108060ffc0bc82bd082e1c7c01d8339038901de13e83a500220acc2db404983ca126c04b84a50e9a128c3b280530dea056c1378841053e15342a583a507560eb41d388490f1a22e42a1812f11260af4024875f02461da427686ad00fa1c7a024c64104fe1c2439782c70092117423184cb09be1da2037c07701d6145c060402d85d60dec21f834b0556115c18182cd06322024037802c830711241a140db86fa110c3d840a78e8a1ae438b875107020b143de40538332014c25284a304be060c3a4875309b207ac0c680db0eb62214224871b0ec6029c0c4815b0c7a19fc14284710995036e25184a50306063402987530e9213640f5841706fa126c0b0821d0a961ddc3c1855b07ea0af41b0873d0316113c0b880da831b020c04b831e8307014c0cb84a5094e128c066818d04ea158c170836105b61ce435c867109ca025c18a875103060584212818b043a1c5c2a58443060222e413243158f4210dc200871702aa029a16dc00f031a1294029827505c20d842b180cd09b207ac2f587bd082e0b6c18a87190eba062431d80a707320a142e884cb098a11d428e40a7843a029c18842db8946126c0b082db01b61c4c04b821d05c71ddc2ad81dc85b7058424d803b03161cfc0fb82da85c3158c02984a509361d143a584d903ee1ef425d8747082e110c0b0871500760b6e0d2828c84eb09d43a284f507120e4c39b871503161d1c21b81230bd909d61be837707021ce438b818b0ea210dc091840107fa1d540aa847101c209d433d418d80a60af40c682db06fa0ddc1c087390e2e025c449818b0b121d442a78437104a087413a81550f8e19ea16dc00f094a1d1427a83890726136439b8715012e224c0c585890e8e153c21b8825043a17b4133815505c5063615e8053094a158c0c687450e9613643de84bb0e8e105c221816107ea1c542298310831b0a6c0cb80cd0426095c2b182bd00a6128c1708097031a19c416d87a10ea2058421287e085b71c5c01d818b08621d4444984370b0a17b427d82e505e906361a9849b09b217ac3de82db06260fac08f818c85c3158c15e8053019a084c170833309b207ac2f587bd082e0d0439f87130e7607dc01d81610fc6083a1a0c1af040e008418d80a3015e03ec2654333894619c439c834f01061b540fd87cb02e10b86029829b0946033400186710e720d3c0c4809f0c71000e063836f038e0db400184d9079607ac3de840905c20b7c11781af0626027c44d814284bf0a6c0cb80cd0426097a197c2c908ad0cb615e8892855710fc1a582fa83bb05c4227419980a6126c1d2819903ba1d5c1d983b90e820cb432041dd874a014c25284a305561d4c3a2837707021ce438b8097090a0a7c0c5858904ea1d442a781dd0cf50aae1d2838906fa0ee439b832d0c6d06660cc83a5076e0ecc1dc84a30936115c26c84bb0556036c0c485730c61036e26c84bb065e1c6c06d8762865f158c221871c855700ec19785630f7a0aac0fb875d0663062c39f42ab8ac61ef415584bb082e0a3413b8830865f1cf431e832d812e09dc14f42ab832e084c2a8818908250a3622681a28333014c0cb84a5094e128c24d80cd0ea61d5c35c8671031218e41de819883bb10dc10e84710a0906663a280c9030612fc3de4189811e09dc14681c282c7025c0ee8484817b1d943a686c1037e1c7a029c189017a0664029815b02c2055409884a309361d943a0875f065a1f2438f816308620ce426884cd03f106260cc818902621294251849b05560c7c04182a08557062402981610262129424d80cd05560c5415042ab82b6055421b87d508020c6c238845e817b06640c4805302b605840aa84a50946126c06681f70556020c1968315063e02f43ea432d8eca1a0c3b4875f08d21fb218fc749069e1cf218ac08309e60d3c3a342ab8262126c150c043089d0666098849b031906260298131074a06241558097090a16242c185610276164406a83d703320a820c4c0530262023c13b818885570e94029815702be126c012844e831306f410d81990555009609884a50936)) (q (ReplayFast.packedGroup 6 0x113c148826903f6010c2a28777024a13c42ad864104c204cc04f81ad0d06204c29e40018936129c00187570d8217cc384802b0cca08e437a8131089e014c1488269041a024c04780870aae15642af84f10282164c13082631052052c01282e700020e842c5852b075e03ac1e4809c814f0d84010836280a708e415a86f4807b020c04787fd0c8100b61dd84568007129c0168003094a1adc1bb86b506fa00f2016c4a3005a00ac053402d800600ac252802d06fa13d41e0865a805b0904001802b094a196c32e837700a5000e01584a5094e128c01686bd0d6e19242228347094e000c01686b5007b1ae40158649093609440d386a8805b00ac25180a7005a00ac01e402d894e1294015802d01ee036c0018241047a19643268097022a0e941dc829f04ee188208ac65309b21ef432f84d3008a0b0c2c485850a9e1e0c41283f104ce1bf207bc02b0482197400180538cb2025c11e80f70c9900f612085630cc5000e00183b3007a129c0158649094a00b412886a900060e941a986b902620bf404782770422153410d403d8482000c015803c8007128c25384a5005600b400186bd0c92111425d84d9094e00ac32482510d520d3c041849b0d7204c41504003894600ac0538115019a128c253802b094a00b41a7805305e2084c09083ed047a0d8426c80028243045401587f3088a10dc32f4115894e1294015802d069e020c120823d0c9a197407bc1310086192a029c0530d7a1abc175807a80a7014c053c2410cc1014e02982410f62194a029c4450886194a016c65b04821ada015c02d093604543b480a70ebe084c40d84a500560d4c3a680530dea129c25180bd01ee079c1d9808f025e1d5a07bc42b09be118402487030d060dcc133827f0f261d5c320854d011e03da08ac213014e126c016881b094a1d340158353094e128c05e811506e61d5c09081e7011e04be0c088988243126c25184a7094a00ac01680bd0e9a04541b987570672065c053848705e2116c01d875f084a084c40d876502420fd415e8367010608742f6854d05ca13fc2d141218b42167c2a784ff043a096c17c411589361294015802d014e1d7c212821310360d4c3a68049074a079c1d9808f02421d5a024c36100920d8a05ec74d0e3e0dd405e83b302130cbc1b040d186ee0d3c1b0804981060af43f0402d8056014c25284a70946042402480d1005a10f42fb40d18dd60c3c37940498946129c25280530056042405380cd042603441788115025e012411e83b30d71012610984a7094a128c084819701a20bc409784d300920d3c1bb836100420b7c18d823d0d761ae40b0813d102a0e0a097c6a90dd61bb41bb84d907660d84001c0030681045625384a500a600ac251810901a200ec053835307a20ce408a812f02c6061c18382fd05ca023c44c85e30b45061e11e811482c700ac252849b077a18dc227808f024e09c40de412f832e0bc4269804906ee0d3c1b0808300420af416f82f9063615bc2a7821d027a0e62024c4a5094e0122016c02d0091045625384a5032e014c01584a30212034419c83d105e2029c26986a90dd61bbc1bb8161022a0e941de862b011e04860938216822b106c0dc834e81a319cc06884d90495042635e823d0de10346339824b09b61aa437586e306ee06fa055c3750ee1029e24d844f094a029c3a6802b06a6129c25180ab0766079c3ab808f04e2086c2a6884911321c7c1ba80bc8157126c05384a50e9a128c3b2802b02121da4068875706e602ac1b041098156048a068c3d10936113c25180a70eca00ac068841708721c7c01d81150d06056c1378108822b11c422b82d308e60d9c2018083003e055429e821d013e153432080f790922262068c49b089e128c053802b06a6129425381f5007610c407b80d10d06056c084c1f1051903de137868301a311c41fe80ab85a6115a053c02b00a6129425384a3014e1bc435486eb086e0ddc11682eb014e014c01584a50dd60ddc05584a30de21ef424383e88157029c02984a30de200ac25286eb06ee1ef426c800f00a6029c37986e3007600ac25186f1094e1aa425286eb086e0ddc11682e50f7a1bb419c85a30ade140409d859101a20db41e180cb07aa049c1d2862b069e0d8404f80ab05a6003429c40d1816a0344041819e814f00ac25284a7094608f435e86b7086e00b61bb81148057129c251802d030e208c0c3802d094e00ac11e86b48057061c016802b094e12940c4402b81ee00b421b80a70242061c24385ed05ca136c090802d012e061c02984a7047a19cc01d8431064e00ac17b8627074a15bc2a7827f0996086c2388814814f00b407b8437030e048424384a5094e029c2f682ed068a129c0168187047a1ae2053c3ed05e2074c05340f7830e00b425284a70312061c01684a701ee062c31940f7830e00b4253819a80570ce401d8097094a128c24281630afe16242c285830b8a04ec27d84fd0b2204bc43c82f707aa042401584d1099a07a407b4187824200b402984a5094e128c37886a90dd61ba40c386ef03161f143714187886e0814376818703d5081621b86e9012e121c3d086e30bda00ec17282f70ade159c2a7877d05250486007802d00a6129425181210de21bac37486f3087a08141c086e303161bbc1f4812306520af4133829c840b158c37941218946129c252802d032e) (q (ReplayFast.packedGroup 6 0x1d0c38585a10a9e030a04cc0530131030e41486de813300040278063070a00f425d4053894e192402984a70d72018c20b8437087a110c35d86bf0d5e05840fb80bd0186022e38585a10ac205c405f40538132129c3248001009e018c1c284bb09ae018c25386b90d7e07dc02986bb02c210943e786af067202f406182c30e16167c2cd84ff0b4e0bcc04582be81871ad417e80d0817b09dc09580f480a7129c35f80630d7220ec35784310672014a04cc4a70c92061405e8417086e10f435d86bf02c207dc04c819c817b00040278063070a12ec26b8185094e192435f81f7017a129c35c86bf030a030c35783390c9210c4029c053017d030e32486bf03ee018c03680bd8d76058416b80998a6e050441480be80c70804253879c809f187c2538602805700040158241047e1872022c44508b20ba2015c0450dea199401580010c3a1db4252874d06fe030c25187650456084c0d2804f0ebe206c10c854b0f06018c3a0870b0b69018e3b684a50e9a128c024842b0179013e000861d094a1d341bf84a30eca17d41f6804f033201843b482f109ba119409184350fda008c01f83b7069212641f583e50922076c031404f80021874252874d06fe0694030874101b6056c34181dd0ab2050410d80830132190409f83b9050a041c027845681b70b8c10c4061876601660908360805701143ab876d094a1d3437a866500021874109805900c20694015875f103608642a5878301ba000430e84a50e9a030c25187650fd61c7c21583f5057a0b0c3a0836106ca079c041844f0256010a015c4a30eca1194091843507fe00ac0aa82190eee156c0a5864102560834227406180c21992045c2e507f501863b481f70eda1d5c252874d000218742f987090e5e069404587c106f21c7c3a0833900c1022e0d2876903ee1db43ab84a50e9a128c3b280010c3a17cc384872f10561c7c19c80db0e82018603084fd057e1334267847b076a15642af81410b26086410d83d502be055c045879481b71c7c19c81a500021874252874d01860d4c1b6844f07860a440b885570ab2157c27881410b26098c0bd821b074a079c07983d880a707dc0b885590aba050427e882900a6123202cc0450eda12943a684a30eca1bd433280010c3a084c27381a500b21d7c40d82190a961e0c06d80dd8f820de438f870b0e81036e3a6882b0e3e10ac1fa82bd05861d0425f836080b31db4252874d09461d94000861d08ca048c21a87ed057a008c0aa82190a9a1ddc3c6855b00b2037c3e0837901ba00fc3a08319063a0d6c04c86410296041a02cc2bd0eda000430e84a50e9a030c251876500b21d0406d803f06320c741ad8083013219040a580030209052e142844f02061a0a06dc83b038e064429e4045808a0004121861f0c0e1e2425288070c26036c1a3860b082e10dc30b8421009208641a88610808b011400082430bfa187c3038789094a184c2f5860b100e052c2b183770c22058c30b842102d1058e00084a50c26158c1bb85eb08ca048c3f681550046086401f87770632156c05f8129023e08320a5c0010f12011430f84a50c2617ac30586070c2a17f430d81f70296108410c854b0eee13f42ad81628297000430f84a50c261e2402287bd06ee052a0b4c2c3085620820b1c2bf099e0ed20a5c437000217f430686090b92185430f86070c36184425280610296184a099c4a3094a1d22022c0010486011400082430c3e129430984a30c32181c30a85c90c1218342fe84b5096e135c30d81f70266184403088b90f06052c30b8421084a083c1fa8035057a0b0c1f3860a8297181c30d81f70c2a1e84274860a80c315742a583b500c2086c10c82950116119a099c001048617f426b861b03ee187c25286130946186430a84b5096e1ec4305843100b2185c21080d101ea0ef42024059897a04841fe4045900e181a000c059008a00043b6849f0e9e012c03a81af0e85043608682771005043636282710c5501be086806e81ef0efc22b409d877603da02cc09d000201143b683cf047200040ef8001008a1db409987610dee127c3a7809d071e0f3c0c7804d097a12fc260807509ce016436f842d10a60d9c206831d0e420af42478481084e053c19587de82730eec216409d80020274333404987660dcc02441338002014207bc00b000e003429f409d813a03da097c00702fd048616c82d3022b0bbc005800d057103de07b80010e86014402684bf00ea1d841b3816108520af444f40f7808a00043b6407980f2115a075c739077218d2029c15500a50276000804a81270eec2ef408787160e64322405388ba0ffa022c001009a0004020c4b7007b012c03a84bf0515003e0078328800f003c003400b801e002a006c00f001900ae0078418804b003c09c400382320db2000c0010006126c015866509461d94252874d094e1b041c6871f04721bd422780410a9a1e344498045057a1d7c21d806907f9000624d8003094a1d343a0800106e600f425184a7017a0bc4360876500561994066821304721bd40128769034a086c2278545052213c413081ad0766137438183730882029c1b081af031e014c063809f06da08bc14383cb053211b40f181d90925014e1d983730a7a0d040b48152804b126c001802b0cca129c36082390dea1d04252874d00020dcc1d980a7007a06bc2518765031e) (ReplayFast.packedGroup 6 0x240ba805700e60a22043c3d101ba056c04380f482fb0df426c823702f206bc10383b306c2088c3d941798112129c35a4177838a1a820adc71300261c72075c4a70d5d00ae079802a818703ac13580c282b305842158835029b058441440eb829a189206ec0cd0d2e1cec021816101d606ec06e41298d421d54209811f82620372073c74701ce1a6208cc4a50cb503ce11b806281db08dc35a40d585d20c1a04bc00101a9023e04b81f700761fe415383050ab605842a880fd0ea2023c44840c38c8e1a74215803b00f7057403d40c18ab6157443184fd016502de25386b8808704940478042816707dc21b803b08620c440d08155030a061a058c3c30551022600984a70d7d01f601d80fd0a02224422382f480f707b4182406d814e0f4a032c1f70b4615243cc4045803a041a01bc4e3046e02f4031837d067500d600086a28053058408c401980020062012c1af068e011403d4021850202541144019894e03b2009c0010936004c35184a70d0e090400986a3094e1a1c251869f0056174c349868d0032056c24384eb0c8e008434d813101a21e640d986910ab2156c2ae855f07021e84175877d0fae03f443184fd0b26009434e40218026191c35184a30d3e00ac253815b090e13641be83470202052407a81b28033004c14880010d11004e24d801900a6004c2538180803308dc00982330cc9004e24d801302b607dc0cb80190946129c05e80630d56175c35886c10d7204c401085cb0f321abc2ac855b0aba157c221806d07020bac3be87d701fa218c27e85930d76009601b817901f2109405b85090a6600941f883f502b20192012c425057a0c0417d8035066a02cc0144021802611aa00cc01302b6065c1098487094e02f403186c1068e110c21b80f50d5d004e0fb815b090e0a6c11b84a30936013c3b2817700261d5c27385cb0f321c7c2ac82eb0efa1f5c4518641017e1a0c0c680c10ebd004e0bb823709361c242fa85f309461d9402784a50456056c0fb80cd06a6113c00983b90252047c01282a503a2064c2ab85590ab613c43eb80fd10c60064341826b031a098414b81b1086200ec0448878803317d40128193050601f41f083df018e025411480f30151004e24d815b046e013c251876502ee113c0cb80cd06a61904445826d02be155c2ac871f09e21f5c175837b038e09840d680c30ebe0634341828100fa025411480b10042006400981cd09920042009c3e30025030e07480c282ef126c1014089811214cc014415b8002129c24d80ed81da056c35182430d0d056e076849b094e056c12786c082b708d4076c4a70c060004300849b046e1872070c3750f6101de26e8076817f0a140be409d8766027204bc2f109a5007618e801c810f00ec20f8097019a13641a98087029206f408f812502ee0ee40084087819a0d4c0e280e101da056c043855107720a140f78011023e011a002c4d906a600140a480bf09461c6a002c4d9000902fe26c8149031202fc0af81770772132c237800b000e0034251852483130a0c05f815f02ef128c31e415f83aa210c07140f582ee122426c80f5046e1afc0af8267017e09b413586270cd60ee426584750fb9057e0fb803b019a13641a980ed0c4e0ee414180110996047c3ee830508ea057433540f589b21a84275815f04ce02fc07a803e82bf00ec066835301da18941dc8011023e0c140ae866902be17e20bbc69d046e1aea002c44908ca060c11b800506460ffa0a4c1770f7903d607a83b90bf101c61c9828f00e100a60a48028830f1f54263840c82ef13d406d40ed83aa210c0e140c5818a03b203bc0770e0502560bb816b0a79009e0138406806f025401b40c7818e0db20bfc6bf0b3a05fa0c0c24d0c9105fe31386bf08ee135c265417d81ee16da0bdc1ed08a903561208686803712fc0944015803600540828107069a04440a24037806e03520bcc3ab066e0f720b6c0510ec1044e08983cc825704ac13c82a282d3135c3da414d82be1a8426b814d0c5d058e34f85630d41057e14182850cd100161768004801f135c00740e982de05f429e406d85d610e4036820901d1055e0fb82d50195003e224800e827f05bc09f415382420d9a00ec01d05bd001621b8004829b0efc3114005832a1044002814d0ad9052e135844e827f05f429d403d807a013208bc16d022d039e3a5816101cd04d623c84d481f30f1407c40dd81ba083208cc0e7089d03b6076808081eb09b4134862481e706dc0a940e988ca112c1ff403f900a1a2413586688047048c232803f00461fb2073c17101bb1f2c41440db886e17b206cc0c7010204641b84003818e000c04040bb8b060cd405d4015802a008c17f40d18262000432386a109d6172c26782b6809f017c3b6402b8fa60006015849b093e1d3c000861f009e0de43a180d90055013e02781350055013e015849b007900ae027802b000218743b684a704761b02027c02b0002094c11e804e818701a40bc408b84c6098407380e901ca13bc0da404983221042015c02b00921db4029c4a70d810126000804f04aa02f404c805303fe02f404c805300c6129c3248347094e105c21b843d08861aec35f86af02c2012404586b4817b22cc25184a70d79026637b84a70d51014e0318001009e014c33380990eb20e1421b843d08861d843b5872102c207dc05e86430ffe)))) (q (q (ReplayFast.packedGroup 6 0xbac02480f70152005200bc01d00121d04009876900060064092809100421d5c1d6801701760d62010c00300121d040098769003a0d2c00bc4a3009e005c3b2401d80121d04009876900060064066829b0046099c0d286a3040601dc1cd84a30eca10fc1758049003a009c320401d84ce01dc3ab813104f2228c00e86830b120f0c236856106e20a9429e8021012a07940964023801200d4004874100261da40018019019a0a6c10180230c820a0c03b839b09461d9421f82eb0092009e07b80a901b2005611480150a79008e00480030032049415185590efa01fc1bd804e803b02440e4401785d6071c21f804905f60c0c29e82cd002d002600180230032033400e802b00120c1c175824d00021e7a011c06304820076011802b0006009c01b802b004e000c00e802909461982014c02b004e000c014870f097e02aa014c0190046000c0138061040608dc014844f025207dc3cc85590282128c3cf814d0eb5009e08c802b000604cc1258443004e0b3c3ba4027894a000c015802701e6039c22740298eaa1a6c01487508057000c015838100ca08dc02a80b080cb000c015817900c3135c18b402380060064066839300e213640808061004608dc047406187260ecc021c0a706c20b2408a4037860e0bac05e402789ae0b72011c08901e1007622180e08007001401a8003000a00da001c00500d601943ab8019026201841b4871f0e5e1994001801d089e0a44011888b04da156c01380fd0d06043c43c402386a6010a00ec00306a6001438f80190cca00ec03580650eae04c4066829b0ebe10ac0118683089e0a44036864103ce02b405f8367045212f400e8155012a09740838833018a05140f288a480db0064002806500d61d5c09886650e3e00ec21580230d06113c148826d01c607842ab855b016a13c407e8879010608a404a87a90101008e0a5807a80070014035806500c21c7c00c80cd0e820e7c00987690946129c3b286c100061d7c232812300461fb418c80e9018e044c00840038cca00ec3ab813108560b0c1aa813b0a0621e404182290006055404a81a303da1a0a035c019000a1c7c032875700c20da43978267078e0a04141844f0d06190403680278256155c278806f0ab603f42af8131007607b443c806b04160214253802680df039413940278aa6009a036c0370cc90196030800500ca01dc3b480130e820ecc1b98059000a019403b876900261d04030837307660d842fa806d040e007418d84a30eca01bc341816b039a073c0a884ed081a06ac22d406f800a018403280770ed2004c3a08373064a19041d98361040e113c14880191116157427e85590fae155c278826d061a1c7c3af8423057a17d403681470e5e17cc384806e806f129c01b4065800a0184032808700ca00141418641089e1c7c00c801302be1da41578664810f1d041d9837300b1019600282830c82113c1e380610bea0064066829b0ebe222c2ab85c500ca0ecc1b9820700da0d841868313057a0c6c043876909ba07f40a183e500e60f0c09a8494810f051c00282830c82113c1e380191116157427e85590fae155c27882810d06099c38f872f0be61c24211806f88c607cc24683f7067a059404540658032222c2ac877d000a1d7c38f8741058602441ad4061800a013a021c64103ce02b40a9403784661b02012c4a70d0d00261bb8241004900160028009094e025a004c24d000b00140238037000b002401582030032033414d800506ee01bc03082570192113c17282e900ca1a4438b82690086033c31880830ff9019604380650d3603040b8406f80560024002837702d20064101881900c208dc18382e9086e170c05b856b0f1e156c2ae84a710c613f435780b30d7d01861bb8060800b0024015836904060064066829b000a01f422780a30306003c1338257045602c401d80010d3604c43c781e102be155c2af84f10b26098c07c806e814701f405180b1002603443aa40a389b20df40a4808f81e201560098086800b00240028465001e08dc11087d50179001600c802b00120014101815b01461cfc39c81f708620ce4032813103f20b9423e80db0e79001626c81830292001407840098012011c0048036808f00043234037846e0152004c02b0032033414d8009006e023c02383770ac6095c1748356808f023c01b8009090e006403e80af0262113c02380b180021a5a023c15f008e030a057c7510e72062c34d408f806e0024015808f06ee158c06a408f8012006422780b1011e129c076408f890e057c253823702fe0a0c31340378012121c015837d006e021e00084a302c501f60008690806f00dc004c0190056080c004844f00fa04a4043808f0d221c6438b8161023d023e1bb81f70076023c3fe8083072a1a6c0ac875080fb1224057807d016308dc075407d86ee20643fc803b01621d5431f826d021607842ad80b503ae01f2058c0b100ca0b9418340b1894e08dc35c408f8ff207dc152855f0b26023c03280cb05ca02c2047c69b0c7209dc04740878912056c0438176815f12240ad80870e7e028e11b8088810f00ec00981f70e76179c37d87390f3204c419c85e50aba20cc0ab81f905820fbc27e83c9078a0cfc10a400980560064066829b09b20df4227817d04ae08ac04381af040e0ecc053836101460c6c00e8313099603ec0578143050e) (q (ReplayFast.packedGroup 5 0x1a8a00dc051003a009403b8005003e09ec124824700d2115c33284030632132c158801a803f01dc0288003004d007602880770006007411882370de90076028807700061a2c11e86a2800b01440908005080611bc005800d000e004c2ef8001104e08c4253853a800b01e4090801f00e20eec1b38005004600d4023806b07f201c41dd801d0996048400f83670046020c01780210002017401f802d083a026c3128601073a207201fc121003e01c41dd836700460084000806b07f2007426584df0d42055401781170cd207c4217811d0c01008e0b780a10059008603883bb00d6105c0908367004212c42de854f0ac2020c0aa8023043e20a401f810d013e035a011c071077604841b3801f00a21a240818669022e00b420e809b0c4a038c300401d800a048403883bb06ce0144113849b0069001603883bb00b201ac1fc802f05e2048402884af000a12cc00e80230996000413d87a280e3048400f80510016003400985390002188c2538231027d01ae03c812100d500be03c8121005e01ae1fe840100e211bc232801f02de002c15d806b005100be090807b0806007c017807f0616002c1dd8367014201f203fc07b005e0484201816f00f9007e00f800707760d9a017c06b005d01ee028846f00160034003830b094600ba03cc12100f60ff4200817300f101ee09080510352100c237800b001a001c0098539048a01e6000882680ef126c028407187fa1004237847100db0034097406b8946014202dc06d0dca01ac02d406f83ee10ba036c0010d2601ac124872e80d7126c399406587a20512031c3d109cd01861e883cc809f0edc027405f89ba013a02ec4e1009d010e02783870085016e001873280470484011404f809e016c37680030eb1016e000869b0eb208c405b4043813a010a02ac0a50099013e24d875880930b2c1d4402d805a0c22014c5ed005100de3f5802880670bac0144031886e00a2017c439005100b601b805d006600c4241802d005d00de01b85f5006600c401685ef087a1042016c4ab005900de250802c805f10542f7402d805e00b400085d4805f176402e805b006200bc14c822e805b08c42ec402b82aa1e02014c02900021a7a014c7670052004c378402980521af412484a10ec900a63b3823709361d92013c6f50033006411b80988047177c049846f06ce100c010c225003100761bb83608033000434540178026012a00ac4290961004e24d80038012004c0018015005a042200ac0130012000c1ba805e8027000c004874100261da403c800900a6002401a801d00121d04009876900060064066829b002e190414180770946013c3b2843f038e) (ReplayFast.packedGroup 4 0x10a4010870d0076003c069817b0026130c37b4019803a00941248018804b12bc001802380820132010c039026d007e02f804c80170a04005401d8002006e35284af00061a2c11e802480230ef40568366801f10cc07f400d86ea0032005c00b09361a12006c033006e0dac08d806080171a0c0058249000219a2005c685000619ba003c16d090e000435280090cce0a0c1f6804b0e860ef4056800b000e187c01e836701be0112005c0010d4a00243338487000e096430f400984660934432400780021a9402587430ed6065c0668283077a02b4026806700be08a400284bd06ce10b418e8105020e044403280ef00ae01cc0a7878a800b014400d800b095e0024002817300020072002c00b095e01440048019000a09240054005800a02c400584af00a2002400c80010016003413e800f000e04f426d86230c8e1a84008840f009e1a443128253064e1802006c00b095e014400480070036001403680010f861a2c0068031095e002434584ab047a1a1a006c25307fa0c6400684ca8023002c00380488017002c00880770de9004e02d80b88023004c028400d855a0042005c077006a014424d80510462014a003c01b00a211bc23283f90016003400382bb094600a200dc00100a201dc001801b003a091437a85df08a221d200ec68b04a2))) (q (ReplayFast.packedGroup 3 0x199c3b08429117a187c00380170ed61d0c03784b102aa05742de800b027608a404180ad10f204940064015802a219c37b401583be004c0e0861f000e0a6c257804d00c6010a009c0230ed9003e00086a4801b00644168640800f00340038643024a049c02a400d80321db400086a5001a003c2d987d700961d0c004866700321db4005800502721d842148075045200ac1b3400f8012199c00280150ec100360b680190eda0004352800d109216ec009400d800e190c00c876d00021a940048667011a003400788b90b72004a006c0190eda007c390804b0e86127424f800d0e9d004e00480150ccd003e004866702ba) (q (ReplayFast.packedGroup 2 0x1c118800a80030024000400b80321b02003c4a70009000600080068013126c002400780361a8a002c00f000a012c00586f70e862274003876b0012199c00a87210076004c00586f70ec210a4026805d096216f42dd813b09fe059c15e80170022003200bc899024e020c1ae81ca8017005439080130012) (ReplayFast.packedGroup 0 0x50936001400180270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2197786 : (runProg 6 (evenMask 217) (s2197786,get4 s2197786 0) p2197786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2197786 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R (R Z2591 u113 113) u122 122),Z3942⟩,⟨(R (R Z436 u89 89) u105 105),(R u126 Z1544 126),Z2839,Z4013⟩,⟨Z701,Z1868,Z3339,Z4090⟩,⟨Z913,Z2257,Z3708,Z913⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1325 92),Z2658,Z3960⟩,⟨Z476,(R (R Z1628 u28 28) u64 64),(R u59 (R u57 Z3003 57) 59),Z4030⟩,⟨Z764,(R u101 Z1941 101),Z3434,(R Z4113 u127 127)⟩,⟨(R Z995 u28 28),(R u37 Z2285 37),Z3783,(R Z995 u28 28)⟩⟩,⟨⟨Z247,(R u92 Z1429 92),Z2680,Z3977⟩,⟨Z519,Z1724,(R u126 (R u125 Z3188 125) 126),Z4047⟩,⟨Z799,Z2033,Z3530,Z4137⟩,⟨Z1099,(R Z2377 u109 109),Z3868,Z1099⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1469 u25 25) u61 61),Z2765,Z3994⟩,⟨Z594,Z1762,(R u126 Z3306 126),Z4066⟩,⟨Z879,(R (R Z2164 u105 105) u122 122),Z3619,(R Z4157 u127 127)⟩,⟨(R u71 Z1174 71),Z2480,Z3914,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2630,Z3946⟩,⟨Z444,Z1553,(R Z2881 u64 64),(R Z4018 u93 93)⟩,⟨(R u7 Z710 7),(R u101 Z1890 101),Z3382,Z4097⟩,⟨Z922,Z2261,Z3715,Z922⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1339 u89 89) u122 122),Z2662,(R Z3964 u93 93)⟩,⟨Z483,(R u92 Z1639 92),(R u59 (R u57 Z3013 57) 59),Z4035⟩,⟨Z773,(R u37 (R u7 Z1973 7) 37),Z3443,Z4121⟩,⟨(R u92 Z1011 92),Z2336,Z3829,(R u92 Z1011 92)⟩⟩,⟨⟨(R Z269 u5 5),(R u92 Z1433 92),Z2684,Z3982⟩,⟨Z538,Z1749,(R u126 Z3198 126),(R Z4052 u93 93)⟩,⟨(R u1 Z814 1),Z2051,Z3566,Z4142⟩,⟨Z1125,Z2392,Z3895,Z1125⟩⟩,⟨⟨(R u7 Z343 7),Z1501,Z2792,Z3999⟩,⟨Z609,Z1791,Z3317,Z4070⟩,⟨Z894,Z2170,Z3654,Z4162⟩,⟨Z1189,Z2485,Z3922,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1233,(R (R Z2644 u113 113) u123 123),Z3951⟩,⟨Z453,Z1557,Z2906,Z4022⟩,⟨(R u71 Z733 71),(R u37 Z1912 37),Z3390,Z4104⟩,⟨Z958,Z2265,Z3760,Z958⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1421 92),Z2666,Z3968⟩,⟨Z488,(R u92 Z1651 92),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4039⟩,⟨Z777,(R u101 (R u71 Z1999 71) 101),Z3469,Z4127⟩,⟨Z1028,Z2366,Z3854,Z1028⟩⟩,⟨⟨(R Z294 u69 69),(R u92 Z1438 92),Z2688,Z3986⟩,⟨(R (R Z570 u28 28) u44 44),Z1754,(R u59 Z3230 59),(R Z4056 u93 93)⟩,⟨(R u65 Z849 65),Z2062,Z3589,Z4147⟩,⟨Z1129,Z2435,Z3902,Z1129⟩⟩,⟨⟨(R u71 Z366 71),Z1506,(R u126 Z2797 126),Z4004⟩,⟨Z652,Z1818,Z3322,Z4074⟩,⟨Z903,(R (R Z2222 u105 105) u123 123),Z3661,Z903⟩,⟨Z1195,(R (R Z2562 u49 49) u58 58),Z3932,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2649,Z3955⟩,⟨Z459,(R (R Z1603 u93 93) u127 127),Z2911,Z4026⟩,⟨(R u71 Z746 71),(R u101 Z1936 101),Z3425,Z4108⟩,⟨Z982,Z2269,Z3776,Z982⟩⟩,⟨⟨Z158,(R u92 Z1425 92),Z2676,Z3973⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),(R u92 Z3098 92),Z4043⟩,⟨Z788,Z2028,Z3510,Z4133⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u126 Z2371 126),Z3862,(R (R (R Z1073 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R u92 Z1442 92),Z2693,Z3990⟩,⟨Z583,Z1758,(R u126 Z3302 126),(R Z4060 u93 93)⟩,⟨Z868,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3615,(R Z4152 u127 127)⟩,⟨(R u71 Z1163 71),(R Z2459 u64 64),Z3906,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1514,Z2806,Z4009⟩,⟨Z678,(R Z1844 u44 44),Z3331,Z4080⟩,⟨Z908,Z2253,Z3689,Z908⟩,⟨Z1202,Z2580,(R Z3938 u127 127),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1221,(R (R Z2592 u113 113) u122 122),Z3943⟩,⟨Z440,(R u126 Z1545 126),(R (R Z2856 u117 117) u127 127),Z4014⟩,⟨Z702,Z1869,Z3341,Z4092⟩,⟨Z914,Z2258,Z3710,Z914⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1326 92),Z2659,Z3961⟩,⟨Z478,(R (R Z1629 u28 28) u64 64),(R u59 (R u57 Z3010 57) 59),Z4031⟩,⟨Z765,Z1957,Z3436,Z4115⟩,⟨(R Z996 u28 28),(R u37 Z2291 37),Z3823,(R Z996 u28 28)⟩⟩,⟨⟨Z261,(R u92 Z1430 92),Z2681,(R Z3979 u127 127)⟩,⟨Z529,Z1726,(R u126 (R u125 Z3192 125) 126),(R Z4049 u127 127)⟩,⟨Z805,Z2034,Z3531,(R Z4139 u127 127)⟩,⟨Z1102,Z2382,Z3875,Z1102⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1470 u25 25) u61 61),Z2766,Z3995⟩,⟨Z599,Z1763,Z3307,Z4067⟩,⟨Z882,(R (R Z2166 u105 105) u122 122),Z3620,Z4158⟩,⟨(R u71 Z1175 71),Z2481,Z3916,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1228,(R (R Z2641 u113 113) u123 123),Z3948⟩,⟨Z450,Z1554,(R Z2884 u64 64),Z4019⟩,⟨(R u7 Z713 7),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3384,Z4098⟩,⟨Z926,Z2262,Z3742,Z926⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1341,Z2663,Z3965⟩,⟨Z484,(R u92 Z1643 92),(R u59 (R u57 Z3014 57) 59),Z4036⟩,⟨Z774,(R u37 (R u7 Z1974 7) 37),Z3446,Z4123⟩,⟨(R u92 Z1014 92),Z2340,Z3830,(R u92 Z1014 92)⟩⟩,⟨⟨Z289,(R u92 Z1434 92),Z2685,(R Z3983 u93 93)⟩,⟨Z540,Z1750,(R u126 (R Z3210 u122 122) 126),(R Z4053 u93 93)⟩,⟨(R u1 Z817 1),Z2054,Z3568,Z4143⟩,⟨Z1126,Z2415,Z3898,Z1126⟩⟩,⟨⟨Z360,Z1502,(R u126 Z2793 126),Z4000⟩,⟨(R Z621 u5 5),Z1799,Z3318,Z4071⟩,⟨Z895,(R (R Z2217 u105 105) u123 123),Z3656,(R Z4164 u127 127)⟩,⟨Z1191,Z2487,Z3926,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,(R Z2645 u123 123),Z3952⟩,⟨Z454,Z1560,Z2907,Z4023⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z3397,Z4105⟩,⟨Z961,Z2266,Z3762,Z961⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1422 92),Z2667,Z3970⟩,⟨Z490,Z1652,Z3095,Z4040⟩,⟨Z778,(R u101 (R u71 Z2000 71) 101),Z3500,(R Z4130 u127 127)⟩,⟨Z1032,(R u126 Z2367 126),Z3859,Z1032⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1439 92),Z2689,Z3987⟩,⟨(R (R Z571 u28 28) u44 44),Z1755,Z3231,(R Z4057 u93 93)⟩,⟨(R (R Z859 u89 89) u113 113),Z2117,Z3591,Z4148⟩,⟨(R u7 Z1146 7),Z2444,Z3903,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1508,Z2798,Z4005⟩,⟨Z653,(R Z1839 u44 44),Z3323,Z4075⟩,⟨Z905,Z2250,Z3663,Z905⟩,⟨Z1197,(R (R Z2563 u49 49) u58 58),Z3933,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2651,Z3956⟩,⟨Z470,Z1606,(R u59 (R u57 Z3000 57) 59),Z4027⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),Z3427,Z4109⟩,⟨Z989,Z2272,Z3778,Z989⟩⟩,⟨⟨Z161,(R u92 Z1426 92),Z2677,Z3974⟩,⟨Z499,(R u101 (R u65 Z1698 65) 101),(R (R Z3099 u122 122) u123 123),Z4044⟩,⟨Z795,Z2029,Z3512,Z4134⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u126 Z2372 126),Z3863,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u71 Z327 71),(R u92 Z1444 92),Z2699,Z3991⟩,⟨(R u92 Z584 92),Z1759,(R u126 Z3303 126),(R Z4061 u93 93)⟩,⟨Z875,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3616,Z4153⟩,⟨(R u71 Z1165 71),(R (R Z2460 u44 44) u64 64),(R Z3907 u93 93),(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u126 Z1539 126),Z2808,Z4010⟩,⟨Z690,Z1865,Z3333,Z4085⟩,⟨Z909,Z2254,Z3694,Z909⟩,⟨Z1209,Z2583,Z3939,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1223,Z2613,(R Z3944 u93 93)⟩,⟨Z441,(R u126 Z1546 126),(R (R Z2858 u117 117) u127 127),(R Z4016 u127 127)⟩,⟨Z703,Z1870,Z3351,Z4094⟩,⟨Z917,Z2259,Z3712,Z917⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1328 92),Z2660,Z3962⟩,⟨Z479,(R (R Z1631 u28 28) u64 64),(R u59 (R u57 Z3011 57) 59),(R Z4033 u127 127)⟩,⟨Z770,(R u37 (R u7 Z1962 7) 37),Z3437,Z4117⟩,⟨(R u92 Z1001 92),Z2329,Z3827,(R u92 Z1001 92)⟩⟩,⟨⟨Z264,(R u92 Z1431 92),Z2682,Z3980⟩,⟨Z531,Z1728,(R u126 (R u125 Z3193 125) 126),(R Z4050 u93 93)⟩,⟨Z809,Z2048,Z3563,Z4140⟩,⟨Z1113,Z2385,Z3880,Z1113⟩⟩,⟨⟨Z334,(R (R Z1472 u25 25) u61 61),(R u126 Z2790 126),Z3996⟩,⟨Z602,Z1765,Z3309,Z4068⟩,⟨Z883,(R (R Z2167 u105 105) u122 122),Z3651,Z4159⟩,⟨Z1182,Z2482,Z3920,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1229,(R (R Z2642 u113 113) u123 123),Z3949⟩,⟨Z451,Z1555,(R Z2885 u64 64),Z4020⟩,⟨(R u7 Z716 7),Z1905,Z3385,(R Z4101 u127 127)⟩,⟨Z943,Z2263,Z3756,Z943⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 Z1375 92),Z2664,Z3966⟩,⟨Z485,(R u92 Z1644 92),(R u59 (R u57 Z3015 57) 59),Z4037⟩,⟨Z775,(R u101 (R u71 Z1988 71) 101),Z3452,Z4125⟩,⟨Z1023,Z2342,Z3831,Z1023⟩⟩,⟨⟨Z291,(R u92 Z1435 92),Z2686,Z3984⟩,⟨Z546,Z1751,(R u59 Z3228 59),(R Z4054 u93 93)⟩,⟨(R u65 Z840 65),Z2056,Z3569,Z4144⟩,⟨Z1127,(R (R Z2432 u109 109) u127 127),Z3899,Z1127⟩⟩,⟨⟨(R u71 Z363 71),Z1503,(R u126 Z2794 126),(R Z4001 u93 93)⟩,⟨Z626,Z1813,Z3319,Z4072⟩,⟨Z897,(R (R Z2219 u105 105) u123 123),Z3658,(R Z4166 u127 127)⟩,⟨Z1193,Z2541,Z3928,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1305,(R (R Z2646 u113 113) u123 123),Z3953⟩,⟨Z455,Z1562,Z2909,Z4024⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),Z3408,Z4106⟩,⟨Z964,Z2267,Z3763,Z964⟩⟩,⟨⟨Z141,(R u92 Z1423 92),Z2674,Z3971⟩,⟨Z493,Z1656,(R u92 Z3096 92),Z4041⟩,⟨Z780,Z2011,Z3505,(R Z4131 u127 127)⟩,⟨Z1038,Z2368,Z3860,Z1038⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1440 92),Z2690,Z3988⟩,⟨(R (R Z572 u28 28) u44 44),Z1756,(R (R Z3235 u61 61) u64 64),(R Z4058 u93 93)⟩,⟨Z864,Z2135,Z3613,Z4149⟩,⟨(R u7 Z1148 7),(R (R Z2456 u44 44) u64 64),Z3904,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1511,(R u126 Z2799 126),Z4007⟩,⟨Z654,(R Z1842 u44 44),Z3327,Z4076⟩,⟨Z906,Z2251,Z3665,Z906⟩,⟨Z1199,(R (R Z2565 u49 49) u58 58),Z3934,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2654,Z3957⟩,⟨Z472,Z1620,(R u59 (R u57 Z3001 57) 59),Z4028⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),Z3430,Z4110⟩,⟨(R Z992 u28 28),Z2273,Z3780,(R Z992 u28 28)⟩⟩,⟨⟨Z164,(R u92 Z1427 92),Z2678,Z3975⟩,⟨Z500,Z1712,(R u126 (R u125 Z3186 125) 126),Z4045⟩,⟨Z796,Z2030,Z3515,Z4135⟩,⟨Z1089,(R u126 Z2374 126),Z3864,Z1089⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1445 92),Z2753,Z3992⟩,⟨(R u92 Z588 92),Z1760,(R u126 Z3304 126),(R Z4062 u93 93)⟩,⟨Z877,(R (R Z2143 u44 44) u58 58),Z3617,Z4154⟩,⟨(R u71 Z1167 71),(R (R Z2461 u44 44) u64 64),(R Z3908 u93 93),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u126 Z1541 126),Z2811,Z4011⟩,⟨Z695,Z1866,Z3335,Z4086⟩,⟨Z910,Z2255,Z3696,Z910⟩,⟨Z1217,(R (R Z2588 u113 113) u122 122),Z3940,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1226,Z2627,Z3945⟩,⟨Z443,(R Z1547 u93 93),Z2859,Z4017⟩,⟨Z704,(R u37 (R Z1888 u5 5) 37),Z3372,Z4096⟩,⟨Z919,Z2260,Z3713,Z919⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1331,Z2661,Z3963⟩,⟨Z482,(R (R Z1632 u28 28) u64 64),(R u59 (R u57 Z3012 57) 59),(R Z4034 u93 93)⟩,⟨Z771,(R u37 (R u7 Z1971 7) 37),Z3439,Z4119⟩,⟨(R u92 Z1005 92),Z2330,Z3828,(R u92 Z1005 92)⟩⟩,⟨⟨Z267,(R u92 Z1432 92),Z2683,Z3981⟩,⟨Z535,Z1732,(R u126 (R u125 Z3194 125) 126),(R Z4051 u93 93)⟩,⟨Z811,Z2049,Z3564,Z4141⟩,⟨Z1124,Z2388,Z3881,Z1124⟩⟩,⟨⟨(R u7 Z340 7),Z1500,Z2791,(R Z3998 u127 127)⟩,⟨Z605,Z1773,(R Z3315 u127 127),Z4069⟩,⟨Z891,(R (R Z2168 u105 105) u122 122),Z3653,(R Z4161 u127 127)⟩,⟨Z1187,Z2484,Z3921,Z1187⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1231,(R Z2643 u113 113),Z3950⟩,⟨Z452,Z1556,Z2894,Z4021⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),Z3386,(R Z4102 u127 127)⟩,⟨Z952,Z2264,Z3759,Z952⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1393 u89 89) u123 123),Z2665,Z3967⟩,⟨Z487,(R u92 Z1650 92),Z3052,Z4038⟩,⟨Z776,(R u101 (R u71 Z1997 71) 101),Z3456,Z4126⟩,⟨Z1025,(R Z2354 u62 62),Z3832,Z1025⟩⟩,⟨⟨Z293,(R u92 Z1436 92),Z2687,Z3985⟩,⟨(R (R Z569 u28 28) u44 44),Z1752,(R u59 Z3229 59),(R Z4055 u93 93)⟩,⟨(R u65 Z843 65),Z2057,Z3570,(R Z4146 u127 127)⟩,⟨Z1128,(R (R Z2434 u109 109) u127 127),Z3900,Z1128⟩⟩,⟨⟨(R u71 Z365 71),Z1505,(R u126 Z2796 126),Z4002⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1814,Z3321,Z4073⟩,⟨Z899,(R (R Z2220 u105 105) u123 123),Z3660,Z899⟩,⟨Z1194,Z2560,Z3930,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1309 u25 25) u28 28),Z2647,Z3954⟩,⟨Z456,Z1563,Z2910,Z4025⟩,⟨(R u71 Z745 71),(R u101 Z1934 101),Z3424,Z4107⟩,⟨Z970,Z2268,Z3764,Z970⟩⟩,⟨⟨Z155,(R u92 Z1424 92),Z2675,Z3972⟩,⟨Z494,(R u37 (R u1 Z1672 1) 37),(R u92 Z3097 92),Z4042⟩,⟨Z785,Z2025,Z3509,Z4132⟩,⟨Z1050,(R u126 Z2369 126),Z3861,Z1050⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1441 92),Z2691,Z3989⟩,⟨(R u92 Z575 92),Z1757,(R u126 Z3301 126),(R Z4059 u93 93)⟩,⟨Z866,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3614,Z4150⟩,⟨(R u71 Z1158 71),(R (R Z2458 u44 44) u64 64),Z3905,(R u71 Z1158 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1512,(R Z2802 u117 117),Z4008⟩,⟨Z675,(R Z1843 u44 44),Z3328,(R Z4078 u127 127)⟩,⟨Z907,Z2252,Z3670,Z907⟩,⟨Z1200,(R Z2567 u58 58),(R Z3937 u127 127),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1314 u28 28) u58 58),Z2657,(R Z3959 u127 127)⟩,⟨Z473,(R Z1627 u28 28),(R u59 (R u57 Z3002 57) 59),Z4029⟩,⟨Z758,(R u101 Z1939 101),Z3433,Z4111⟩,⟨(R Z994 u28 28),Z2275,Z3782,(R Z994 u28 28)⟩⟩,⟨⟨Z188,(R u92 Z1428 92),Z2679,Z3976⟩,⟨Z503,Z1723,(R u126 (R u125 Z3187 125) 126),Z4046⟩,⟨Z797,Z2031,Z3528,Z4136⟩,⟨Z1098,(R u126 Z2375 126),Z3866,Z1098⟩⟩,⟨⟨(R u71 Z330 71),(R u92 Z1446 92),Z2754,Z3993⟩,⟨(R u92 Z591 92),Z1761,(R u126 Z3305 126),(R (R Z4064 u93 93) u127 127)⟩,⟨Z878,Z2158,Z3618,Z4155⟩,⟨(R u71 Z1169 71),Z2471,Z3910,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u126 Z1542 126),Z2815,Z4012⟩,⟨Z700,Z1867,Z3337,Z4087⟩,⟨Z911,Z2256,Z3707,Z911⟩,⟨Z1219,(R (R Z2589 u113 113) u122 122),Z3941,Z1219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2197786 ok2197786)
