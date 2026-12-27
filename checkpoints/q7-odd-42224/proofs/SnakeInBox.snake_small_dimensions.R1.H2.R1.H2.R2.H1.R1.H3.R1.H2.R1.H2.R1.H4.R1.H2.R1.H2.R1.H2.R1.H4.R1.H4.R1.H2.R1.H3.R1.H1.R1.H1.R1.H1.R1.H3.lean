import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436734566) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 53331750395921) (lf 3326235)) (node (lf 1302663) (lf 132504104607913) (lf 123160135041180) (lf 3375457)) (node (lf 88520954929289) (lf 106115557073053) (lf 827433) (lf 94568200896536)) (node (lf 14966579351) (lf 55531042086981) (lf 8389615707) (lf 109963377180726))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 46734814781461) (lf 3277113)) (node (lf 7674638256168252833928) (lf 105015642742935) (lf 8265145767599913156766) (lf 3359091)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 68727060930605) (lf 94568469331996)) (node (lf 106113677893785) (lf 5436416071) (lf 1720444884026638398) (lf 117660227125306))) (node (node (lf 1122313) (lf 8707709974640019669132) (lf 122060287959190) (lf 3293511)) (node (lf 86321931657363) (lf 1531963) (lf 8302034753247350751392) (lf 3408255)) (node (lf 51129505521691) (lf 7084410014100092207262) (lf 140203907735783) (lf 102265856147496)) (node (lf 93469629776035) (lf 1925325) (lf 141303352131776) (lf 126456722931776))) (node (node (lf 42334217805837) (lf 62126769446959) (lf 122060556427418) (lf 3391829)) (node (lf 118208171548823) (lf 68723839311931) (lf 15973802182) (lf 1105999)) (node (lf 1302559) (lf 106115557105825) (lf 141303419347153) (lf 105564659515436)) (node (lf 127005338443943) (lf 15906480325) (lf 3211535) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 14362001492) (lf 1597573) (lf 1597573)) (lf 96768365985928) (lf 132505178579145) (lf 3359011)) (node (lf 1187857) (lf 3959840803) (lf 69825498701911) (lf 3514795)) (node (lf 119307280490633) (lf 35738356244535) (lf 7449976939) (lf 13087473688)) (node (lf 53330676293663) (lf 112163609419970) (lf 8523833403) (lf 117659958689846))) (node (node (node (lf 11074183301) (lf 15033401440) (lf 11074183301) (lf 11074183301)) (lf 90673421238057828838834188) (lf 1531274456545656852) (lf 3440955)) (node (lf 3422773267) (lf 12282282134) (lf 1585320401457348688) (lf 3449251)) (node (lf 102814874558611) (lf 106115691372719) (lf 132507057873069) (lf 13087506460)) (node (lf 123708011454621) (lf 972891882211819716) (lf 140754603065566) (lf 131953878499386))) (node (node (lf 92919001325701) (lf 7449600047) (lf 123709622509721) (lf 3244363)) (node (lf 10537345173) (lf 94905178124558541550600218) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 51131384569877) (lf 1581121) (lf 140203773452463) (lf 109962437656616)) (node (lf 11611185315) (lf 1053962173398220994) (lf 3252619) (lf 13423370312))) (node (node (lf 112711552868493) (lf 106114751783085) (lf 68725987057749) (lf 3359063)) (node (lf 118209782210711) (lf 35738221912093) (lf 7584145509) (lf 14362402902)) (node (lf 2080595991) (lf 1153027620231151776) (lf 1153054011731837104) (lf 11543412780)) (node (lf 127005875364007) (lf 15906480269) (lf 3326223) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 16107044948) (lf 1597587) (lf 1597587)) (lf 58826892337187) (lf 132505178546321) (lf 3522861)) (node (lf 10805715085) (lf 1548437) (lf 105785658223678075989245982) (lf 3359083)) (node (lf 972861642219094152) (lf 69823350956063) (lf 16040960235) (lf 117657945423896)) (node (lf 87045020344130017658339344) (lf 98531217785703672605851654) (lf 1711436586065559612) (lf 131953610063926))) (node (node (node (lf 73735) (lf 1015908) (lf 73735) (lf 73735)) (lf 95119232770189) (lf 1540278906820018198) (lf 3522881)) (node (lf 84672462880915) (lf 3691323417) (lf 123710025212121) (lf 3391869)) (node (lf 120409073901723) (lf 140200686117023) (lf 130307833036972) (lf 123155772080156)) (node (lf 123708011454609) (lf 972891882211819656) (lf 140203706269886) (lf 13087801408))) (node (node (lf 110511187435657) (lf 11745452199) (lf 119311374549144) (lf 3490125)) (node (lf 1237015) (lf 104466222637226) (lf 7315693637) (lf 11543830572)) (node (lf 86322065875085) (lf 4362592289) (lf 1974385) (lf 123156577386536)) (node (lf 11611185285) (lf 5436448781) (lf 3350935) (lf 15033983072))) (node (node (lf 918828891648401540) (lf 132504104607919) (lf 68725718556749) (lf 3359067)) (node (lf 1253401) (lf 12953559227) (lf 925799) (lf 15435874311)) (node (lf 10805829787) (lf 581699) (lf 1153054011597390000) (lf 126455380754476)) (node (lf 8486322024707295297670) (lf 909391) (lf 3227927) (lf 13422788680)))) (node (node (node (node (lf 4630618117) (lf 14362116182) (lf 4630618117) (lf 4630618117)) (lf 129204227498147) (lf 6107603027) (lf 3424567)) (node (lf 11879456905) (lf 4228309043) (lf 123710025162911) (lf 3285391)) (node (lf 32437673631771) (lf 69823216705583) (lf 1941613) (lf 131951596797976)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 69827243663423) (lf 12482797626))) (node (node (node (lf 1122439) (lf 139653412798566) (lf 1122439) (lf 1122439)) (lf 130304812884109) (lf 119311441649815) (lf 3227973)) (node (lf 46731190542357) (lf 532521) (lf 141302345474265) (lf 3506557)) (node (lf 981886983952621714) (lf 140200551866543) (lf 69826438291503) (lf 10469998620)) (node (lf 87650737709102135901454371) (lf 876623) (lf 141303419248833) (lf 12885590080))) (node (node (lf 7379454313395251101828) (lf 16040452263) (lf 6107586587) (lf 3260753)) (node (lf 87421443301523) (lf 104466155389082) (lf 7449927779) (lf 12885426183)) (node (lf 6936696433977169445004) (lf 106115691421857) (lf 141303419363565) (lf 11275305000)) (node (lf 96218610196643) (lf 14832771277) (lf 3178761) (lf 15436636262))) (node (node (lf 647215) (lf 106114751766673) (lf 123709890863261) (lf 3277151)) (node (lf 10330320810210796666888) (lf 12685107357) (lf 843817) (lf 1106044)) (node (lf 10671579287) (lf 1630403) (lf 679987) (lf 102266795671606)) (node (lf 401449) (lf 1958095) (lf 3490073) (lf 14362001487))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96768366002340) (lf 62128917192777) (lf 3522845)) (node (lf 1433759) (lf 132503030800529) (lf 1826911) (lf 3408225)) (node (lf 119307817394327) (lf 12684992669) (lf 925769) (lf 100065759117336)) (node (lf 14966841503) (lf 46734412128261) (lf 8389615675) (lf 12214460470))) (node (node (node (lf 10000375941) (lf 15033204832) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 1531274456545771588) (lf 3309881)) (node (lf 1204243) (lf 104465886920854) (lf 9371954918371161129118) (lf 3391859)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 68726792429613) (lf 100066027552796)) (node (lf 123705863938201) (lf 44535120453641) (lf 141304358887615) (lf 123157785346106))) (node (node (lf 79791760605864921497911300) (lf 8707709976289488437388) (lf 118761685827734) (lf 3342663)) (node (lf 10268876947) (lf 34638576050203) (lf 9445746397716005191840) (lf 3441023)) (node (lf 18143888187405) (lf 9371810785588751483038) (lf 132507192058031) (lf 105564391079976)) (node (lf 1351717) (lf 1794243) (lf 3187075) (lf 131954281152576))) (node (node (lf 9887797121270329483268) (lf 35737416605713) (lf 1810525) (lf 3424597)) (node (lf 118209782161559) (lf 33539064438813) (lf 15973802150) (lf 688135)) (node (lf 2214846487) (lf 141300197728433) (lf 141303419347121) (lf 11543273516)) (node (lf 127005875314855) (lf 13758931085) (lf 3244303) (lf 13422420040)))) (node (node (node (node (lf 1204359) (lf 15033172052) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 132506252353741) (lf 3227943)) (node (lf 5435957261) (lf 3959840787) (lf 53332690001951) (lf 3228003)) (node (lf 119307817394313) (lf 69823350956091) (lf 7449960547) (lf 109961363914776)) (node (lf 53328528777241) (lf 109964384813188) (lf 8255135803) (lf 123157516910646))) (node (node (node (lf 13221666949) (lf 139653010145376) (lf 13221666949) (lf 13221666949)) (lf 90673421238059478307602444) (lf 1761367) (lf 3522875)) (node (lf 5570256915) (lf 104465886920854) (lf 1585320401457348640) (lf 3187075)) (node (lf 120407060603027) (lf 106115691372703) (lf 132507057627309) (lf 109961632350236)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 140754603065534) (lf 12483264570))) (node (node (lf 110511187370117) (lf 11879702695) (lf 119311441666201) (lf 3293515)) (node (lf 10268876933) (lf 94905178115550791936065562) (lf 6778806307) (lf 10470088732)) (node (lf 85837127663781805736280084) (lf 4362592317) (lf 8855513644349823500462) (lf 11274936360)) (node (lf 11611218085) (lf 5436448837) (lf 3260675) (lf 1597519))) (node (node (lf 95118293049477) (lf 132503030849709) (lf 53332555767837) (lf 3408215)) (node (lf 6715326495144419672198) (lf 68723839311917) (lf 843877) (lf 15033491552)) (node (lf 6375596059) (lf 1153027620231053472) (lf 1085498367919390896) (lf 117659287601196)) (node (lf 6715398561535624495238) (lf 663631) (lf 3277077) (lf 13422592072)))) (node (node (node (node (lf 1597603) (lf 1015892) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 132506252353681) (lf 3178801)) (node (lf 11879456909) (lf 1351829) (lf 123710025195735) (lf 3309933)) (node (lf 972865490711134344) (lf 34638576148527) (lf 15906726059) (lf 123155503644696)) (node (lf 88521357631641) (lf 127008023060679) (lf 14020088513050138345532) (lf 12214829110))) (node (node (node (lf 188423) (lf 17046683748) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 1540282755446259734) (lf 3547567)) (node (lf 1220629) (lf 450601) (lf 123710025212113) (lf 3416479)) (node (lf 120409073868947) (lf 105015911309487) (lf 131957301805228) (lf 10469802012)) (node (lf 8264866511433774596240) (lf 972891882211803272) (lf 141304358904033) (lf 109964048269376))) (node (node (lf 110512261177481) (lf 12819226795) (lf 123159866572952) (lf 3178833)) (node (lf 84022336846697872777953286) (lf 104466222637210) (lf 6778560549) (lf 12214255623)) (node (lf 88521223348365) (lf 4362575905) (lf 7584211053) (lf 11275108392)) (node (lf 774711505958748292) (lf 7315497029) (lf 3514795) (lf 819267))) (node (node (lf 918828892453707908) (lf 106114751766697) (lf 51132995575837) (lf 3490139)) (node (lf 1677910037) (lf 106115557187757) (lf 7584145481) (lf 15436144742)) (node (lf 10805829783) (lf 680003) (lf 1007699) (lf 131952938975276)) (node (lf 1384489) (lf 1712335) (lf 3277079) (lf 139651399532616)))) (node (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 129205167038635) (lf 5704933395) (lf 3506487)) (node (lf 14026940553) (lf 3691405335) (lf 140202833862815) (lf 3309935)) (node (lf 32437539397651) (lf 69823216705567) (lf 68726792478821) (lf 10201563160)) (node (lf 123705863954585) (lf 1646665) (lf 1720444884832075870) (lf 13087752250))) (node (node (node (lf 1237127) (lf 16107143280) (lf 1237127) (lf 1237127)) (lf 6936768500368374268044) (lf 122609976533143) (lf 3162439)) (node (lf 46730922074117) (lf 532505) (lf 123709890896033) (lf 3539325)) (node (lf 1286173) (lf 140200551866527) (lf 110620845065368920025317422) (lf 139648446742556)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 141304291786976) (lf 117660629778496))) (node (node (lf 1155085) (lf 16040583343) (lf 104576584825608357357961242) (lf 3342673)) (node (lf 100615582834835) (lf 1548349) (lf 6913024071) (lf 12886007872)) (node (lf 8117414157133615939732) (lf 141300197744829) (lf 132507192107217) (lf 139649252048936)) (node (lf 100616656707747) (lf 15906513101) (lf 3227913) (lf 16107044931))) (node (node (lf 9961593105864873607174) (lf 132504104607917) (lf 123160135155916) (lf 3293535)) (node (lf 88520954929301) (lf 103916399599773) (lf 925797) (lf 17046757502)) (node (lf 12819095707) (lf 1613893) (lf 1666398938913718322) (lf 105565330604086)) (node (lf 97318121824421) (lf 1712209) (lf 3195163) (lf 819279))))) (node (node (node (node (node (lf 1204357) (lf 1015887) (lf 1204357) (lf 1204357)) (lf 92919873962120) (lf 62128917192721) (lf 3178785)) (node (lf 1695903) (lf 132504104607889) (lf 53332690034775) (lf 3440993)) (node (lf 119307280507017) (lf 864795044787617948) (lf 925737) (lf 102264782405656)) (node (lf 1318945) (lf 55531042021381) (lf 8523833451) (lf 13893025846))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307651620) (lf 1531274456545771540) (lf 3326265)) (node (lf 1543675923) (lf 12752183462) (lf 9371950412022486253726) (lf 3424627)) (node (lf 87421711769747) (lf 106115691405471) (lf 68726792233005) (lf 102265050841116)) (node (lf 106113677893777) (lf 5436416069) (lf 141304358756543) (lf 12483067962))) (node (node (lf 84122371432581) (lf 3288719403) (lf 122060220711062) (lf 3162443)) (node (lf 10537312403) (lf 94905178124558541550665770) (lf 9445746397716005126304) (lf 3506559)) (node (lf 33537319477269) (lf 9371810785588483047582) (lf 140203907735727) (lf 11274838056)) (node (lf 95119098552483) (lf 1925315) (lf 3195139) (lf 12885917760))) (node (node (lf 86321394720901) (lf 91882494649641645491159056) (lf 53332555817045) (lf 3490133)) (node (lf 100615985488019) (lf 68723570860077) (lf 130857387475110) (lf 1106004)) (node (lf 4228128799) (lf 869299194305052832) (lf 132507057660081) (lf 13087637548)) (node (lf 100617059360931) (lf 15906611405) (lf 3260687) (lf 13422461000)))) (node (node (node (node (lf 1335431) (lf 819284) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 132506252353737) (lf 3309863)) (node (lf 5436088337) (lf 12684927125) (lf 69825498701855) (lf 3342691)) (node (lf 720660063086346376) (lf 69823350956087) (lf 7449960491) (lf 10201194520)) (node (lf 53328528777233) (lf 112163408068740) (lf 1711436586065690716) (lf 12214632502))) (node (node (node (lf 13221798021) (lf 15435874404) (lf 13221798021) (lf 13221798021)) (lf 103915728511147) (lf 1540282755446358086) (lf 3350935)) (node (lf 10134659219) (lf 104465886920854) (lf 1585320401457250336) (lf 3219847)) (node (lf 120409073885339) (lf 140200686117047) (lf 131957302051020) (lf 10469670940)) (node (lf 123705863905425) (lf 936859236700815496) (lf 140754602934462) (lf 139650460008506))) (node (node (lf 110512261111941) (lf 12819243183) (lf 123709622395033) (lf 3342667)) (node (lf 10537312389) (lf 94905178124557991190806554) (lf 106993846205060452603936802) (lf 11274616839)) (node (lf 85837127663780156267462668) (lf 35738356260897) (lf 9372026984762365821102) (lf 11274977320)) (node (lf 95119098552453) (lf 6241787981) (lf 3293443) (lf 1597524))) (node (node (lf 112711552966797) (lf 106114751783081) (lf 68725987057741) (lf 3424599)) (node (lf 7895918115861830975622) (lf 68723839311901) (lf 6913040457) (lf 819207)) (node (lf 4228112407) (lf 1153027620096835744) (lf 9445818464107209818288) (lf 123156845821996)) (node (lf 8486285992611741450374) (lf 647239) (lf 3162391) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 17046683732) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 8265082710607389065360) (lf 3309873)) (node (lf 14026940557) (lf 12617810068) (lf 140202833862875) (lf 3211631)) (node (lf 972865490711117960) (lf 34638576148511) (lf 16040943787) (lf 10201366552)) (node (lf 106113677910173) (lf 7896134315035445444742) (lf 1711436585126035516) (lf 139650191573046))) (node (node (node (lf 319495) (lf 131956831289446) (lf 319495) (lf 319495)) (lf 130304812884133) (lf 122610110881991) (lf 3178821)) (node (lf 46730922074131) (lf 450585) (lf 123710025212065) (lf 3441021)) (node (lf 981871590655615122) (lf 105015911309471) (lf 1957999) (lf 126454307012636)) (node (lf 8265006124671624773776) (lf 647245) (lf 141304358904001) (lf 12885549120))) (node (node (lf 110512261243017) (lf 16040452267) (lf 6376104027) (lf 3211601)) (node (lf 84023517438318590189256710) (lf 855787295844155546) (lf 13134568224772871192612) (lf 12214919222)) (node (lf 121506572181645) (lf 11806208975238779502624) (lf 7584210993) (lf 126455112319016)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 3547567) (lf 1597540))) (node (node (lf 647185) (lf 97318390276241) (lf 68725718556701) (lf 3211615)) (node (lf 2214797335) (lf 106115557187741) (lf 7584145449) (lf 16107044871)) (node (lf 12819112095) (lf 811075) (lf 1007667) (lf 11543740460)) (node (lf 335911) (lf 1695943) (lf 3326231) (lf 688207)))) (node (node (node (node (lf 10000343173) (lf 131955757547606) (lf 10000343173) (lf 10000343173)) (lf 102816082649251) (lf 5839151123) (lf 3522871)) (node (lf 11879587985) (lf 4228309015) (lf 140202699612375) (lf 3342703)) (node (lf 50029725442067) (lf 69823216672815) (lf 68726792478765) (lf 139648178307096)) (node (lf 123708011454623) (lf 44535120453701) (lf 1720444884832075838) (lf 109963645616186))) (node (node (node (lf 1368199) (lf 139654083887216) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 122060287959238) (lf 3227975)) (node (lf 46731190509573) (lf 335897) (lf 141302345474209) (lf 3359103)) (node (lf 18143888236565) (lf 140200551833775) (lf 132507192090855) (lf 94569274638376)) (node (lf 11476967587) (lf 1679555) (lf 141304291786944) (lf 123158187999296))) (node (node (lf 24740957921293) (lf 1450033) (lf 14967087323) (lf 3195219)) (node (lf 118207768879251) (lf 35738222026797) (lf 7449927751) (lf 13422362631)) (node (lf 8117414157133615939724) (lf 141300197744817) (lf 132507192107185) (lf 100067101294636)) (node (lf 127004935774371) (lf 14027432077) (lf 3326221) (lf 16107724912))) (node (node (lf 1302673) (lf 132503030833297) (lf 123160135155868) (lf 3318163)) (node (lf 84122774184073) (lf 12953559213) (lf 7584129065) (lf 85772107743256)) (node (lf 14966579355) (lf 46734412161093) (lf 8523849851) (lf 12214362166)) (node (lf 97318121824393) (lf 53331750395977) (lf 3244315) (lf 1695844))))) (node (node (node (node (node (lf 1335429) (lf 17046683727) (lf 1335429) (lf 1335429)) (lf 96768366002312) (lf 101553901283135817486237712) (lf 3211553)) (node (lf 927837191354318982) (lf 3959873587) (lf 69825498701915) (lf 3490145)) (node (lf 88520954912905) (lf 1564735) (lf 598057) (lf 105563317338136)) (node (lf 18144022470681) (lf 97926681079912863791333380) (lf 8523833435) (lf 12214501430))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651596) (lf 1531270608053633044) (lf 3359035)) (node (lf 1812127763) (lf 12752183446) (lf 1843297) (lf 3252619)) (node (lf 102815008792731) (lf 140200686117051) (lf 110016382146554406048989228) (lf 105563585773596)) (node (lf 123705863938193) (lf 119310502125705) (lf 140203773386943) (lf 126456320278586))) (node (node (lf 92918464454789) (lf 7449468971) (lf 123709622509769) (lf 3195211)) (node (lf 86321931657349) (lf 94905178124558541550665754) (lf 9445746397715736690848) (lf 10200743943)) (node (lf 51131384602653) (lf 9371806279240076607646) (lf 140203773485287) (lf 13087604776)) (node (lf 11342749859) (lf 1925339) (lf 3227907) (lf 139650862661696))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 68725718605909) (lf 3539285)) (node (lf 118209782145171) (lf 68723570860061) (lf 15503769766) (lf 14362001415)) (node (lf 6375612447) (lf 1153027620231151792) (lf 1153054011731837136) (lf 109962706092076)) (node (lf 127005875298467) (lf 14832738445) (lf 3293455) (lf 117661166649416)))) (node (node (node (node (lf 1335443) (lf 15435874388) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 123709085524113) (lf 3457325)) (node (lf 9731940489) (lf 1548453) (lf 105784551419033653416149022) (lf 3424613)) (node (lf 972865490711134356) (lf 69823350956079) (lf 109412288176133265261609002) (lf 10201235480)) (node (lf 53330676293661) (lf 1630279) (lf 1711436586065690684) (lf 126456051843126))) (node (node (node (lf 7231862348606289805445) (lf 16107044964) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130304007577771) (lf 1540282755446358038) (lf 3408193)) (node (lf 10403111059) (lf 532535) (lf 1585320401323032608) (lf 3375485)) (node (lf 102815008776339) (lf 140200686117039) (lf 131957302050988) (lf 117658213859356)) (node (lf 123708011454617) (lf 972888033719779464) (lf 1153061708313116862) (lf 12885450816))) (node (node (lf 92919001391241) (lf 16040468655) (lf 123159866687688) (lf 3457357)) (node (lf 702645114753925252) (lf 105015911211163) (lf 6778806341) (lf 11275395112)) (node (lf 85837127663781805736230924) (lf 4362592305) (lf 9372022478413690945710) (lf 117659019165736)) (node (lf 11342749829) (lf 7315529805) (lf 3326211) (lf 14362894422))) (node (node (lf 918820095555379332) (lf 132503030849705) (lf 68725987057693) (lf 3490135)) (node (lf 7896026205551422750854) (lf 68723570745373) (lf 6913040425) (lf 1106020)) (node (lf 6375596055) (lf 565315) (lf 1153054011731607728) (lf 11543543852)) (node (lf 8486322024707362447494) (lf 778319) (lf 3211543) (lf 131954818023496)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 5839167571) (lf 3359031)) (node (lf 10805715081) (lf 1499191) (lf 140202833862871) (lf 3244399)) (node (lf 1269787) (lf 69823216705591) (lf 130857723322538) (lf 126454038577176)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 2089087) (lf 105565599039546))) (node (node (node (lf 581639) (lf 15436054630) (lf 581639) (lf 581639)) (lf 130303739076749) (lf 122610110881943) (lf 3195205)) (node (lf 46731190509587) (lf 4362412057) (lf 123709890961617) (lf 3473789)) (node (lf 981886983952629915) (lf 140200551866551) (lf 69826572574823) (lf 131951865233436)) (node (lf 1335331) (lf 745551) (lf 141304358772929) (lf 13893107776))) (node (node (lf 7379382255801213173892) (lf 12819226791) (lf 6376087579) (lf 3244369)) (node (lf 84023517546408279781031942) (lf 103366643761306) (lf 1892455) (lf 12483354682)) (node (lf 121508719730829) (lf 106115691421873) (lf 7584194641) (lf 131952670539816)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3383707) (lf 15435874371))) (node (node (lf 647199) (lf 132503030833321) (lf 123709890977949) (lf 3244383)) (node (lf 2214797333) (lf 12685107373) (lf 843849) (lf 16107233392)) (node (lf 14966595743) (lf 1614019) (lf 811091) (lf 139649520484396)) (node (lf 335909) (lf 1827023) (lf 3408153) (lf 1695828)))) (node (node (node (node (lf 11074084997) (lf 14362312790) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 3178809)) (node (lf 14027071633) (lf 11437260579116744491030) (lf 140202699612319) (lf 3482023)) (node (lf 50031738724379) (lf 69823216672799) (lf 68727060930661) (lf 92369446043676)) (node (lf 88521223381137) (lf 4899528773) (lf 1720444884831944766) (lf 12482936890))) (node (node (node (lf 1630343) (lf 17046683772) (lf 1630343) (lf 1630343)) (lf 8707709976289488486540) (lf 999917878962077846) (lf 3260743)) (node (lf 10182728842672787832836) (lf 1405158271735889944) (lf 9445746397716005191888) (lf 3383707)) (node (lf 18143888236557) (lf 140200551833759) (lf 140203907735787) (lf 100066832859176)) (node (lf 11476983971) (lf 1794253) (lf 141304291655872) (lf 12885721152))) (node (node (lf 24740957888517) (lf 35737416622125) (lf 14967070875) (lf 3375445)) (node (lf 100615985504407) (lf 35738222026781) (lf 131407143297191) (lf 13422878792)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 132507191877809) (lf 102266124582956)) (node (lf 100617059377319) (lf 14832738501) (lf 3162383) (lf 1597564))) (node (node (lf 1433745) (lf 106114751733905) (lf 121510666272924) (lf 3342687)) (node (lf 119307280507029) (lf 12953559197) (lf 827465) (lf 92369177608216)) (node (lf 12819095703) (lf 55531042054213) (lf 8389615723) (lf 13087719478)) (node (lf 97318121808009) (lf 62128917192781) (lf 3277083) (lf 15435874383))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1332203c3eb080d0e1e1b783868a770fc429d449187de1242247c3ef091d010e0188042872300dc1c840d78066035a06ac03301a9105619b85b0849f0fe412743f787ee243a02cc03900b1015e01c805687e70fcc20a40ed807603b2077c03b01dd03ae01d80ea90b7094442d41ef807a07ba0f6c03d03d9152e1fc854a83d700f40f541f1807a07c2251c3f709450e261bb838887170ddc1c5454d87f21532252c3f7094912861fb84a087330de41cc439586f20e522a7c3f90a9d0e5e1bc839684ab09544ae499f865a16d41b5499d925e1642499c393126517962f2807a91a316e446845c58b8a000a4cdc5010a0a20ba10cc219047918ae319862a8c4f1afc313489b813a226a42fc0e7054d157e2af85ae84fb1afc42f426b84fa09ac043468d800613342e7862d0d1917f610b82d08b8f048400185c70bf9191e1dd853b0c8e1ab434a4999809e25ac08a83e7132f008c039499581d20a9a4c9c9290b2110fe071843e854700ec01e82a2932311344c7c05502290f661ec83e50ad926361c987c0931704d416946058b6a15042b4439d89520e74216419180f606442ef86ab0c09262603f807d068d261e2a385aa92f715f42c845e58d3217923d6c7a30f5a12243d0497592ea25ea1c6c377071926162a0856e930704ec23f498181ba11024bfc4170849231e15382a501be231a4bec0db021925ee2b7857107ca14441e44979860e14d42ce486d8a6a21b24bbc32b0652021a4b9c9730a0e13dc3aa497586ee0de41d449738e9213e43f6489784fe225a4b8c33d067e021a4b7c40f098d25b6071811292d7013c050496987f20fcc2b7489d899e108a332c665113a16524b3c5910ae6108a4b2c38f12c7105c21849618a4614844174549878e11ea240c1e10a92138a23ec481077e11f24afc4830881257628a821e92b7071410b823a92b3085c0e049578252056a4aac1e10a86138a4a9c28312a3014c103494f8afa167a4a6c067033e057a31cc6a70c71252e3e1894989f61efa4a3c1e30c6f01541034607832218dc35686068bb71a9c2ed494580aa0eca4a1c54109c1250615c875a927f160c49ec46f0b21193632683ba91330aa41538257113124ee22083a7088924e60ef82a4926f24c44768590926b0bfc14a493380aa0eba498c469084924be2b98424925b120c222492b8b2624a64768424924f076c43c492584f209a404345f9913a17e22f0c5e100f504e60be8138924710242b8492183c60a9248fc0e70551247620b84229237038c221491981c60a9a080c1010401245e0ed82a490c3066c430491581c60aa2334c6bf0cd1244e19082d2922306ac13f836a921f05dc486c09d010d242e07084409213060c043490781be021a432c8650c4d24162758732920709bc04349018a82078c27148ff8726138247ec28504e2021a47dc411010d19160718440849f027412780868b87170c32283ba91f315f42c748f7882e10ba47ac589058923ce2ba859e91e31514137856e91df06840d187bc91db1ad4331c6a90cc523ae46e808711d3049c19a82d291bb085446e48e784da0d9412b820691cb0e4c22248e38a4622c2470c6470775237e17b82d291bb0ccc16842dd85ba1eaa19cc3390676021a46dc3170f8d175e2eb8627058d236610b82d6864b0c8c19248d78912167a45fc17105a60b5c0ba88be91ab099c043421d83b208740e048d3866e0a9a468c40d089a1322467c6bd0d5d23361978331010d232e10381bb0411232619082a6918f077c04348c5842e08f2461c26f040d230622681a3022522fe1298086917b072c13b820891770cfc15348b983c6081231fc6990c7d22de2be88b58a46163a459c5830b2122c6115860f0b1d22be0ed82a8915b076410048ab865a16aa454c015114f0ddc1bc83ae914b08ec11e83e900dd0c961928086914709cc0e582089143077c301489f83b60a8a44ec6890d71226e126889982ea021a301c329054517562ea86028c1f1adc34f860e912f09b40434895864e0b4a449c3b1075e0f5c1c648918726139a447c46b085121d62f785fb8d5a17ea330c8750cc1223613981cb0401222e445827304ee1f0a445c76105021dca444c1cb0edd1f363e680148f3710341d8468f8d521a3a36bc79b0dae0052443c7bf035e208a442c743035e1d42441c2810add17b635585ec91031af4340487f82fa04d243ec3170b3d21ee03d83bb0bc21ab43234879854a0aa40bf80ec8d0f1a24343487789561ac635888758d661a0a30ec5d50c3921ce395887188d6063c25546bd8d7e1af2437c489095521b6241859a8c331aa430c486b83c6139a434c42f10cf1b0c336c6a90cd91a862bd85910d42219635f86ae90c711d42c84861835a021a428c32d10a1217e350857a8bd30a040cc836a8bb301ec02185df0d5617622e8c07b0ba217a242ec46f0955216e0df81f090a30cc41408087009e214242cc37b084d174e2e986648c5f18bc42bc6b30d61185e35f861683a7001400781d290ab000c03d85c50d5a17822e4c0030b8f17242e346318baa18c2429c6b30cc1192600183bb0b8e1a9c3244851840e08240dd81f0909f160c2c742cf85f60b3c11f484d89d614043f681e30e91212e0f1820690931e743d2879f06fe108a1e2c3c50029211e422882d09e220ba422c4fb09d620d2421c78d09f61e42420c2af0db5) (ReplayFast.packedGroup 6 0x3d633880c50e6503ce20b80f301ee03d44e18930944b0d4443b4a2385d622da079c46909561a04341866910a623dc079897e94430f841c64a1f8a6a139250ec2f513d60d924e1c9c311ed1356129821e8843163435a868f09aa108435049c7938e12aa50dc207119607c250cc4890cd21af447b829d11ad03964bb80e4942f0c0c14a40e581ca021a2fcc5f901f12856288854e9427215c45b4a11850e0c5c14f40e581ca0a9a507c05504112836029820882f305e40764a0b83ce0aa2504c0590225281e087801d02250086010838c940b11d44bf4a03840602641024a018afa27fe2378876927b15f449e490d8316122442e46618cc212a20b8c171121927f61298257038127ee17182c6843314a410c49f9925e16324fbc27f04da25dc04382ab81be0aaa4fac0df022527ce08a817302210886121823b0a5208824f5c1a513d527c629e88fe93df0a0410149ed8a7a138a4f5c195010d27a60ad815907ce01c24f3c5b9081a15ba47dc98513c623ea4f2c1a106d9093e196836906ce274412749e38a8216a40c185aa93c3037c45d49df90ae214c21185730b25277613b856893b711a425548818b3e220425549d9816a02ec2e249d78da2056a4eac307030a0d924e9c8570cd527460b982a6939306940ca8977139124de20b8469126d21de43b8590938f271c34140a5814a034a4e6c687073a108a4e4c92506cd186e1ef838c8c33186c30c864b0d862722434c2a505520c1c06888690b41198633084228b0b16144e649cf882e10b24e6c58710f50ffe20283fe939715dc26a49c9885e15cc46b49c790a610924e2c1a504fe0db24e1c8530cd5212620b88489383073c0e386d6937f073c1e249bd8ef2160c3c949bb8af61ad2494c0b908ea24a44b449b984a206fc10f49038506240a075c17301d526de20683b2920f25dc15282a703d2241a4dac2ff0e4926ce244859a8fbf19a435e842d0fbe166a4d3c0b908ea269c4b449b184f60bf41b649af8832119c4d2859093431cd406689a0935b1c8c0668690935711a44d3858c856f0ac415b877a830f04640c3814a9353215c2c8445b823e116a4d3c6b50cc610a24d2c6b50cc6108a4d1c501057a1c524d0c735018a19ea0b7c75f0a461e920b1c16302de12aa4bac6950a750eee3fd83ba92d3160c173886292bb14fc2d4469383ce138a293c3170b390eee29383bb0d25243e39b83030ee523ae17f82fd0e41238639880c5019a1a8a468c3eb07de12a21b7c37306de108a45fc51f101921660598858914f1fec3e986ed10f51f861b687e106d121d619682a68fef14d447f46ab8fee1aaa42dc18d095d0dd61ba82870ef9119623284aa879b0f341e5842887a70f4c214450b8a16166a0a3c1470849115620c84550849116e20c8465090e116a0b3c16502ce167a42ac3f107de166a1bac37306ea09f2213c427070a1712428c1d105291f8619588fc8f6f1a0425546ab80121aaa3a3c7b70e8d1f7e1c7853509c11f7618783110b99170e20385c30ca51f662c4830b11ad1f563c280130012004434847d184ae07b23e7c58911ad1f360078007019d1f2e27084e704b215323e4c59b10ce10b23d8c5370b391dfe2e6863d06e11d9620d84248e8f004c00880090d150ffe1ff887a8e53029c090887501a91aae00986aa8e131a0437cc48309551bae10688548dd310a4257837b07f60eca2a3c54709c11b9641186e18a021d4236fc74b0e8a2152368c179015e03ba365c33705b11b26028841101411ab635682d285ab049c19a82d48d7f0cdc16846b3808e0282134c2f304d209e41928087024e0b52356c13307851aae00886888d5312244a746a78a52004c33846a5865e2142042c2fb11d502060408084802b1bdc00a46a38dd61a8a34fc6f90d3d1a6636486988d231b54348468b8db61a2a344c6e50f9919f637486888cf71bcc33e46738d9619ea338c6ef0ce519be37d86708cbb1b3c33746598da21972316c6df0cb10f26370862c86f300fc1bc4399807a216a1cbc3f507310e561fa839487230fd41cb437187da0dc41c8401380260f22004c0090791004600883c8802b1f7400a46a38fa2005234fc7df00291a6638480148d231dfc00a468b8f620052344c7cf002919f63ec80148cf71ca400a46738faa0052338c7e1002919be3a380148cbb1d9400a46598f920052316c7cb00290f0e1e1801486f30de400a43bd877a00521bbc3770029173e31685ce8c4b18b431246018c5a18022fac62d0be9177631685dc877719f41dd407b8cfa01ea001c67d0005194633e867a8c8319f432045cb8d32172a327c6990cb1133635384cc8c171a9c30545f18d4e17c231ec6a70c79107e356841e8c771ab447045c58d5a17122efc6ab0bbd18ce355863a8c2318cc308457b8d5215ea304c6b30c11179e34485e68bc71a242f1464b8d1219ba1eac69f07a9143e35f850e88b71afc22d41b98d7e06e22bdc6a50af51826351857a8a1f1a4428744cd8d16133222dc67108b5179e339845a883f197420f43d58c9e0f522f1c65107a90eee32583ba837318240dc407b8bce01ea2efc5df00f517362f1807a8007173400145cb8b96000a2e7c5cf0005224e4b489748c8f0fc43234085810a22fa2ecc8a7112500c601885d8909b06bc46841d789fe2132069c03301a500d601a81d6883f0dcc20f44cd86ea)) (q (ReplayFast.packedGroup 6 0x173624488f6828f05140a34537882e12244e3452f91da1632265c0c9126906e626581b883d706fc0f543f986a60d2c44043f581b60aa217dc3f507f2138417d87fc89fb072c14a44f58912235c4ea84aa89e7088c29842fb89d6200216ac4f310590b3e17a89c5064a292a15bca45149e021a036c23f0f0a14dc28b806d04831d0c096c2af0e7d01b611f87850a6e04b4036821705f60adc0e482950482032429584fd0e3109a64cd8756847f0bec006821700da04b413482d5059e09ac295823e859f0bec036821704d20b5427a83da84d304b417d800d042e01b429785cd059e226c13481c509ea090409385d6859f085c4ad823f0a560b3a2e6c2fb0bf914be0f9826985f6085c03681c90476070412581ee825b0bec10b806d0b9a0bec036821705ae049c27a87d5025a14dc3a1412d80da085c17d800d039208ec1348217039207043ea812d0f7e14bc3fbc2b30ef514be0f384e90f8104b63ea800d025a004c29482fb00da085c29787c28fab04b4009852905f601b410b82d7024e13d43ea82b90ead1f5617d806d042e0b5c09384f509fa1a9e27d875289fb13f417d8007025a085c036800f03920904353899a8f0b085c0f381c903811d963a685011019175e1f2815c8b9b0724120454989f620c229bc2fb001a085c036852f84d2072411d406d85f601b42fe451783ba14ba27ac00d12b609d446a4237907a1aa441d406d842e003409682fb00da019c009832506720b5c0bd8085068a27f412d82370a2d0f6e16783db105a13d441743db89de13f441a42cf8ea61d5c274875484630f042a4412d85f604b446c40b5816a1d9210cc05b1085054619382d080b7016c0d086d50f0a27ac38182bd0e7e29743c6406b8ade0f6c2b4405b80b609ec1b2806b00b609ec3fb86d50f0a0c94033815d059e04b429585290fa901ae02d827b0fee1b543c28219046214dc51f8365131205ec035808702a22564129823a8463086408b805b04f608c418383648433016c3fb827b0daa1e140ae815b004601b403380c512b21a4410c87d506ca27f4484846084631fdc02d8793137a1de413d86d50f0a28fc4d883650f2a26242dc878b00d602cc3c3846912f6264c35785790bad01ae36a878502be056c49a806d00d605ec11881c9046e021c348825b0256145c3ea405b8daa1e1452f859700b501c610682c880b7016c3fb807102b617341428365131204a43488935038e296a038c05b050a1d7436a878501661e4c51f836d0f2a16e42be878b00e21cfc3c3878d0526148c4d5837f14aa1e02471c483060e253a1eec4690851016e02d813b07ba01c439f80c9018a26b438189af037e071c10143dd80b60a0439f8071857a0324381405b8eba1fdc36a878502be056c02d807107d20f743c98a3f0f2a15f44d9877905ca27e40bd836504ba24d40e188e30f1927e636a878511fa021c1b2825b0ad526ce192812711fa0d92038c7f702be01c43fb815f004a0a523fbc7f70b7206a44d9847914c21e1436a88fd04f60a144fc836894c31fdc2dc81a906d91fde36a87850fee297e3ca8a3f8b6a28fc52c819511f929764aa84eb0f1d1fde3c587930afa118c36a878514be1e34530873f050229742c686af0d7a13ac3c784ff12aa1e044f58365060e235c2ce87f70f112986280878c94bb072c52e42498b3e09242cd4a5f936624d252ec78d0a461d7252dc78d0a021cfa52cc36d06d20a1446649f982f60a540ac802500e12726429885713f126ce4d980cd019203143818691037e06f415e89ef0e7d26ce06680c9018a1c0c34889af857a1cfc3c681c709d607040ee878e92b303140e48690924f04b4169463d8a260b422e6c1a500ca057a29bc79305b6001c002813b0ef20b943ae81d1135a0a5206bc5e50be6035a299ca45054a070412983428a5f07144ac439d809e0432099c00d124d002e005813282db11a42be85910d5e1af44d98669082e122421686b50cc6108c35c8687073a235c12488f702da0fc401984ab095202342e6863d06e20f2c2ef86530a6e101a1ffc52f078214ca180c30113910fae1f583fe8d630bb435840e580160392493c00f124d1a9e29586a68dbf1b3436f489994762262166c289059924fe173893e8b1716044d7445b8b16116a040c07d01010e5e01f8396872300fc1c842cd8b06083c16649b7889a26da52bc1bf03d928ce23a8a328d5b085416844f389e61faa21bc43b086e0eaa26ac32305ae06f410f41338266003c00283c70d5a135416b4a5584fe2832529c321054922460f1889090f328ec43c4395807e0e52528c977132a021a527c1df06660a92023c27f008e0822526c2db06c9292e1b3836904da27aa524c1dd09c5284e50986c0948f039c2224a45855205fc1524a4383061112520c57d0b350fce2b4856f07b6027c1f94a158ae228542b740f58e66033407a4a3f86da0d9c19789ea947b105c23a80b9125510d64a18541072a10d42d446b188de063c358496790a6215c4b34a3b807600f41544a39831611bc358c4af0d62165251bc1df067a0a920e6c275008e07341044a35815a0a9a519c583125528c60f182a8945f148447c4179815e05e2436c39311fe21b421e4a2d87c215c24e3c18f08d6271a307c60f044928ae0e381cf0cdd03ce24480f2945309542d84665817211d43328424944f02e44e1c4751325) (q (ReplayFast.packedGroup 6 0x198442348e9905a20d627d88348cc325342ec81cf04110fe60718a67123622bc1fc4403816603244e3872a85ab23a400b81e50722246c51d89f505aa29ac2448a6d101e1fb441a841706fe100c3308469106d29b627b84e90fdd29ae275881a93eb257c4a682091196073c33d89ad89d619c24afc0c301b604424a6c89b0506037c3c289f48a6f13dc3f5423f88220ec20f2c23f03ca011226ac0c307f3032c1bc41e583ca005c1fc80b305721d5406180c90196135438f874d0a6e1d3a26ac0e30886282c1bc43f9802e0ae453387590afa1d3c244874d14a211a41fc433585ee1dd20f2c1e5047f298c3de41e5847e253419a8a6b09ae005c07184430722030c06480cb05520a9c1bc81e5135a0d0c089818312750cd64a68017066a29a406482b90e9e1d6426a871e866b135c071844305520a9c0f6839103ca0c1c19a841d0226061453482b90eb215f4234895f1101253600b894c94d729a415c87410e9e1d64170816c929b2534534c2b90e99253653384d705721d3c3ac816d05b60bac14a873d129a072406881ec94cf038c532c111021e025c3c24a6187f612ba52cc3911235021633781db0409005e04280171072295e2758832838b0714100826704ea021a4d6c175135a0d0a16ac2d5105d292e44d8208810b021400b8a43904a28062758822938b071c0e786a291d3209427b87e8818f031c06086a2810b005c04285850f8110be0e381cf0d1503fe27b87b2810b021400b842f01a2038c06d80ff137e21cc24488e913121cb414a818f10260b6c50048e9891223dc334866d0d021b0c438873509d623a441849bf90e625344c4829505f20c0c52c879e9313071c0e78688929b122447b866d0d8623a441b892d89d620c2439c94d103521a60e381cf0cf910be0428017085e21a402a892d1036203c439873509aa20da496c085085e24b4244894d89d62062496c05509d621cc40c892d10261cb42be81b8925b20c42be846907f205b2474c94f069605b2439c0c914960432434c42f089d1f662d087ed0fa313fc41645a189ee13ac3f5442f810a005c22582a7072210bc49683070b421eb640784f70fc916862d08735031e11ac440857d106d16862d086c50d0e13dc43945a1929e13dc3f8442f819210ba2c2c4eb0f7d14e6027819f02191356176816c8327064c4e2442d8d0219a435e842d09ba1682217c0e314760a9c1548a1f04ae04340278a43010d021600b8085107213e43ad4147828e12aa042c017010a1f0411fc4f90e85021653182b90e9a0ae436687450e96005c3aa8759047e1d3c52882db05c20bb417587410e3e021439e423f802e112c4b941ed85521f44153418985a20a941288a56810b105c2448a3b047e237404281ed01120a941548869060e034407f853911ee253433586690cda118c42986810d8612a4255842311ae0f2c0c48584883b00e44c440179476005c0f182a9054a291406d81051366138c12d854d083a071c4df441d83c60aa408288b8877b096c2714017802e0112156c0c301961a2a00bca6312820ab400b82b90eb21d3c38f83738afa12240dcc18f05da27fa00bc017008b1d0c28087be802f298c4a08a61055a0ef41cd80170d020ae43b287590e9e2944234848906a612aa00bc6690d7a005c3ec8045060e0c2c15387ad0f421e7c06888f6808b1aa40dc401783ce075406484d705f20a5447481c3008a034415082d10416005c0dcc2b90e9d005e3348489085e23dc219857906e610743718689101a0dc40dc801709a90ef622782ad94c2112c15c81d70ea5011650f80c9021a28ec17c82ad11d2023c022815f077a0f0c23d4a6194c2298e15c875094c3250415283070552038c06882b90eb21d3c24486a90d8a192c47b874c94bf1ecc52ec4ff0f7d296e24489ce8eff0fb43bf46e7806600dc4b186e68fb3207c3ec87aa803f01f40ba810d003e01623e7c4890f9e219c47b4a5989121f6436086c510ae192c47b88130ed2288c4064a518e9e05b43a649cd882e1b0436288530c96273250fc103149523a606d8a1e855b0ab44748086855b07a419982ac9497067c3c2453383c6071c2994a3f803e00b41d64a1f825202c250ec9b30f8527e6208898491f7078c47d49f783c623ec10349eb83560664043451f8a3e1dba24ec49d0b51275606e8110938b067c04349b39136212a4d7ca3b10021f524d6c07f036926ae51d8801054a0a9c0f480df010d18d60288634931301440434635833e0452319c3710c6618d24bbc38f143d25c64d2897a92b715042724925924a20bc4acc4ff0fdd249628184fb0fd5242628385010fd5224e14284111125241e2a0856691570e4421e424f849e22aa17dc54109c50b3e17d82ce856f0bec15b406d85f601b211fc2fb047d225e17d889692070bec52c48fd85f628720b8c2fb02e123ee17d89f681cb0bec07248d985f62942180c2fb0601235617d88fa919b0bec4f548c785f6241a44dc2fb12051f8617d87e080130bec004401185f6004244cc2fb1249004e17d801290c30bec4bb485b85f6226a400c2fb12e10ce617d83388ffb0bec46647d585f6231a135c2fb04d51e1617d88988d4b0bec47e464385f62182042c2fb01090c9617d83248c330bec352408785f6021a2e7c4890c311016202885a89ab173c321414989aa0b4a0a2c149028a12aa2ebc1a106c9) (ReplayFast.packedGroup 6 0xa8c3ac81050196030c48b869e810b02141a2820b061a0ae439f86d506960d4406b80a90f1a13ac3c7884309fe25543c08643132102a6186877d0f061b4c2be8311061e035c25380b30192032c06187230d2211d40db85910d5e1aec35a86bd0baa198c0a7814b12fe017c030805d0fba17442e4867f08360474054887b091e142c350420b868a02141a5834f06160c1c1518459128a0ae421682a504160b44392420b8376070c111820b13720f140e78753116e148c307442d860e0c2c1a2845905720a541e1842d01921b5c3a04459851e1162424c74105f21c7a392c9c10e81116618382a3068a0214111830b01ae0d2422c830505720324082874088b30c1c151834501ae0be415c842d0e3e1b5c082c2a7054a041422c46d7860e032c061867303b6227c07e8204885b0c1c15183450afa02141a5834f06220c3c06b84750b221abc35a86690cc610b415382a501a2038c08284590e9e1d4c36b84170a46017421184d31161116615184588daf1b9c3a7875312c613ac27f877e820b037c2268105124a075c525875288b31f5402781ad022910b62be84750b221ad433183070166032c061897f054e038c3a789170cf90d161868703060e0ae437f82a50e2a078c2758716866b116420d8122810b0c2c18380850e360d144a683350f550d161868792810b0c341858345085a1b5c04282f70eb91b5e2be834b06160c1c06b88df0ebe0ae418187410e4a11d42c886b50cc6212406186d690930a8c15387d501c6013c0d687a1022a113442446d78546032c36b81db113e037c07e81c491bf15f41a5830701ae0bdc17c872108ea164435a866305721cf448c876b082e108c1bd82a3054a1f543b781e503c6013c4db8844885b1c1417b8700868b0c3418583070b2e0d2446f894d077a02143ae873f03960d142168294929b25144a682950786032c36b82a50572076c3a0494d928a0ae44a5c94b0396071c0e7865892971cf40e881c90cb90f0e4a282a3052a032406582a7054a0b4c16880df037e0f0c09a494581b60a9a46fc30706160c3438287030e020ae437f82a711be1c544a5817881af035c2cb8349002e0aec3894353928a1ce206bc59706920d4a019c03301ad219e43388f286a70aec00b871b08d20ae415783530e06122438886ff0e2a252e27584ff0e2e22443854945819a1a7a2fec5fd0b1923160e781c7002921ce522889b04011fde0e381cf0d311eb620c841b0241161e2c384870b3d03fe0648a16802f03fc3e38017055e1e52374c0c3019619ba07fc0ff0f7a005c157878a8c6b073c34f40ff802e03fc120c787055e1ee2088c049041103fe07f82db0482005c31a877b0f8a11a40b6897b0f761abc30b8a5f089601543d681d502221ba4104829111891ba614689d5085d044617c80c90f2e04440688a108c6b0b6c34788730fee0abc02a846912f61ae434386b50cc605b436a878906a6120c4c086fb0412081412586350e46063c37480b3118b04544f9809d036918d6064863513e6021a439c2db0d1e05b43fb844b10a30abc3c447f7855e1fda347c2af0f2517f635a83738d1e198c4e5842281ff090400b80ff06e621443e2887314ba1ecc3df85fd0ec20bbc462816d0f7517f63df805509f622f43e14345842e17f416b89fd02f60d12462c57d05de24f435784eb0d7a21b43e048738f8a11a42be872701920a543df81cb0ec2148c2c684eb09fe1abc3e087b30d7a286443687ba90a303fc15783728cc304440e381cf01ba1a7a1b9c77b0f2615f423486610e46063c17681b906e624f424186b50d72260433186870df612bc14a83fb016610a41bd83a5128a1e02330c79308d2032414a81cb0df61d74175816d0f1219841a940ff81fe214415787c514ba1ecc22580550f76252c0b682ef117a1d82428c77b06e6112c3fbc78109fe1e323e7c0b3052903fe3e787f70f8a1c9c2be846901920a543df81cb0ec2148c2c684ff0d5e1ecc50c80fe8fef0abc3e7c77b0f261c8c064829503961d743c682eb02da1e2427f844b0f011eb602a82050f7e100c275898c8df7071c0e786908cc3120c4c0440185a2198416b43eb87d614ec323869d0802174236dc77505c21d7a330c17b026917ae065885086a715f41a9834b14490d4e2be894f11021b041a989a88b97030c065865c8a670724462442d8186032c34844038bb200b41d743738f260dcc3c44241802e09041dec2b90fed0b561578786817f172c2f580be83cb1dbc1bf876681ff112c3dd4085861a0c2c3bc401781fe1bec16a81e501fe0b5400b895f14560ef40658084877b03fc16a801712be28ac1de811513e606d404e8208877b1bec1de81e58092013c02a87f309ee20e40f182b7055214cc0f243bd81921bec4af811513e628ac0cf808703be080442d82a485ab03fc4a087c683cb036c33740ff877a079436d80ff03c6291452f87bf00aa13ec50e40ff877a07943e082d500aa03fa1dec1e50cc200e4027840303c61f5452283bd010d100e0f28661009e005c20180c301b61e140874403802e079433080550722246c5218055009e012401c88730f5a1f5418384030cf6076c45782b701a21f3c3d34403882e122421684f710e218b4201872b115e03444df466183ca005c4af82d510d622e40e381cf06f10fe641184fb104d0b5616a801703ca257c51d83f9072e)))) (q (q (ReplayFast.packedGroup 6 0x73418283370d961e6c2d6400d922e03a40068307066e09741aa862f02dd13f643787c105761c5c4d7804f00fa28dc27e84a70b820a0c416828f0de60ccc4974933905a072c36b892f83ae0802437c8650f8107b600780db03d913f63e082bb0e2e129c2e084fd0e6a032414a868510cb0ae43aa468581921a140e387d1839e19ea27ec837105a0aec38b813b05721d544d7807d05061f4427e82950ee2071c0e785230cf61ac406d894501620fec46985a3026e240c2b547d18526032c06180e90cf51bae18d867e81d3076c07489ae8d0b036c29c89ae8ccf0aec38b465783a2072433d465585661d52326c2c710ca163a31cc44b072d0e1e00d838687c70154102413988be04e2013c02707c60e32300c0dd0885177619689188ba70db41b381ab064915ce2c482c711ea046408d86ea8a4f281c504452183560db21f9ca130d5103ee1b3836d13d6096c1f940eb81f602b407544398b12149a1e8c4750b1a1ae405c85d308510e8e2c1827c845b0b4c11682d8841702640b5c07f08222852091c68510dd022e17c872680c71484020c2ef0b2900060c5847501721ed43d7891f0cd617dc34184af10ba010433386630baa1ad43e8814f12d224f410585950b2205ac04583d10ae615fc326863b0bba180432a86750246124400080a700c603e421885210745010605c84750852062c49785910d7617540a78019123e1a0c257808b06f6218c3dd83cd07f617dc07882b511620e943bd87b3008228c43e084f109d6101c1c386390cad010606880f900820ecc21c83ac923f214c42b899c8d5b0c8c356490f86360b1c0b5859e86330a944a98800848f0c6416282470b39240e1df83c70a6123ce06c80c3021900360ed800c91bf001401180ef0b9523063df87c50ec21e5c291884e917b1e2c15787bc82d305a43e2876105ca1e5a0b7c5910b2a160c0b748b191621d0c15e870691630aec15c86fe837706ec152434d869a0642455c1ad13d6005a3ccc4fb10191b2e3cc86ca913f078c4ad43a38746101a130c261080d190e24b864290ff0ccc296487388a622aa431c0b9140921561bd83ac8c871114321844090a305d41a0484380a60eb224fc49f0b591f7619b82a4884f276421347d5883210923e8c46b02951f261f787b187da273c3fc4461913611823cdc45f10fd09560de82548f3309542d545ff8c9e17fa28ac5151371179e2c084670bcd082e2c0820a8eff21542be88048db70a2410788f488c3014c05042dd929e120c23041698db60bac16e4141828204f4212403f810a1c3c3bf82b9101a1d343cc82af0f0e13fc3f2844d00aa257c3cd8989007e05a23ccc4fb10211dfe2cb8349002e035c3874725810a203236bc055117919fe2c48119091a23cc4fd451d8a4a1474326464588ce10644c943779136232a1a2c02d06ed05a622680550f3622e41a28396820b073c082403382d2029c01943758f3216241ba4643888e0e422f3c4190bcd0fae1f883ea856f28ec439401f82fe007a0e2ca3b056d003600681c48c6b112c499460f8b6a240a01bc0370efd08fe029823e8a670bdc299421985fe08622e5c1ab073916f617e84fc83d709440f54473908e251c49240e9809e080201dc03b01d2021a0a6c47300c205322a6c4fb0edd142e068896285470a8c3ea44d5878625144a544598ff2105c1f683f107de1f221a9c739018a0d4a042c2bb01090f6e44d833303be080a199c89b141a021a188c1db04050216042833306160abc09683db069e035c3c684ff061e113402a879b136e0e4c1bd8851082e1164391868f0afa0c4222cc1a3019204521edc55110850cce0428333077b0abc3c7434f855e1e421a2c055089a0d141024333855e0cca1a2c2090496226c32180e102250cce275878c861f0abc3c0430b855e1c0a096c349077a04b2126c04f0229021618580d70b2e0d240428459049a0d3c18781e314760a9452284e304b6190c043804f136615341e384a50b7a0ccc3f584fb0fdd0cce226896e861f035c1a787ed072e113402a879b11d10936187830b010a116406b857d05720d143a4875507b628ec3a784170a1613540f482a505520ccc126825b01a21d0417084fb0eae10342b584e50a320e3c2c789d30861142e05980c90e3e0bb44e144d5889a190c087811501be107222cc4590736035c1a7839510d61f4222cc2b9085b13fc3a943db8892038c5338a0b0b950c4623a89a506210216042892c869f11240718a67069e22bc26a435188e60e04211434f8892246a187c2b90eb102161858085061e0d3c27b857d09ae035c1a8831107b6113402a895f085a1e6c1cb80e314ce22bc46080cb0ce510b64178737118a288c064890f05290f6e3f5872b144603fc3b3435189ae1abc35e894f090613ac42387eb081a113402a83b10c8a0e5a1a7c4eb068b0ae43a9430f8afa1ec4360885706220d1418784e906971ccc3b780ff839603fa1a2c2eb145d0c461768862861f154426b83da86171c6c15c86ff010a15f4187871703c628ec1548a4501a20c4438c889b0616080c38881cb0e2a1c0417588b70d5e19a435e896312ee1672188c4fb0e290c3e27587148617291448f889b0fee080a105c4670b2104764dc80a9878e262a042c30d010a1e4c042830701521c6c4a282a5057206ec31a8758820b071c34f40a9810a1c6c18380d70572) (ReplayFast.packedGroup 6 0x1b56518800c8d9f2484006418989ae0622365c8fb00191b264d5800c8d2727e400646859366003233fc987001919ee483800c8c6b18d4006466793ee003232bc89100191956472800c8a2f145c006464590da003221ac4350019190e46a800c8c7323fc006462f8f96003230cc9f1001918164f6800c8b0322e4006455f93c600322a7c7df0019152e463800c8a8f181400645438d2600322a0c547001914f64aa800c8a73135c4b944818902003227ec9850019139e435800c83d307a400641e183c2003226fc4df001907760ee800c83cf079c006439387260032272c5430019138e29e800c83c7078c006439989ae0e620f7c4d703dd07c626b81f089c31394006448789c60032233c4e70019109e270800c87b3135c42343bd8a8200321cbc4d7072d0e4626b8390859b212c00642c985e2225201ec4670fa900e61de82c905661b3c01e8039040e0a0416643bd90820b22166c6ef09f61bda164ca3b0da909e612d854e847f0c8416841bb88d222ca0dbc1a100aa112c08a417193d6040c4504137889625b2099c36d06d209e419240fb8b021912023c36906da0a14192400d808e1f0400683bc8147162443e404791d203ec41281330e2e011c17887a7106e0bf43b882ff05b600343c786f3105a04dc41c81710b7206bc226884d0146126c352836b065e1ff42d3841d0d920f644cb8114826f0c5c2c188b705661abc3aa86bd0502167427f853513ce1fb207dc047106e0bfc39a81330e2e0bf43b882f10f4e0b6c006878f127e1ae434386af0d7a189c23785510b060a1c3ff87d70de61bc4159875501f620e418b867f11ea253c123859d0426121c29d83eb0d3a12bc0c685d081f70a0430c85b50bd224441b58087030a298447840a38b72131c20987fd0abe0daa023c133014600343c786f30e2e20b409b81b7008e21141b689eb04ae0acc3aa863701f506de0d7804706d904de416813701460d741af800d0e2e20b427f87ed00aa239c50d40a3905a028c38b8133801a0ad43c740a3826e203c0518185001a1bcc0d081af13d61cd4412826d08d606dc3b881bb038620dc29182ef0b2a1ad435c83730d0e0dec25788470fb20fec09980551036112c1d941bb852a032c0618107115a19ea0dbc1ab0342072c2de80cb020e22941cc888c826709c41b385b50956122441c40a3905a0d94006878f008f21141408654801b003405187a705e20c840238913026606dc0ed82a702f2036c3e883c2836f00340518a530f4d04ce05187a7001a0c8417881888147028c41b412386da0da4195889681af198c09140a3801a028c11f8755105a13fc42287ed050227bc52a820903be076c02680e50cf5028e05186b50d721a1c33186af0d7a160c06b823f0ea9035e00686f3038e073c33d88470fb20a0406b87170266011c40d800d133e20e40db83070d521674412853513cd06de006899f1072011c40d836506d60bfc2dc8735121a2092099c6f3001a035c38b813303be0ca41524133808e206c00686f3119a1cd4431880e81af036c0618055114227ac08640a38b06035c0518755039604ca051c0d70b0607cc15e87170376163c0db80a283770b943b881b783da195a099c771105a0b9445a40d7836e04cc06b87348267011c00684cb0e2e0af40998754836f06dc06bc969101d028e41685230ee1011e06b87170146217c02381bb0cf6073c164404781ae1c5c02382c9857a1d520dbc00d0e6a268449a4047801a028c42f82a5106e035c379891703be19ec0db80b305222684066802300761e9c173804680770a9c01d8995112e0d940d8891710be244c16880a9026a1e6c10f83bf10e621fc12141b78146003448b8837101e035c38b8935052a1cd416d80b9008d028e41b882d01ae1c5c407800d0ffe1f5c37986f1060e0c8419688610f4e20e404480a3047e1d541648935052a16f439a82db0ee202e44948969134e011c2bc86af070a06dc313857285931bcc006832b047e1d5444b80a305920c444d042c9816608fc3aa80a3001a0c843d3883701ae04ec17387cd008d08fe280882c814720b405181378a021d52051c293106e0034196883906421e9c2c18307105a035c38b880f0fae1bc40e381cf039619ec3b880a301ce0b9445b80b109f61abc35a81170c4e1af433182cd058e0b242ce85790a1a083429d84270d29011e4078475001a247c3608047065a04dc41c4047801a0a94153885f03be19ec023803a826f1bcc1838861129e295402384830722291c33d40d781c60aa406b844b03ae20b206bc00d0de6246443081ab01c6044c0288a58801b1f04006882501ae0aec38b813701c6190a09bc7c1105a0aec38b800d104a21bc09b844d02e104de3e0882d05761c5c06b89af026e05c627f87ec826f0e5c11f883481d3030c4be40d790721f04042880e801b1f04253800d01ae203a006c8390f82199c3e084a7001a1cd443280c90de628dc4d78685032601f40278539022a038c22783db108d003641b87c105da11bc15c8755135e013c00681c30396071c0e7882d0ee219ec407852312be165435886b507f60dcc1bd87d90c720eb2006c7c105721d544d7804f00fa28dc09d84fd0de6003406180db052a234c058810d060a04dc0b883c708be24cc2a585a8801b1f0441b818f05da11bc15c8755135e01f4027813b001a13f433d80cb052a)) (q (ReplayFast.packedGroup 6 0x1dfc40383b9076e0ed403c807700ea16d43f4c80309f6229a3e8c7f50b6616e440380850f691ef61dc83b7076a01e403b807509fe229a3d1c56f03fa138224ec3bd093a0f223c5c1cf01960a523b6c40d0ae11cc625f84c902ee06c4389c087064a13942b7464d889a06bc264434d8b061932123c589048d05960b2834c8dcb162448746a382d22302230c07d08c118060ba89d08b83112c30043ff83560ffa2bac5b50ae916ee03f87d0894f129c2dd45bf894e16fa227c4a7089d114e25384528367129c0d941b5894e06d223dc4a708f5131e25385c08947129c25144a1894e128223ec4a708f9005e26380168983130400b44c5898a005a261c4c3002d12fe25f80168993132400b41ad835a005a0d8c1b1002d065e0cb80168337066c00b419d833a005a249c493002d11de23b8016897b12f400b41af835e005a224c449002d111e2238016889b113400b44bb8976005a25bc4b7002d104e2098016881f103c00b440d881a005a25ac4b5002d12ce25980168933126400b449b8936005a24ac495002d125e24b80168817102c00b447988f2005a2d9c5b3002d068e0d18016834f069c00b44b18962005a2dcc5b9002d12e625c80168b6f16dc00b41a98352005a1e4c013002200241e446678726119a307c46911a111b6140863687fb0ff423684ae88030bcc200432385e604cc0ca879b0eaa0c8c1b340c78b6a183a00bc6e5018e199c389801705761ef40e582730405005e3338713002e0ad415d878b0f7a076c3d14667802e1db4398426784ea099c0434017802e199c41141018f9a077c08088a0802f1a8c3f480c7002e072c4d782750ffb013c10442cd8ffa0b32333c7e90cce1a8a3f4c6a3018e22f413981cb104613fc50787e88d471c4c35182b50f151a8e389813b018e0aec3de81cb05fa16f40038823102e007435180ad104f13ac36a4817818e1c4c15d88a30f7908860488220901709cc17e83668ccf13ac27f86670fd11e8e06388e10b791db607f80c68ea3036c46943f9809e26ba063c0c70e260fe415d87bc87f3208c275876d0f160fe43a886d5105a078c27389ef072a039c4e24751818e1c4c15e87508edb031c15a87128dc316d43214693838e07744f745e989e2078c3678a030d7d001e003800f019e0a52154c1dd07c5031e41180c70dc217a415443a3850e0e8a126c1ab049917a627584ff09f61fa441380550b6a0a04103869303c20fdc2f4808685530aa445e460f8c1e0d9c0d583f684630bc42e940c78eda20a400b83490dc2202c39888ef05fe132c06489c5018e0b943d18129029208c40ad40c7802e202c39886e10192208c06381b709fe1fa2063c82910561b84154801710161cc406482ff10461db445b86b50d5e19a426581c7069223bc27f87e9102e015423189d7018d202e3b6882905de20ac405882308ea22dc35786b50cd2205e414876d1046148c40586e1002e13ac27d84ff104e1fa4140853d00aa08243e681c3138a0a4c1b988f3022a04341bd80870896034437b8965102d1b86154878b05661d42154c6e1002e1b843de8a63106a0aa4152863d01b6271450148358dca28040f146e1905220d406d80df10821b842c1857d0f4620ac19082f10fba047608e823e8dc31db441488410e620bbc41a80e3102e037c06d880b104611d420b84fb0a46164c41386b50cc6108c1bf87e910720f6c3704841906a036c2658839938a1b9241ac82309d620d241bc5cb0d7e0a9a41ac8230daa1b82063c8ef018e0432333c0550ccd1bc6378868500aa0e52416c1e312a61afc3674825877a16aa293c0df0a4d14be23a852f10c51ffe3ff819983320c92300c3930c01206e1de85a8901f002c1a3449f87ee127c043443b8876044a400c15105a51ffe3b8836706521f323fec6cf009e1afa3f6c6bf06d51f861ae82ab0f951f7e1b282d3024e1f2a3ecc1e307c51f5e06f80868fab079c2a189790549092e1b4824b02e6027404344018266174c0cc875487ff09fc4b5406d801e085c03684008467088c1ff413582a2021c040836482471ea41198134807300e40914171807205c2099c0390265011e01c8046807700e401d47d1807222aa0c9c03903250c6601c8318868b00e41a245d38072174a230c03908c10dde01c8376866700e419943db80720f6a365c0390d951f3601c89ea8d0b00e4342424f8072093a333c0390ccd0b3e01c82ce8f9700e444b460f8072183a3e0c03911f910d601c84348f4f00e446c430180720c02321c0390c851e6e01c88cc8a9700e42a5478f8072226a3b8c0390fc11d5601c88988e6b00e445443c580720f1235fc03910c11a9601c885a8c7b00e4400433980720ce21fbc0390ff909ae01c826a864b00e4352422f80720fda0a8c0390649021e01c8086826b1f0c19381350f22054419383ff045e085401c82b506ca27ac38c42338f520bc43e141358f860bc401c87c30d7e1cd411788dd122618f411988fd132a217c29683bf02691cd635f863d13720a92119c2f105920544152863d11a626e40bc8233078515ce17185728e2f22fc408405b8ef61c8c02d879082cf12340b384aa8def104442145758a8a0cbc2d744d78aea15e4495427989ae09e20b5c4d702d500ee26b803a83db135c0f6420b89ae082a006c94300191bce480800c85f70bec00646f1913e0032377ca490019) (q (ReplayFast.packedGroup 6 0x20cc27d84eb09a220f436b843b08be1e54088873b0192064c08686d1077e12560c980c905fe24d4140815b02b20d9451583e702fe203c23d41118dae1ddc40a844b1042105c2268055106611ac4bf80b3107e0bbc2ca82af0d5e1f1c33482810f9a044408688f301a2021c218838f0ded110621a87f3102a11f4220883e88fb015441984eb09f620f422f847d03ba1ba44f981150b76021a23ec83309f620f402a83e3040e28ac3c780c313e5117e0f088c2888311342258469123a208221dc1e3148a1a1221ac4ff106510060f18604877f0abc3e341119456283c3f984ed0d260444337434d8186036c41b433985f2255a191c1a7010d05f624a881a800f179408b800706461ee2003c765000e1da440685e5022e204c19c870f03e60a0416682310f0e1e7c0be8815077a031c2a3806b0a6225742a0867f09020fdc1ac86e1009e10d421d839482fb160c17282870a46154418b88b7069a1abc30b86270d7a091c36d82c5014610e437282130a6a14ec2b786970be2182c01a8a11014e035427f848902f90ce615a82bd0f0e1d34416821486470ae415d82af0e9a1c3c01f8787102a0c064f086d501c61bc2141c19d0932005a0b5c28302d50b76172884e844313fc406411789d62032040c36706d202043e540af86620fdc3e581b106d9024635f81b1007101a608d811f088100861b38369033a1f2a003c813004201a4048822105fa045c38b8007076e02ba110c2210f71094e0e581e304ee080a120c49b0b59088611088110042146415c8240844322fc010417d881a1f92048c787055e1ee417e80210a320acc3a681cb101609cc048836c804317940be87b900420884120c74d05761c3c36b87e5048200fc40a424189ee0ef44ee422182fa0ae43dc417d804205f43cc881104821d92048c243047a0244110424184f60bf40e585bd048626c4011809102a601ba116c1330f0d08860ba825282fb1e640108811101a13fc3b287e504ee248a010c8130042179203cc3bf078e14b2010c0790f0e05f440a80210f72203453482bb0e1e1b5c10ac4ff0fc905f64068069042a04ec280874d02fa001e13b81cb05fa0edc3b8880b000e1afc1948220842b1cb408b817d84361ee208bc303060101e603c82b30e9901e613b80790ba2205203cc52900f20ad4387803f0f7206bc4d8407980d21e7c03c872d01fe04ca03cc317050e04ec173893f08fa0d3435781170d7a0b72034c0690f7201e43c3840102670ad4387407986420bdc09983670c021d52034c5e100d216b41938337048101a617b806902fa01e416b8215045905f60be85e10f7105f603482f7102605f416942c9833a06c4043417d80d20b2440a81830eaa0c1c24182f70afa04cc2af8323030a1cb42378880815f1c3c15e874c80d3117c0be8069094617843dc87550abd01a603c80af0bbe0ce403445e1902a086e15d803e80f3169c03c40af8392074434480af03961d3415988d30f0d01e62f0806985ee0b4c22f817d05a2086c3558215010e01a403c85e58f32204203cc52900f117860e587648bbf01fc116c80d0eca13ec27584ff045a204432187e48a5710341d845298a5614a435545d1855e0ad43dc870f05fa031a129c253010d170e24b85ac8b4b15c42d1856a8ae71e3c2b7422d84ce0cec2d8817d0459157e179813306ce06c40a8452780fa149a28ec5011065138e2dc81b1033a1c4a0b2c6410d3500360068164893b00342b94493801a170a22cc00d0a3911060068648806700340194191801a0642204c00d10f5100e006863a87e300342e843ef801a17921f6c00d0bc101ee006807a87bf00342ef4031801a00c21e4c40b09910ee60d886be876f1ffc3b843ab881e0eaa180c301076b0da41b6832b0ea909ae24b881a80f309ac12140778e020aec3b0407589d620ba006c07500ee01e41da83b70772003427588a687131e9c35f8938845f103c0d8801680430bf4127400d8ff6003427d8802801b1fec00684ff0fc5003600684410fea20141f783f10812103430786810cd21af43e48a410c321274403400d8ff61fd4402800d0f7a1f8c280874b0042201c2be877f08b21b141d486870c1d008622084fd0abe1e3a006c00d06f6008440287f508d2183c341885312ce10a416d87ce80430dec3fd8441045e0e24010840307be15bc1e4844d0e1a0aec3da82810a021d2a1e4c4410fea0fbc1f683b107261fe420b89cf0cd619b442986c308461dfc2318807097e132424a86a50cfe0f221efc7f5100a0ef428883de880711043fa88050ace19ec27183df900e0f242be845909260e4c223843c845f1fec22087f5100a0f7c1f085670ae20ef427288070afa116427f87e3088e08ba006c7fb08821fd440283ef07e213fc3f184fb10060034016838d14420f5c33d8571100e15f42cd86c50d0e116430785010726111c3a581ff080508be264822f097d00363fd84ff0fc61fd440285a5081a183c34086690d7a1f243bf8393001a201a2d2c7fb0a021d2c22087f507de16943d8866d0d861dfc40384fd03f60bea2d2c7fb09fe1f8c280874b072618d438682b509ce1e0a1d4c393088e0ea2220c3b9076e0ed403c807700ea11043e887e888831ef43f188050fea183c34086690d7a1f243bf8807102e1ed415d82af0e1a1e0c48c80e30896169422048178fea201430786810d7a) (ReplayFast.packedGroup 6 0xac08a434589f20bec4cd43198892299a0b8c087083a06b41d58113071e142a0aac0f1007e27844a040a1835a013c050811502e2055426442b780aa1134295402d8dee00b41994147823e04642044107934a06ea007c00f020e112c07185a10da9041e007891b056e003c0a380e314ce041c457895f06f10ade00780cb14cd051e0a3800f01c6044c02a804f122a077c0f1808703060e4421f41479232003e0a38319001e076c1fc834510d20ada1a2c81906c60c640ed8147148a206437884fb10390c6618c8147069a0fd41fc834504090d360f18819069a13b43f3434d828e26bc03e8319069a0d1440c838703c50d360f183191032051c00280db11760d341c5838787b60d8e274881c869b0c640a3834d07ae0f8406d82a703c607ec2d284f110390d36002838c86330c641a68147135e0e1c1f9800506c50fce0a389af009e19f406d895f0186043422781ac870f051c4d7804f05550d8e027807d09e220743c7886904110d361ca84e686330c6440e84f103c60f8c1fa88688633051c4d783190dee0e5c0f1414781fa1eec0a38820859b013c04342ab83b6071c102419188d611a439c40fd81fa0d340c840fd838e03f20c8c2cd032226b2012c0250d6506460e780fc82e32664264410182da20c207ec19101fa040401c8171054e0d5c10441fd8db612720c8c191020203f402781fd0fd9093602a844d022505c60c881df01fa05c20c8c0fd020200e41c387cb06ae0aaa0b8c0df0542244404341018322040207ec17107e6077c126836301be03f4219c7cb04110d8e0b883f303be1f341b18112849b1f3412687d7021d0fce3f0820106c7013c35f82a286bb120c523417182e20d8c1ae83650ffa1afa1aec27f06ba0a8a1b1c363141e0d6c48c8363089e14c449243cf89ee18b21d0c475123d0b3636582cc870f0804080804f0fd90ce60d6819b010d0c7e19b8926863b06b42078016861b077433342cf898a130c2068450853303241b4836d02b605ec1924293881a132211bc237056a1bf211bc133055e0acc393871f046e032c0618673038e1ccc29484fb05021cda11bc727035e0594110c3390e550596226898e828f03c401f4145881a159a099c237063e0c5c18683070912165c0a28147011604cc20b82b505320a741f988f70cd619a4340822102ca1c6a110c8530afa11a4304808d0956181c14941658f8a1eac39c81a1059d04ce0a38237062e0c3418385970266022c396879f0f72001c2eb84a705a6049c1924147846e0c5c18683070912165c14e816508d60fcc47b81470cd21f143d5868105e2020425584a7030a119a0b2c237053a051418e831f102612242be846f04421a0434186690d7a215c2198a410b1a14242a984dd06e2059429d422188de122404684a9044219a435e84331482137401b42218afa1abc2c68557079e101c32986e307bd05160a283870442051e237857d0912105c0b68a190cbe1a040a34387828a08dc18b830d060e12243e287ab05e20884235850310760a741f988f708ce19a40c287b6828b051419cc4ff0e650516256823706720e841c38599062e0c34045830709b6119c0d08237063a0c7c1868489056a1b1c387871b082e051226dc2b307e61d32256c23706720e841c38599046e0c343e286d9063a0c7c24487b9082e03cc0a2c16d143205121d0c339046e0c5c186808b060e12242cb86c50c961a1c159829d11ee10cc1d084ad030a1d3423385bf000d119e1408364870f08dc18b830d01160c1c2448a410f8a1eac39c82d3024e0c942eb82b50e350ce611b83170a061ea42cb84a70a0608dc18687c3062e022c183808105661d5a045c33905e2022a19cc9b50f2d064613687cc828b11a432f868112620234255814503210b3e16783650502129a046c08d095508de19c8117046d0ce611b84eb067215f44184339882e08dc24488d70d821b1432588f714b60a6c26d8608846f08dc19c857d070d0ce611b8339082e122446b8a190d821b1432f86810c9623dc52d829b0c12119c20b89cd0c660a4a233c469070f1fc427f88308527109421184a9099e0f2c1c342378672105c15783f3046e1efc14987c487e7105c159875305261d6211bc339082e0ad411b87150e360a4e2be84691432197c357842309a2163211bc3390b2e015414983f30cda1b0c3548549046d0fce244859711ee296c068838f08ce18bc0f081dd0f9a043406180cb07890a4e02a833909120a0429e846d141e1f340ea8293021a034447b85cf10ce0a7a19cc2af05660ad4244859710261c3c00387b90e9a20342be894f094e1b04140853d10ae1f3427f87e50dae283c3b4829313120fcc172852305de1e7c2c6872d08c60ce22a0c213041a1022046c08d095114c62dc81af06d514b6140852d0b720d9a296c5b9012114a615a86fd09fe283c395421984321c8a23ec1e314a5025604a808f075910d6400812f010d0446088871d05761f1c21a84fb106510d641e847d086a1fca23ec47d14ae20b224ac5230b2911f6088871d056a1e52220c5b91361044621a87f300aa20cc40a81110cc61ad423e844d089613ec275883d0876117c36b87950eee0abc3e386930f9a20fc374810d0a46010436884950e7501062358040877f10341d94111886a1fcc088847c826f04dc07185bb0f09044621a87f308961134220837b00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x25840ff88110bae2794008816512b1004623484a709fe0c9c3f787a90896160c172828705ba207449b86b50022108203ac34f00ea231426d882e80eb003c21584dd0326113c03a87d889bb068c266c1651249064e4088193022a015449241938342064c3e18085107a28dc1a744ad818616f211dc23b007903be36880ef00fa2002238c3ef0cee118e248808c86130c2446d4461822602b408a42fd85fa00f2220c1af083f110401e43fd87e2196a010c5b7004102be01f8706804302bc01043d38d7e0d9a1ddc40d09c505ae0b5836287630ecc223839684d716cc135421d8bea1162098c131043a021a13ec41100a20eca09bc40d026d094623184750e660bfc12840ab82660c5c14382e50b0625ec35786b909ee140c31386bd0d0e1b6c16282c70dca161c2ce82470426191c29d83fd0d2e1a5434e84cd0bf60fc413e818d0f5a02ac20f43af856a1c521d4c1f3073302143b24379881a1134271834d08ba005a1a6c40d0c99004e2be818b091227fa008c4cf06e50026009800900220de2191c2bb0e2907c646581f085e70bbc33241378672005a071c0e3054e21d409b80510d7d0a66143831711e909ee234858c84db09ec01e424f876217641d7809f069908be17986ac825f04bc3e6832f04da0d9a0dbc40d075104d627d8732825f0da41b683310f9501a6171858913f61b6c034410b832e0c8a063c24f06421f7a04ac1e10c6d01de22384970b8608bc1fb403d8ed21dd403b875d053201dc3ae83d30ede13ec3b7834900ee1d743b9888b012a1c84475803d13ca137201ec721007a02cc03b875d0b7216d43bb81330ed613fc3b381b709b902561a4888b0ee607cc01e80b300ee1d7405c8701018e1ddc04a82f104620a542dc894b0266002c3b580dd0b9602c40a88135025e119c168853d09460e644c0810b040d025601e80b90e020d243af809512d1031e01e80b90e0211d41a4888b0ee616d4063823105b605bc04ac6af0cd2025201ec0770eba00f425683bb08d2272433582b5055e1c0404ac76103e61dbc27d84ff09d61dcc445876700aa283c22f894b0f9a030c479810d010e034406e841108c21dac0138965012907fe3e581ff11e50eee29483bb0eee11c4042876088e30eec3bb857d095a00f403b875d0ec60a042dc847106d60db418382db05e223ac47c80fb07421d7c23a86af0d6a1b041438439014624ac31386630a6a105c47a86e5085215bc286848f081a19d43b3837d080511c603b84fd0eb90eee03b875d08e20eec27ec1af09bb0ad438043bb895a11c414083bb0ed6105c2d9803d06d60db419382db11d628cc3af447180ee0f4c3ae43bb80ee1d741dd83d3855e1d821ddc5b3092e12b403b875d050215d416482b506d61c041fb84490826028214cc2b30e7909460d185b9053100f628f83d30ee611c4380851900ee1d743b182b3055e1cf43b0888b007a16e40d784e904620db43b3875f05b623ac07d89690d6a198c27f8251077500f626e84710e021d8c01e80770eba04cc3b5857d0cbe1af43b784ff09d61d9c276c44b0c8913763b984710e0201dc3ae877709ba13b433186b505660abc39e8761111616d4063823105b606ec3af44ed89ba1d8c01ec03d04a20f7426883ba89bb1ddc3b985b308e21c0428c80770eba0acc157873d0ec2222c0d7836b07ee1276209857088e301dc15a875c87a7146c3b7425188e20f4a08ec32d0a8d01de08e87010a9201da08ec251023a14ac27686ce84a313f425641e58b720da4128836682e3105c226807f00a205c442c8114823b1da403b811d060e0cb419086bf0eee1d7c2c481e506ae0d6c475877512d21abc35e859d0a6a12743b985e90a0a1cf224ec56f0822026c3b382090a0e1cf20f2c11d03ca01dc35f81ab0e0215343b982bd0a121cf20f2c077023a0cac26e849d00ee047419684a70ede0794284c07706560f6c28444dd80ee13742dc85298a9a1dca26ec077023a0cac24ec36d00720c9439e85050ee5047608e8529078728d414a424b84960d9a128c19d0649093e11f879b04a2294a08ec529052a1dbc08e8721019a196448b81e58a021cf208ec7750a521dbc14a80b30ed211d412787770afa04743b5841713261374173870107861d7a08ec0770eea14a43b7876902760a9448c89950e0204743af89a709f60af424e81e489bb1da449484dd0ebd093e03b824f0b6a13ec3b9452980ee14a4380854981fa12b6256873c8a8f14c44f083248a5314a4367852b857a1cf2294c07709e21dcc294828109f21cf2294c0770eea0bc43af876911d60af4494873d09ee105c10487670ed6014c1c444fd80ee13f4284c76709fe1dba27ec6bf06c62954276c4eb11110d8e0f1836289d316e43b644dd80ee1404275847d0e7912862d984fc80ef01dc3b4443f83ce199a03bc43f00ee1284256873d1296222426dc0db104d12b6280876e894301dc3b082bb007e1ddc3b789e109f6140424ec77307b61cf221fc43f0e7a0ae43b0443f8ece1d8404280770eee26bc02784ff09ee22242c042558b56095416841bd85a60b4409381bd094228a21fcc4170912153a1f9c0df054d07f602f805d050e07f21f0c5b905920daa0b5c6bf06b605aa1ebc6bf06be0eae208846084f315bc2b8851104f10e362918a3c8717062c2fc893c870f078c152836386561afc3e58950869b) (ReplayFast.packedGroup 6 0x1d4a0afc5830c521ad416282c70b26083408f811909c504b62db84970892005c26185750826102c1104107816603240c8897e80971d3413e8349116206e409a80c9009604b40428111143e041c3a088490fba1d4419b8189052a0c7c0f3865d09aa1b240de806504aa12e40af4107869222c40dc804b04fa1d3c20b87530eb20aec366874505c2160c27f8749089a11a449b81bb020e1ad400d84cf0af602fe1458289017d0bee170810683731d340aa8085022206e43a9847f084d0b7e33188550845098635380b68373012c096834911620aec15786cd071e09f43a78397072a0e6c226818f0e9a021423581110d920224130874103721d62130c38f11a61f7406884df12c61054334870883730bb42358417031e160c4b48107132606e435786bb0d72122c33486310d0e258c25780d1014a0f2c15385f3060e193c1f7826106a909f602583491162112c1cc41ad88d60e8434184af074a10a2025c04b02ab13ac3a9404b825a0d2445881550732012c0d6841d03d20fd4152865d04b6150a0d6c12d069222c44af8753009619740f382bb04fa0bec04ec4fb016d012e15d827d025a0d2445880cb14ce1d3c1cc804b022a1b240d6819f013e04d404e87dd0e820b7c1d9837b0e9a105c23581070eb102761a488b1019604b453282a1069222c406583990096045409686c9033e04d40d6809f013a1d4c3ac874d08ea0bb427d847f076602dc2b585b106f6146424189df0d0621c21ccc42d0e9109f601f811081330d2427d84ff09d602dc3a4840d025a0e6408885b3094222c4364844d035a026413e84c9095a0452250c40d094105f60be8110893f068c09a4237889608da24ac6bf06c906a60d4813488ff13ac27d83bd016d04d609a872c86330ef42d740478b72011c0f2406b80d613ca180c2eb0929088624f847e826b04d4110423780aa0c342e087348443088439382bb0dfa241439b83190e3e021439d83010a290886482873706321c7c14082370e760ef42da856f104a0fdc2088220890b032c0248114846f0c6438f851d0dfa121439182370e5e241439b82810d261ccc27f872b00aa283c2e0844b039e1cd228ec485056a1c8a28dc57d0a6a13942ce830707c1121618c871f0e6e2414416822086331404399429185220c62232c48508c9145e07f876c8a2b0abc39145098b720d3227eca510eb50446088851d0eb5048609085fb07d9138e1f88458808f05440d8804689bb0bbc00944db85de0e32124c2f109b50036234857d091205b446b84ab011a0924177800c89b7136c2e9828502a1136e1b481990ba504060808832899b003c3c444c785761c2a0f8c1f1040d09e62dc827907c102de0088756800702e405e80b7057e000c31144ad8056186a227c4eb09f6094c03a43b5883602dc21240d781ae25fa1b1c77b05761c0a191c0ef0ea5088e19187be807b12b401e41bd844606f212ac22304a9028611180a084a7094c01e434f8bd600f2036c06d0079099e133803c864f0ed401e43058a2e00f2117c22f00790c0e111890283a7088c0e9416f844605ba17bc22313d105a611181688583088c351427f8446145213bc6d7007909d62de803c8293088c0a4400b8446002a0e6c1cd007909ce11189b884d326c401e42438eaa00f211ec8a30079019e033803c80e7088c0394239847200f210bc217007908d6139803c843f088c10f4231847a00f20e8c2430079072e1118304839308d401e4131839200f2091c1d1007903fe13b803c81df072c01e40cf860600f203bc32114a62324178824a80eb004413440418b6e01da008c0110e320f6403a82bb0f8611f407f401180ea0f6400887c31022021441e834f066e1b3a008c83b00ea0f64008873705e203f40678811105e11d40208021035e20f42be858d0d5e1af427f87ef00aa1134126864508c203ba020c07501020104253408185e208c4040827f02a1010603a82f1102220ec067834907b20b04008873702460c9c098803d00821ad433184c7090202cc3e6829506ca07fc462413180ea0bdc0e585eb052a030c00a821700da14cc16b82750261033e03a851906920bc44b0803d111612b42f58533002900ee19082f1052a0f0c06788c9149e244c011803b02f10976299803c80eb097403a82b50e3101d61b1807507b2113c06180cb118a00540ee83e31249113e0d784cc86c70d8c03a83d90f520974143881100221cdc235844f107a20ec2c189690d6a0ad43318719098e02cc240882f124a1f3402a81150896207420b889d0d41131e0088737140a223c40e837b0c6a24921b1c3630f51113e12e87a91022004439b83d90fb61bd4210893f1075108623582870d5e1ae431386bd08b61a1c14c82470dca10e4286853b07d61a74257818d07e1097603a825d0f210d8e008873705ce20ea12ec92507b20e1a03ac7a900221cdc3e182df00ea063c1b188111076131c41e82bb08d6160c49f88770e320abc35d84830f2218c42d6830708e609741aa40758f861ea403a883d06c70214408407580221cdc41d882f10220aec4b487190d5e1ad43348663055e1e4400789e1146e26bc27f833902e21fba008c0110e3201d441780110e3213ac15a87910d9e0b761b1892483270c9c3ef40ff856a1e4203ac2bb0f850046064883b00ea1f0c07e87910342064c07f82ff099600f40e188c5105e)) (q (ReplayFast.packedGroup 6 0x129a010c78b018619c40e3892507b20aa200ac82f0042044440688310afa00543c580c70166030c0648671026a071c23a85910d6a198c502850310321fac225805f00aa10ca063c349110e20bc036c1650a061faa00ac06d05de0b9409a87a50996071c0e7801480db03f41a780ef007a0d2c33882e70f4a01b418240c180aa112c0e780cb090a0a541b08208817701541408a0f1196015422581cf0ce202d606189d48153073c14a407181260a1440c80f105b60ad43c680710f4a268c17282e70ea604d401c806704ea094c1b283d702ba03141c88453027210f2038c2db012600ee190828500fa01fc152885f0f820b440548273037e19c40e68033857a1d4a00dc0930e2a021408e82970b2e203437687d30202206415e8753071201fc03e801b0f4a0c84063847d10be245c054803b05a2087c077401b811211a42be85910d6a198c05a86b90d0e1abc35e81670c4e006409a81a508ce0c1c2c3801b0af20a2421289d9016602ec1f682750b8e01c200dc24702420b1a00cc57d08d2164435c86870d5e1af40b386b50cc61aec2ea8627057a269c51380b9031615e40d6814b029e091c019801900350216049880d0afa02142a886ed0fa60b6c17f82fd05e204d43d28969144e1abc35d85790832105c15e86270d7a1844372824710321d4c1c4808900fa0f7c1f8861308b2099403081c307b6280c2d081e280f31e3404985b9101a105c1838281017a1c5403c87eb08da0154060825703e102f615a878c80f3024c14085b9101a010c034c2db106215f437687d305e2110417f82510f4a04d40b7897113260a1c05e86af06fa189c35e82c500d214342ce406d829a01b411a807904b9053610b822f03de07020a3c6690cda1a0436184f4828310442b5413f89ca095c270413d87fa101a06ac6bf06ae1272053c287062e15f40fa861d0c56184414f81fd13f60ac40fb81f9023e029c08c822b043a035208ec5b90ee20ee40f2406184560894030854081f7141428084f90a0e03ec3f5882f0f7e04742dc82bd05661c543c6844d069a0de4449854a823b0af4280883101f614043df87150a0a20bc28387eb09f2044408e86c50d86192c406846905661e34071854b10321044028841714b60e3c16f411d81f614043df81f30e2a141441785070fd6044427c82b30f1a038c2a588190eca16ec14286a902020c1c52640fb87520442023c2f1008d03e6206856e81a7078c43c40c1881a0adc02a856f09be081a049c7250f7d023e275808d89f21d4a02fc4991215010e0d7836c807f0b144fd820d028d005600a81290182068c17a82f702b2056c047803f0972118201fc2f5002a04a406081a302b20bdc04985d2802b00fc34582f5008e005427d8670807f00fc226862d09fe19c201fc2f90192068c078803f022219c415c865d052a045415786fb009e13ac31e86ce80830e44222403585761d0a018c6670e9d000e3a6804b05b61d0c17e82ff05e21d6409a87410b06000c018838d0ea500c63a78031006a010401a839b0062165c05c858308ea062c0dd891f01f621dc35d85f70baa0ad40c3814f0e7e124402e805f10ea19dc06885db008603e201ac0b90e9200d40c581bb11da06b201ac74900621d3c28180b70a7209aa018c0b90b0611d4088897b056a289c4d3891f0d5e15e41bd86c10c4e1b941238189022225ec35d85d50e7e1d3c1cd8031088e00d405b84f10c8900d622385b9081a0ecc1418325036e082c13c856f0d7e096415240318316053c0a5805d00be00cc00dc0310715000e3a1875905e21d0417f813505fa0b6c069815503761abc35e86270dfe11d43a186cd0e8a04743a7801b0222116c37580350e7e0afc48c86210c4a152c183845901121b6c1f7800309ae091a01ac1bb0d9a1d14353842080371d3c23a81bb0d6a198c1da86b90d0e1aec30886af0c4e185c37f85830d9a1d142cb85dd0e7e0a1c0b88035060e0c4c18a801b0596047c0a6885d095202340a0813d027e0fc42bb888f079a196c22c83a50812089c20385550a1d05362cb8483092219e41f78405016e16d418c401b88ea06ec35a8663076a1aec2ea86b90b061b343a2820f0586084c0c8814d0832162c22a86a10036133c346414d892219dc33a85c9029a100a0c8c68708ea1b343a285e7011a1b7c204814d817a053201ac287058a0b1c14f820f041a047c08c80350c1a1944231807a82e30a1c14e816301aa0b1416385f30be2083408f8470823b11d40dd86b50cc61abc33485830e8610ac20b84fd08460e641cd811d0e7e0a1c35084cf0ea5047614b8875057e034431084310c7e0dc2069c6ff0e861d64178874105fe04d423a82fd05b61b343a28885023a04444bd86af0d6a189c334866303221cfc0aa82910a961d3c03e8417140a05c41da8423057e000c3a4861f0db60e7c2f6831b01a6258a0c8c47512f61ad433186af0d7a189c35c85830d9a1d14143831708720a6405186e5048e07f416386db0426120c08f811b04c215442dc815f0a7606443a7848f089219dc33a80170b92100c1fd83830a4a178a0c8c41709b21a820afc6970d36172432880bd12fe123a096c3250a6104763ac82f10e820bfc09a82fd0b6e098408e873f025a057c1b582410649057e3a78417050e11d416d86cd0e8a0c1c19883f70112057c331866d084605c40c4c74906fe) (q (ReplayFast.packedGroup 6 0x79e0f382a484b309fc152425387ea03a40f4841c84070d241118203105e08e402582770a6e094a101c20304730abc3c6420384060d2404981cd0446012c2a8826708e5080e27886cf009507fe064822283b300940ff4027889206bc02a824d01c21f2c10181d9010e103c1ff8073004e0f9c21b84c08207040c0cf87848467032414a4219800a08ca0ffc1b9032607fa107c1c103ee0daa04ac0950f99082e0e38310840320c4002817103df13fc3f841dd839220c20d8c5b901fa06c41db41db800a005c2b6845d041e06b20e4c5010eb106c60d780050a4e01f409641a984361f120cdc2b30f1905ae02f820a82130bf408e40098302080a002c3e50432001400485590a2215742ad81810406082412c84f302ae00a419c816b01920424138416b8012157410c83e50a2206041018259000a15642ad84f302ae00a419c8a0f052a033c4c1845d002e05ac2d081b8830313cc077417d835208d41b640d98d1e1f12012c1f103de021a004c005043200942d08008804b015c01480250091015e20685b91105012622680d8805305341858706804b066c25e84bb0ae500260028219001201242dc85610ac6031c25c84bd029a02bc06c802900ae013c012820881b301540b284ad077d015e0a680af0dde00a41e2804f08c1012600483c7043200141f2805702fa159425d8413096e1034014829106d900a6377814d015e03641e28049022a00a410440d98186043c06c80dd010e0e540f084e082fb15bc140826f0f1e0534057833902d6005c0c08499049a044c1ca87a282d70534057844d01ff024c10d80ed89fe1eca02bc20b03fe12cc0c1857280130f94004821907ca13cc07f800500ae080c0f081dd01da055e164841e81db0534049821b0e0e1f1405182ad0529015e07782188013031c0be8008800b08641f281c9000a10040ce84f301fd0016144800509d6088a002c1c905120864140852d0516001435f832b06b205ac2098057033a0e440ab845d0962083c07680e7088506760f1820282af08642968289039200141ac86bf082616e400b805702d60e440768a4708a103b64f781db079d015e14083e50d66055c1398238800b0a042dc836b07c206c40ce81df0c060f6c1008057000a0e24076428b8b7207041b583e1096a06f40fe41c984320a2c29681c907ca13cc10c828b0a5a0f941e38291930608d2145c28904320f9407784f3044613ac200428984320f941448253080213ca144c00f08560e5c15b85a084330864144828284e309c400b42898b720f94220827304c10a0e025804484e70c0c4c1427188ba260a130c1af046a07941b6827104c20c9210cc279043209cc4588703023a0c0c17e427d8382081a10cc3e5130609cc458827d043109e615e803504e609e213ec235023909e615e873f00060472139c2b304d70ad437f4261830604dc064801f05290026004842684bb139426f8953010d03ee18b86270d7a091c14c86db0872084c2e28974806303ec01842578372138212ac1a303fd0946026868a849f105c01b843083970334062868a80030bbc00041c58546079c04341a7834e13141258746834f069c12084c4825f1034043878f038a014c09783b0838b1e3c09786f6836b254c0e2413b8276072a0d9c13b0365056609d81b480e704ec039406f827601ba09ac1590269056e0ad8134819f033c09a4197832e04d20d3c1a70269092e23c8134848311dc09a4195832a04d2033c0670269055e0ab813480cb019409a40cd819a04d20a9c153026906960d28134833f067c09a41a1834204d211ac2ff0269031606281348193032409a4127824e04d2092c125026904ae0958134825304a409a42278b2e129a110c597068508762cb8346842f165c251420f8b2e1292088c5b10221082e2d48110840f16b408841ff8b5604420fec5af022107e624d811083ef16dc08841f5867604420f8c331022107be197811083cf0cf408841cd867e04420e0c32d022106f62a28110837714fc08841b9877a04420d6c5a70221068e19b8110832716d4088406185c6018201fc2e3007d064617181fc81ab11a4128405180a2093a03ec35b01a900b603e802c80030aec000418981fa237a090c46b024102662808098826f113409b416b865a05aa0c3c57d0b3905c614084e881f70d1407d415d889a0c720aac2fd069d053615d814c80970ae4025414f82021ee2051c77b01460acc3a140a38f720b6c051814f056a1c1a051c135019e13fc05187b2829f11d427f87b300aa053c3dd844b09f61f0c275845f061a1704156842f13e60cca0a7c0550266105c226897109f60dec1df87c281470b6c15a8707026a022c06480a30266068c0b240a3916e1abc35e80a30c4e165c184857d050e0b1c22b84830dca0ad438386170f761ca42258981142210bc0ea83e2829b0ad43bd410b821604d209cc2a504960a9a097c40b1459048605c818b029d045e17c8134820329a416a879900ea086c08881170de5031e2d98110810326ec2c7405f892e0442010c2230f7e20bc4cd875300aa13c4157878d05561f640f181cf07ea19c200ac015105e1e2c0108275052a071c3388831101a2584234805f0b2a1abc334850309e21fac2e080551032040409784810f9a07fc086836501a2168c4b1838f084d017e010883104ea005417782e5026a1e940d080810326) (ReplayFast.packedGroup 6 0x5411a82fd00c61ae434384050d6a198c35786690c2e0bc43d287eb0f1a2064083828f050e015450783e30f960d840ea8161021a03444b1829f062600da013c01f004e006c3c6402780261c5400f882f00421efc28187eb05661d4c00a82fd005e004c38a803b101a11d4059801f105e018c35a866312fe206406580c30ce200843df81c7004d00ee01087bf00261c540d7801f105e00ec3c682b300da1d4a01dc01f003500be00f80130e2a00843df8235002a266c3a9401f80421efc0098715003e16e4017817d05020982017c0210f7e004c38a801f007600bc01e875301fa00fc03c8818807f00843df80130e2a007c02387a5007a1d4c07e878d050e0a042dc804308820b9401d8307005e15f42a887d30dda02ec3f5880d01aa25a403486af0d6a106420d85a10c4e1af433182990db6091c2cf81870dca084c0af853a807b00843df80130e2a007c0d785b900760acc3c683b70d7e0cac1ab8413007e00f426480e3036100fe2268908807b076c264401f807600843df803d0ea6018400f803d0ea600ec183802f0afa24fc027804a803f00f43a9803b005e00843df80130e2a08d40d080c9052a00fc0aa8131010a19c400f878d065607b41298908803f1d4c14b813309f220642e080dd003e043410e807f00b100fe01087bf007a1d4c01d803f00c31e94190819a807f00f43a9803b060e00bc2be82e5009600fc4bd804f8d5e1af446b8187103214d427c8638807f004c38a8021007e1efa025c03d12121d4a01fc0d5101900f601780210f7e004c38a87d30dda03f43c68133103200f411a80c906960a5405d81c70fd60374058880d025211a405587a4807b00843df80130e2a00fc0aa803d04ee19c42d08692807f11bc01780210f7e004c38a80fd0f1a04cc40c803b0fa61bb405d87eb01561e942d082f102a21a4c3c58671018603742e5403b805e004c38a80210f7e1f4c376803b0a6200fc16d82fd05e208d43d2846f009603f43c681330156206405d87ea809724f435d80130e2a1f4c3768753009605b4406403f80261c5401087bf007614c401783650356013c3c680fd123200fc40c404f80261c5401087bf007614c41b287cd005e04cc40c80210f7e004c38a82b30ea602ec2d0853c8077004c38a802100761efa025c8191232029c3c6403f80261c5401087bf02661e34047854a805f004c38a80210f7e00fc017803b85020c943a982b3009500be01f80130e2a00bc01087bf032609243d2803b127e1ae4343846f06d606143e681bd0df207f201fc0130e2a00bc01087bf032609243d2803b127e1aec30886af0c4e0b9c2c185510fa61bb418381c1004a1e3404481ab050a0acc14382690ea60b14163804f0426083408f8119007e01ec2928615041209940e180608077064c11a81a106d20db40f88324805f00843df8193005e009401d828502f900be01087bf0a6200bc140808d0371012e1f9878c807700843df81af0882064c0e0802503e21e34142841305661d4c4b580a10892062403983e907ce15b40d684c4805f064c0fe81f90259006e01087bf07b2266c017401380421efc009801b0b72012c3c682bd07b200be49283870ea5006e025878d002603c401087bf00e20244113802f052a006c01d80f500ce0b943d28a53037e08fa033c29504da024c0e8815300ce1252049c5590416023c2a1403b80e20244017880d08d2012c3c68013044e03c400d8295016600843df818b05de0b9c06b87a5103208bc01d87a68123012c3c680210f7e07040098193105e0af4048875280e3012c3c6801301e20af43a98323038e024c113880d003603cc17782e500e21e92049c75300421efc0c981c1105e024627886ce80e3089c01087bf05e2002c09482d3100205241af83c108f601c2042c0210f7e0bc41178123007219c40338129026900e64008127010d00ce0dc856f08260762009c04b057a1e3401980130ea600e4367808507b100e601087bf010a0f6416e4033806600843df81c1054a0af43a986cf03be0b24049820e806700843df801305e21e942c1823505b611bc0c5887709060ad43c6827d005f00843df823505e21e9415a878d05b60bf426e8819057a1d4c1c4808901b5004e01087bf012e004c3d283210179004e15a8033012e00843df878d0d7e022400982e5012200bc01c81a509ba036e00c880c812f00843df8367057a0ad43a9878d0d9e024e14083d88123008404887be802700843df8013012302f403bc1c10271004e01780210f7e012c3c6832700ee1e9404882e700260af440c87530712025c11e4091864e06540d2824307a501be1f4806e805f00bc05e404b81e20eba017c0210f7e04e401087bf012200ca010c203005e0ba41a481010446024c4188475004204ec0b786b50cc60abc3c680db140a012c0598295039e071c1fa894503be0734074808681b70abc3c683490446003c025402184720d2411182b90ea6024c52781a300ca1b3c06d80df038e13dc3f58333004103a6027800f082e10ac155867101b603a436a8339013e0e5c2d0846b05bd01960d182a6805f0d24111834903fe012c418809302020abc3c6800f082e040c06f80db038a067c02781c7052a081408b89170d9e1e943388065005e13dc1bd87eb02ca11a417d4205854208120e3c1cf038e19c2081c2a714ca0734081839d0389)))) (q (q (ReplayFast.packedGroup 6 0x14d401c84390e09002e00781a100aa170423388f3021a021c10e86d10756002c0ad83e708f501ae3fb86350cf9018e11a80c9018a033402982b500b61f5432e882d0c59014e37f86930d31011635e800f043615f402287b300a6018c14a842f07f21eec32b85c10051018e007821b0afa004c16d80a302da1b5421d87bb0faa039c128405383960324062830d01a600a2008c06300a6012c11a8011056a1e4c14a805f105a041436a806989ce039c1ca406380a6012c00883530d26017a020c1c30529004638d8053001e004c280823501920a540d080110f2604cc0318759103e119c08280dd0162043c0bd812b0896085c0204063852a1d6440f8467020a0374030c0b10b9614f40bd808680a706a4007403b83d228fc20887a6804b01ac2b4401181fa1d62007c0130a02003c012801f0006064c01d873f056a004437f4025803e0094007403d807a2024027c44b002b015400a8114807b032c11b8808804b012c0c981b9050215bc0ec809f01360db4147820880371d3407e8786802b27cc3e58094802300441b3819906d100460f880150049003e01e8a5f002613ec01e800f00d2006c00887070f8a00040a74011850600441cd8013007a1ebc00780690036015403081b90c72014c22f86ef0f761dec15687c5029e148c177846f0b2a105c35786bb0d6a1ae433486110cc61a1c037897f123a0d441bd84cf09a6018c25784ab08ca0fec24183ad02220e3c0278963010e0a6c04480810afe124a031c185031a050c086822b04520344122824e80c300f42c2404b89d6004a01fc0550896045408982ad01c20dda01ec01309f600fc14180130022012c01f82830b4200f4029c43b0d9e018c0e682cc807b004c01e803f8086004c141801100a60abc01f40538026006c1418069001e004402a814f00a6148c275843b01b1014e02a80f100220e6c174818f08d613ac0dc863908760abc06c86d30efa133403886b1082e1abc35d86b50d720fec03082df0cd21844331868707020e141c78a0508ca01bc4b18053076a029426985ef044a1714108840280a7097c131813c809f05fc0ba810c801f0a0c0098043002201cc00782af009600fe1b1806309d610ec3678053007d003e00782830026010c0088073055e1e4c27f87f100aa24b421d400f8506004c00d806900860044039814f05d6148c27f846906021abc35a8669055e13ac007866308d206e403b8639099a134c48e400f8f02013c215800e80ef06e4331836f019203c41b98385099e01e402a863908761334373841712fe01dc3bc89bd017e020203bc117052a01dc37d40798f02075c48a804e80e70a0c0218011002601cc38382b50ef6018c27584ff0876078c3d98053148a021a039c01b0506010c008801300d2053c06487c50a4611a427584ff03721ecc02a863908761eec3bd841700e6165435786b50cd2198c48e84cf07461e5c0458295085e01de2138129071e142c058407380aa117c0dc86ef01920b6c0b48295085e04a424382d305ae07ec0fa821f010e144c0a0406f82c6122c47b406980d20a0c009804300dd01c623782ed0b2901be00884ff089e0c3c13b802880d30a0c009806900260a0c036c44f029901a638384fb0022009e13b80ec803f004c27d80748037009c00f801300860044140801a80cf1f2c4b5818907d201ca02fc2bd0eb1009e013801f03ee00dc15a873f0077000c03b401b89d6006a013c013004e00ce28086fe804f009c00f81f7035e00dc39f81c100060da2013c01f03ee004c15986ff035e000c1b4836d03e20c9404e401f803e009c009828309fe131c01d84fb0022031c20684eb03c606e45228572804f0a0c019842b001e112402f801f002613fc0218011018e0c3c013826f026d012624f80c902c900ce00f82830026019c031833909f60044063804f009200ca027c3950b42013a033c4fb0022031c034803c80cb26942c94061934a0c02025c4ff098d00f627f830e804f1034013876c80770aec185402f819e08ca00fc283002600bc01d806f003e01841418013029e1f1427d87c3007a01c43c78066807b1c1c3dd84db0b061e5c01e817900c900ee141804b00de0a0c4a487c300da017c01d8063021601c40438413034d01c60e6899480db007c4a487c300de0a0c52f840d00da01c43c7857307b61db40dd81bd037204bc0c04071832e07e4167406f803e00a2036c0610482092c10c87470376159a00fc2830026007c017c0c709f6004200fc013050600bc52f844d00aa257c27d842f0f86007c1ed402f8506004c52f802f09f61f0c034c40d056e0e5c00f825d0ae500be02f815d00d2017c0b5802f040d01a602f816b040e096c428834102fe0932033c0c709d613fc0dc80f90f65018e0ef81e680c30a0c00980ef12921f0c0638061005213fc3d9840d0a2e0f6c00281f9039a0a9c0b984c480c32524141888b002603bc50780ec80b30d3c118806f0475013e0f182568097031c4a48010808713ec009403f839a021a01ec2550346096416c403b837605aa00fc083003d00de280801280671134149402f84b607d40434027800a12fa010c40d028a0014398401f83f204da00dc1f70065004e0098830802b0c942904013901a00843df80130e2a007c41785030fd613c44cd801b0ea600540608236802b007c417802708d200843df80130e2a) (ReplayFast.packedGroup 6 0xb7c361400b8006003c099874f052e002400082fd016e09b4225804b0b820e4c4a58051005e199c0f580588007004c27f800f04360014004800b016e004c000800d0006113c3c04003800209b4234800f0022012c41682fd04ea03bc11e869300b602cc4f7804d0d22062c0f080ad01ae000c3c4401184da1c0c077823d041629541ed804d0106039434c400d801a0ad4385400d816e0ad40078133000209b438882fd04ea03bc11e801d13de012c02981e1015a000a005c009016e004c00584ff01fa000400780130f020bf409984eb0071002e00082768013003c05b821b0e860004007821b001202bc0368012801300040138012800b003c10d8759002613fc000888b016e00143e2871b0fe20bf413a80ef047a007452a82b50f26082c35f83c30d3d001613b87f080070ccc49d817703060d92000c04300ea004c00285230002003c00180f1001216e4006800b05de23e427586af0d7a09e415a84ff05021e0428d84010049002e00180f1000200240058278801b004c0078009000603c400084eb001a09e2005c5b9050205f2004c0090006004c15d80ec8013053c002800f000615f4009852300020aec02580090a5e0f443dd837b036d00260258003001e0af401a800900161b3c0f1843b148a06d41d380108017053400140098002000c15e8035009600540058008802b0aec12582410e8e10040a6400b8002000c15e8035009614f4085400980020014007800305760af401a804b081a1304241814d0d9e078c18381b5129e233c16040038026002c019800b0006004c27f85010e91000e0098005001e000400580090b72098417788b70d5e1af40d7857d089a103400b8483129e166c183853503ca0084277800280170004004800b0026003c27f870b09d60032005c013000a003c00480010b720a040be82ef116e1abc35e804701fa14c418381870a6a015c003800f0026001417788b70d5e1af44a7818706ea1ad433186270afa000423a84ff0dba1e743c086db050e0a6416386e5048e084c08d811f02be13ac29d40098026000400780af0012140404c87428013002407f800e8013012c00780050afa004c29180010092113415b805505de053c10d8393077e11d43dd837b082e0192002c07500260724000800f04361f142dc8281001603c4025800d056a1e4c08e86cf03c6100436a819d06b201f40048105000a0f240738450801b011c14085b9081a0eec02b8171105a0dac00284e5098a060c10e400b801e000410d87c50e36077400982010a1207ba000c07500021d940a7801309fe002c15a84eb0fca20b43c3400b829e004c27f81f3001e004c38787e5003604cc275803c8003002c007801308d600340c580b909fe035c00085230afa0bbc49e83d105e621dc51c82b50d760e0424685d50242052c02e8019080e17fc19a4001801a017c009800d09fe000415a804b0fe220b43c9400d8002002c235800f00260034291857d05de24f428084ff02da13ac35786b50d721af4331868702ce0ed41b780150d8e1bfc38587110cae0e4c381802d0e0a0bc401880a90082014c2fe853d06f61bdc21a40318726195c05983dd06f61bdc0a88467036603ac0bb8654805b1af4313846b001e004c22d8317053210e41438191041a143407d83eb0c8e0e142f140158026002c00682ef001e24f435786bd0c2e13ac0b6846b09fe14040008031002a29443a4844b0afa191200ac00f0afa004c291878b0d2600b414a81c30bfa0dec01c8237002a133201cc693005a1e2c3f3862d01ba14f42e580b10f9a021c0bd8466802b0a54349878b0502003c02a8095002a08dc035846711e60c1c0a8859d082214d4033856a8063003c009800b05de13ac0b684ff0a02000400180fd0d2600b40188789009e1e02018c00b08d6003c17780130afa13fc0b684eb0a02000c0008693005a0bc449e86b50cc60dbc35c86870d5e1af40b386270c2e1adc29180150f3a116c18b82990872083428686470dba06441f5838107a90056140846d00aa025400a81d5021a112c0688a110f4100b606580c30c5a08dc33e400d8e36000400981c9001e004c14080fd001a1e2c3c984ff02661fc440f80550896232c05a8734801b03f4140800f00261e4c27f81330fe2207c02a8a0f08960a343304001801e086c005801309fe1ecc3e282ef0a0200040b684eb0e8602bc3dd8635001a00ac11b4011827e0882006c055046e112c01f839308be27cc01681588017002c3b28011001a002c009803109d608d414a834913120ad402d86d5105a01a2018c00d0016004c06280cd0d1213ac3494011801600343b2823500220a540f9800f00261c3c4c481a101fa006c2338133101203742e580b102a20494275853d04390046064870e801b053c005c00f002215f4009852304f6086c28084eb09fe1abc35e8045046a018c14a800b056a03cc02d87d5001a1d240e9874f0cba00c41c9803a801b02a441686d50fce039c316400b8022004c291800f0afa13ac27f827b0d5e1ae434386bd0a02002c37f86cd0e920034276874e8017003c00980110a4615f423484eb09fe09ec3578045046a086c28086bd00c60a540e185fd06f61ae4343828109ea00e4416800b00b500e611a80a90d261c2c3f3862d034203740308466801708d40548693052a003c035853d00161c441c986390dee)) (q (ReplayFast.packedGroup 3 0x240008441003d002601b8009001e086c00080130e86010c01380b68013003c10d8001002600dc3a1844f0051001605b800100061d3400982770429000e00280b70012000c00586ff04d61cfc025800f001a03cc3a7400d8026003c27f874900020bf41c98015001a004200ac393087e0bf4136894b0cba0a5400e802b00460eb40e8855b0c71004642f88e3148d0036007857d0002004c36086c510a6215c343827b09a20f7405980f7052a276c1ae894a8017000c05b8001001209b40028469001e15f400982fd09fe1d24005873f01c61d3c20b8489028e173452d80d1071e0a9c183832906561afc4a7841d0822) (q (ReplayFast.packedGroup 2 0x600180010e1e002c00982bd089e1d32005c22d000700dc004801309f6000a004c0130a02002400082fd0016005400680110dfd003600a800900020bf4005801309f602dc0068278802b002c009801509fe1c2a00ac0090002004c15a84fb016e042427f87808023010c05b800d83ca055c12d80568017) (ReplayFast.packedGroup 1 0x18001000a1e1c001814f01fa000c3b240058002000c003800f0012089c2a882b30009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h44 h59 h60 h64 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4123,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1017 u92 92),Z2026,Z3449⟩,⟨(R u71 Z327 71),Z1226,(R (R Z2381 u106 106) u126 126),Z3758⟩,⟨Z577,Z1540,(R u60 (R u52 Z2662 52) 60),Z3941⟩,⟨(R u71 Z749 71),Z1729,(R u57 Z3111 57),Z4038⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),Z2126,Z3585⟩,⟨Z386,Z1384,Z2430,Z3833⟩,⟨(R Z621 u5 5),Z1580,Z2768,Z3961⟩,⟨Z796,(R u52 Z1824 52),(R (R Z3236 u59 59) u64 64),Z4057⟩⟩,⟨⟨Z141,Z1127,(R (R Z2219 u105 105) u123 123),Z3649⟩,⟨Z467,Z1447,Z2483,Z3882⟩,⟨Z656,Z1600,Z2837,Z3983⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1892 101),(R (R Z3316 u124 124) u126 126),Z4074⟩⟩,⟨⟨Z267,Z1191,(R (R Z2325 u105 105) u125 125),Z3708⟩,⟨Z526,Z1504,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3919⟩,⟨Z705,Z1646,Z2899,Z4002⟩,⟨Z950,(R u101 Z1937 101),Z3384,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1022 u92 92) u116 116),Z2049,Z3477⟩,⟨Z334,(R u57 Z1253 57),Z2388,Z3763⟩,⟨Z587,Z1554,(R u37 Z2703 37),Z3947⟩,⟨Z768,(R (R Z1759 u106 106) u114 114),(R u57 Z3118 57),Z4042⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4151 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1101,(R (R Z2143 u44 44) u58 58),Z3593⟩,⟨(R u1 Z404 1),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3861⟩,⟨Z631,Z1584,Z2783,Z3967⟩,⟨Z800,(R Z1865 u116 116),(R (R Z3258 u123 123) u125 125),Z4061⟩⟩,⟨⟨Z181,(R u7 Z1149 7),Z2256,Z3665⟩,⟨(R u90 Z478 90),Z1471,Z2487,Z3896⟩,⟨Z671,Z1606,Z2850,Z3987⟩,⟨(R u90 Z895 90),(R u101 (R Z1904 u69 69) 101),Z3322,Z4080⟩⟩,⟨⟨Z289,Z1210,Z2341,Z3716⟩,⟨Z538,Z1514,(R u52 Z2648 52),Z3924⟩,⟨(R u7 Z716 7),(R Z1655 u92 92),(R Z2907 u116 116),(R Z4008 u106 106)⟩,⟨Z961,(R u101 Z1941 101),Z3390,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4136 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,Z2056,Z3534⟩,⟨(R u71 Z362 71),(R u122 (R u90 Z1333 90) 122),Z2408,Z3801⟩,⟨(R Z596 u92 92),Z1563,(R u101 Z2729 101),Z3952⟩,⟨Z779,Z1788,(R (R Z3181 u58 58) u64 64),Z4046⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4156 u114 114) u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1108,(R (R Z2194 u44 44) u59 59),Z3619⟩,⟨(R (R Z436 u89 89) u105 105),(R u28 Z1402 28),Z2462,Z3874⟩,⟨Z641,Z1589,(R (R Z2804 u114 114) u126 126),Z3973⟩,⟨Z804,(R Z1869 u116 116),(R (R Z3263 u123 123) u125 125),Z4066⟩⟩,⟨⟨Z185,(R u71 Z1167 71),(R (R Z2273 u106 106) u124 124),Z3677⟩,⟨Z493,(R (R Z1495 u89 89) u125 125),(R u52 Z2553 52),Z3902⟩,⟨Z683,(R u28 Z1612 28),Z2859,Z3992⟩,⟨(R u90 Z907 90),(R u37 Z1909 37),Z3328,Z4090⟩⟩,⟨⟨(R Z296 u69 69),Z1217,Z2346,Z3733⟩,⟨Z546,(R u90 Z1527 90),(R u60 (R u52 Z2652 52) 60),Z3929⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),(R Z2911 u116 116),Z4012⟩,⟨Z969,(R u37 (R u7 Z1974 7) 37),Z3425,(R Z4112 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4141 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1056,(R u57 Z2070 57),Z3575⟩,⟨(R u71 Z366 71),(R u28 Z1342 28),Z2415,Z3823⟩,⟨Z602,Z1568,Z2753,Z3956⟩,⟨Z790,Z1817,Z3226,Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4161,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1122,Z2205,Z3635⟩,⟨Z453,(R u60 (R u28 Z1412 28) 60),Z2473,Z3878⟩,⟨(R Z651 u69 69),Z1594,Z2824,(R Z3978 u126 126)⟩,⟨Z833,(R u37 Z1880 37),Z3310,(R Z4070 u106 106)⟩⟩,⟨⟨Z190,(R u71 Z1174 71),(R u37 Z2294 37),Z3692⟩,⟨Z520,(R (R Z1499 u89 89) u125 125),(R u52 Z2595 52),Z3909⟩,⟨Z699,Z1635,Z2887,(R Z3997 u126 126)⟩,⟨Z944,(R u101 Z1933 101),Z3351,Z4094⟩⟩,⟨⟨(R u7 Z316 7),Z1222,Z2370,Z3754⟩,⟨(R Z568 u44 44),(R u90 Z1532 90),(R u60 (R u52 Z2656 52) 60),(R Z3936 u126 126)⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),Z4034⟩,⟨(R u52 (R u28 Z988 28) 52),(R u101 (R u71 Z2000 71) 101),Z3437,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4124,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1018 u92 92) u116 116),Z2028,Z3458⟩,⟨(R u71 Z330 71),Z1227,Z2382,Z3759⟩,⟨Z579,(R u90 Z1543 90),(R u60 (R u52 Z2664 52) 60),Z3943⟩,⟨(R u71 Z751 71),Z1730,(R u57 Z3112 57),Z4039⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4147 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R (R Z2138 u44 44) u58 58),Z3586⟩,⟨Z387,(R (R Z1388 u89 89) u92 92),Z2432,Z3835⟩,⟨(R Z625 u5 5),Z1581,Z2771,Z3963⟩,⟨Z797,Z1825,Z3246,Z4058⟩⟩,⟨⟨Z164,Z1128,(R (R Z2220 u105 105) u123 123),Z3651⟩,⟨(R u90 Z469 90),Z1461,Z2484,Z3883⟩,⟨Z663,Z1603,Z2839,Z3984⟩,⟨Z864,(R u101 Z1898 101),Z3318,Z4075⟩⟩,⟨⟨(R Z270 u5 5),Z1196,Z2329,Z3710⟩,⟨Z529,Z1508,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3921 u106 106)⟩,⟨(R u7 Z710 7),Z1647,Z2900,Z4003⟩,⟨Z952,(R u101 Z1938 101),Z3385,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2051,Z3501⟩,⟨(R u7 Z338 7),(R u57 Z1254 57),Z2389,Z3769⟩,⟨Z590,Z1557,(R u37 Z2712 37),Z3948⟩,⟨Z771,(R (R Z1762 u106 106) u114 114),(R u57 Z3124 57),Z4043⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1102,Z2170,Z3596⟩,⟨(R u1 Z405 1),(R (R Z1392 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3866⟩,⟨Z632,Z1585,Z2795,Z3968⟩,⟨Z801,Z1866,(R (R Z3259 u123 123) u125 125),(R Z4063 u126 126)⟩⟩,⟨⟨Z182,(R u71 Z1161 71),Z2258,Z3668⟩,⟨(R u90 Z480 90),Z1472,(R u57 Z2497 57),Z3898⟩,⟨Z675,(R u28 Z1607 28),Z2855,Z3988⟩,⟨(R u90 Z901 90),(R u37 Z1906 37),Z3323,Z4083⟩⟩,⟨⟨Z290,Z1212,Z2342,Z3718⟩,⟨Z540,Z1515,(R u60 (R u52 Z2649 52) 60),Z3926⟩,⟨(R u7 Z720 7),(R Z1657 u92 92),(R Z2908 u116 116),Z4009⟩,⟨Z964,(R u37 (R u7 Z1962 7) 37),Z3417,(R Z4108 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u106 106) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z2057,Z3545⟩,⟨(R u71 Z363 71),(R u122 (R u90 Z1334 90) 122),Z2409,Z3816⟩,⟨(R Z597 u92 92),Z1564,(R u101 Z2736 101),Z3953⟩,⟨Z785,Z1799,(R Z3183 u58 58),(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4157 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,(R (R Z2195 u44 44) u59 59),Z3620⟩,⟨Z440,(R u60 (R u28 Z1403 28) 60),Z2463,Z3875⟩,⟨Z644,Z1590,(R (R Z2805 u114 114) u126 126),(R Z3974 u114 114)⟩,⟨Z806,(R Z1870 u116 116),Z3298,Z4067⟩⟩,⟨⟨Z186,(R u71 Z1169 71),(R (R Z2275 u106 106) u124 124),Z3689⟩,⟨Z514,(R (R Z1496 u89 89) u125 125),(R u52 Z2557 52),Z3905⟩,⟨Z689,(R u28 Z1618 28),(R u52 Z2860 52),(R Z3993 u114 114)⟩,⟨(R Z913 u114 114),(R u37 Z1911 37),Z3337,(R Z4091 u114 114)⟩⟩,⟨⟨(R Z298 u69 69),Z1219,Z2347,Z3739⟩,⟨(R u28 Z549 28),Z1528,(R u52 Z2653 52),Z3930⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),Z4013⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),Z3427,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1058,(R u57 Z2074 57),Z3578⟩,⟨(R u71 Z367 71),(R u28 Z1344 28),Z2418,Z3824⟩,⟨Z605,Z1569,Z2758,(R Z3958 u126 126)⟩,⟨Z791,Z1818,(R (R Z3232 u59 59) u64 64),Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4163 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1123,Z2214,Z3642⟩,⟨Z455,(R u60 (R u28 Z1413 28) 60),Z2476,Z3879⟩,⟨Z652,Z1595,Z2829,Z3979⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R (R Z3311 u124 124) u126 126),Z4071⟩⟩,⟨⟨Z247,(R u71 Z1175 71),Z2299,Z3696⟩,⟨Z522,Z1500,(R u52 Z2597 52),Z3910⟩,⟨Z701,Z1636,Z2888,Z3998⟩,⟨Z945,(R u101 Z1934 101),Z3353,Z4095⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1223,(R (R Z2376 u106 106) u126 126),Z3755⟩,⟨Z573,Z1534,(R u60 (R u52 Z2658 52) 60),Z3938⟩,⟨(R u71 Z745 71),Z1712,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4035⟩,⟨Z997,Z2011,Z3443,(R Z4120 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4128 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1020 u92 92) u116 116),Z2031,Z3469⟩,⟨(R u71 Z331 71),Z1228,Z2383,Z3760⟩,⟨Z581,(R Z1550 u126 126),(R u60 (R u52 Z2665 52) 60),Z3944⟩,⟨Z758,Z1732,(R u57 Z3116 57),Z4040⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1098,(R (R Z2140 u44 44) u58 58),Z3587⟩,⟨(R u1 Z389 1),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2434,Z3837⟩,⟨Z626,Z1582,Z2773,Z3964⟩,⟨Z798,(R u52 Z1830 52),Z3247,(R Z4059 u114 114)⟩⟩,⟨⟨Z178,(R u7 Z1132 7),(R (R Z2222 u105 105) u123 123),Z3661⟩,⟨(R u90 Z472 90),Z1469,Z2485,Z3885⟩,⟨Z664,Z1604,Z2841,Z3985⟩,⟨Z891,(R u101 Z1899 101),Z3319,(R Z4077 u126 126)⟩⟩,⟨⟨Z284,Z1207,Z2330,Z3713⟩,⟨Z531,Z1509,(R (R Z2643 u113 113) u116 116),(R Z3922 u106 106)⟩,⟨(R u7 Z713 7),(R Z1653 u92 92),Z2901,Z4004⟩,⟨Z954,(R u101 Z1939 101),Z3386,(R Z4105 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4134 u106 106) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2054,Z3505⟩,⟨(R u7 Z343 7),(R u90 Z1331 90),Z2392,Z3774⟩,⟨(R Z593 u92 92),Z1560,(R u37 Z2716 37),Z3949⟩,⟨Z773,(R (R Z1763 u106 106) u114 114),(R (R Z3179 u58 58) u64 64),(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4153 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1104,(R (R Z2191 u44 44) u59 59),Z3613⟩,⟨(R u65 Z415 65),(R (R Z1393 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3868⟩,⟨Z635,Z1586,(R (R Z2800 u114 114) u126 126),(R Z3971 u106 106)⟩,⟨Z802,(R Z1867 u116 116),(R (R Z3260 u123 123) u125 125),Z4064⟩⟩,⟨⟨Z183,(R u71 Z1163 71),Z2267,Z3670⟩,⟨(R u90 Z483 90),Z1473,Z2511,Z3899⟩,⟨Z677,Z1609,Z2856,(R Z3990 u106 106)⟩,⟨Z902,(R u37 Z1907 37),Z3325,(R Z4086 u106 106)⟩⟩,⟨⟨Z293,Z1213,Z2343,Z3719⟩,⟨Z541,Z1516,(R u52 Z2650 52),(R Z3927 u114 114)⟩,⟨(R u7 Z722 7),(R Z1658 u92 92),Z2909,Z4010⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),Z3422,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4139 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1051,Z2059,Z3550⟩,⟨(R u71 Z364 71),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2411,Z3820⟩,⟨(R Z598 u92 92),Z1565,(R u101 Z2742 101),(R Z3954 u114 114)⟩,⟨Z787,Z1813,(R (R Z3184 u58 58) u64 64),Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1120,Z2201,Z3632⟩,⟨Z444,(R u60 (R u28 Z1404 28) 60),Z2465,Z3876⟩,⟨(R Z647 u69 69),Z1591,Z2806,Z3975⟩,⟨Z808,(R u37 Z1873 37),Z3299,Z4068⟩⟩,⟨⟨Z187,(R u71 Z1171 71),(R u37 Z2278 37),Z3690⟩,⟨Z515,(R Z1497 u125 125),(R Z2566 u58 58),Z3906⟩,⟨Z696,(R Z1630 u64 64),(R u52 Z2866 52),Z3994⟩,⟨Z917,Z1931,Z3339,(R Z4092 u114 114)⟩⟩,⟨⟨(R u7 Z306 7),Z1220,Z2348,Z3752⟩,⟨(R u28 Z552 28),Z1529,(R u52 Z2654 52),Z3931⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),(R Z4015 u126 126)⟩,⟨(R u52 (R u28 Z979 28) 52),(R u101 (R u71 Z1997 71) 101),Z3430,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4143,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1060,(R u57 Z2080 57),Z3579⟩,⟨(R u71 Z368 71),(R u28 Z1347 28),Z2420,Z3825⟩,⟨Z606,Z1571,Z2762,Z3959⟩,⟨Z794,Z1819,(R (R Z3233 u59 59) u64 64),Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4164,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1124,(R (R Z2217 u105 105) u123 123),Z3645⟩,⟨Z458,(R u60 (R u28 Z1414 28) 60),Z2477,Z3880⟩,⟨Z653,Z1597,Z2833,Z3980⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R (R Z3312 u124 124) u126 126),Z4072⟩⟩,⟨⟨Z261,Z1182,(R u101 Z2304 101),Z3699⟩,⟨Z523,Z1502,(R u52 Z2600 52),Z3915⟩,⟨Z702,Z1641,Z2889,Z4000⟩,⟨Z947,(R u101 Z1935 101),Z3380,Z4096⟩⟩,⟨⟨(R u71 Z320 71),Z1224,(R (R Z2378 u106 106) u126 126),Z3756⟩,⟨Z574,(R u90 Z1537 90),(R u52 Z2660 52),Z3939⟩,⟨(R u71 Z746 71),Z1723,(R u57 Z3106 57),Z4036⟩,⟨Z1002,Z2022,Z3445,(R Z4121 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1021 u92 92) u116 116),Z2034,Z3470⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1248 57),Z2385,Z3762⟩,⟨Z583,Z1553,(R u60 (R u52 Z2667 52) 60),Z3945⟩,⟨Z759,Z1735,(R u57 Z3117 57),(R Z4041 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4149,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1100,(R (R Z2141 u44 44) u58 58),Z3589⟩,⟨(R u1 Z398 1),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2435,Z3854⟩,⟨Z628,Z1583,Z2776,Z3965⟩,⟨Z799,Z1853,Z3257,Z4060⟩⟩,⟨⟨Z179,(R u7 Z1145 7),Z2254,Z3663⟩,⟨Z477,Z1470,Z2486,Z3895⟩,⟨Z668,Z1605,Z2843,Z3986⟩,⟨(R u90 Z892 90),(R u101 Z1901 101),Z3321,Z4078⟩⟩,⟨⟨Z287,Z1209,Z2335,Z3715⟩,⟨Z535,Z1510,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3923⟩,⟨(R u7 Z714 7),(R Z1654 u92 92),(R Z2906 u116 116),Z4005⟩,⟨Z958,(R u101 Z1940 101),Z3388,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,Z2055,Z3531⟩,⟨(R u71 Z361 71),(R u122 (R u90 Z1332 90) 122),Z2404,Z3778⟩,⟨(R Z595 u92 92),Z1562,Z2722,(R Z3951 u106 106)⟩,⟨Z774,Z1765,(R (R Z3180 u58 58) u64 64),Z4045⟩⟩,⟨⟨⟨Z87,(R Z4154 u114 114),Z87,Z87⟩,Z1106,(R (R Z2193 u44 44) u59 59),Z3615⟩,⟨(R u65 Z424 65),(R u60 (R u28 Z1401 28) 60),(R (R Z2461 u44 44) u64 64),Z3873⟩,⟨Z637,Z1588,(R (R Z2801 u114 114) u126 126),Z3972⟩,⟨Z803,(R Z1868 u116 116),(R Z3262 u123 123),Z4065⟩⟩,⟨⟨Z184,(R u71 Z1165 71),(R (R Z2270 u106 106) u124 124),Z3675⟩,⟨(R Z488 u106 106),Z1487,(R u52 Z2544 52),Z3900⟩,⟨Z678,(R u28 Z1611 28),Z2858,Z3991⟩,⟨(R u90 Z904 90),(R u37 Z1908 37),Z3327,Z4088⟩⟩,⟨⟨(R Z295 u69 69),Z1215,Z2345,Z3722⟩,⟨Z545,Z1520,(R u52 Z2651 52),(R Z3928 u114 114)⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R Z2910 u116 116),(R Z4011 u114 114)⟩,⟨Z968,(R u37 (R u7 Z1973 7) 37),Z3424,Z4110⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,Z1054,(R u57 Z2067 57),Z3572⟩,⟨(R u71 Z365 71),Z1341,Z2414,Z3821⟩,⟨Z599,Z1566,(R (R Z2748 u113 113) u125 125),Z3955⟩,⟨Z788,Z1814,Z3211,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4160 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1121,Z2203,Z3633⟩,⟨Z447,(R u28 Z1411 28),Z2472,Z3877⟩,⟨(R Z649 u69 69),Z1592,Z2811,Z3976⟩,⟨Z811,(R u37 Z1879 37),Z3300,Z4069⟩⟩,⟨⟨Z189,(R u71 Z1172 71),(R u37 Z2291 37),Z3691⟩,⟨Z519,(R (R Z1498 u89 89) u125 125),Z2594,Z3908⟩,⟨Z698,Z1634,(R u52 Z2871 52),Z3995⟩,⟨Z940,(R u101 Z1932 101),Z3341,Z4093⟩⟩,⟨⟨(R u7 Z315 7),Z1221,Z2359,Z3753⟩,⟨(R u28 Z558 28),(R u90 Z1531 90),(R u60 (R u52 Z2655 52) 60),Z3932⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57),Z4016⟩,⟨(R u52 (R u28 Z985 28) 52),(R u101 (R u71 Z1999 71) 101),Z3433,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4145 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),Z2086,Z3581⟩,⟨(R u71 Z369 71),(R Z1367 u59 59),Z2424,Z3830⟩,⟨Z609,Z1572,Z2764,Z3960⟩,⟨Z795,(R u52 Z1821 52),(R (R Z3234 u59 59) u64 64),(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1126,(R Z2218 u105 105),Z3647⟩,⟨(R Z461 u26 26),(R u28 (R Z1415 u26 26) 28),Z2482,Z3881⟩,⟨Z654,Z1598,Z2834,Z3982⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R (R Z3313 u124 124) u126 126),(R Z4073 u114 114)⟩⟩,⟨⟨Z264,Z1184,(R u101 Z2317 101),Z3707⟩,⟨Z525,Z1503,Z2639,Z3916⟩,⟨Z704,Z1642,Z2895,Z4001⟩,⟨Z948,(R u101 Z1936 101),Z3382,(R Z4100 u126 126)⟩⟩,⟨⟨(R u71 Z321 71),Z1225,(R (R Z2380 u106 106) u126 126),Z3757⟩,⟨Z576,(R u90 Z1538 90),(R u60 (R u52 Z2661 52) 60),Z3940⟩,⟨(R u71 Z748 71),Z1726,(R u57 Z3110 57),Z4037⟩,⟨Z1008,Z2025,Z3446,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
