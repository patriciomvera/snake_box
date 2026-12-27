import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1570475 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12819243183) (lf 6376087579) (lf 3211535)) (node (lf 14161240211) (lf 9224227823600260169882) (lf 15504007331) (lf 3539273)) (node (lf 103914386186389) (lf 117111747322053) (lf 15772442795) (lf 116558702215196)) (node (lf 95119098552453) (lf 132506252353737) (lf 1024101) (lf 138552827412566))) (node (node (lf 11074183301) (lf 35737416572945) (lf 53332555767837) (lf 3195163)) (node (lf 702645114753925252) (lf 139101174472877) (lf 1892455) (lf 3359067)) (node (lf 12819112095) (lf 179226167279687) (lf 139104127639725) (lf 105564659515436)) (node (lf 127005875364007) (lf 12544200349672429617172) (lf 140753999036632) (lf 127005875364007))) (node (node (lf 900812294652502148) (lf 12282388627) (lf 139103053652125) (lf 3522857)) (node (lf 819742003801809042) (lf 4228341815) (lf 57731273498665) (lf 3391851)) (node (lf 35736342732817) (lf 7969930299079227113608) (lf 7449960551) (lf 105565330604086)) (node (lf 58827831877675) (lf 9076798002144061571270) (lf 1153060608667254972) (lf 58827831877675))) (node (node (lf 82209907429036952849055752) (lf 1499289) (lf 12986944728738600517664) (lf 3350935)) (node (lf 32437539397651) (lf 1441187619047604256) (lf 16175145189) (lf 3383707)) (node (lf 11208532131) (lf 15906513101) (lf 141303419347153) (lf 116561655005256)) (node (lf 130303739125925) (lf 123709622509781) (lf 3187075) (lf 130303739125925)))) (node (node (node (lf 10872832132) (lf 16040452267) (lf 16846135515) (lf 3326223)) (node (lf 46730922074131) (lf 68723839311931) (lf 59930162274341) (lf 3293515)) (node (lf 121508719730837) (lf 117111478853765) (lf 68727060930661) (lf 100066832859176)) (node (lf 774711505958748292) (lf 1080978823225868432) (lf 2023639) (lf 138553498501216))) (node (node (lf 22541666164741) (lf 91882494582086001678942224) (lf 139103322218715) (lf 3391773)) (node (lf 1237015) (lf 1135012671898730668) (lf 13208364209916567142438) (lf 3440993)) (node (lf 14966579355) (lf 14362935495) (lf 139104396091597) (lf 1490998)) (node (lf 57727112224777) (lf 117112149942421) (lf 16846250171) (lf 57727112224777))) (node (node (lf 95118293082253) (lf 34638307581975) (lf 6510338139) (lf 3309873)) (node (lf 18143619768329) (lf 4228309023) (lf 62129454227529) (lf 3441009)) (node (lf 53330676293657) (lf 876635) (lf 131407411994799) (lf 125356540198966)) (node (lf 129205167038635) (lf 9076798002144061472918) (lf 25636356158) (lf 129205167038635))) (node (node (lf 14026940553) (lf 105565331456152) (lf 141302345490653) (lf 3473729)) (node (lf 102814874558611) (lf 12953559201) (lf 15638241449) (lf 3506559)) (node (lf 15235113123) (lf 15906611405) (lf 9445818463007429755056) (lf 126457259802696)) (node (lf 130304812884133) (lf 14564384969) (lf 3326211) (lf 130304812884133)))) (node (node (node (lf 4630618117) (lf 1450033) (lf 14967070875) (lf 3227927)) (node (lf 10182981046450943836164) (lf 68723839311901) (lf 130307766132933) (lf 3342673)) (node (lf 8117414155484147122316) (lf 125907840311429) (lf 68727060930605) (lf 117659019165736)) (node (lf 30239724216359) (lf 14295916691) (lf 16577650871) (lf 138553901154406))) (node (node (lf 40134926082057) (lf 132504104607919) (lf 123709890928845) (lf 3211559)) (node (lf 30238650343447) (lf 35738356244535) (lf 9076870068535266394278) (lf 3539297)) (node (lf 18144022470681) (lf 57729796874309) (lf 139104127590573) (lf 1736788)) (node (lf 10920940892388331929608) (lf 972894631594852500) (lf 141304224768221) (lf 10920940892388331929608))) (node (node (lf 148437157003280) (lf 1396149973036613654) (lf 123710025195735) (lf 3473719)) (node (lf 10330573015638421438472) (lf 105015911309487) (lf 132506789404901) (lf 3539313)) (node (lf 123705863938193) (lf 1925339) (lf 1974385) (lf 109964048269376)) (node (lf 26941055131685) (lf 48934106603545) (lf 17249050817) (lf 26941055131685))) (node (node (lf 7674638256168252833928) (lf 1414164371814563866) (lf 9445746397716005191840) (lf 3178821)) (node (lf 1286173) (lf 1613893) (lf 132506789159081) (lf 100065759117336)) (node (lf 55528088969251) (lf 53331750395977) (lf 2023603) (lf 125358553464916)) (node (lf 8707655931444491223180) (lf 14564368585) (lf 3514795) (lf 8707655931444491223180)))) (node (node (node (lf 11074084997) (lf 35737416605737) (lf 68725987057755) (lf 3424537)) (node (lf 86321931657349) (lf 139101174472891) (lf 1062977070778040484) (lf 3359063)) (node (lf 4228112411) (lf 1026937276696404100) (lf 139104396091627) (lf 131952670539816)) (node (lf 10847144912193109418018) (lf 981902380739747986) (lf 2023641) (lf 10847144912193109418018))) (node (node (lf 110512261177481) (lf 132504104607889) (lf 139103322218653) (lf 3408169)) (node (lf 10256777044239291965458) (lf 4362592303) (lf 9076870067985174806694) (lf 3424615)) (node (lf 53330676293663) (lf 99135754527523827993837576) (lf 1957999) (lf 1884262)) (node (lf 8560081976655523119240) (lf 1540282755513507910) (lf 1153060609606910172) (lf 8560081976655523119240))) (node (node (lf 2214731785) (lf 9076653868811560468630) (lf 53332690051153) (lf 3391803)) (node (lf 10805780617) (lf 35738356260913) (lf 16175145191) (lf 3219847)) (node (lf 2617548835) (lf 6241787981) (lf 13577312605488510795824) (lf 125357211287616)) (node (lf 90673421238059478307602444) (lf 53332287332425) (lf 17248952545) (lf 90673421238059478307602444))) (node (node (lf 10134659219) (lf 9224227824150620029098) (lf 15504023779) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 46734143692805) (lf 1630363545496281130) (lf 138548666662936)) (node (lf 55528088969221) (lf 62128917192721) (lf 1859795) (lf 123159664394326)) (node (lf 3288719399) (lf 15101272217) (lf 3178761) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 1558297154291458074) (lf 3244303)) (node (lf 7748434236364146507923) (lf 1548349) (lf 15772442787) (lf 3162443)) (node (lf 121506572230805) (lf 125907840344261) (lf 9224444023324234498218) (lf 123155772080156)) (node (lf 125905692598437) (lf 123709085524113) (lf 1024085) (lf 125359358771296))) (node (node (lf 13221666949) (lf 62126769446953) (lf 68725987057741) (lf 3244315)) (node (lf 954848893111279762) (lf 139101174472861) (lf 1612349146718330950) (lf 3318163)) (node (lf 14966595743) (lf 179227241021511) (lf 139104396091621) (lf 116559775957036)) (node (lf 819750800968704162) (lf 121510599237843) (lf 16980599019) (lf 819750800968704162))) (node (node (lf 24740957921293) (lf 12550824099) (lf 9298167940976811278492) (lf 3195179)) (node (lf 963857191877664914) (lf 4228341807) (lf 62129454243913) (lf 3285391)) (node (lf 53330676293661) (lf 8560262138234951729288) (lf 7449960495) (lf 109963377180726)) (node (lf 10994736874783114616866) (lf 8191327264458147414166) (lf 7449862207) (lf 10994736874783114616866))) (node (node (lf 10805715085) (lf 1581225) (lf 12986944728738600452128) (lf 3375425)) (node (lf 50031738724379) (lf 1441187618913386528) (lf 132506789388489) (lf 3408255)) (node (lf 11476967587) (lf 14832738501) (lf 9445818464107210014928) (lf 117661166649416)) (node (lf 130303739125901) (lf 119311441764553) (lf 3195139) (lf 130303739125901)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 14832853147) (lf 3457297)) (node (lf 15944596496389) (lf 33539064438813) (lf 13134568226422339960868) (lf 3342667)) (node (lf 6936696433977169445004) (lf 125907571875973) (lf 62129722662989) (lf 105564391079976)) (node (lf 1026913085091496068) (lf 1080987069898653840) (lf 2023607) (lf 126459138850916))) (node (node (lf 40134925950981) (lf 97318524526761) (lf 139103053766869) (lf 3522845)) (node (lf 17044108140563) (lf 1135012671898730652) (lf 128108608643271) (lf 3473761)) (node (lf 14966579351) (lf 15436677319) (lf 139104396091565) (lf 1523770)) (node (lf 10920688686960707141640) (lf 121510599237829) (lf 16846119099) (lf 10920688686960707141640))) (node (node (lf 95118293049477) (lf 170428463505446) (lf 6510338135) (lf 3359031)) (node (lf 10330573015638421454868) (lf 106115691405495) (lf 62129454227497) (lf 3457393)) (node (lf 53330676293649) (lf 181426532859980) (lf 131957436268718) (lf 126456051843126)) (node (lf 129205167022243) (lf 9076798001593970114710) (lf 210014103650366) (lf 129205167022243))) (node (node (lf 11879587985) (lf 1531963) (lf 141302345474257) (lf 3506497)) (node (lf 120409073885339) (lf 17248559293) (lf 128108474212521) (lf 3539327)) (node (lf 8338730055520019054755) (lf 14832738445) (lf 2056439) (lf 131954818023496)) (node (lf 130303739076749) (lf 14564384921) (lf 3350935) (lf 130303739076749)))) (node (node (node (lf 4630814725) (lf 26941189365801) (lf 9224371956933029675162) (lf 3277079)) (node (lf 86321931657363) (lf 11658900734477227884572) (lf 130307766132901) (lf 3375445)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 62129722466349) (lf 123156577386536)) (node (lf 56628003282983) (lf 14698602707) (lf 17249001705) (lf 138554572243056))) (node (node (lf 9740205152083120300036) (lf 97318390276241) (lf 139103322218709) (lf 3227943)) (node (lf 47830836387863) (lf 35738356244527) (lf 8781695141208057757862) (lf 3375461)) (node (lf 35736342749213) (lf 44535120437257) (lf 130307497500845) (lf 1753174)) (node (lf 10920940892388331913224) (lf 990909030104334484) (lf 141304224653533) (lf 10920940892388331913224))) (node (node (lf 1302673) (lf 12819292327) (lf 123160269373598) (lf 3506487)) (node (lf 10268893333) (lf 105015911309471) (lf 15638257893) (lf 3252619)) (node (lf 123705863905425) (lf 15705260236) (lf 62129856716849) (lf 116561118134336)) (node (lf 33538393350181) (lf 53332287348809) (lf 141304224686305) (lf 33538393350181))) (node (node (lf 1543675923) (lf 105015911211163) (lf 9445746397716005126304) (lf 3227973)) (node (lf 33537319477269) (lf 46734412161093) (lf 15638012073) (lf 105563317338136)) (node (lf 55528357404707) (lf 62128917192781) (lf 2056419) (lf 126458065109076)) (node (lf 8707709976289488486540) (lf 14564368537) (lf 3522821) (lf 8707709976289488486540)))) (node (node (node (lf 13221568645) (lf 26941055115281) (lf 53332555816989) (lf 3473689)) (node (lf 117108525703317) (lf 103916399599773) (lf 1044961022799544484) (lf 3424599)) (node (lf 86441664369572614550798358) (lf 1026937276964839556) (lf 132507057873069) (lf 138549740404776)) (node (lf 96218610196643) (lf 1744981) (lf 2105577) (lf 96218610196643))) (node (node (lf 756688309946753156) (lf 7084346957107568115856) (lf 139103053717709) (lf 3424553)) (node (lf 118207768879251) (lf 4362592287) (lf 1908841) (lf 3457383)) (node (lf 18143888220177) (lf 99135754527527676485877768) (lf 7584211051) (lf 1966192)) (node (lf 1400875) (lf 1540282755513507862) (lf 1153060609606910140) (lf 1400875))) (node (node (lf 5435957257) (lf 1581239) (lf 53332690018337) (lf 3506491)) (node (lf 7969714099905612644488) (lf 35738356260897) (lf 132506789404873) (lf 3391869)) (node (lf 2885984291) (lf 5167947789) (lf 13577312605488242360368) (lf 126456722931776)) (node (lf 97318390292645) (lf 53332287332377) (lf 17248952513) (lf 97318390292645))) (node (node (lf 10403094675) (lf 9224227824150620029082) (lf 15772459235) (lf 3424585)) (node (lf 85837127663781805736230924) (lf 55530236715013) (lf 16040960235) (lf 92369446043676)) (node (lf 95119098552483) (lf 12396644407632368042000) (lf 1859763) (lf 125358687682646)) (node (lf 7449485359) (lf 14564270233) (lf 3326217) (lf 7449485359))))) (node (node (node (node (lf 1335429) (lf 11745452199) (lf 14967087323) (lf 3260687)) (node (lf 1220629) (lf 35738222026797) (lf 1053968771944571042) (lf 3195211)) (node (lf 121506572230797) (lf 112713432342661) (lf 1941613) (lf 94569274638376)) (node (lf 125905424130181) (lf 132505178546321) (lf 827477) (lf 126458870415456))) (node (node (lf 13221798021) (lf 62125695639569) (lf 68725987057693) (lf 3277083)) (node (lf 954846693886673028) (lf 139100905906333) (lf 1612349146718330918) (lf 3375457)) (node (lf 10671579287) (lf 179227241136199) (lf 132507057823949) (lf 117659287601196)) (node (lf 1035923583082487970) (lf 119311307530437) (lf 16980599003) (lf 1035923583082487970))) (node (node (lf 24740957888517) (lf 12550824083) (lf 1826911) (lf 3309867)) (node (lf 963870386419851410) (lf 4228341791) (lf 62129454243881) (lf 3375473)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 7449927727) (lf 117659958689846)) (node (lf 102816082665643) (lf 9076798002144061571222) (lf 25636487262) (lf 102816082665643))) (node (node (lf 10805715081) (lf 1581209) (lf 12986944728738332016672) (lf 3408193)) (node (lf 10404368998033204142098) (lf 12953575585) (lf 132506789388457) (lf 3441023)) (node (lf 15235063971) (lf 15906480325) (lf 9445818464107210014896) (lf 123158724870216)) (node (lf 103915728511141) (lf 14564384981) (lf 3227907) (lf 103915728511141)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 14967070931) (lf 3358995)) (node (lf 46731190542357) (lf 35738221912093) (lf 128108474425541) (lf 3178833)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 62129722662957) (lf 109962437656616)) (node (lf 1368103) (lf 14430150867) (lf 16577781975) (lf 131956697071716))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 121510733455517) (lf 3522847)) (node (lf 30238247673875) (lf 1135012671898615964) (lf 131407277777095) (lf 3490145)) (node (lf 14966841503) (lf 15436792007) (lf 132507057627309) (lf 1572928)) (node (lf 10920940892388331929636) (lf 990910679573217476) (lf 2072701) (lf 10920940892388331929636))) (node (node (lf 112711552966797) (lf 170428463505430) (lf 6510338079) (lf 3408183)) (node (lf 10330573011789929414664) (lf 106115691405487) (lf 57731139051561) (lf 3482023)) (node (lf 123705863954589) (lf 1794253) (lf 131957436235950) (lf 131953610063926)) (node (lf 1053937981860438178) (lf 1777753) (lf 17249050865) (lf 1053937981860438178))) (node (node (lf 14027071633) (lf 1414164371881812010) (lf 9445746397716005191888) (lf 3522881)) (node (lf 120409073868947) (lf 17248559265) (lf 16175145161) (lf 92369177608216)) (node (lf 1351717) (lf 15906480269) (lf 2023651) (lf 138551887888456)) (node (lf 6936768500368374268044) (lf 123709622493385) (lf 3449251) (lf 6936768500368374268044)))) (node (node (node (lf 78582687194285503361908741) (lf 35737416622121) (lf 1810525) (lf 3375385)) (node (lf 117108257235091) (lf 106115557187757) (lf 130307497435301) (lf 3391829)) (node (lf 1302559) (lf 954875284611965060) (lf 59930162339885) (lf 125355600674856)) (node (lf 56628540153895) (lf 14430134419) (lf 17249001689) (lf 56628540153895))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 123709890928797) (lf 3260711)) (node (lf 47832447000599) (lf 4362592315) (lf 9076843046387410583718) (lf 3391845)) (node (lf 35736342749209) (lf 99135754527527676485877828) (lf 139104127393965) (lf 1835104)) (node (lf 11342766245) (lf 990910679573102740) (lf 141304224653501) (lf 11342766245))) (node (node (lf 1433745) (lf 12819292311) (lf 122610177982622) (lf 3522871)) (node (lf 10268893321) (lf 864796144030826654) (lf 128108608659657) (lf 3449251)) (node (lf 7084274890716363292816) (lf 1679437) (lf 13577312605488510992464) (lf 117660629778496)) (node (lf 59926403915789) (lf 53332287348761) (lf 141304224686273) (lf 59926403915789))) (node (node (lf 1812127763) (lf 138001528610971) (lf 9445746397715736690848) (lf 3227975)) (node (lf 51131384569877) (lf 55530505183301) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 24741763391493) (lf 62128917192777) (lf 2056403) (lf 131955623329876)) (node (lf 8707709974640019669132) (lf 15101272265) (lf 3547567) (lf 8707709974640019669132)))) (node (node (node (lf 11074117765) (lf 62125695672361) (lf 53332555767885) (lf 3490073)) (node (lf 117108257235077) (lf 139100906021037) (lf 1062975421309026468) (lf 3490135)) (node (lf 10805829787) (lf 1630279) (lf 139104127639781) (lf 1409068)) (node (lf 127004935774371) (lf 51132995510293) (lf 2105561) (lf 127004935774371))) (node (node (lf 900803498022609028) (lf 12550856883) (lf 121510330736797) (lf 3457321)) (node (lf 118209782145171) (lf 34638576148527) (lf 62129454243941) (lf 3506535)) (node (lf 35736342732825) (lf 99135754527527676485861384) (lf 7584211047) (lf 2064508)) (node (lf 32438747504683) (lf 1540279456911376406) (lf 1153060609606779068) (lf 32438747504683))) (node (node (lf 3288604689) (lf 12282306713) (lf 53332689952801) (lf 3522875)) (node (lf 1269787) (lf 1441187619047702576) (lf 15638257865) (lf 3416479)) (node (lf 2886000675) (lf 14027432133) (lf 13577312604388730732592) (lf 131954281152576)) (node (lf 130304007577771) (lf 48933972287513) (lf 17248821441) (lf 130304007577771))) (node (node (lf 10403111059) (lf 9224227824150619963546) (lf 15369789603) (lf 3457353)) (node (lf 88521223397525) (lf 11953868503918762827780) (lf 15906726059) (lf 94568469331996)) (node (lf 125905424130211) (lf 12396716465226405969936) (lf 1728691) (lf 126458199326806)) (node (lf 7449468967) (lf 8265118743802991411352) (lf 3195149) (lf 7449468967))))) (node (node (node (node (lf 1335443) (lf 12819226795) (lf 14832853203) (lf 3293455)) (node (lf 15944596496403) (lf 35738222026781) (lf 1876069) (lf 3244363)) (node (lf 103914654638229) (lf 125908377215173) (lf 62129722712165) (lf 1376296)) (node (lf 125905692565637) (lf 1080987069898653896) (lf 2023655) (lf 131956428636256))) (node (node (lf 1122313) (lf 62126769446929) (lf 123709890978005) (lf 3326235)) (node (lf 954848893111279748) (lf 864795044787617948) (lf 1612345848116068390) (lf 3408225)) (node (lf 12819095707) (lf 127008023060679) (lf 132507057823917) (lf 123156845821996)) (node (lf 1384489) (lf 121510330785989) (lf 16980598971) (lf 1384489))) (node (node (lf 9887797121270329483268) (lf 1499191) (lf 53332690034775) (lf 3391789)) (node (lf 1253401) (lf 4228309039) (lf 57731273269289) (lf 3408241)) (node (lf 53328528744465) (lf 8560262142083443753096) (lf 132507192090855) (lf 123157516910646)) (node (lf 102815948431523) (lf 9076770979996205891734) (lf 25636487230) (lf 102815948431523))) (node (node (lf 11879456905) (lf 1384601) (lf 12986944727638820388896) (lf 3440961)) (node (lf 102815008792731) (lf 17248559295) (lf 15638241481) (lf 3473791)) (node (lf 11476983971) (lf 13758931085) (lf 9445818464106941382832) (lf 125357748158536)) (node (lf 130304007577765) (lf 15101272279) (lf 3252619) (lf 130304007577765)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 16846151899) (lf 3227925)) (node (lf 46730922074117) (lf 68723839311917) (lf 130307497681093) (lf 3211601)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 68727060930637) (lf 116559507521576)) (node (lf 30239321546787) (lf 14698586323) (lf 16577781943) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 132503030849709) (lf 139103053766813) (lf 3359011)) (node (lf 47830433718291) (lf 1564735) (lf 9076870068535266394310) (lf 3514795)) (node (lf 1318945) (lf 1646665) (lf 139104127590605) (lf 1638472)) (node (lf 10920940888539839889416) (lf 990910679573217428) (lf 1711436585126035516) (lf 10920940888539839889416))) (node (node (lf 918828891648401540) (lf 170427993604118) (lf 6376087639) (lf 3424567)) (node (lf 10330573015638421454856) (lf 106115691405471) (lf 62129453998121) (lf 3506545)) (node (lf 123705863938201) (lf 1925325) (lf 131407344877742) (lf 138550679928886)) (node (lf 1053944579064422562) (lf 53332287348821) (lf 17249050849) (lf 1053944579064422562))) (node (node (lf 14027202705) (lf 1414164371881811994) (lf 8302034753247350751392) (lf 3547567)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 16175145129) (lf 1245208)) (node (lf 24741763391523) (lf 1712209) (lf 2023635) (lf 123159530176596)) (node (lf 8707709976289488486564) (lf 15101272277) (lf 3482023) (lf 8707709976289488486564)))) (node (node (node (lf 10000343173) (lf 62126769446959) (lf 53332555817045) (lf 3408153)) (node (lf 117108525670547) (lf 106115557187741) (lf 1062977070778040516) (lf 3539285)) (node (lf 2080595991) (lf 1026932878649892996) (lf 132507057873125) (lf 126455112319016)) (node (lf 10847144907794660253730) (lf 14698569875) (lf 2105591) (lf 10847144907794660253730))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 139103322218701) (lf 3375401)) (node (lf 47832446984211) (lf 4362592311) (lf 9076870068535266164902) (lf 3359079)) (node (lf 53328528793625) (lf 99135164195684672269221896) (lf 8855504637150434525356) (lf 1867876)) (node (lf 11342749833) (lf 1761367) (lf 141304224522429) (lf 11342749833))) (node (node (lf 11678236816) (lf 12282290327) (lf 1843297) (lf 3359035)) (node (lf 10805780629) (lf 1581121) (lf 128108608659625) (lf 3187075)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 13577312605488510992432) (lf 123158187999296)) (node (lf 90673421238059478307651620) (lf 48934106505241) (lf 141304224555201) (lf 90673421238059478307651620))) (node (node (lf 1234000593027235859) (lf 7010609527555859234970) (lf 9445746396616225063072) (lf 3342663)) (node (lf 85837127537679366701088780) (lf 55531042054213) (lf 7449976939) (lf 131951596797976)) (node (lf 55528357437477) (lf 53331750363153) (lf 2056371) (lf 138552693194836)) (node (lf 8707709976289488437388) (lf 123709622395033) (lf 3383707) (lf 8707709976289488437388)))) (node (node (node (lf 13221601413) (lf 62126769446957) (lf 68725987057749) (lf 3522841)) (node (lf 117108525670533) (lf 139100906021021) (lf 1062977070777794724) (lf 3539287)) (node (lf 10805829783) (lf 56630687899719) (lf 130307900350637) (lf 102266124582956)) (node (lf 127005875298467) (lf 6241820693) (lf 1908953) (lf 127005875298467))) (node (node (lf 900812294115631236) (lf 12282388643) (lf 139103053717661) (lf 3506473)) (node (lf 118209782210711) (lf 34638576148511) (lf 57731273498697) (lf 3539303)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 7584210991) (lf 102266795671606)) (node (lf 32438613270563) (lf 12617996333166656798742) (lf 1139548160517701820) (lf 32438613270563))) (node (node (lf 5436219409) (lf 1499305) (lf 12986944728738600517712) (lf 3195197)) (node (lf 32437673631771) (lf 1441187619047702560) (lf 15638257833) (lf 3359103)) (node (lf 1306066984232058915) (lf 14832771277) (lf 141303419363565) (lf 138551351017536)) (node (lf 103915460059301) (lf 53332287234073) (lf 1157563658807279808) (lf 103915460059301))) (node (node (lf 12013723795) (lf 9224218816401005428890) (lf 15772475619) (lf 3490121)) (node (lf 86322065875085) (lf 11953940561512800755716) (lf 16040943787) (lf 1277980)) (node (lf 125905692565667) (lf 132506252353741) (lf 1126035161941164210) (lf 131955757547606)) (node (lf 11879702699) (lf 1794139) (lf 3162383) (lf 11879702699))))))
set_option maxRecDepth 524288 in
private def p1570475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15b425b467f81da002233ec1f30a360d4a33dc3df10f519d614d88368cc3083c46540018cc20002313c6610c4d17ee33085fa86971a8c1a540518d460142319c6d30c65184636986108c1f1b4c307466f8da619d232fc6d90d09178e36c85e28cb31b6432f45fd8db217f22f9c6d70be5046e337811a802b19bc00a46418cde1902317c6d50cf513e636e84f88c5b1b7432c460d8d5e1a72305c6af0cfd018636680608c0f1b3436546038d9a1aea2ffc6cd0cf9100e370840282bf1b840af40778dc201da27cc6c109f1100e350840286971a241a5415f8c5e057a08dc62d023501de306807680c3182c03040518c0e01422f9c5ff00a117a63018050802b17cc00a40018bd20002465c4fb0abe152a06fc28b01bd21ee267887a906f08f441b488987b22222463c3d1118d17de21885f6907f0fa441f4833847a20ca464c58d064e12ba463c0b5077509f613e80508bc7178c000480d832a06ba32ec66f0cb9195e3708656846f01ac406422f846e08bc02b48c5831a093a461c1c704f1188e2d482788bcb039400085e50c4509ce13981ec86d70da41b581f2918308f42d481c904f122fe293849e8d8714e425c46718a4e18160c1849e8793065429e84a887870f0c2b783c88bc3163419383c888171784338427d8d86181213bc27d0aee09da204c409081609ea45ec2af0b9122ee05d83c49173159c2b4836909f60d4a45bc5390b8d22d623c84ae9167138c24b48b181520f12457c0a9088a0f12456c185093122ae0bd81c703d9111e22383b88ce71b4c339469b816a04fc1dd85ed88c217b434d48a98ad614a42dc48a78f420b7a345c68b0695229643082e2914710fc1d748a1886a0fb41da489f86ee0cea44ec6a908cd226e05880ad0f45226605a824c912f0c7c2534895846a08b402b486d827e119a30fc3df10d9186636a86188beb17d430f46018c020142449c31f094517de2ba847706ba0eb20a8c5f7016a0542448c4dd0b4118f602681f48bdf17bc31e488f80a21a3436b85fe86bf0d841af85c0911b1e940d9463b8daa18ea445c4d109312226046886c910f1f84233488583660b843d2c7a50c75220e1ba8149067a0b84440c7a50cf521fe1ba846690fb0a1c09e82de90f7052411180310366034443cc63d0d9a186a43bc3db0292032a436c13f10d921d60c1849890e70fd4438c4e70b4121be1ee886d80620342435c2a10ba21702434c30d0939219e0ba81b290cb0a1416e486383220af4125461d8d5e18723cec57308f61e742dc48618f4a186242fc4cf06ea0cea42ec4790b1a0c9c26a84b4907f161c26e883e90b706541254859898206540d6485789a612c242ac195098e06ba429c8270b760d8c414485188660fbc1da46998dc21a62427c479060e135424d484d830a0c4c24d484b8a8e11fc257484988a20e4c1e04847856e0b72341c517047311ec24b409d813a0ec2118c2390462015a2f0c5e10d060d2a422c53d0896172a421c22706f21572420c4fb0a96083c1048278904f17042de85190a52209a41fc327102a15e425a483d8a7a13143cb483b8252104422948398582093241bc83300ae039c169827a906707144194835860e125a3ffc0e90ffd1a16342834a90670b4413c4831838e09fa417c09b059f10fc1c683ae859b0b34167481f8896172208ec11d04f609fc090881e905b0a7c2de482b89da1682414c5a3104f16941a94825887e0a8c2de43f787020fdc23b48238e6220862c28736903f081c02b481d8a7a129240dc479092d206629884988c531b7431441558a461262091c46d08ee048c0aa481786ca0d8c2dc4815864e16341e348138b0e162419648118ada1262407c56b04f508ae183849a833705ec115819b03710b3e1678056901b080409080568c5717d431546b58dba1ad2405c52b0b7520261a2834306ba0c6a2f6c5ed0d51188636c86208c8f1b7432348078a6216ea321c6d90c8520162bc849a8f531ea4314480387020d12400c38108ed1ffe1c880828ffb1cb42e8873c8c6b1b0c31a47fb8f860b723fcc58709a616823fbc7d30d4917c632985f10d3a112c1dd47f58f4e18da32ac655077617d434f464b8196192c37086148fe701441a586010db21a123f8c2f107611fbe2bc83a509351fb621a83ae8fd713842d047e987de1f8a3f3c5a70fcb10fc2de47e388660eba3f0c66b0d5b1abc35647df871a0f1a3eec5570b8a1f6e3e986c48f871b7c2e347b385c21b7e3d986de8cdb19b43e185c88d731b5435c47d98bea19523ebc4e909311f56210814308c11f4e37086de8fa31ae436a86e48f9f169c2bf47cd824a01f406047cb8bee1a641dd47c98a7a155a3e3c44b08c11f1609e82e28f8717d437547c188f212c23dfc2b7016a172412687bd8dca193e36a864e8f771b943dcc6d50d351ede1c7857e8f6b052417047b38dc2198a3d8c38d07811ebe02880330bfe1b5c2fc46098cee17ae02885eb0c111eb602480568f57109423047a98dba199236dc6dd0db51ade37086b68f4f1b8432547a58daa199a06fc0fb01f2011407080df0f47000402885e30db218022f3c0010bcb179c2f247a18bea19b23cfc0a904991a5636e86948f3b10a421b83528d0f00041a585e50da61a1a3cdc4330b711e66075827e82a3192c126414d82a2053402b4797832a129220dc41b088e11823cac3070759) (ReplayFast.packedGroup 6 0x239c170439d8b9a1cec1ce872a8f670eec367c6990c290e7600a839d0ff902fe05f84530781187e35686ce873b173c3778223073a161c2c5874b0e8e052415a87b30a250e763778223073a187c47648f188f2134c24c48ed8b9e1cd439982b5089619b4476461f8c3e088c39c853d056a171c36f88ec91cf19ac35686670c5e1864473461f8c3e208a476c5cf05c2238e0a487348c3f17342e7847909a6217439783dd0c3e05b424d82f10e6a0ad4441485d89a611e41f4832710ba12bc12b81a1033e20542a58395001213ec370c30b092d187e26982230b9e00c41ee84cf036618fc31d860b0d92187c1ba8734873b088c2e7874702920ad417086630cce19ac3e986190c5e1ab4289839d0e961d0c37088df903e1d12370c4dd0b9a235437048dd895e12d4106854a91ab0c9c23c885d095e08342a581a309f6058424c48d3882e107434548cf856a0b72466c5050a72155a465c2b5106f0b74390c6df0a25037e1bb837101bd1b5e29d865e8c3f11e430f466f88f217fc303861f8aba156c2828539092e12bc178831d0669144e29e85c6802b005439e43238bd219bc19143bd87d221c200ec01d0225005600a872a83ab137425840df889211343f940c9805a051c06840618062133c0d9401591ba005437740438436010c0ec40158582187c396871d0e6201841de873501921cec413828305461bfc06f847707021cbc1ee801481931c7410e80c91132216c41b87330e720f9c3fc847708e21684465836f088a12ec0ea40c98e3a0874328864f0c0e1b942e4844508e211cc06f83f506de0a8c064872e877b1c74398806107b6144c39d882705060a8c37f80df077a023409f842109da234c46780d08a271cc41ed871d00c2087447c85131132216c41c824b0e661ce405480ad016206340c7883f0e5e00c409884cf06ea1bfc15185c10a0a157436486070c5e1b5c42f8147101d144e39886510ca6193c2ff861d0d5a1b942e485c7089a1124225853b0e66144c1ce88ed1199144e09f81470dfe1804151865f0b7a0d5441441d58aba1f6c2e440c991be1702030c5d111aa17343a987210eba0f6c10e88f90192144c44c885b1072092c3aa875b015202b40c6818f107e1d4401884cf06ea23c436b85ef0c0e01840d981d50ab91b5e1ba83db0d56186c373846710de171c20b841d011e14ec34345138ca2194c32785ff0c3a1ab4372839d0b92171c3a88445089614e429e87550dba1d6c1f4832709ba238a064c8f9043a04dc0a385eb0a26226442d883904961b5c3aa880f0eb602a4064818d02ea20fc3a884cf10be06cc32086808a270874328864f0c0e1b942e485c70892112c22e85390a7a14ec3aa86dd0eb61a2c289855d0976133c26587510eb20c9c45a461f8e5a1ff4150886b0c3e16f2478c031107202c41ed86d7101e023c06888f110bd23e60c8853f04961ef42e348f787ce168247ac4dd11e70fa42d048838062088c267888291e317fc30d402b899e0dd401582f9067923be1b987f291db0fa439748eb91321cca474c5871121239e0a4839c91cb20fc39748e3895e23862bc83c0873b0f6c01884cf06ea21bc19e839d08cd237e26785050ab9237616b824704d1236e3d3885a90cb086443248d98fa6171a098c13f08420f6c098888891af216c3fa81ac8daf0b0436b88388d3716f42e0861f8b461694198c53506a50af616b8268851700c41ef885e81bf1cac145872b079a1bfc06f83f507d21ccc39a842108961a6a06fc08d079a0af41e6873307ce1cd430f813f0842023406886150c2e186c30c87a70c521a542f786a901f60e8423380430e5e0cc443d886301bd23562e885cf0ead233641b88cd0e5d0a2e14586fe91a7185430b87a70c52092c36580fb031e010c06f48cf8582009c34987a7119e20e2349c6930d4a23461d0846705e20dbc1a348cf805a00a43d386d6919b21c441148cb8a1a1cda44ec2f907410ef639586ff002a1cf2124c6530c1a0ef200ac08d0492005415ec0b5057a1854066861f80621cba15ec0b50579092604685d10b9e17343a887570eba108409f861f02630dd430c889c802b023441b85a10e5e00c4124813f026204ec39a8477002a033430a82bd8f4e20e2022c21d0ab900561b784bb008a0b0400a41bd8aba18ec3644045806218dc33c887b067a0be444d8191042606c200ac031011a1e9c32b86cb10b6203c19d86810c8221ec0de804505f205d400a4249906e1cbc01885a10976023406886150c2e186c30c87a70cae1a542f786a904921cd4210846707420ddc17c887b1072226c15e81bc90f7063c0b781ae8493023401880d10c3617fc30a87a7097611dc1b7833d05f220e401885ef016221ec15e8249036206bc10d816f113521ee365885b0bfe0cec407821b0086018241bc5890e65203e30483248dc316143a446dd8b0e16243be46d989a611e424d849906ca0c520dec89b037a09b236bc6cb1136063c12546d58b0e1734369c4d90b411b360bb81b28d97064412540c5824a01f406246c1853601240f646bb8aea0eba357c1c70c460d4a209c5ab08251a8e1e183c50b1a0caa350c47b0afd0ece122824300110dae344836b03e60d9c1d9468986d20d941d9467f8b5619fc13d423581ce0b4c13b422d852a08b411a86888d3b15c44074689859a015c07382768d0b090c13f44b38966)) (q (ReplayFast.packedGroup 6 0x2006103820b02d50fb61f6880088bf0dd422f40f381e603d423341f983f607e425249c189a2206a4dfc4410a5216fa43ac4790a4e21d202cc05b00b211924dec663123d26ee1c683e5075d26e60a482e2936f12f448349b58a821fca36fc6df123d1e8e0a38225019e1574303861a832306440c787a28cab195412749378bba0fbc2d048b982560302124c0b507ae092223ac3f50bb20e0419f8345003600ec0328067126e11d420288b8936717243fb846093630e341f2858912b21f7c4c9812b075e26be202845291ef176447b45e38112023c2f149078a2614f448349ad81360ed2369c5870da5268629e89a093570fc441549a9886a11c24d3c2b905761fca29fc53f0a761fca4d2c7d30b91268e16f8861019d1eae09f87aa9343144c254c7d1095118c623c8630894712f429e84a2903b12f440e499f8a7a224a3ddc5c90f760efa4b8c4ed12e1267614782dc847f08fc2c7819f04b1266e2c385a093330c542978363132f16fc2b98498932b0dd4232464b8c9609324c9c3c7078204ac03c80c08fb7172c3ed897a93231f4c28945538aa6171a4c7c7e108c9263623c834f0a3a25fe478893592fe125a10bc2b90a7e085c49a85ca93170ae410b82e08cb30e341d642938c021964149498988fe15fa4c3c42b075d23be1bc88ee930b138424b835d0ad2158c101854e930713b447947cb87aa247c3e58662930315ac24b8499102e25fe012831492fb1f84170497b86ea133c2ad46bd86ea1af2448c50d0aad1c7e2c383f111211a6e34d871e8d7b0f6423340a789461af430683b88147028c00180a691e71624479497989a623da4bbc0b50062033242cc21910b12296111813d114925d6273849692e70c4c010849e8d9f0f7c0a4822300620dd426780d10c36186430386670d52156c17085c308c90eee1dd86cf019525c61fa85a092df173c47b496d827e032a4b5c7d3103d251618f894490a7148c2dd88530ae6125a452c8a510dd25a621985cf0b7921e60d98879019d220e1ef888292cf17fc355496582fe061c0044249863e09223d2c7a50361258e23c84b492c302a422286a2911b2234171415589ca05524afc13905bd2576144872a92b7181c33449598b120f943d84955840a2552461c2431185255e12280e904f525560b381cc92a717642d084d909da0caa4a8c2b70499046607c80fb0232011c2fe8600929f1adc41e494d894a128c0c986090641252e1d68949875e251e0118316811700a404580d08483072c0b540b3847e090400440af816602bc3d1485982ee216446d8636928b131c0ca84a70d7e1f6442d4943860e126c4a0c579076124fe2e287db0aa924f6263831f06760dbc2b18539094524ee22585c48c631a643e983b90c62171249cc587096a12bc106c20d034523de2c488f6926f17641c083f508ed21be046813d10dd0926124824e926b1f6c2ad47c584461f12499c2c11263207c3de8898925f1cbc26e8738925b0b04495c85b12531ef428942bf81620afa10ac21505720b7226dc4db124f163c240819f0961150e2a185c6828b08840a282e2924b04dc05880ce8027004c17f4705843e1c12491c02f01a1219e49185e70052219a491c16f031e06b2490c1450bd1223e44780ce91ff11f40044179805205e40d94159836605640d84199833206c2447c8ff03610afe15f824c86f7223c1bd491f82920b7a48ec5230b71246648d8918827700b409d80d0923714bc1a949198f1a14a41a949178e76148c39b49158a6a14841a942c38aba0b0c1bc860091ab0a1c0a182de8daf105c230435786b20d5c1d040138052004c0d946358b1a135446a42b3842a0acc16e4403882e112420142c5889a0b12161c55d0aae0dcc36b42b1858614fc2e34015802a1c1a0cbc2b105be198c3d386570fa620e4125826d04de244c2e485c7015a02c40fe815d080203940cb86350c49244e15a8512802b005439e48e78446052447382e2922314f42e2490f88ca154c2e5490d8a76141c2ab42c5858a1722459c3031165242e356863e8fbb131429e87dc921322dc25849078fb6155a482c02701a1240e2d1851d0b7d005600a873092030ad4432440b856a21f217ec40b05f923fe0c680a904b102fe05f83c68c630c7429c84ae873b198c3e985ca85ef0ae415d85e8802b00541ce82f70e561ca4227873b0c6223d627088228c631cec3188822919f198c3fdc7d311f118c641382830a4616e42b985a30b4a125c1a982b506ba158c2b4853904221fea17bc39d002a0bdc394844f84b61cb217bc72b0dde088c394858b05ee23d41418733119e198c33386690fa618ec30388ff0e6a24041fa872f065200c426781b30362056422744b78a5e11ce28e8352889f063415a88cb0e72171c2e4853903fa14ec222844f096e066423984d30c620dbc39b865f0a161572480c471088a0ad42e448ff919e198c3e982f711fb1ccc47cc2b5103d233e1418223119d23d611185c10a0a0ad4399869b0e3a219433186690fa6181c40f85c90e6a1114238847307ea0dbc39784cf0ab90bde2c5822311f20a0c46786670c5e088c15a88cb0e7223d4397803107ba133c476873507ce11dc3fc836f0e6e0bdc19e48fb829204f438148f98b16088c2e08505056a1a6c38e828510ca232c33487390c0e23d439784cf11da157439a836f07ce11da476c2230292) (ReplayFast.packedGroup 6 0x186117852c80830a6c00283b3007a1abc4618573021e090c33e8493038e09dc061857501ce03fc030804d14061cb403880fd0081043e0bf853310d101060b2804113de0adc4f840418082198c3e9881f05c903f611f825902c207d4165875a80e3280c01e829b1186071c13b857501fe00141d986af01ce0184396804d04220dac45581f303da0214165816d01fa01c433d40fd8e26088c3c3407180e2088c2c0878c80e3160438a4061912a0dac07e859d05dd00f650181c70536066c01e8211046e0804116810f024e015c119822f00e207d40b6817f03ce1d5c3ae86f30ea21d7c3ac870b0a12132403083750379079e14d819b038e01c40fa817f007a08442498a0303cd0906377873b0e5e018438341e7855e059402081058cc61f4c40f873280e300f40cd8237021e049c117820100ae08cc13a81c7045a08441578493140619f4121800507660a6c0f382cb020a12e4399807104a60b340b58241010a15e434483528973090c240819f03d50b360b280410cce18644e4871b0eda049437c41658f1216043c14105800a0ecc1658505007a066c11b810f024e08bc10080570466071c1168211055e124c5018165010a04141668734820b1d5c082875489270e341f280fe859b010433386690c32181c249872f06ea0b342ae44938e321bdc092876a820b041437b874d0eba02d41ea81490c95041639783d306ea0b342ae86d10f4217d408280410de625dc3a0404180820b82166c5510ece132438a410f838e00141d9829b021e1a1421e83528597147c4fc4165838e00f411b819b0536042c09387ac80830524377403d833619f412181c7000a0ecc14d803d008207cc0f6852d092605840b284f503d615d42cf80fe83d715fc42084b9071a0ca20cdc1c7000a0ecc14d8243009a01241a982cd09061a142d481270cea0b54400820f03d6140a020c1c7000a0ecc14d824302f622ac360804d06a6120c3428801059500f60e3800507660a6c020817b11561b04026803d06a6066c34282cb824e015a020ca030cfa071c00283b30536010411a82cb05a2015c02486c10a5a05840bf81650bbe16841f28329096a1d6e17289c90f121db43c989d70f210b963c085810ef501c63ab875d0ea2275c3ad4041800a01040e383b3053609a417282cd009207cc29687bb00e1280e00283b30536169c21f89150b7d1eee1b083868cfb15bc2cc80fe8a5b07cc296867c8ddb1c4c38687110e121c5c376844b063e02d43dd49f98a660d4a31ec7130e1a1c444fc871681ff071c00283b30536090c08189ff06a61abc24186850b52049c2bf858b0c7a1eb407f81f30a4228024e7c73b0a261ce246fc8df0e8d041638a85810e3503fe08280ff075d1eb610087ac8983273c260878b098a1e32260c4c109961e3a4e7c7150e3212f438b47ad845a0b5231ec3070c79040e0e3800507660a6c1218a03020605fc23e88010c7a0c341a9851f0d0a07d409387ac8c7b11f40bf83ad093a10f428f83528207280c0e3800507660a6c4e7863d075a10f4081868506a518f60e3829b0486001418b836506c60d9c31e81f302ca08dc100822d021e09d4093857f0b160b52501c00507660a6c46186af0b4e10f41d6830d1403272439e47679402132c267876694031e34266876a8cf71c6c37c876d0cf61e4a4ffc301087a0eb2184c309013e0ec24fec18900320d1a4fdc3eb07f60ca21b4c5bb06d216f24fcc9d70e3127de086811100c6013a418c2c104950ece14d80eb0b560ecc41849f587e21e524f9c56706c2159220fc41f074107de02581f68d0b16a4342462389fa188a45dc395117527c62c0874e8c2709f430980b893df0adc3a446cd8cda247a060c4cd0d99000e1c687b1132604ac4e780030181104e0758412933315e424b49419282125a3d1c02d0f4525fe2c3897e930b14944c249539026254a27fc38d09fd090624182408f470de43d1485d8b1e21723e5c44b0f950c664cc831893bf15e44ef487589a221d205fc591017d1abe12186ae933f12f44cf447589da11d2076c5ab01d9222e23c888a92e317644b8424184860902459c52511650476029811c9383148c4e043bd8b120ef24e1c5a9138527b626282230359202e2e6880a93d715b4273822a8fe302143f849e9839209fa4f3c5210b7525b605a83d512d9218643080ca84930654124443188620d4a4f2c72f13ae1cca33fc76713ae1dea206c66705c1081e096840d08a503b60768245000e000c1a8867f040e09fa4f1c30709d608e24f0c09f12c7025c004493f89ae258a0f8c5090846106429f893e839f073c0f8497f88f212bc46e834f09f625fa4efc3ad075e008c03c800893bb112c4ca49db854611042e049d9885e12da4ebc4c30a7a029a4eac481033a12c24e9c3770296119a44bc29b01d2044225fc4bf112d0bee17a82fb0d0d153e2b4854f0acd274621e842d06a5273e1d883af06c60c5a061c07d0185151615c85450b8d27361b0838a936f14244db49cb8f1217343c3431b86ca0c6a4e4c5810e6d1f8e3a985d10eed081e10381cc8a9f13ec2a7412582922712061c125018513fe1f087e28317000c003818a810308f42c3847909a612d446e84af033e16a427d84ff0afe23c424b82810102271e0128008814f0c7c1e9844b014d252e1c683e10866252a4e2c03107be03424e1c5ab06a5))) (q (q (ReplayFast.packedGroup 6 0x8322ccc2b710b50fae13083eb07f627ec2cc859f0e5a1c1c3bd88230db311e449c84b5000a058436c477b8ef61eb615b87288ef71ccc3948739128a1cba02ec05d0ef50646125824d016e064239fc2b7056a1cfa359c3950d6513ae18384eb06851e9604d88a28f1b13c43c647958ee61ce23c9c3cf0fa91e4614e871c8f07026c3c1478d870a0d123c5c5390b951c0647e872a840f0e6c3608701075d0506103827a8267085409982df02820b8a3aec21b0eb9138e18384e3067d1e0e21f82a50d7616fa3bdc05f08c91c061a88700825b04b44d741a5847a069236bc4490dad1dce4f2873a8edb0a94295c5cd101614ac2d185a50b8211041a9469d8b4e1a723aec059036506963ae81a48ebf148c27184988ebb09640b382788eb7235439547558eaa1c743acc28d0dfd1d5e217810c834b096413c820503491d5616e82df0432050c37e414184420bda099c133028217a23a8c2bb12bd0ee622583b88e2b0d8c38a428f8e7a0a3c38e47418e560a1438e471b8272118238ac9c10a460c54012888a80a7169c2dd403f80a600fa385c4d312fd1be615a86f3919e23520d0c58f03420b4412c46c18b4626220cfc481033d1ace0748082813b0c4c04e46af8306206234ec29d0b751a2e21f89ac833f067c25a468987d60c9c41f84b3096a02ec06a847f090200241a283430a960c141c5c05507151a1626f84f3065515261c685488cff11041b0411f93260ec2031c10d0222047c03181568cfb0a7c13d467b871a0f8c4ff4675872a15fa330c3e10cb20c3618683528c9711f42bf4533861a14cc24f430f887a0c3a308c4790306126a2cdc21f1371094e12984b48b2b10cc1d945938292263c16f4003871a000c1e34555892216e21e0c8b907811536183899913e91526152843f0b7e008c1d68535062d14b621a83a5871a0e92285c4790a4e20d20c3c533030d0c3e04f830f0769061e0c38311093d14264608352897310fc1a881c90df9124e22285ca8827005c1da4407853e1f9a011c3ad00460eba1d9c3ad075e205c4a343a988f2240c46e43a7853a0d8212bc341064e095a1d2c3e30f29095e3ef825709690e1e1c9841286db138447b436b93c226ea1acc46106b211921b0c5a70b7d02e630880b886a310ac21d8352868312042bc832707c620543d880bf080a277a107c20f05c10c6e00687ae85cb23bc23242cd863e0ee213ac191049d09760ca881c84a3088c465423382ce068a107c95b0ab50806285868a83ab06343d241cb92d6198a00dc01b007504760ca8250814b161c45a4065815a093a020c041009f098c39640418e7a0804020858b0ade15b416b824300ca013c0be820f100214bc28e82d506a604b4217841280cb0a7c2d382430d3a09e407581cb06a6165c1b4404f818a010440985890b1615bc2b682d70b4e0a7c03282430aa20014157804f0b7e16f428285930b2a02941d682f106ca14dc0e5868501ce0b54400816d0e6e1ce429e84bd03aa122a052c5510466029408e827484670c6c19f880900d22732027c43f104501062d3829f0486154402085bf0882097424181cb0a06013c13c420f88fa08ca020c5a7053e0104032c5cf087216f2027c20f0a990106166825d0a3a208c16b82cd04ba14740e5829f0d0a039c12185a704f2120c2bf8351018a001421f87e50082013c02a825f05a901061c6832d0aa201944e68387007201b427983f100820d0a032c38d065a0b5c0028065062e01041d284f3068a099c01c8156859b0a7c2d3834d06d211042e785bf0a5e0db41b2836100ca208c2ce83ac8597161439842758b0a1dca032c2d704be099c2cd859d00ca0e34196833f0e7204764f28734814b1e2c33f878280cb090c0028007014a0e640898111023a055c41d87cd00ca0f0c1a3832a84bb031414f85a704860014003835301d610bc13f89f702d21edc13380a4846705f43eb422d8a1a087c3e442018aa212042c3819d09be12c4131825f0e7a079e2c384810486169c2bf829f0b4e090c42081e683eb0fd41f3832883db0dd42aa41e78902090c2ba85bf080e11041a981cb0d0a140c2a4827901ce0b520eac8d90d65071e1fa84dd068d06f62c381d483371e342c287748207098437740c5807a0a6c00283b3038e040c062882282ff1e9c3e9895102cb22bc2e4410f8406152a081c00507660a6c026819b0d5d03fe26e871f0cc212c2038c43508dd00f614d803d07e203fc12181c70aea09e40cd8005076603145018a0080c30d1c1a084dd065901061d483a7022500f60e3829b048600f41f781030af215d413c827f0336049c020817b115608cc400805680830a6c00283b3038e090c01e83ef020615d413c819b018a01042bc84350926280c33e807100c103160bf82cb03e901c612181c704f209fc093845500e208dc100846f00de015a038c1c7048607cc0f6816103d5018627a89370e5a1c1c157873b00c21e442c0878a80c3088c39b89b70e7900f62498a030cfa090c0e3800507660a6c01e809b07e6040c2bc857504f209fc0cd81270082018403881f303da0b2c0b080c481fb1cec1118706818b0fcc0f584f50b4209942ef4071824e08dc100805700ce036c12a80c480c3066c0e3829b115609743d640418486071c14d827904fe049c0cd80050766018201ec1c7000a0ecc14d803d0d5e09dc02680e70082) (ReplayFast.packedGroup 6 0x50c37f4165853e12d20a1c143051a0b7a002c0050e6904ae15b892a817716b43c389cb0fd502de3d3879e800b0014396403f8dd2183401f409d8b1226ec1d88307065625641e3812b135d0256122857e807f0f4c166403d88960f4c22f40058e0e025400283eb04c200f439482b7013a041415b803e813b098439482b7071a162401f86630f4e1f4c2e484450c6900fe39e845d0dfd00f61308729056e00fc08283eb012a09840028729056e00fc39e80f10eae00f4395828905660b743a88221056e1ccc380844b0c021bac0c886210c861f6432e818f107209b413780b7017500f6399871d103e00f437587d91392216c39c84d308f21fe449c85df0a160ca201fc26107d6001404a8729056e0e3439e803f0cc61e9c46d8739079e116a01fc09b137610b421e8353071a0ec42c482b70eae1c740b282dd05be03f4097851b139202742708307007d05961c6895d0d6600f4004809d1391049e1c6858902fd036e01e829b0afa15d41c78391001209e418781c906a502ee0728349038500fe23d849912ca02ec45d80db007e114a04ac707012a00141f58261024e1cac39f81650e661bcc37f41658e561e941c787010dd61e84480871d122a1e0a093c7330e52112c15b812703960fca093c7290b4e1e94345843f053e05942bc857d0ade0e3c10b85bf0e7612dc4208365038a14dc39c862309fa09fc09382d5041606f40f540ef853a169c2be838f072203bc25c81c9066216fa077c27901de09fa231c3650a6d05963d28783071e245204ac00507d620bc2c4838d04c21ca437f82b702860fcc331866b0f4e1f4c46d86ad0e7201841e7872f06ea118c4dd8023012a0024240872b02ca20e2231c38d082a10ac21d846306a611143f386c087e71bfc3ad85a70dfe050c3aa82e1053a0fca0bfc2b702fd120624084ac89ab139c41a44ad84861f3a22ec14305220b7a22dc7a70fa609341ecc9610b910f3e3cf8814873b1ce426a872e8733180c3cb4005800a1cb21c5c24b01db063448440938be2093200ec53f0b8d001638383eb000a154c00e81670e610076398801d089611140a18421012603b415b87390e66018407e82e10cc619ac2f086ad0d7a1cba076c2b712561cea049c01d0b9a112c399858901d9007615b801d0cda1c8a00ec09307161cec15b814304460b84331866b0f4e1ab43c9824d049602a40c6801d0e650e2e0e2873a8127108415b81430aa2173436a838b0ad6162404988db00c1024e0a186630d4a0b7c3e487930506024a1c5c5a10e7213b446d872f0d4a0f6423040ef824e03ba191c22307b225ec30f887e854b14f4111844b089a0b84107866306ea0de435b894c8413088c29e839d05c107ce2e687ea800b1bfc398800502cd0646400883082cf160c39e410f8ff21ce2076c8f50b4102661148822800b1cc42a983eb04c20014076872b01320adc08787a70cc624040a5c0350e3a14ac39d41398eda209a087c85b00c1026622587331046112c395892d0dba088c2a88445056e04e404c86510f4e198c170845b08ba00ae39c872f09a600aa04cc72b056e026408785390f86219209cc4d50e71043e01a872b107202a41e283930786026419584ad131a0d4c087854b096e1c74026820903e503b6002855307d60984411844b0e66162414f85a7042e03f439d8445056e03b432887a70cc60b8422d845d12521ce426984d500561cba085c6e50a2503b62c4829f0b4e0adc3f385990e7211e426984d50afe26341c98353096e19fa04cc589107220c4054818d07860f14195857910ad024e40587248057133c33740058aa60adc1f580050e56172437587d910b600ac030c7390daa1cea01ac2a50e3900ae15b85c90dd61f64418818d107202a442d88630dd2183430587a104460b8409c814b003a1ccc1e783b9032200ac191401d8e72007441f83d90e5d0076111873902162392002c55307d6098414f85a7042e1cec0e28739000a208c14f85a7042e11e4182801d006a024c00380ed031212dc47840358b0e0a7c2d3821702ce002200ec4d308f21fe404c830b006a206c030849b0b662734036801c860b0ca436c40058b4e0e6400242178b9a068e4df85bd0b7610bc06ac51906a500162a88223038a085c39c872f125e0c9c0a0868901aa20241a28343000a0c141c581a2873308a439d80fd038a1ce426a872f042f0f6408541c5856e205a085c2b7099e1f541ba87db0272052c10b853b0bd6234c324845e8127169c14f8093048a03a44ab827f039207143bd810b021a0134217835283cf091407489e906a5059e12181e70afe06f41cc81670f31205e42d853d0f9b193c37285ca8d13162426e86888c932694352455384c21ca2114c5cd0f99017e0ca883080a3017c02885530c9208a23c9c44b0f2515c62b887e69003193c37285c88bc31e9c2f047e78afa18d6458824c8bc31e7c2f041418bc2205441d857d0281163602d846689ab0c9c2c684d508f218d4106875e8d67024c35944bf832a12fa3eac22312fa26523e6c4e110a51f2610c828d05b91dd622587328e47050c46a82e105be1cac10c82230506169c391880b0ee90fce3aa880b01f90fae1f983ea803f007c18b46d98b0e134c36c46b3848a02ec35947bb848a1aca3bdc12105a91db622088288e4f1db439347578432267225ac0eb0ead083625a84af02c2)) (q (ReplayFast.packedGroup 6 0x202c37f873b01fa023421086cf008e1a9435886a70d56100c2fa862b0c821a5430380290192034407b83a105ee06a4100835b0ce6004a023c08d0d9e1cbc21082b70e52162c15d82b907b6052436b8793059a119c399837911de0fa417b8601044219cc2fe8009008e002c34b86d107420bfc265890c838b0f6c0a481c48267052448f81d305c1003e1ed8149006603ec4c585f30bf20b844d9844902661a9435886a70fa617d434a85c701a2003c1d0413382920f6c01980fb13161af416681330dd617d418d80d080571cbc35e837506461aac29e802a804f0b5c1cd802702cd00a6047802884430e5405e83c4842f11041a4421590c20b820e2c1c501f719ac356814907b607dc07d41fd82920324110861908190716333866b0c321ab42c680d08067089c1bc888705c1003e00782230a7e0bcc01941979366112416681a281f70f6c23386d70cc6199433387d30d2a18641ed80d107420d5c07d40f9851a0b8c3d480f8828716f42d3869a808f17d4315808b008e03da07dc333034603ea028c17f00a103ee1be868f0d1a197c2a185f2804f0f3c39a80270e0e050c0e2805b85061c1c0a481970dfe016c39d82150fc20b7a02dc421011a05241ed855105be1994333866b0c521a5430c86ad01f6016c1d0419785061c1c0a480f1053e00d439581fd032e1cea0fec72b02920f6c2e682df04be198c33587290f4e195c3e986ad057e20e441880ad0b8e1c0436b826f04da07f44c180e503821cbc312862711a6274c13e4143804e1c1c0a181c5856e04ea0a1c735079e009c38380990e760f6c0e286ff011a108410a86b10d4e1e8434a814307420bc441184e90a62181210ac421011a05241ed86d70f2605fc23382cd10fe1ccc1bc872f07d213cc0fd8615120a1a4a0e2c735079e009c38380990e7605240e2841d082e085435286b10fa61e8417082270345085639a83cf004e1c1c04c81c5082a08543978217104505061f4825f0e5202dc0a042178e0e13cc39a873b02920f6c05c80410e3a087c17086630d321f4c2e5853d0e72161c1dc83a8842b1cd41e780270e0e02640e284150e7605241ed89951046010639a844b0e661114078873b0e0e0524020872b01721d040cbc1970277097c39440b9830609fa020c4e90b1216b402080b902750716078873b02920f6c2d682150d4a1ac43e987a105c2084410f82270e3a0714197814504d606ac0fbc44d1365071641181c50a62060c0fb421582920f6c36b817f08c2119c166887f088a112c1bc872f0e6613cc1f4825f0b121ca40fd866305c204cc10f86eb0e3a16143ec824d0e6e02a419841fb8fa600720d5c149123e0b844c5821f052504ee2d384b70b7e11041a9847b03f60024122867480b7004402d413385c2089c15940b9885e0e1a013c3cf0e6a05241ed81a7004e0a0c09980fd0e760b8c47386630cca199c335872f0fa618a430c86ad028a0a7c37f808d084204ec3c98877054a03e40bf82b705ee01d405c41458e5e1cec3958701056a144c2c483e90b8e273c2e4892f0a720c9c464844511c104ce141814907b617340d586ff011a108408c886f01161cbc4c187330f261ac435385850f4218ac34a813301f60e84339835b05fd046604686170c3218a434a866701f60e8417182df042a0514008835b043204620d5c5cd053e00d43958219056a219433186670fa618ec2e387010a7216244c1872f006206cc06081ab0976131c39b818d04171f0439c4027879e069c39a8149000a082c37f84210132085c15282af056e0ad4394872b0b4e208c11e827b0b161cd40a481a70842085c07e808d07b6139c01387330186112c3c981a50c621a92013c4e70b161cec0d3873507b60fa442e8739034a131405488790196009c30b86190d2a1aa446842a58e6a05241ed82a51045082e1e781a70e6a0f6c09c80fd0e760e7420a841d082e0f4c15782b7056a0aec15c87290e56162c2d382d506c208f428286230cfa09e407581bb12aa12dc12c87370152132c3d182c304161b1a1e9c4150e76069c07e814907b61ed447686630cce1cbc34c87d30c76055c39c892f0b0e0ee41d48737099606b40c684b30a72083c22c85ca87730c7419383b90e650e7609c83cf034e1cd40a483db000a085c41182a5055e0adc15a87290e5608f42d389570cfa09e4075819c854b0cbc39d81a70e6a26cc22582a50e661ce442e839c833b139c25b85bf033a11040b183530012140437042178e7603f4397824112161af209cc5cd0272085a1e7c0050ddd0dce09586f4869314bc2df405b87b60e8423380d100b60d5c199837d006617ec348427f89d214c44cb42098b4e20b20d1c5c704fe1722014c02901a105962d3829f0345055e1528208812702d4049404981d60594088804902ad0cc61e285790d5d0a9626282a48633247438a89c0861f1c9c38141ef8a4207240f742018bd60c2c161890d04010c2e26484cb0f5d0b562d381e3047a19f40758508859b10741b9846685670b8400e844d121d09fe226853e84171fcc29f84f883c7110429a85be824303ac0b281110092078c0ab812104ed014602885c6833b139c24f8499061623fa0bdc17b033a06e2002c267000907162748531030607120fdc47b0a3a22b20f5c38f130d072e4a48658838b0c6424f417f889a1c6a028c2e108ce07ec02841438e3a) (ReplayFast.packedGroup 6 0x5fe000873082df0fe40024169871a13fc2c4896f0d0a264a0adc5d90fd500ce21e842d0065056628681770cca199c33486b50c76181c24581b3066615720abc31f098626820aac283053a05020a2c7350287173c0654141827a1f1438282e280b314040b4848480a3091c44780510c66016209ac7a70d95045e3d381170499004e26b80128267163c1f18256808f0a6c02341218582064208cc58f068103fe2c380fe822b0a7c16a403980721e32019c29b0065044e2d3867c8207139c2a640fb89ae184207cc4d10a1503de2c8822080eb08f40d040498b1e067a01bc1f512a5007e1b3801e803b0814119401388f21aba000c001006e208400e80490aa2059c009873900c2161c0fa81b5127d012600e882100020e6c0b385cf01f61ce41978048804f14c43ce86ae803b128401b882109d2121c000839b00ea15442ec836d065a059c48b8013004e1e744568099062a0fd40db801c80eb00dc41084e90002059c2e7896f04be1ccc07b83d10e761ca415b80b501f21cac03a891281f7173c397873907ea23a207cc0b901961bfc10f813d011a0852065c791019503de13386ee806f00dc38340c98a261f444cf40378002059c2e782d7019200dc063882110e603ae2c58268806f059c00085cf01920fd447482d7104221cc273856d102603ac1c080630452148c3af83450ac615a401b81e5040608ea075c58b01d503c641485350e81039639d8251125e266c39c40c981ca00040b385cf07362084397802500921cec07e873901920a0c076874101e220a440340c98b9e232c45280c90e5502ae14185a7015503c621b85350b8103b614180b90eb2032a012c5cf04521384291836d0f3a0ca424c8497004a0c541a7843706fe26144548569060a07940cf818881cb039400081670b9e0e6c37783f91042138429185a10f3a2602024c0490ff1039600081670b9e0e6c081882101ca03ae07680ea815716ec2de83690a3a02aa076c7290e7600041fc85cf0256043a075c6f706e61bc2072c9790609032e38e826b0b4e1a740a183690a4202aa064c6ff017310e410440ab88520d4a04cc34f130901d63de883880c70fd44a9847480b709243994059826a2482028c1590331013647888cd096101260fa870a808f0314089810d009603a40044041806206c201ac4c5044627b40d98193005a00c41bd403383ce16a41a9402b844620da009c5d3002500a610f8890804f174c27285230f3a125a00ec4f11005004e291879d02a900060008734801f1e9c3e980ed106100360748063112e020c0268575072e079a000c2d7000a0e6c37783db0292160c39e802702da004c00e870700b6026439d800d0266087c33186670cd219ac3e986190c0e1ab436b82cd001e1054014800101a2068c1bc802f00b21564397844b0a7a1ccc39c81450b4e0502014c5050a1a16fc39b85730fad000616b800507361bbc047808902920f6c2c180270e7a004c00e805b01321cec00681330cc619ac356800f082a19a4303821f00521bfc01583790ab2119429d804111a61cdc0b9800080570b5c002839b0dde05241ed8583004e1cf4009801d00b6026439d800d0266198c33586ad059a1b5c3e981a2801f0b3436b80330069003616b839b000a160c39e86ef003a1c1c013801300b6026439d83db02921c7401580470e56003c20a8417083a02e439b800d0cc6199c3e98619028a248c0d1400d8e0e0524170898b044e068c37586e70bea1f6430380d1001a012415f813a80931fcc29f87af0616141c0f6400f87b60524007404780560b5c1cd871d004e001437785830e7a004c00e870700b6026439d802904d6011c20a80b91045011e1ed814903ee071401981aa80570b5c1cd871d004e001437785830e7a004c00e805b01321cec014808500561cac1cf83db029200cc02386630cd61f4c3568196808f0f6c0a489b30892113401980891316180431085e301ca056c138865b0c5a1ab4371805080570b5c1cd8027000a1bbc2c1873d0026007402d80990e7600a437f85a703c600ac20a83610a4204841a9402b8b060b5c1cd873d004e00143778013003a016c04c873b00521bfc2d381e307b605240b680330056198c33586ad0dae0b3401ac17f03f500ae13586ff0dde052439e82d705c206ac108811503de0d4c217804880530f6c0a4808d0842003e0fb800e803b0b5c00280270b061cf400986ef07b6052401586ff003a00d4141829f02ea05dc0b781330e561cdc33186670cd6195c3e986190d5a1c0416286d70052271439781450b9a0ef2014c0890bca09ba00ec2d70736160c39e80050dde009c009802b0dfe069c1ed814902721cec07e88ed02ae1ed43978739125e198c3338669054a161c34c87d30c32181c20a8417083a0ee40a2802906c20ea4282873702e2132c486884311a60074000808901560852015c1a707b603c4046842107e607f407d40138dde0adc394801304be1c1a009c2b50e560aec15c82b707b605240098283053e0a7437f871d011a108408c8175043205bc07c80c9019601d4057861280270adc394858b056a1cac11e85a7055e0f6c0a4827b04f2037441d8013043205dc39b82290e76011c37f895701d612dc0ce8361082a00aa023c149011a108407c4013855e0ad439585a7056e1ca411e827b01ba069c15d82b907b6052438e82d51186)))) (q (q (q (ReplayFast.packedGroup 6 0x332005ca01000a05fc007800b09d2031c16b825f00c20f941c685891362168419585df10ea0a3c39a8729056e070c48f406184be00fc39a800d8e521ccc15b80928017003c0bf8a01000a002c006872b00c2024404ac72f07be1cd2048c38d05120ad4383872f0e6a00c40c840798b160e343ef8959017e02f4202840f00460024059864a801b031c16b826905ae162c11e800d071a01cc26984790ff215fc2ef85a90b560c3440d852506a501ce2c5838d047a0cac04e87df12b202fc03c84050b56008c47f857e801b0b5c1948073001a1c1a039c23d0b16134c23c87f9095e177c2af854710360c342d587b6807f05640398764801b1cd4039800d0e66112c40f872f007e1ce2039c15907aa1d8a006c2b905761cd40a487330e5e1ce4018800c8017003c0bf8a01000a0f94005872b00c30a2415a87350eea1b32005c3e50652002c02483cd018e1eb403086ec8093161c2698479095e083449c849909361fbc121804880c3002c3d683e50096018440f86eb0fb22264394406187ca1cca025c7650ef21d1c1248784809313ec2bf85ab06190036225831f098e06a40d080a706e20ddc4da400b847a162c1f28329079a031c16b804b09a611e402484af0a72002c039873502921bfc39787070e66171c22586eb0d9a26cc3ea85f505060a3c20a873b024a149c042800d00c101ce09e82910f860b7a005c23d07ca0f341cd80950e6a052437f872f0e0e1ccc018844b12761bac37485f50d5a04940678465010a01cc054837705ee183c048800b0ffe002204ac7350e66112c49d87f70f55012e1f2804b012a1cd439787950e0e1ccc39c81490062131c22586cd0506068c147409580960f941e688fb0dfe0a4416f86630cca19ac36d86ad0e6a1f4c2e385c90522109440f85af08ce1df43b184f70a8a037a025c3cd07ca1cd40a4872f0e0e1ccc39c8031098e112c18f80a7035206842a083710389011e1c688490d421982007c17f07de2804002804709d2097c025872b12ba1cfc39480950b0e11e40a7873b001e198c423840b05be084410f86ff025e1c7421a81830a6603ec478851f11ba0c34194838f08a2067c237817b00d20e2204ac3ef065602543d3864f0cc61b9420582df139e172437f812f0bb211144d440959072226405487330b121f7a025c0950522012c147409587de13a412f8729056e07940c987390b0e11e40a7884d0e76056c33187d30b8e14e44ea8009072202520adc2b702b5064e1f7825f0e520adc0d381e30e76064c2ec873302a2198c16f812f027a1bfc21a8471088a1efa0f1c2b70a261bac3d0815b908e0b7c10f813d0e3a012e37f829b0095013609e8214808f001406382d704d2011c3958289056a05fc1f78a01000a031c2c5815b0e5e1c1c39d80fd0062094426782dd0e72199c33484d308f218ec3038241036205b40c6804c808f001402380c70579011e0bf83ef1402078c1418291051e079437f8833086a053406289e1008d078e00283ef0b16056c11e87070e7603f40f281e309a611e42bf838d0652094c04041e38e72078c157802a83cb16a406bc5ab0862035a0f1c72f099e00c411e858b07de0cac39c81e30e3a036c37f813d0f8a198c33387d30c3218ec488888f088a0f5c4ac873283c714f426785110fba155c22286c512b21adc449873283bb11144ac419d833a0eba0d1c44b07be0c7c05381a10a720dbc0d141db85e219620e2c377134d036e06d81c483970f7c01886190c5e04943f8833883031f4c3d383d91071044610c888c809703141f78435033e0e4406d8009013e06040258047022208dc13941c5818a067a0e1c45b0cc506ce111828b11021ed20d5c0c506d623044e841a9888e10642f641a38b3a167c2b18567045e077411a41a188ca259c19d419f886a1fb40cec02312c5066639987290e6a065e15b80b50f95064e39d870709de23da0c8c1490d9a25844d1414f87de053a0c4c3e50b12000a0b7c3e5071a256405f834d080a072a0acc3df07ae1de2030c47909a2222c24b8049138d0016377826700c205fc00286ee81b310cc06c415389f623c206cc5cf01b104d63a6876b0efe0adc4a2412b8866173c439856f13e903c61d6848d0afd035e2ba85a90b56026e18683ac800b0b5c0b7800501ae1ce42c387f902b609842e780fd0e521cf4078809b051d03c615b847909a6161c42386630f4e1f4c1c540d982b615ac48e40d789420b5c002870702de036439d82610bb213841b6815b0e521ccc2b6856f0ad60adc0ca809901ae109c1a98517102220d439784c7063e03c429c85650a06158c03781ff03b608ea078c4a90b8d035e0ca89f5075e1cbc06b84c7063e11c422285c90dce180c25340d98256154a069c4330f360ecc2828579071a155c19486c280c31bbc0bf873704ce0b5c00285810e7a173c21980ed04c21ca40b7870701a61ce403086d50e3e036439740ed850603b42e080f10b7903662658223056e0b5c00288470cc619a40ac87a70cae1f4c09a860701962434395883104de09b42e4818f088a10040e1847108da19140a9834b06aa0e22069c2d7000a173c13087070e520adc219816f032a04ac39d803701a61ccc0c4872b1062194430184bf0e5e13b41fb838101b20d120c4c8590195034e2c484ff01a61f7a0a7c5d90da5026e4ae82910dfe053c04d8435008d) (ReplayFast.packedGroup 6 0x11dc222838900d201bc0dc818d02421d0c3a2874d02ae1d2a026c3ef0b9e13a42d0856f0fd2021412f80d501721cbc399873b0e52032c37f83d7016a087c026404b800e011c0058005009601e4395825f0e661cd4499872881031cec01f872f0e6a052438087f7010101e62d380730b9a097c0b286ff03320a34141880b0e3901ce01f825f00e601e43bf878701261d32039c0730e8501e612f87330e6a052422589950d4a1f4c0a888de80e700fc3b180930ec9012e0bf8007008e002c00285cf07de097c035804b09de16842b7856b022101ae2c384df0b41012e030804b0e850186475864f0dca273a025c74d0e8a1d24064874a804b13241ba83df10fa0a1c33186670b261e9c32b87d30c5e1124418883904da171c19a80ad02ba14ec17d4007800e1c1a00fc1810cc5001e0038025008e002c00280c705ae05fc1f2801f04d201e418e872f0b1207cc39d81b30e69007e1f285cf12de10cc32c809b0aa9001e38380250016001406382d7003e001c0bf83e50daa09a4195816e800f002c00f85cd004a011c00280c705ae0f9c4118061000d007e0028025008e002c00f873b00961cbc1f2806b059e0214367873480d723ec11182e10cd61ab439a83df0366265418e81dc80971d9c079819b0062000411187710ede1ed40a483df06ea220c33488850faa083c17a84890c0e113422488430a7d007e012800b000a031c16b85cf07ce012c4118007871a13fc4a584330766008c1d6834f0bee0d9400f835d0b82041c0508123054e001c0c5805500d6073a025c5cf018e0b5c08a817e804b011c005800500e602ac395870706520004012803f0e62029c11482830176012c48f80a50cc61fec3b140bb8b9a13842c386d51382212c1d5830d0b4a2472025c5230b9a13842a8804b0b1602ec06985b906a20eac11c40d38b9a15cc2d185a501320d4a052c22905061ccc06880310a46173427080d30cc6199c35b87d30c5e24f42e387850a720292069c40b10ca0c3a053c03f0e76034c3974025804a173c0bf83ef08661fe404d89690f360a0c28280d904a2029c3b440d98b9e0fbc219809b0f3614743fc84870f1e246409a838f0b160eb424885a0813715d42d185a50135009601280d587de0362055c5a701561c3438883d700021c3c07887130292024c384858b047a03542e6891d03e610ec21583a30d420d4a06ac7110e26112c38683290e3218f44ca84d308f212bc06a86a481e3000438785a70b9e02e44b483ef08661bec3fc891d0e2e1c643908154815705fc055872e81ab1f4c3c540ab815600fc2d380d50b9a08a448e816505061054076c8fb05be19ac35687330f8e1cd206ac73b015600fc06940ab8b4e173c1f784330f3602ac3fc891d0e5e141439d80a7899e088c16e86690c0e155c29e873880e7011c005800500e61cac39780a70e0d034636f88f8814f0354068855111c61ccc39a86f901da0a1405340d1806203542e6855110460fbc219873307ae0344097813d08e211142e486eb0f422404076c14b0dfd034621985cd01a203b416f40d581aa00fc07840d58e0e00c4411873307ae1cec21983ef0b9e088c07a812f08e211142e486eb0f4203b416e40d188660fbc2e786630cce1f4c30c85c901a21114042846d03d61aec1bf80d50f3503d621983ef0b9e0b8433186670fa618642e480d1088a0214238846d10a20d74036838881e700043b040738e5e208c03080f30b9a059447d85a700e60da42dd85bd0a3210ac1a940f39046018401f872f01e31cec38380d38e661cd422581490fa9020639989dd0e6901ce14180a70f2101862d385cf07de1e6c4b48111050615bc1c785a100c214a406a4061897613d439d872f0b4e1c1c018822305ba199c334863b0c0e06c40c680d2808f0adc09d804680a31f3c1228008808f001400582b50e56014406382d700c205fc134838d07ca16242d3823d0f9e11e419580730866011a030c00500160ad439582af056e01440bf85a70e52162c11e80f10e6a02042e681f3123a10ec21583a300c1020619480810f2903c62e783ef08661e6c2d084b7071e03c2028c2b702761cbc06380f50b12169c15c82b7055e0b5c0bf83e5071a044408a85cd017e01441c683e50e521c1c39a80950e761bfc0b7876706ea1b3c18e80f303961aa2028c58902fe0e3402840bf871a169c21f8549053e06742df80bf0cb104562d383e5071a04442c485a104d208f40b787cf09560caa088c5cf0b2902fe256848308c501462d387290e0e1cdc05f823d0062133438e87910f9e230c08a880b1182121437f873b01fa12843e286670c3218ec0288143012903d608882b7055e0b6416d872f0002031c08982830b4e1ca438387370e661cc438e858b047a037c01884cd07ae202c13d86ff0e76030c12c818d036218fc30e86ad01a203d443f814482270a34394873101be1bfa088c2b7055e0444089872e81bf162c08a80de8227169c06387290e0e1cdc38e87910b1608f401884cd022a202c13d86ff0e7603f406187c503aa0962088c72f017f02fc0a480a78e0e1cdc2668031014d037e11e85a7087e0a7c08985bf04f2030c311895504b102fe38387370e6a133401885cf014e02e409e86fe817b16a435040a782ee0442048c4e90b0e11e40a7893f11ba12bc0da81528017002c39e406186a6270c350400f8c2a)) (q (ReplayFast.packedGroup 6 0xae415d802902f206c40d6802d02e20bdc05785e7010e0eea014c44b0c7e18ec35686c9005100d626580350dfd00de00f8007001605fc2c58025000200dc38387350e76001411187b50cc61f4c40f85130ef900de00280c7055e0ad439585a7047a09ec06181a4806b112c334866b0c0e1ab4014c90d08360b9200cc3f109ce0062010c5cd1305007e0058001000e05fc00bc3f5086625a42ba85a30b4a0eb4180835280171cf4003800b07d2000400280c705ae005c0bf838d04d200ac00f895d05220a3c37f80c5061206ac0048255012e1eea00fc2d7000e002c00b817f003e27241c683e9061219ec1de83a5013a177c2168097001211f41a9851709a9007e4e48005002e23ec16b80c7000e002c0bf8269071a0fa42c4800109ce0ef41d2809d0bbe105400f82df0cca1b6c2d787350a0a1b344b9844501ee028200fc007000a031c15782b50e5608f42048443116614942b9897304f6069403e80a0802f001c0058005018e0b5c0bf89c9071a0fa427383bd060e0e942968269076211a423580f7068e005c050400b8e7a0b5c00280c7000e002c0bf89c907e2139c183801910260cb4438884f103609a42ef855f0a4e158426d89fc80330c1c1a1833f00d200ec00c80171285002e00280c705ae09a439e817f000e0fd4005895d05220a3c37f80db018a0b4c168819f00ae05341c7838308aa01c2005c58b000e0014063817f00c60fd4000800b09ba2724183881b003e008407e82dc80431374183881b0a0a213c33186650fa61b6c2e385af0a72105449389f5076a0e440108008803f001c4278005018e0abc15a872b047a188c06b8013847a188c13d82790186058c0f080750399002e0bf800707ea0014063832d1392139c183887306860cfc034803b08d6104a000c007000a031c1418013003e002c01484f304be23cc00085cd0e6226c419387350e521ce439d82b7132226f2014c0070016007c00280c705ae0004398803504d2001c00f800b0b12004c0008731004a00a40028283006e1cac15a873b123e198c3e98913065e1ce44978132806f0e340028007047a1f3c08c84c105061cdc3c887390e76166c4ad822c806b00d41de40258b9a26aa005c013050600140cc825f003e001c00280c705ae05fc1f8800b09ce009401ac5b50b6e040a005c013050600140cc800702fe0fc42c58029000a05241cd801f05060cbc38387330e6e002c1ea844b0e560a7c3c886ff02ee086417186630cca199c334866b0fa61ad430c863b0c0e1ab4045841b06b200d42d085cd0e76132c286890d05fa122a01ac21902ee112c19784bb09da24bc3ae873b108a24344d3402980261cd200fc0130506001c002801f006a1e2401483f104be1d3c15b8197123e1e040938662806b001c00f84f30026001406382d702fe0fc412f8035071a23cc4d885df064e272418383a5013a042433882ac806b007c12f80050026013200fc0071402139c0098005018e0b5c0bf83f1060e007c1d283bd071a177c1d8810904d20aac156823d0a4e22fc26a897303be15cc050807b01ee04b4140401f800e05fc500801f00260a0c00280c705ae066418383f109ce162c438873b006a0cb407c847910360ab4459851713a20d4c1c789f4806b0c1c2718343070a158401d8973128100ae26e8132805300043bb4027836e27aa012c0eb0b41007e003801305ae15442ef8a01077a139c141800502fe0fc42d0858b0331004e00383f5000a031c16b817f0026173c219801f0e760e04031803712e20fb401c856f0246041c3f4401f82fe001c00985cf0e3e1ce4095873707ea001406385510a7a12f400f803f04be1ca415b8060803f15441418007065e001438380e50e560a7414f87910dfe00a44ad8140802705fc00383f51402004c39d8381006e138a009c28302fe2804003800505ae1544009825f0e520adc00f8739139e078c37582ab0fb214b4475401f860e0fd442780fb030a05f415680090722067a009c00702fe2804273845705ae1c1c00f8435002627d408182a90af207a4115401f8aa203f43838007060e1cf4141800505ae1bfc15687c50cc61f4c0128739139e0aec00f4025860e213c0f4881a803f19a430386670c7614f426285570ab61414287849f02da00d2009c3f503ca0c1c2738283086a22844fa8103013e040404b85790afa0024115816302c20a0415780ff00561ce2005c2b501a1001e0058005018e011c003817f004e16241f2838d007e097c4d8832b0d0a009423c8013109a012c39587410e6a1ca400f891e809712040284025800a031c005800702fe009c01f83e504be26c419586d500d60c742c4804700961cac1c687370e5e1cec04a87350e5213241ba8181004a19e437f8335087e076a025c0bf11f60e3424085a70e5e1cec04a87350e521bfc025828d0e3a01bc20a843b085616cc43f83530d4a11fc0e485030d821e9c3e98539092615c2037c38d0cb20e9c0118365062d012e1ba838d05be164c331866b088a1e9c35686a30ae221fc2bf841513bd00fe1f2825f02d1009e0038047001600140258027007e08a412f804d8506066201fc0810b4e01cc2e68229123a05941418415007e03b2013c007009613a4194817f008e002c00282d70b9e0fbc06a84330122009c12f85a1013615bc4b4879b0fd20eb42978495009a1cac153810708e2) (ReplayFast.packedGroup 6 0xd4c2158822800b0b5c031892f00b6098c13286ef04b61ca439785810e6e01640878061015a0c74002844b07aa02d41df869f0f721f64372893b0a72231403c405b8ffa168200cc7070dde160c4e4873100320f9402d872e80e302fc3d840178142005c396843f05461744026826304b604e439587070e521cbc39d892d00e1005e00b80a18ea60a8c2d687e3104601ce00a80a1042e16ec2178472802f005c151872c802f0cbc052872d01d210fc2e880a10b8220942d1853706ca005c194877300e503a621f85d5104d01ce21f85d1104a15d42e085a30b4a0d4c1b283ad0a5215ac2b9859f00e5029607480a50fc903a621f8829002a02942e08529014e035a072c13705920392073c42510d903960588117089a046a041c1290105035e06b85c10aea168c23183ac814300542de40818142035a034c4c50791018602c806100e6020427d806881c7065412740e18b120f941c6825b023d01f60d383b7065e092408780a700f9037e17987f281a704340738230808f1cec48b8046807f019c105402d805a00fa05cc4190fe5028e07080e30d0d014e0ca803100a600ac43d81750426086c44d4029889602d41ea81950ca9006e19f83450052006a04dc19500a61fd41254097813e02ac19440838822034a00ac001009e026c39880010e5a0054150822901be21ac2e888290e0e1cec04b89db01721cbc37f826502621bba00ac5a70e56000406f808302da026c2d285a30ae616b41a987fd0e5a1c74383801509761384033873b043a028a06ec2650ddd028e000872d0146036e12d8728802b099424b8363002a170204bc0df0ae6025a00ac2e90029028e160819511ad020e000804f0b4e1cac000809b0b4a168c2ba85770ae616b406c87fd096e0d4c396870713b6127424c806906060d8c18884e10e5e21ac2e0873b0e3a0a0c10e82650e521c1c0ca86ef014600ac041863681b3000422740838cae1e9c41c82c1106202a4137826d031a03740dd816b0106002204dc8290876036406d832f0b46169418684e100ce026c00b877281b7168c2d2830d01b6139c39740df8b4a168c48d40d98b46169418680d8813702cc053809a81b716942d180d98ae6246c24b406d81a201b406540d7816616f2029c4c700a5012e0b9804a805f0f7c017403987be00e206ac45707f9034e22b845281a311c439a40cb88da1cd2064c4510e69030e2148734817f0f8439a40bb87021cd205cc4370e6902de21c8734816710cc39a40af87f21cd2056c5dd0e6902ae1f38734814f0fbc39a40a58b9e1cd2050c5d70e69027e1fa8734804301c401085a0806703a4019409d90ce06c401685e881331314288821d120d025e1818974805f00bc44f4095835e074c0d8409387ca0f041e34029894200a2024c0490e710246425873881171b4c39c408786321ce2040c20d0e7101f6182873880f71b6439c4079837a1ce203ac4a1139d01ce46e873880e31c7c39c406f93821ce2035c4a1013101a6478873880cf134c39c40638b0e1ce2030c4af0e71016623c873880af1284195405589b21ce2029c0311019014615089e6803f0a6400f404d8b4e0a642e885bc806700cc08640458a220112025c18f037e057a023c5d50b75010628a81d906b6122a01fc225036100ee1608180807300bc0a380ce806f0afc13a4035811e2272015c4c7008100a60338055070a153a013c18907ca1b4c19540258532014a011c08d12d900661f88019102621c2010c3e50651007e2d385bc802f0f9432c400b843a002a009c1d104d9002e26581770359001e49a8498800b1ce419387328003001c00584f3000205fc4798017000a0e9421d842b0b66278c1a94005800e000400280c7001605fc12f8017007e26c4193831d0b12009439c87370e521cec15b8012802f008c003800b00020fa40bf838d0b120014500830709e623cc16b80170bbe1cd400f8671051d007e15b86cd123e111433180b70789005e00580010b12001c1f4873d00460adc0bf838d04be00140638a01060e0ec44c9832709e623dc29689cf0dfe1bac09e8291114d00362c0873c8003001c0bf800d0002005c0028023056e009c39a400d80160084003817f0e3e007c002800d0e6a2804183884f030a05f40db8009038e0e4423589f48043008c15b8021000a009e49887328047007c3944021800e00040bf8021002e1cd2010c01f000a008439a800d8e660f540064021800e05fc1f8832d001613cc500830709d60cfc013830707e213cc2d0846b036e20144fa401f84be002a009c4a30d72042a005c005018e0af40bf8013000e007c015870702fe004c1c68589000e0fc400f800b0042139c1de83a5013a10ec21585b30b6225cc1a980b30d410086002801f000e002c009802102fe0e342c4800100461cd439d82230f6a198c3e989ce80470abc15a872b0b4e08f43e7805904f1004e00280c705ae09a43838007001605fc2c580250e76004c0118005044604143da4023803e1cd2009c007006e13740bf800b0002001406382af056a1cac2d38023060e213c009881a80470014003801f02fe002c2c58025006e031c15782b50e56037c39a823d0002169c13d80c304b2063411f88fb04f2091c1f8873b0e661cdc1ea822305720aec157839b018e00d44dc811300521bf425c80ef040e008c03d80088053132c1ea844b0446))) (q (q (ReplayFast.packedGroup 6 0x14007800b001a1ccc1f280010e5a000c39d825b018e1ca42708487005a0cbc0358007122e005600c873c801f002c006873307ca1cc400280030e7600b41978167002a021a006c0010e5a096c0638707001600243948005065e0edc124832901aa0124499872a8017000439680030e76096c394802d000a1fac04582630b121c1c132873304921bba004c0010e5a000c39d825b0e5200b400280090fd6098c2c4870704ca1ccc03e86ee8013000439680030e76096c394802d000a02bc05586ef0e6601f40284003800a0cbc000872d000602b400482630016043c12d8097014e01ea005c0050006002a004c003000a0024005c7371392002a004c01b0dde0014197805700021cb400180090e62029c12d872904c61c1c12481950e66162403880e1071a1f7c22280c901260c3403f80bd02421caa004c16700361bbc002800300021cb400480ab0e66013c383824901b50026000872d04c600043968003015a096c394801b0dde14f4002870704921ccc0048445019212dc012872b05821f3402f400980060004002801b0dde1cb4056825b0e521c1c124873300620f7419780570aa201a41e180b701521bfc4a7808d001d000e000872d01ba000c398858300121bfc000872d0e7a1ff4151800d00e61cda006c003059500260018731000a0004396813100a1000e000872d01b6000c39980b512660034395400380021cb41f2838d0012000c39580db076e1544002832f00021cb441c82c10076193c30a86790dca00e403a82c50562203c0144009871a0f942c4800507be0dd419780010e5a02a41e287df088a020c18e80570012096c2d08263021e1ca425d87070e6e02c4018828b034219e4317813f028e00ec35486ff0e56117c20381f10e7900262c48005065e0004396805905d60b9c131825b0e0e1ca4145867900761f4c39585c504ee14e400e803e8007000439680030012036a001c3e50b1200141ef80010e5a096c13187290e0e00c400180cf019a04bc09f80850dfe0b3c39e801f0cf21e9c01189c880070f942c480c7065e185430d894f0bfe043c145831d00050036004800507be1544123832f00021cb4399832913ca112c13180170e6e1ecc00280010e5a098c383803107be033c09f86ff080e0032004c00500021ff400f86790d0218bc3e980e50bea1aa401c80090e6624c449d803d058e14ec21180b8801300141ef80010ffa0dd400f862f0d52039c37f86c90d0217d41f28059071a000439682970ffa00141ba83df05da098c3838031099e033402280850e3a0ec406280330626002200fc00500021cb400f80298516014200fc0010e5a0c74028800506ea0f7c2a880c7048e0cbc0d38031099e0cf4178801f13ca005c4e4401f8b120f941c6811e802f018c03380608023000400885830ff90046000872d00a21614002801700521864354861b0bfe17bc30a86b70062069c1ee839b048e0cbc39b801106ee007c26784c70e7601ec18e833705e201bc0b3401f834e091c197802f063a01ec08e8195094a00ac2e1805c8023001400b80290c2e1a5439583dd00021cb4020801105f200d420f8415003e1cf2008c72b0022005c00280290c3617fc01883dd00021cb412682c7059200dc2f580650cee160c0ca83250e7a217c14c85a7008d01060478089049a00de1648274805300c41ee8039019a2494047808904e9005e39580110e66162400283dd00021cb405680ab0b42098c3838031002e1bfc04680cd0c2a161439b80670fd6253c39d401780021cb400b81668047168425d80010e5a019c3f5811d032a1cec157894f00b618dc0d84017816e0132008c01102ce000439680ad004a013406184b71041004600280010e5a112c2c188c70e7a1a7c34c8299009a17d43528415004600f437f81390e750016000872d0e5e001400883f107d2027c37787310e66112c00b873701b21ca42c180b5118e1cf43fe869f0bea1f6401188390dfe1cac00f89d90049005e002872f07e20b2a008c72f07f60012005c00b090e0044053882280230b5c014873d0036096c3778729059602cc026872b002e00440278706802f02cc150886b0a6a20a40404011806202cc1cd84c9090e154438e801701ae143410e81770dfe0a0c06086370c721e9c02586470d6a218c020804303ae076424581c100220bc4051889b076a00dc042807680d30344065806d05d20d7c1c4405b8422087417782950e39013e000804e80b31cdc2c0802880a3098c383402d8bb6002a014c0010ff9006e00082650e590016002800b80021cb2002c72f000a176c415825b0e52176c131870704ca1bbc276858900c6204c399801b005202ea002c72f0e76096c394826504c61bbc3838005098a002c39b853d005a0ef439980b501c60e64328402d8e76001400587370e5e139c29e82630e0e131412d8729032a099437782d70ffa02b4175859705ce24b4395894f0c6e00b402886510c9e180c37280690b8a24ec03a8321089a0b1c30440518e76014438e853d032a20f435c86e50b8a24ec222873300b20f14054824e80b315f42ba8393072a09e446180090392061c1a940518a7a13140ca8511043a02642ab82c705921b1436887a70c82019404e400b84c61c1c39d800504b61ca416b85810e7a1ff4243819504ba1afc3ec864100be002c395871d0f22169c026805106d2) (ReplayFast.packedGroup 3 0x111404180190c6e18fc3e9861d11121bfc14b88bd04f50066263803110aa014c0b688bf0e39005e001873b09c21a0c000872d04b61ca40ca8005098e00c400583cd001200b432886530bde17fc301861d10aa00ac3cb892502da08440fc85390a8222fc2b389f30e3a0dbc1a9821b067a0ffc06f4013832a131c01882c100be026c326865102da18b42f788bf00561c7404a8012802b1c1c000872d00061cec12d8729001e065400284c7001600c41e684e1005a0bc400a82c100be194432785ef0bfe1b94015833d04220dbc45b8566802b003c00580c700021cb4001873b04b61ca4016872b000e123c0128014800f)) (q (ReplayFast.packedGroup 2 0x26004801b0ddd002606380030e7600b4000872d04b6001c002832f00121ccc013882280130004396825b0e5200141248050800f0004396826300021cb406e870700160024000872d00061cec12d872909c20014197800d0e6616241f28731001e015c00a80130e56001c2b985790af6005c00880a90796) (q (ReplayFast.packedGroup 1 0x994377803100aa096c394808b079a018c39880a700420f940488733089602d43d980cd019e0214097813f0dfe27444988933055e1cac14b80d305dd) (ReplayFast.packedGroup 0 0x1c39b8585000a000439680030e7600b400482630e0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570475 : (runProg 6 (evenMask 217) (s1570475,get4 s1570475 0) p1570475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h58 h60 h63 h64 h90 h92 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570475 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1163 71),(R u37 Z2291 37),Z3384⟩,⟨(R u65 Z431 65),Z1499,(R u121 Z2529 121),Z3660⟩,⟨Z684,Z1749,(R u101 Z2745 101),Z3971⟩,⟨Z902,Z2054,(R u58 (R u57 Z2951 57) 58),Z4145⟩⟩,⟨⟨(R u65 Z69 65),Z1199,Z2342,Z3443⟩,⟨(R Z487 u90 90),Z1541,Z2594,Z3733⟩,⟨(R u71 Z739 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2788,Z4002⟩,⟨Z961,(R Z2139 u41 41),(R u124 (R Z3099 u122 122) 124),Z961⟩⟩,⟨⟨(R Z191 u67 67),(R u121 Z1277 121),Z2375,Z3515⟩,⟨(R Z540 u67 67),(R u63 Z1566 63),Z2651,Z3803⟩,⟨Z772,Z1866,(R u63 Z2817 63),Z4035⟩,⟨Z1032,Z2217,(R Z3210 u122 122),Z1032⟩⟩,⟨⟨Z360,(R u124 (R u92 Z1430 92) 124),(R Z2458 u64 64),Z3613⟩,⟨Z605,(R (R Z1631 u28 28) u64 64),(R u124 Z2684 124),Z3881⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z2899,Z4105⟩,⟨Z1109,Z2250,Z3318,Z1109⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1171 71),(R u101 Z2310 101),Z3390⟩,⟨Z444,Z1504,Z2560,Z3668⟩,⟨Z697,Z1753,Z2764,Z3982⟩,⟨(R Z911 u90 90),(R Z2060 u103 103),(R u124 (R u121 Z3028 121) 124),Z4151⟩⟩,⟨⟨Z155,Z1205,Z2358,Z3452⟩,⟨Z493,(R Z1548 u90 90),(R Z2619 u59 59),Z3760⟩,⟨(R u71 Z746 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2793,(R (R Z4017 u26 26) u90 90)⟩,⟨Z986,Z2152,(R u121 Z3149 121),Z986⟩⟩,⟨⟨Z287,Z1358,(R u63 Z2385 63),Z3550⟩,⟨Z551,(R u63 Z1572 63),Z2659,Z3828⟩,⟨Z777,(R u37 Z1885 37),Z2845,Z4044⟩,⟨Z1058,Z2221,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z1058⟩⟩,⟨⟨(R u71 Z367 71),(R u92 (R Z1441 u90 90) 92),Z2464,Z3617⟩,⟨Z631,(R u92 Z1644 92),(R u124 Z2688 124),Z3885⟩,⟨(R u65 Z856 65),(R u101 Z1939 101),Z2911,Z4109⟩,⟨Z1120,(R u124 Z2257 124),Z3327,Z1120⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1182,(R u101 Z2317 101),Z3425⟩,⟨(R Z465 u26 26),Z1516,Z2579,Z3696⟩,⟨Z703,Z1757,Z2768,Z3991⟩,⟨Z922,(R u121 Z2100 121),(R u121 Z3041 121),Z4160⟩⟩,⟨⟨Z161,Z1217,Z2366,Z3500⟩,⟨Z499,Z1554,Z2642,Z3764⟩,⟨Z759,Z1830,Z2797,(R (R Z4025 u26 26) u90 90)⟩,⟨(R Z995 u28 28),(R Z2167 u122 122),Z3187,(R Z995 u28 28)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1366 u28 28) u59 59),Z2409,Z3577⟩,⟨(R Z572 u28 28),Z1590,Z2674,Z3832⟩,⟨Z799,(R u101 Z1901 101),Z2859,Z4067⟩,⟨Z1077,Z2227,(R u124 Z3303 124),Z1077⟩⟩,⟨⟨Z386,(R (R Z1473 u25 25) u61 61),Z2484,Z3632⟩,⟨Z652,Z1712,Z2692,Z3943⟩,⟨Z868,Z2022,(R u121 Z2938 121),Z4134⟩,⟨Z1125,(R u124 Z2263 124),Z3337,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1193,Z2332,Z3434⟩,⟨Z477,Z1530,(R Z2589 u122 122),Z3716⟩,⟨(R u7 Z719 7),(R Z1762 u97 97),Z2781,Z3995⟩,⟨(R Z943 u3 3),(R Z2112 u97 97),(R u124 (R u92 Z3088 92) 124),(R Z943 u3 3)⟩⟩,⟨⟨Z186,Z1228,Z2371,Z3509⟩,⟨(R Z519 u3 3),(R u63 Z1562 63),Z2646,Z3787⟩,⟨Z768,Z1842,Z2806,(R (R Z4029 u26 26) u90 90)⟩,⟨Z1019,(R (R Z2191 u41 41) u59 59),(R Z3205 u122 122),Z1019⟩⟩,⟨⟨(R u7 Z339 7),Z1393,Z2437,Z3591⟩,⟨(R u92 Z589 92),Z1608,(R u124 Z2678 124),Z3868⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R Z2883 u64 64),Z4073⟩,⟨Z1102,Z2234,(R u124 Z3307 124),Z1102⟩⟩,⟨⟨(R u65 Z415 65),Z1495,(R u121 Z2516 121),Z3652⟩,⟨Z675,Z1727,(R (R Z2722 u49 49) u61 61),Z3958⟩,⟨Z880,Z2031,(R u121 Z2942 121),Z4140⟩,⟨(R u7 Z1135 7),(R u124 Z2268 124),Z3351,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1165 71),(R (R Z2299 u41 41) u61 61),Z3385⟩,⟨Z436,Z1500,(R u121 Z2532 121),Z3661⟩,⟨Z685,Z1750,Z2748,Z3973⟩,⟨Z903,Z2055,(R u58 (R u57 Z2952 57) 58),Z4147⟩⟩,⟨⟨(R u65 Z70 65),Z1200,Z2343,Z3445⟩,⟨(R Z489 u90 90),Z1542,(R (R Z2615 u49 49) u59 59),Z3756⟩,⟨(R u71 Z740 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2790,Z4008⟩,⟨(R Z964 u67 67),Z2144,(R u121 Z3136 121),(R Z964 u67 67)⟩⟩,⟨⟨Z261,(R u121 Z1279 121),Z2379,Z3519⟩,⟨(R Z541 u67 67),(R u63 Z1568 63),Z2653,Z3823⟩,⟨Z774,Z1868,(R u63 Z2821 63),Z4038⟩,⟨(R Z1046 u5 5),Z2218,(R u63 Z3231 63),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z362 71),(R u124 (R u92 Z1438 92) 124),(R Z2459 u64 64),Z3614⟩,⟨Z609,(R (R Z1632 u28 28) u64 64),Z2685,Z3882⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),Z2906,Z4106⟩,⟨Z1112,Z2251,Z3319,Z1112⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1172 71),(R u101 Z2311 101),Z3395⟩,⟨Z451,Z1508,(R Z2564 u49 49),Z3670⟩,⟨Z699,Z1754,Z2765,Z3984⟩,⟨(R Z914 u90 90),(R Z2061 u103 103),(R u124 (R u121 Z3029 121) 124),Z4153⟩⟩,⟨⟨Z157,Z1209,Z2361,Z3458⟩,⟨Z494,(R Z1549 u90 90),Z2623,Z3761⟩,⟨(R u71 Z749 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2794,(R (R Z4018 u26 26) u90 90)⟩,⟨(R Z991 u28 28),Z2154,(R u121 Z3150 121),(R Z991 u28 28)⟩⟩,⟨⟨Z290,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u63 Z2388 63),Z3572⟩,⟨(R Z569 u28 28),Z1580,Z2660,Z3829⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2856 u103 103) u127 127),Z4045⟩,⟨Z1067,Z2222,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1067⟩⟩,⟨⟨(R u71 Z368 71),Z1447,Z2475,Z3618⟩,⟨Z635,(R u92 Z1645 92),Z2689,Z3886⟩,⟨Z859,(R u101 Z1940 101),(R u121 Z2935 121),Z4110⟩,⟨Z1121,(R u124 Z2259 124),Z3328,Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1183,Z2325,Z3427⟩,⟨Z467,(R Z1525 u26 26),Z2580,Z3707⟩,⟨Z704,Z1758,Z2769,Z3992⟩,⟨Z924,(R u121 Z2102 121),(R u124 Z3083 124),Z4163⟩⟩,⟨⟨(R Z164 u3 3),Z1220,Z2367,Z3501⟩,⟨Z500,Z1555,Z2643,Z3775⟩,⟨Z761,Z1831,Z2798,(R (R Z4026 u26 26) u90 90)⟩,⟨(R Z996 u28 28),(R Z2168 u122 122),Z3198,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1372 92),(R (R Z2432 u103 103) u127 127),Z3578⟩,⟨(R u92 Z575 92),Z1591,(R u124 Z2675 124),Z3854⟩,⟨Z802,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2869,Z4070⟩,⟨Z1087,Z2228,Z3304,Z1087⟩⟩,⟨⟨(R u1 Z389 1),Z1487,Z2485,Z3635⟩,⟨Z664,Z1723,(R u124 Z2693 124),Z3945⟩,⟨Z871,Z2025,(R u121 Z2939 121),Z4135⟩,⟨Z1126,(R u124 Z2265 124),Z3338,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1194,Z2333,Z3436⟩,⟨Z479,Z1534,(R Z2591 u122 122),Z3719⟩,⟨Z728,(R Z1763 u97 97),Z2783,Z3997⟩,⟨Z944,Z2117,(R u124 (R u92 Z3096 92) 124),Z944⟩⟩,⟨⟨(R Z188 u67 67),Z1229,Z2372,Z3510⟩,⟨Z523,(R u63 Z1563 63),Z2647,Z3789⟩,⟨Z769,Z1843,(R u63 Z2808 63),(R (R Z4030 u26 26) u90 90)⟩,⟨Z1023,(R (R Z2193 u41 41) u59 59),(R Z3206 u122 122),Z1023⟩⟩,⟨⟨(R u7 Z341 7),(R u124 (R u92 Z1427 92) 124),Z2442,Z3595⟩,⟨Z594,Z1609,Z2679,Z3874⟩,⟨(R u1 Z817 1),(R u37 Z1912 37),(R Z2884 u64 64),Z4074⟩,⟨Z1103,Z2236,(R u124 Z3308 124),Z1103⟩⟩,⟨⟨(R u65 Z418 65),Z1496,(R u121 Z2519 121),Z3654⟩,⟨Z678,Z1728,(R u101 Z2729 101),Z3960⟩,⟨Z891,(R Z2033 u39 39),(R u121 Z2943 121),Z4141⟩,⟨(R u7 Z1139 7),(R u124 Z2269 124),Z3359,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1167 71),(R u101 Z2304 101),Z3386⟩,⟨Z440,Z1502,(R Z2537 u97 97),Z3663⟩,⟨Z687,Z1751,Z2753,Z3980⟩,⟨Z906,Z2056,(R u58 (R u57 Z2954 57) 58),Z4148⟩⟩,⟨⟨(R u65 Z71 65),Z1201,Z2345,Z3446⟩,⟨(R Z490 u90 90),Z1546,(R (R Z2616 u49 49) u59 59),Z3758⟩,⟨(R u71 Z742 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2791,Z4009⟩,⟨(R Z966 u67 67),Z2145,(R u121 Z3137 121),(R Z966 u67 67)⟩⟩,⟨⟨Z264,(R u121 Z1280 121),Z2382,Z3524⟩,⟨(R Z545 u67 67),(R u63 Z1569 63),Z2654,Z3826⟩,⟨Z775,Z1869,(R u63 Z2824 63),Z4042⟩,⟨Z1051,Z2219,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1051⟩⟩,⟨⟨(R u71 Z365 71),(R u124 (R u92 Z1439 92) 124),(R Z2460 u64 64),Z3615⟩,⟨(R Z621 u5 5),(R u92 Z1638 92),Z2686,Z3883⟩,⟨(R u65 Z847 65),(R u101 Z1937 101),Z2907,Z4107⟩,⟨Z1113,(R u124 Z2252 124),Z3321,Z1113⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1174 71),(R u101 Z2313 101),Z3401⟩,⟨Z453,Z1514,Z2570,Z3689⟩,⟨Z701,Z1755,Z2766,Z3987⟩,⟨Z917,(R u121 Z2093 121),(R u121 Z3039 121),Z4154⟩⟩,⟨⟨Z158,Z1210,Z2362,Z3467⟩,⟨Z496,(R Z1552 u90 90),Z2626,Z3762⟩,⟨(R u71 Z751 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2795,(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z992 u28 28),(R Z2164 u122 122),Z3158,(R Z992 u28 28)⟩⟩,⟨⟨Z293,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u63 Z2392 63),Z3574⟩,⟨(R Z570 u28 28),Z1581,Z2663,Z3830⟩,⟨Z788,(R u101 Z1891 101),(R (R Z2857 u103 103) u127 127),Z4046⟩,⟨(R Z1072 u69 69),Z2223,(R u124 Z3301 124),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1469 u25 25) u61 61),Z2482,Z3619⟩,⟨Z644,(R u92 Z1651 92),(R u124 Z2690 124),Z3940⟩,⟨Z864,(R u101 Z1941 101),(R u121 Z2936 121),Z4112⟩,⟨Z1123,Z2260,Z3333,Z1123⟩⟩⟩,⟨⟨⟨Z61,Z1187,Z2329,Z3432⟩,⟨Z470,Z1528,Z2586,Z3708⟩,⟨Z705,(R Z1760 u97 97),Z2772,Z3993⟩,⟨Z926,(R u121 Z2106 121),(R u124 Z3084 124),Z926⟩⟩,⟨⟨Z182,Z1222,Z2368,Z3503⟩,⟨Z503,(R u63 Z1557 63),Z2644,Z3776⟩,⟨Z764,Z1839,Z2799,(R (R Z4027 u26 26) u90 90)⟩,⟨(R u92 Z998 92),(R Z2169 u122 122),Z3199,(R u92 Z998 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1373 92),(R (R Z2434 u103 103) u127 127),Z3579⟩,⟨(R u92 Z580 92),(R Z1604 u127 127),Z2676,Z3861⟩,⟨Z805,Z1905,(R Z2880 u64 64),Z4071⟩,⟨Z1095,Z2230,Z3305,Z1095⟩⟩,⟨⟨(R u1 Z398 1),Z1489,Z2486,Z3645⟩,⟨Z671,Z1724,Z2696,Z3955⟩,⟨Z876,Z2028,(R u121 Z2940 121),Z4136⟩,⟨Z1127,(R u124 Z2266 124),Z3339,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1195,Z2340,Z3437⟩,⟨Z481,Z1535,(R Z2592 u122 122),Z3722⟩,⟨(R u71 Z733 71),Z1765,Z2784,(R (R Z3999 u26 26) u90 90)⟩,⟨Z947,Z2135,(R u124 (R u92 Z3097 92) 124),Z947⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1274 121),Z2373,Z3512⟩,⟨Z535,Z1564,Z2648,Z3791⟩,⟨Z770,Z1844,(R u63 Z2811 63),(R (R Z4032 u26 26) u90 90)⟩,⟨Z1025,(R (R Z2194 u41 41) u59 59),(R Z3207 u122 122),Z1025⟩⟩,⟨⟨(R u7 Z342 7),(R u92 Z1428 92),Z2444,Z3596⟩,⟨Z599,(R (R Z1628 u28 28) u64 64),(R u124 Z2681 124),Z3875⟩,⟨(R u1 Z823 1),(R u101 Z1932 101),(R Z2885 u64 64),Z4075⟩,⟨Z1106,Z2238,(R u124 Z3309 124),Z1106⟩⟩,⟨⟨(R u65 Z424 65),Z1497,(R u121 Z2523 121),Z3656⟩,⟨Z679,(R Z1734 u33 33),(R u101 Z2736 101),Z3961⟩,⟨Z894,(R Z2034 u39 39),(R u121 Z2944 121),Z4142⟩,⟨(R u7 Z1148 7),Z2271,Z3373,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1169 71),(R u101 Z2307 101),Z3388⟩,⟨Z441,Z1503,Z2541,Z3665⟩,⟨Z690,Z1752,Z2754,(R (R Z3981 u26 26) u90 90)⟩,⟨Z909,(R Z2058 u103 103),(R u124 (R u121 Z3027 121) 124),Z4149⟩⟩,⟨⟨Z141,Z1202,Z2356,Z3449⟩,⟨(R Z492 u90 90),(R Z1547 u90 90),(R (R Z2618 u49 49) u59 59),Z3759⟩,⟨(R u71 Z745 71),Z1799,Z2792,Z4010⟩,⟨Z970,Z2148,(R u121 Z3138 121),Z970⟩⟩,⟨⟨(R Z270 u5 5),Z1341,Z2383,Z3528⟩,⟨Z546,(R u63 Z1571 63),Z2657,Z3827⟩,⟨Z776,Z1870,Z2833,Z4043⟩,⟨Z1054,Z2220,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1054⟩⟩,⟨⟨(R u71 Z366 71),(R u124 (R u92 Z1440 92) 124),(R Z2461 u64 64),Z3616⟩,⟨Z628,(R u92 Z1639 92),(R u124 Z2687 124),Z3884⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z2910,Z4108⟩,⟨Z1115,(R u124 Z2255 124),Z3322,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1175 71),(R u101 Z2316 101),Z3415⟩,⟨Z455,Z1515,Z2573,Z3690⟩,⟨Z702,Z1756,Z2767,Z3990⟩,⟨Z919,(R u121 Z2096 121),(R u121 Z3040 121),Z4158⟩⟩,⟨⟨Z159,Z1212,Z2365,Z3477⟩,⟨Z497,Z1553,Z2641,Z3763⟩,⟨Z758,Z1818,Z2796,(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z994 u28 28),(R Z2166 u122 122),(R (R Z3182 u61 61) u64 64),(R Z994 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u63 Z2394 63),Z3575⟩,⟨(R Z571 u28 28),Z1582,Z2666,Z3831⟩,⟨Z797,(R u101 Z1892 101),(R (R Z2858 u103 103) u127 127),Z4048⟩,⟨(R Z1075 u69 69),Z2224,(R u124 Z3302 124),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1470 u25 25) u61 61),Z2483,Z3620⟩,⟨(R Z647 u69 69),Z1656,(R u124 Z2691 124),(R (R Z3942 u26 26) u90 90)⟩,⟨Z865,Z2011,(R u121 Z2937 121),Z4133⟩,⟨Z1124,(R u124 Z2261 124),Z3335,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1191,Z2330,Z3433⟩,⟨Z473,Z1529,(R Z2588 u122 122),Z3715⟩,⟨(R u7 Z716 7),(R Z1761 u97 97),Z2780,Z3994⟩,⟨(R Z940 u3 3),(R u121 Z2109 121),(R u124 (R u92 Z3085 92) 124),(R Z940 u3 3)⟩⟩,⟨⟨Z185,Z1224,Z2369,Z3508⟩,⟨Z509,(R u63 Z1560 63),Z2645,Z3784⟩,⟨Z765,Z1840,Z2802,(R (R Z4028 u26 26) u90 90)⟩,⟨(R u92 Z1010 92),Z2170,Z3200,(R u92 Z1010 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u92 Z1375 92),Z2435,Z3589⟩,⟨(R u92 Z584 92),Z1606,Z2677,Z3866⟩,⟨Z809,(R u37 Z1906 37),(R Z2881 u64 64),Z4072⟩,⟨Z1098,Z2232,Z3306,Z1098⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1494,Z2487,Z3651⟩,⟨Z674,Z1726,(R u37 Z2703 37),Z3956⟩,⟨Z877,Z2029,(R u121 Z2941 121),Z4138⟩,⟨Z1128,Z2267,Z3341,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1197,Z2341,Z3439⟩,⟨Z484,Z1536,(R Z2593 u122 122),Z3724⟩,⟨(R u71 Z736 71),Z1773,Z2786,Z4001⟩,⟨Z958,(R u58 Z2136 58),(R u124 (R u92 Z3098 92) 124),Z958⟩⟩,⟨⟨(R Z190 u67 67),(R u121 Z1276 121),Z2374,Z3514⟩,⟨Z538,Z1565,Z2650,Z3792⟩,⟨Z771,Z1865,(R u63 Z2815 63),Z4034⟩,⟨Z1028,(R Z2195 u59 59),(R Z3209 u122 122),Z1028⟩⟩,⟨⟨(R u7 Z344 7),(R u124 (R u92 Z1429 92) 124),(R Z2456 u64 64),Z3599⟩,⟨Z602,(R (R Z1629 u28 28) u64 64),(R u124 Z2682 124),Z3880⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1933 101),Z2887,Z4077⟩,⟨Z1107,Z2241,(R Z3314 u127 127),Z1107⟩⟩,⟨⟨(R u65 Z427 65),Z1498,(R u121 Z2525 121),Z3658⟩,⟨Z683,(R Z1735 u33 33),(R u101 Z2742 101),(R (R Z3962 u26 26) u90 90)⟩,⟨Z897,Z2051,(R (R u121 Z2945 121) u122 122),Z4143⟩,⟨(R u71 Z1158 71),Z2276,Z3382,(R u71 Z1158 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570475 ok1570475)
