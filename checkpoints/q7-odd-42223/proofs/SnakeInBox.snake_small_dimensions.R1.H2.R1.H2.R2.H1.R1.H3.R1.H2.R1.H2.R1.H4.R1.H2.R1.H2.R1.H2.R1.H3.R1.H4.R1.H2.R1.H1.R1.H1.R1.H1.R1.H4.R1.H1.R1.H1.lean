import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2450098 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 12013838499) (lf 106115557187765) (lf 1859683)) (node (node (lf 5436088337) (lf 1523770) (lf 5436088337) (lf 5436088337)) (lf 1035927981531660455) (lf 7121298999747529801888) (lf 7181459499)) (node (lf 118208171532435) (lf 8707655931444491223180) (lf 15906611405) (lf 974935)) (node (lf 8117414155484147122316) (lf 1482805) (lf 123159866687688) (lf 3326221))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 69823350956091) (lf 59930162520101)) (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (lf 128104447402149) (lf 125358017388676) (lf 130307833233612)) (node (lf 101715094462613) (lf 11879702695) (lf 745555) (lf 1007723)) (node (lf 14966579355) (lf 34638307680279) (lf 6510321741) (lf 3326241))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 99517145063557) (lf 106115691405495) (lf 4353927054535982366758)) (node (lf 1677893637) (lf 58827831861283) (lf 3837319124235667931144) (lf 1007735)) (node (lf 50031738724379) (lf 35737416605713) (lf 52232641372183) (lf 2089087)) (node (lf 35736342700049) (lf 9076653869361651925142) (lf 53332690034775) (lf 3211583))) (node (node (node (lf 112711552966797) (lf 117659824472116) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 9371810785588483047582) (lf 7047258185)) (node (lf 1237015) (lf 59926403964965) (lf 1925339) (lf 2056439)) (node (lf 18143888187405) (lf 3557187619) (lf 48934106505241) (lf 17249059040)) (node (lf 106113677893777) (lf 864792845495894168) (lf 436900847076180048) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 103916399665309) (lf 7181492323)) (node (node (lf 14026940557) (lf 1572928) (lf 14026940557) (lf 14026940557)) (lf 22542605918217) (lf 9445602264933327044768) (lf 16040943787)) (node (lf 963857191877664914) (lf 1433647) (lf 1712209) (lf 8523800631)) (node (lf 4228128799) (lf 29140413874196) (lf 6241869907) (lf 3260687))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 69823350956079) (lf 468429893160960036)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 128104447402121) (lf 179227241021511) (lf 1957999)) (node (lf 101715094446217) (lf 12819226795) (lf 14430134419) (lf 8523833403)) (node (lf 8191210140627843104918) (lf 531458844581576742) (lf 6510321693) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 100067101294636) (lf 110512261177481) (lf 110512261177481)) (lf 125906229502117) (lf 106115691372719) (lf 9076870068535266394278)) (node (lf 3557007381) (lf 96218878664867) (lf 114912455614601) (lf 1007715)) (node (lf 120407194837147) (lf 97318524526761) (lf 4353854988144777674774) (lf 572024230804963390)) (node (lf 87046200935750735069642768) (lf 106115288719541) (lf 69825364418591) (lf 3178821))) (node (node (node (lf 385041) (lf 102266795671606) (lf 385041) (lf 385041)) (lf 10847144912193109418018) (lf 4362584112) (lf 128108608659657)) (node (lf 47832447000599) (lf 486415151055323148) (lf 6241787981) (lf 2056419)) (node (lf 121506840682651) (lf 3691405331) (lf 6510288921) (lf 3187075)) (node (lf 123705863905425) (lf 549473243359428634) (lf 123710025212121) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 106115557073053) (lf 15504023779)) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 57727649128457) (lf 6778593349) (lf 59930565189677)) (node (lf 13745439023113) (lf 7449485359) (lf 123709085556937) (lf 17114783975)) (node (lf 4228112407) (lf 6936804533563976614036) (lf 16846135515) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 1277980) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063587) (lf 69823216705591) (lf 8707908163813707907236)) (node (lf 29138736029715) (lf 8560081976655523119240) (lf 15436677319) (lf 1648378493627318318)) (node (lf 7969714099905612644488) (lf 16040583343) (lf 5570600981) (lf 16846250171)) (node (lf 35736342749209) (lf 105015777091751) (lf 6241755165) (lf 3195179))) (node (node (node (lf 900812294115631236) (lf 125355869110316) (lf 900812294115631236) (lf 900812294115631236)) (lf 8412526037914533249156) (lf 140200686117023) (lf 9076870067985174806694)) (node (lf 99516339626131) (lf 129204227498147) (lf 128107132035209) (lf 811059)) (node (lf 102815008776339) (lf 97318390276241) (lf 9076770979996205891734) (lf 140204578693311)) (node (lf 106113677910173) (lf 106115288719513) (lf 140202833862875) (lf 3211591))) (node (node (node (lf 1433759) (lf 123157516910646) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 106115691421873) (lf 128108541542600)) (node (lf 10256777044239291965458) (lf 130304007577771) (lf 7315628109) (lf 1859763)) (node (lf 88521223348365) (lf 12550840499) (lf 6510288969) (lf 3260675)) (node (lf 2617548835) (lf 105015911211163) (lf 141302345474265) (lf 3342687)))) (node (node (node (node (lf 4630814725) (lf 1245208) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 1564735) (lf 15504007331)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 468400752277372936) (lf 11953940561512800755716) (lf 7315497005)) (node (lf 396334361072549896) (lf 7449468967) (lf 114912656949392) (lf 16577781943)) (node (lf 12819112095) (lf 9002857884217955877012) (lf 6510321755) (lf 3277083))) (node (node (node (lf 9740205152083120300036) (lf 100066832859176) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125906229436579) (lf 69823216672799) (lf 1892455)) (node (lf 3556941843) (lf 1400875) (lf 44535120437257) (lf 139654017663206)) (node (lf 7969822190145161560200) (lf 35737416622125) (lf 48384015106068) (lf 999532)) (node (lf 35736342732825) (lf 105015642742935) (lf 123160135155868) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 100067638165556) (lf 95117487743109) (lf 95117487743109)) (lf 30239321546787) (lf 140200551866543) (lf 57731273498665)) (node (lf 99516339626117) (lf 1053944579064430763) (lf 8560262142083443753096) (lf 2056437)) (node (lf 981886983818403986) (lf 864788446912512144) (lf 5973401673) (lf 9445881521099197104318)) (node (lf 123708011454623) (lf 101716973658265) (lf 140202699612375) (lf 3162443))) (node (node (node (lf 2214731785) (lf 117660227125306) (lf 2214731785) (lf 2214731785)) (lf 127005875364007) (lf 141300197744817) (lf 7449976939)) (node (lf 100615985504407) (lf 97318390243469) (lf 14027432077) (lf 16443539636)) (node (lf 6936696433977169445004) (lf 12282388643) (lf 123709622509769) (lf 3350935)) (node (lf 3422904355) (lf 9224227824150620029082) (lf 9445746397716005191840) (lf 3211631))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 11476983971) (lf 106115557187757) (lf 6913040483)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (lf 1035927981531652258) (lf 9445602264933595545776) (lf 16040960235)) (node (lf 118209782145171) (lf 8707709976289488486540) (lf 14832738445) (lf 974903)) (node (lf 8117414157133615890572) (lf 3557179428) (lf 119311374549144) (lf 3162383))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 35738356211759) (lf 59930162274341)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 97318121824393) (lf 1630279) (lf 130307833233580)) (node (lf 119307280507029) (lf 12819243183) (lf 679955) (lf 1007707)) (node (lf 12819095703) (lf 30239992635415) (lf 794717) (lf 3178789))) (node (node (node (lf 110512261111941) (lf 1376296) (lf 110512261111941) (lf 110512261111941)) (lf 125906229469349) (lf 106115691405487) (lf 131407277777095)) (node (lf 3556974613) (lf 10994736874783114616866) (lf 3837319128084159971336) (lf 974947)) (node (lf 10404368998033204142098) (lf 35737416572945) (lf 4353854988144777773126) (lf 69826438225983)) (node (lf 53328528744465) (lf 9076626847213796245654) (lf 53332690034719) (lf 3277119))) (node (node (node (lf 918820095555379332) (lf 125356405981236) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540137507) (lf 9371806279240076607646) (lf 7047258153)) (node (lf 30238247673875) (lf 59926672416805) (lf 15705260236) (lf 2023651)) (node (lf 414348759850500116) (lf 3557187603) (lf 5973401625) (lf 17249059008)) (node (lf 123705863938193) (lf 1531963) (lf 436900847076180000) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 103916399599773) (lf 6913024035)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 26940786663433) (lf 9445602263833815416992) (lf 9224444023324234498218)) (node (lf 963870386419851410) (lf 3288719403) (lf 53331750363153) (lf 7986798679)) (node (lf 6375612447) (lf 3557064724) (lf 6241869851) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 69823350956063) (lf 486445941139210276)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 97318121808009) (lf 179227241136199) (lf 69826438324327)) (node (lf 119309428007061) (lf 16040452267) (lf 14698569875) (lf 17114816747)) (node (lf 1318945) (lf 531458844581576726) (lf 761933) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 102266124582956) (lf 110512261243017) (lf 110512261243017)) (lf 125905692565637) (lf 106115691372703) (lf 8781695141208057757862)) (node (lf 3556941829) (lf 102816082665643) (lf 128107668906183) (lf 1007699)) (node (lf 102814874558611) (lf 106114751783085) (lf 9076798002144061571270) (lf 141304358887647)) (node (lf 87046201075363972919820304) (lf 101717107974313) (lf 12913153249393756520478) (lf 3227973))) (node (node (node (lf 148437157003280) (lf 105565330604086) (lf 148437157003280) (lf 148437157003280)) (lf 96218610196643) (lf 4362584096) (lf 128108608659625)) (node (lf 47832446984211) (lf 486413501586505740) (lf 7315529805) (lf 2056403)) (node (lf 86322065875085) (lf 3959840803) (lf 729161) (lf 3195139)) (node (lf 123708011454617) (lf 549471593488007194) (lf 141302345490653) (lf 3211615)))) (node (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 103915996946589) (lf 15772459235)) (node (node (lf 14027202705) (lf 1638472) (lf 14027202705) (lf 14027202705)) (lf 216195324652584968) (lf 4899512325) (lf 7315742765)) (node (lf 18143619768329) (lf 4228243499) (lf 114912724066449) (lf 17114783959)) (node (lf 6375596055) (lf 9002857885867424759972) (lf 14832853147) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 139648446742556) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130211) (lf 69823216705583) (lf 9003056068993060733092)) (node (lf 1677893651) (lf 8560118005452542083208) (lf 15436792007) (lf 1648386740300103726)) (node (lf 7969822190145161576596) (lf 8781505959783715651750) (lf 6241689621) (lf 16846119099)) (node (lf 53328528793625) (lf 105015777091735) (lf 123709890977949) (lf 3260715))) (node (node (node (lf 24740957888517) (lf 126455380754476) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113556504708) (lf 105015911309487) (lf 1908841)) (node (lf 86321931657349) (lf 129205167038635) (lf 7969930299079227113608) (lf 679987)) (node (lf 120409073901723) (lf 106114751766673) (lf 9076798002144061472918) (lf 9445881521099734106334)) (node (lf 123705863954589) (lf 101717107875993) (lf 140202833862871) (lf 3227975))) (node (node (node (lf 11678236816) (lf 125356540198966) (lf 11678236816) (lf 11678236816)) (lf 127005338443943) (lf 141300197744829) (lf 128108541542568)) (node (lf 87421443301523) (lf 95119232770189) (lf 7315496973) (lf 1728691)) (node (lf 121506840682645) (lf 12148170915) (lf 53332287234073) (lf 3285391)) (node (lf 2885984291) (lf 138001528610971) (lf 141302345441489) (lf 3195235)))) (node (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (lf 24741763391493) (lf 35738356244535) (lf 15772442787)) (node (node (lf 1812111379) (lf 1753174) (lf 1812111379) (lf 1812111379)) (lf 468400752277356552) (lf 125907840344261) (lf 13429720636300764741676)) (node (lf 396334361072533512) (lf 7449600047) (lf 123159329734800) (lf 16577650871)) (node (lf 14966595743) (lf 9002857885867424645268) (lf 6510321755) (lf 3326235))) (node (node (node (lf 84122371432581) (lf 102265856147496) (lf 84122371432581) (lf 84122371432581)) (lf 99517413531813) (lf 96114251527134608856825886) (lf 4353927054535982596166)) (node (lf 29139004497941) (lf 32438747504683) (lf 57729259970569) (lf 131407344877742)) (node (lf 1269787) (lf 35737416622121) (lf 50583038361620) (lf 999516)) (node (lf 53328528777241) (lf 135801968320663) (lf 121510666272924) (lf 3211569))) (node (node (node (lf 95118293082253) (lf 102266661453876) (lf 95118293082253) (lf 95118293082253)) (lf 56627600613411) (lf 140200551866527) (lf 7047274569)) (node (lf 702645114753925252) (lf 1053944579064422562) (lf 181426532859980) (lf 2007267)) (node (lf 981886983952621714) (lf 1466419) (lf 729175) (lf 9445881518900173848766)) (node (lf 88521223381137) (lf 106115288604825) (lf 1008928926708973726) (lf 3195211))) (node (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (lf 819750800968704162) (lf 141300197728441) (lf 7315742819)) (node (lf 118208171548823) (lf 130303739076749) (lf 14832738501) (lf 2023543)) (node (lf 8117288054694580748428) (lf 12282388627) (lf 123709622509721) (lf 3227913)) (node (lf 3615787041520735256611) (lf 9224227824150619963546) (lf 9445746397716005126304) (lf 3285391))))) (node (node (node (node (node (lf 141839281831940) (lf 85772107743256) (lf 141839281831940) (lf 141839281831940)) (lf 12013854883) (lf 106115557187741) (lf 7181475939)) (node (node (lf 9731940489) (lf 125357211287616) (lf 9731940489) (lf 9731940489)) (lf 1384489) (lf 9445602264933595545760) (lf 15906726059)) (node (lf 118209782210711) (lf 8707709974640019669132) (lf 15906480269) (lf 8523800679)) (node (lf 2214846491) (lf 3557179412) (lf 123159866572952) (lf 3211535))) (node (node (node (lf 11074183301) (lf 102265050841116) (lf 11074183301) (lf 11074183301)) (lf 29140078338053) (lf 35738356211743) (lf 486445941139456068)) (node (node (lf 10403094675) (lf 1867876) (lf 10403094675) (lf 10403094675)) (lf 128104984289447) (lf 56630687899719) (lf 130307833036972)) (node (lf 88520954929289) (lf 16040468655) (lf 5839151123) (lf 1007675)) (node (lf 14966579351) (lf 34638307581975) (lf 6510321693) (lf 3309861))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130181) (lf 106115691405471) (lf 131407143297191)) (node (lf 29139004465157) (lf 10994736881380318609451) (lf 3837319128084159954952) (lf 974931)) (node (lf 87421711769747) (lf 11215841098488869093392) (lf 4353854988144777773078) (lf 572024230805094494)) (node (lf 53330676293657) (lf 9076653869361651826838) (lf 69825498701911) (lf 3309887))) (node (node (node (lf 918828891648401540) (lf 1474612) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540203047) (lf 1581121) (lf 57731139051561)) (node (lf 47830433718291) (lf 216197523944275980) (lf 1679437) (lf 2023635)) (node (lf 414348759850450956) (lf 3959873587) (lf 6510288969) (lf 17248813248)) (node (lf 123708011454621) (lf 549473243359494186) (lf 436900846807679008) (lf 3178833)))) (node (node (node (node (lf 10872832132) (lf 102264782405656) (lf 10872832132) (lf 10872832132)) (lf 24741763391523) (lf 106115557138605) (lf 7181459491)) (node (node (lf 11879456905) (lf 117661166649416) (lf 11879456905) (lf 11879456905)) (lf 57727649128487) (lf 1613893) (lf 1941613)) (node (lf 1253401) (lf 3288719399) (lf 1513254010118275088) (lf 7986798647)) (node (lf 2080595991) (lf 103915996881045) (lf 14967087323) (lf 3326223))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 88255274414894044026257412) (lf 34638576148527) (lf 9003074085041039229124)) (node (node (lf 7748434236364146507923) (lf 2080894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6789194545579406164104) (lf 127008023060679) (lf 69826438324271)) (node (lf 119309428072601) (lf 12819226791) (lf 6241804357) (lf 17114816731)) (node (lf 18144022470681) (lf 531454995955236886) (lf 6241755165) (lf 3260711))) (node (node (node (lf 756688309946753156) (lf 109962706092076) (lf 756688309946753156) (lf 756688309946753156)) (lf 125906229436549) (lf 140200686117047) (lf 9076843046387410583718)) (node (lf 86321931657363) (lf 129204361732267) (lf 119310502109321) (lf 1007667)) (node (lf 120407060603027) (lf 106114751783081) (lf 8191327264458147414166) (lf 141304358887615)) (node (lf 87046201075363972919787536) (lf 101717107974297) (lf 12913288357932669026334) (lf 3293509))) (node (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 100616656707747) (lf 35738289045536) (lf 128108608430249)) (node (lf 10256632915856673923090) (lf 97318390292645) (lf 6241755205) (lf 2056371)) (node (lf 121506572230805) (lf 3959840787) (lf 5973286937) (lf 3227907)) (node (lf 123708011454609) (lf 4501284809600976371738) (lf 123710025179297) (lf 3277151)))) (node (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 864795044787617948) (lf 15369789603)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 468400752277372964) (lf 6778626117) (lf 7315693645)) (node (lf 396334361072549908) (lf 7449468971) (lf 123709085556881) (lf 17114783927)) (node (lf 6375858207) (lf 9002857885867424759956) (lf 14967070875) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 94569274638376) (lf 40134926082057) (lf 40134926082057)) (lf 99517413499043) (lf 69823216705567) (lf 9003074083391570215076)) (node (lf 29139004465171) (lf 8560118009301034123400) (lf 1646665) (lf 140203773485287)) (node (lf 7969822186296669536392) (lf 1450033) (lf 50583441129540) (lf 8255283293)) (node (lf 53330676293663) (lf 105015642841255) (lf 123709890863261) (lf 3309867))) (node (node (node (lf 9887797112474236461060) (lf 1409068) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1368103) (lf 105015911309471) (lf 7047274597)) (node (lf 99516339658901) (lf 102816082649251) (lf 8560226109437932765320) (lf 549504032302579762)) (node (lf 120409073868947) (lf 106114751733905) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (lf 106113677910169) (lf 106115288703145) (lf 123710025162911) (lf 3260743))) (node (node (node (lf 1187857) (lf 1490998) (lf 1187857) (lf 1187857)) (lf 127005875314855) (lf 106115691389105) (lf 128108541313192)) (node (lf 100615582834835) (lf 130303739125925) (lf 14832771277) (lf 9224480056518695862450)) (node (lf 121506572181645) (lf 12148170899) (lf 6510288921) (lf 3293443)) (node (lf 6644080675) (lf 7010609527555859234970) (lf 9445746397716005191888) (lf 3178861)))) (node (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 35738356244527) (lf 1876069)) (node (node (lf 5570207763) (lf 139652339056726) (lf 5570207763) (lf 5570207763)) (lf 97318121824421) (lf 125907571875973) (lf 130307900350637)) (node (lf 88520954929301) (lf 4058562945784431853606) (lf 1728595) (lf 2056315)) (node (lf 10671579287) (lf 1499191) (lf 761947) (lf 3178785))) (node (node (node (lf 92918464454789) (lf 105564391079976) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552453) (lf 96114251527134608588390430) (lf 4353927054535982596134)) (node (lf 1946361877) (lf 32438613270563) (lf 3837319128084159971396) (lf 139654017663150)) (node (lf 32437673631771) (lf 35737416605737) (lf 50583441014804) (lf 8188166236)) (node (lf 35736342732817) (lf 7010591510958326464662) (lf 123160135041180) (lf 3309873))) (node (node (node (lf 112710479126669) (lf 105565196386356) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 140200551833775) (lf 7047274537)) (node (lf 810731505810817156) (lf 1417261) (lf 1794253) (lf 2007251)) (node (lf 1286173) (lf 3691421747) (lf 5973401625) (lf 9408965512754617893054)) (node (lf 106113677893785) (lf 864792845495992488) (lf 1144036915530088606) (lf 3244363))) (node (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 1035923583082487970) (lf 141300197728433) (lf 7315742763)) (node (lf 118209782161559) (lf 6936768500368374268044) (lf 15906480325) (lf 1040503)) (node (lf 8117414157133615939732) (lf 12550824099) (lf 119311441666201) (lf 3326217)) (node (lf 11208532131) (lf 9224218816401005428890) (lf 9445746397715736690848) (lf 3309935))))) (node (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 15235113123) (lf 103916399665325) (lf 6778806307)) (node (node (lf 11879456909) (lf 126456722931776) (lf 11879456909) (lf 11879456909)) (lf 26940786663461) (lf 9445602264933595480224) (lf 16846282987)) (node (lf 819742003801809042) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 8523800663)) (node (lf 2214846487) (lf 29140413874196) (lf 6376104027) (lf 3244303))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 69823350956087) (lf 486445941139456036)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 101716168335497) (lf 179226167279687) (lf 130307430383788)) (node (lf 119307817394327) (lf 11745452199) (lf 14698602707) (lf 8523833451)) (node (lf 14966841503) (lf 279253416822489110) (lf 6510321741) (lf 3162407))) (node (node (node (lf 110511187435657) (lf 98967589650476) (lf 110511187435657) (lf 110511187435657)) (lf 99517413499013) (lf 140200686117051) (lf 9076870068535266394310)) (node (lf 1946329093) (lf 10994736881380318601250) (lf 110514274869385) (lf 974899)) (node (lf 102815008792731) (lf 11215908654132681342992) (lf 4353827965996922093590) (lf 572024230805094462)) (node (lf 53330676293649) (lf 9076653868811560468630) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 253969) (lf 139650057355316) (lf 253969) (lf 253969)) (lf 10847144912193109426215) (lf 35738356162593) (lf 7047028777)) (node (lf 30238650343447) (lf 486415151055323172) (lf 5436448837) (lf 2023603)) (node (lf 88521223397517) (lf 3691405347) (lf 794713) (lf 3162371)) (node (lf 106113677861009) (lf 549473243359494170) (lf 436899747296051232) (lf 3211601)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 29139809902627) (lf 106115557138589) (lf 13060772241828668530722)) (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (lf 26940786647049) (lf 5167980613) (lf 7315742821)) (node (lf 18143619768341) (lf 4228259887) (lf 1513262256791060496) (lf 7986667575)) (node (lf 4228112411) (lf 134702322458773) (lf 14832853203) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 34638576148511) (lf 9003074085041039229092)) (node (lf 1220629) (lf 8560118009301034123428) (lf 14362935495) (lf 69826438291503)) (node (lf 6789122479188201341064) (lf 16040452263) (lf 6241804309) (lf 17114816699)) (node (lf 35736342749213) (lf 531458844581478422) (lf 761885) (lf 3309863))) (node (node (node (lf 900803498022609028) (lf 123156845821996) (lf 900803498022609028) (lf 900803498022609028)) (lf 8412490009117514285188) (lf 140200686117039) (lf 9076870068535266164902)) (node (lf 99516071190675) (lf 102815948431523) (lf 128107668971721) (lf 811091)) (node (lf 120409073885339) (lf 106114751766697) (lf 9076798002144061571222) (lf 141304358756543)) (node (lf 88521357631641) (lf 106115288719529) (lf 123710025195735) (lf 3342661))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 127004935774371) (lf 4362469408) (lf 128108474212521)) (node (lf 10256777031044749778962) (lf 97318390292621) (lf 7315497029) (lf 1859795)) (node (lf 121506572230797) (lf 12282405043) (lf 729113) (lf 3252619)) (node (lf 1335331) (lf 103916399583387) (lf 141302345490641) (lf 3318163)))) (node (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 851282596235411612) (lf 15772475619)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 468396903785332744) (lf 6778560517) (lf 7315693613)) (node (lf 396330512580509704) (lf 4228243495) (lf 123709085524113) (lf 16577781975)) (node (lf 10805829783) (lf 9002839869819446395028) (lf 1810525) (lf 3244315))) (node (node (node (lf 9740205143287027277828) (lf 98967321215016) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905692565667) (lf 69823216672815) (lf 9003074085041038983332)) (node (lf 1946329107) (lf 8560118009301034107016) (lf 40136939708425) (lf 140203773452463)) (node (lf 7969822190145161576584) (lf 26941189365801) (lf 50583441129492) (lf 8188166236)) (node (lf 18143888220177) (lf 100617327796375) (lf 123160135155916) (lf 3326251))) (node (node (node (lf 86321394720901) (lf 139649520484396) (lf 86321394720901) (lf 86321394720901)) (lf 25841275035683) (lf 140200551866551) (lf 57731273498697)) (node (lf 99516071190661) (lf 1053937981860438178) (lf 8560262138234951729288) (lf 2023669)) (node (lf 981871590655615122) (lf 797232803100295312) (lf 1777753) (lf 9445881521099733975230)) (node (lf 123705863954585) (lf 106115288703129) (lf 140202833862815) (lf 3342663))) (node (node (node (lf 2214731789) (lf 139650191573046) (lf 2214731789) (lf 2214731789)) (lf 127005875298467) (lf 141300197744825) (lf 1925227)) (node (lf 118207768879251) (lf 130303739125901) (lf 15906513101) (lf 16443547829)) (node (lf 121508719730837) (lf 12550856883) (lf 5973286937) (lf 3326211)) (node (lf 2886000675) (lf 9224227824150620029098) (lf 8302034753247350751392) (lf 3309933)))) (node (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 35738356244511) (lf 59930162520133)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 92919941079177) (lf 112163609419908) (lf 130307497500845)) (node (lf 84122774184073) (lf 11879702699) (lf 712787) (lf 1040507)) (node (lf 12819095707) (lf 34638307680295) (lf 6241869853) (lf 3211553))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 125905692598437) (lf 96114251522628260181950494) (lf 4353900032388126785574)) (node (lf 29138736029701) (lf 32438747488291) (lf 3837283095438648967176) (lf 139654017630382)) (node (lf 32437539397651) (lf 26941055115281) (lf 1761367) (lf 884828)) (node (lf 53330676293661) (lf 9076653869361651925158) (lf 1826911) (lf 3162431))) (node (node (node (lf 95118293049477) (lf 109963242962996) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 140200551833759) (lf 57731273269289)) (node (lf 810733704834072708) (lf 59926672416811) (lf 1925325) (lf 2007219)) (node (lf 51129505521691) (lf 3959857203) (lf 5973401673) (lf 141304358772929)) (node (lf 123705863938201) (lf 833265998702641304) (lf 1843297) (lf 3260747))) (node (node (node (lf 3288604689) (lf 126456320278586) (lf 3288604689) (lf 3288604689)) (lf 1035927981128999074) (lf 141300197695665) (lf 7449960547)) (node (lf 100615985488019) (lf 8707709976289488486564) (lf 13758931085) (lf 974951)) (node (lf 8117414157133615939724) (lf 12550824083) (lf 123709622395033) (lf 3178765)) (node (lf 11476967587) (lf 9224227823600260169882) (lf 9445746396616225063072) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22be45286551151 0x98431e86d10751 0x8c4120800c9163 0x10440f284869167) (w 0x78c0e98072916b 0x22e639684e2916f 0xfc418148bb8e56 0x20043dc48bd8816)) (q (w 0x1ee603583450f06 0x1c9439c48bf80fe 0x143bc87769183 0x1db43ff87dc9187) (w 0xe12462c00509b6 0xd7c1c148c786ba 0x1dbe3b7876c9193 0x200c3c248cb800a))) (q (q (w 0x2336002806b0ed6 0x58c029813f027a 0x2c127405382ca 0x874313413f800e) (w 0x93e0df846a82cb 0xb6a467c1c508d5 0x2346183830303fe 0xe0a469c35f0709)) (q (w 0x1c3445848d58442 0x235e24685389163 0x1cf246cc2610751 0x7b403948db8d1a) (w 0x80c14148dd83b2 0x2386113838291bf 0x178a471c2190705 0x1de43c648e58b52)))) (q (q (q (w 0x1e363eb877980d6 0xeb2473c05b060d 0x23a6386863d0da2 0x14da475c4090731) (w 0x23b62ad851f0b5e 0x2232477c5af0e75 0x16cc27145638ac6 0x98431e48f18b6a)) (q (w 0x23d62df874491e7 0x23de0ce80a9020d 0x23e61ba83730019 0x23ee308866b0c91) (w 0x1f6a47ec13b07cd 0x136c3c288ff9006 0x6840ab490180d6 0x241637886329207))) (q (q (w 0x4da3d6c7fb0f59 0x1eca483c57f03d6 0x1ec23d9c7990ff6 0x19bc15847b19006) (w 0xd3c4444909847e 0xf54156490b90aa 0xe52486c34f0476 0x24461ba890f819e)) (q (w 0x153a3cac8030f29 0x147c29c49138e26 0xdcc1c949158ab6 0x246622383f8922f) (w 0x1ca48dc2310725 0x11241de491d869a 0x24860cc8072923f 0xde41de49238646))))) (q (q (q (q (w 0x1b9c1e2492584da 0x247e48f8449124f 0x1114039492984e2 0x24b61ae83a89257) (w 0xd741c3492f8e06 0x9b41bc83c29263 0x24d637083f89267 0x19143ae49378782)) (q (w 0x24ee392873a9273 0x24f638f86970e71 0xffa031c0630601 0x1fec3ea43018e5e) (w 0x24fe13a82b28fab 0x250638a845f0781 0x1ca4a1c2350731 0xdf400649458652))) (q (q (w 0xb3c17f494786fe 0x252e13880729293 0x179a4a6c4410781 0x1144039494f8b46) (w 0x1a5c39f4951889e 0x255622b83c092a7 0x25121a4c34900e5 0xfe41fe89458332)) (q (w 0x25662e2874892af 0xff2495c4431255 0x1bac2a7495b859e 0x257e0a3807292bb) (w 0x1d5a445c4311115 0x1d824b0c5d30e26 0x116c03949638e5e 0x1a041f6496588b2)))) (q (q (q (w 0x25a638a83c092cf 0xfda4b5c243072d 0x101c1fc496d88a6 0x25c63ed84da92df) (w 0x18ba4b9c2cf07e9 0x1c6c1e049758c2a 0x25e6165895e92ef 0xfe24b6c2cb12d9)) (q (w 0x1cc4bdc14708aa 0x1754039497d92da 0x2606366873a92ff 0x260e38484310755) (w 0x1b7c36c805b12f9 0x1b1c3668748930b 0x262639483e4930f 0x262e1c286d30a71))) (q (q (w 0x12f24c6c0c30ada 0x15124c7c4c100fa 0x19fc31249918a3e 0xd7c1c449938cf2) (w 0x265e38f8738932b 0x2666259866d095d 0x189a4cdc8030ed5 0x12b42a8499d8c06)) (q (w 0x1f6426d499f81fa 0x20043e447698ed2 0x1ca4d0c4990fb2 0x11aa4d1c08f064a) (w 0x3e403949a58356 0x173c293854a934f 0x92c11b800c8b9f 0x26ae04780729353)))))) (q (q (q (q (q (w 0x1f0a4d6c2450565 0x10fc3e1c7890ff6 0xdc41c949af80d6 0x1bdc1eb89b18802) (w 0xd541ed84889367 0x164c0ab49b583ce 0x11041fc49b7814a 0x30c1c549b986ee)) (q (w 0x1ccc0ce81569377 0xa524dec3f707ea 0x1ce24dfc65904c2 0xe6a4e0c6270d92) (w 0x23621c8c3910dbe 0x19a4326439b8e1a 0x23663088717095a 0x127a4e1c0fd0785))) (q (q (w 0x18bc31984fd003e 0x238a00fc2450566 0xb4c18249c586be 0xd42bb8116938f) (w 0x272e0ce815a9393 0x273612e842d0751 0x1f7a4e7c061060d 0xa6a3b9c4db0ee6)) (q (w 0x9b41df47df8436 0x49609282ac93a3 0xc1409d82b907d5 0x2756061853893a7) (w 0xf024ebc0610305 0x60a4ecc0fd07a6 0xd408d49db83ba 0xf024efc56d13bb)))) (q (q (q (w 0x124429e49e181fa 0x1b3c29c49e38aca 0x16944f149e58c52 0x2a44e549e78192) (w 0x27a612a82949397 0x18924f5c0fd0aa1 0x1f7426d49ed8c06 0x27be38188768fbb)) (q (w 0xe624f8c1030785 0xf541c949f38492 0x147c29b49f58486 0x6fe0df846e93ef) (w 0x56a4fcc275077d 0xcf423749fb8342 0x1e163c2806a93fb 0x1ca4ffc40d0725))) (q (q (w 0x280e1a98a018696 0xfd2502c4a50c7d 0xeaa503c445028e 0xa62504c0e90e1e) (w 0x1b4c29b4a0b84aa 0x18d21c3c387141b 0x14f439b848d0d1a 0x27b624889ec941f)) (q (w 0x24c2508c2550785 0x38c4664a138442 0xd741c14a1581ce 0x27d637b89f4942f) (w 0x283c50cc6cb0a6d 0x286e0168a0a941f 0xe4a50ec5a30a6d 0x124429c4a1f8812))))) (q (q (q (q (w 0x1cf2510c51f0ab2 0x3340064a238d9a 0x46a513c0d3144b 0x103c1c84a298186) (w 0x1c8c39088c49457 0x28be39889b8945b 0xf0414f86d7072d 0xcb44904a31877a)) (q (w 0x130a490c3c30782 0xd741d6450b8a16 0xdc420383989467 0x28de3f184da946b) (w 0x1cea51cc3d50721 0x28f63928a3b8b52 0x32451fca0d0709 0x24a61e789289483))) (q (q (w 0x45a3bdc7ff0ef5 0x3842a34a4381c6 0x1f2e3ff87ca948b 0x291e40087670009) (w 0x2614524c1db0305 0x292e36c86df12fa 0x1d22524c05b1491 0x52c0be4a4d8e3e)) (q (w 0x29461678208949f 0x294e11782cf05f9 0xe1252ac68905ad 0x30c51f4a579302) (w 0x1c7c39d4a3f8ade 0x296e363838494b3 0x16e2021c0431359 0xa5a2dcc5bd09ba)))) (q (q (q (w 0x260447145bd805a 0x29764c08382935b 0x9ce13986b70c91 0x229252fc4e10b6d) (w 0x147c2a34a618d2e 0x29762cb8a5c94c7 0x18c631b86db0c61 0x1cec31bc6cb0a69)) (q (w 0x1a6405c8a2c94cb 0x89439d873f14ae 0x28b62cb8a5d0426 0x1d6252ec0c90709) (w 0x2523acc75b0dc2 0x25443ab475b808a 0x29a607e813694cf 0x29ae22e845f00e5))) (q (q (w 0x1a1c1df82750d75 0x1c543ac87570dda 0x24761aa891c8d0f 0x299a536c219142d) (w 0x17f427a85171176 0x29be3af87130ba6 0x29c6225844900e5 0x163e2c7858d0a95)) (q (w 0x1d1a539c1a300e5 0x281a53ac4190d52 0x29644564a07880a 0x29e601280de94ef) (w 0x29ee0ee81eb0b71 0x252a53ec271077d 0x252e1e083bf01f2 0x153a53fc59714b1))))))) (q (q (q (q (q (q (w 0x14c43144a8181ee 0x188c1c14a838d9e 0x159c1ae873f14ca 0x5bc4a383fc950b) (w 0x1cc42714a8780be 0x147c2ad85349513 0x2a36256854a9517 0x174c2bc895d0ead)) (q (w 0xd4c4af495d8e26 0xb4c45a83fb0696 0x2352547c411088e 0xf6c2454a9186ba) (w 0x29be2bc8a6e9527 0x290254ac0c9118d 0x23c44124a978ab6 0x2a6e22384869533))) (q (q (w 0x16c2dd4a9d8806 0x5e254fc0950a06 0x1c0c4374aa180b6 0x164c1fc4aa38e02) (w 0x17c4a345918b22 0x2a962c9859102f2 0x5e4553c9790605 0x16e455285b70a06)) (q (w 0x21a4542887c9553 0xd741cd4a8590f6 0x21a441d887f1557 0x14042db487f9276) (w 0x16e45528aa9155b 0x344a389729553 0x2aa4066816d01a6 0x15bc40a49738b72)))) (q (q (q (w 0x1bf44f74aaf8ace 0x2ac6105893093df 0x82c36588db060d 0x2bc0ba83870a6e) (w 0x1bb41fa41758b2e 0x1cc16583fb87f6 0x1044554816903a2 0x18c443e41698b72)) (q (w 0x123439b868d0c46 0x14dc29e820b0d96 0x203443480c31262 0x165c49d817502d2) (w 0x236e2dc8411155e 0x1202559c20b070d 0x2ad60f0804907be 0x16e40ba85671141))) (q (q (w 0x13d42db859302f2 0xd4c023805b012a 0x2ade2dc841114f6 0x24ac55cc93b1101) (w 0x2af655b85971577 0x2ae255fc5410c7d 0x29ec4b98ac18b2e 0x2af455b85b90822)) (q (w 0x1fec3c44ac39112 0x10ec3e1806a8f13 0xbbc51381788f87 0x2b160a383fb059e) (w 0x24ec2dc80731102 0x2b140394ac78b2e 0x2b0c1a58ac69593 0x16e42088abd156e))))) (q (q (q (q (w 0x28b442a888914f6 0x140445e88d0956f 0x5e42c985b709be 0x7841a9805b02ea) (w 0x2af62dc841100de 0x2aee55785971576 0x2542c984f50b6d 0x16c55a817502f2)) (q (w 0x2abc1c081e106a6 0x2a1255ac5b90822 0xf7c46d8aa90cde 0x10441c0848102ea) (w 0x165c557893b0b72 0x229246dcabb156a 0x14f436587370c46 0x2bc31a83870a6e))) (q (q (w 0x1b7c4a38179004e 0xbb417882ef0de2 0x1cc0a383fb07f2 0x1214440896392c6) (w 0x236c1a7834b07be 0x24ec2dc84110702 0x2aec55a8597155e 0x24ec0b4888091b7)) (q (w 0x2aec55a8abb0b2e 0x28042dc88db02e6 0x2aec55a88db03a2 0x268426d48db8b72) (w 0x2adc46d88549343 0x37a46dca2d1112 0x11dc48381390146 0x16c02c858d0bfa)))) (q (q (q (w 0x145c0238095153e 0xe04495857f14f6 0x1c5c256855288ef 0x11de23b8ac09403) (w 0xfec346816f0605 0x23c438f82d30e6e 0x154a542c597115a 0x2a122a6c54d0dca)) (q (w 0x11dc45a84110ebe 0x290441844779582 0xd7452e88308aa7 0x11dc554c875116b) (w 0x954354864a88ef 0xea430b871f0e8e 0x24ec54c887f1106 0x1324268835d0b2e))) (q (q (w 0x69c0d185fd120e 0x24ac039895110ea 0x29ec20c847908ea 0x17542a644c98afe) (w 0x29ec56444d181f6 0xd4c0ae84c90822 0x2b0423b834f0696 0x29bc4f744779552)) (q (w 0x11de53d84771546 0x2152264c75f1535 0x12454f447788ee 0x8f417e487f8a2e) (w 0xfec1fb816f128e 0x24ac47882d30e62 0x16cc0f2887f0822 0x241e2b7881890ff)))))) (q (q (q (q (q (w 0x21fe2cb887f1571 0xe1c38f80c31035 0xbf4346820b0e6e 0x5d40bc83f1117a) (w 0x24ac02d89070b2e 0x118a483c41103ca 0x2ae2537c06f00da 0x122c240875f120e)) (q (w 0x165c1c0887f07be 0x23c243fc41103ca 0x24ac0a383fb05a6 0xd4c1a5841100e6) (w 0x21fe43f8ac1120f 0x2a6e2b78a5d1009 0x154c2b7880b06ba 0x11dc42a859710fe))) (q (q (w 0x11de516888911b6 0x21fe02d88bd02f1 0x5e4183814b1351 0x1e0c400879c91b7) (w 0x1cc08080ac9553 0x2af44954101801a 0x341678302956b 0x52c54f803b0a02)) (q (w 0x16c2db817909ea 0x29ec55a8973154a 0x25ce2dc841102ea 0x223a55bc25903f5) (w 0x25cc55ec56b0ace 0x324b9c88908ee 0x294c28089cf047a 0x5e41ef85b70296)))) (q (q (q (w 0x78402d8481154a 0x5d41c08ab502d2 0x22244b985b90822 0x2b224b9c477157a) (w 0xd2c2dc8411156a 0x2a9655e8a7b06a6 0x1cc0e889630909 0xd4c1a58411157a)) (q (w 0xd3c5528abb07be 0x16e42cb838112e6 0x1aa4b1c4771112 0x258c56049739552) (w 0x7840b9816892c7 0x28b44b1885482e7 0x2a1e2058a8692c7 0x229a552ca830a69))) (q (q (w 0x14d424888f10d3a 0x1a3439b86cb0e3e 0x21fc4954aa98b2e 0x2a1c181487f8806) (w 0x2ad647882d30e62 0x29ec554887f1509 0x29ec264840302ea 0x24ac56244c98806)) (q (w 0xd2c2018a7b00e6 0x2312264c4c906a6 0x87c10785230a42 0x20c243fc3870a6e) (w 0x22042cb8a410992 0x22244b185971276 0x224a264c4771126 0x132623b84c90ad6))))) (q (q (q (q (w 0x203a542c0c914ad 0x203e2648597147e 0x1cc4554875f151d 0x15ac20888f1156a) (w 0x2acc17e4a8f920e 0x23c41698731150e 0x20442b780c3120e 0x241e2088597151e)) (q (w 0x16c0b7805f0201 0xc1c36f82cd05a2 0xd3c507817505fe 0x21f4346883b0c26) (w 0x124439b887910fe 0x1474365851f091e 0xe1c29b853d0416 0x203454c80c30cee))) (q (q (w 0x5742cb856b1276 0x28fc40841018822 0x4062cb89070202 0x4041ae8a9b0aa5) (w 0x132423b8963101e 0x28fc40541018b2e 0x4062cb84c90202 0xfda0b7c15707f1)) (q (w 0x40442a41758dce 0x5d43aa4101945a 0x5d639886830d0a 0x11de183801d153d) (w 0x942247c2cf0019 0x13d40b488db08ee 0x140418189cf03fe 0x5cc20885b70a06)))) (q (q (q (w 0x5a4057838682d3 0x12041e783d1155e 0xe044e7820b02e6 0x16442db85010b2e) (w 0x5a6208844106ee 0xe1c0b9c2211149 0x5e417680af0c6a 0x51c50386e90db2)) (q (w 0x1cc4be856703a2 0xd2c1a988a11086 0x13ec2cb8169069e 0x16442db85030a02) (w 0x5a6208844106ee 0x2062128c0c3070d 0xbb624083d1147e 0x2ae223bc04714e1))) (q (q (w 0x2224080859702d2 0x201c110881682d3 0x1cc416983f68993 0x203a40bc377101f) (w 0x4e2407c3770816 0x165c49d48798096 0x21fc220888090ff 0x236e4e5813290ff)) (q (w 0x24ec440881711e1 0x23c6208859710fe 0x2222483c0fd0a99 0x5a6080816911e2) (w 0x5a42cb8a85104d 0x1d7c5428832904f 0xc0c16588dd090e 0x16442dd85010a06)))))))) (q (q (q (q (q (q (q (w 0x16e42cb840306ee 0x2a14412487f90fe 0x165c43f88f19276 0x9462b7825090ff) (w 0x21fa4b1c5970e75 0x140c181487f94fe 0x2406f49cb8a02 0x54438c827d0266)) (q (w 0x24dc1e083bd0be2 0xf442018377090a 0x29c40398ac101f2 0xd3c1a58a7b06a6) (w 0x37e1c085b910fe 0x15bc2fe897f1025 0x154a0a8c5570ab6 0x13d40a885538b2e))) (q (q (w 0x29c41bb85910b76 0xd2c1a980df0806 0xf020a8c5b910fe 0x204a49bc71b020a) (w 0x1ca4bfc55b0ade 0x24dc4bf4a0783b2 0x54423f80730aa6 0xd4c5388377140e)) (q (w 0x21fc06f85b90696 0x165c0b4882711e2 0x37e51688550202 0x102c0bf83f105f9) (w 0x5460578ab08203 0x102c02d8a490202 0x1f6c40187f882d3 0x1d2223fc4db0d62)))) (q (q (q (w 0x1dbc3cb45538b7e 0x32c2dcc143000a 0xe0c0f9809f031a 0xeac1f283e711a6) (w 0x24ea3b7c72506ba 0x14ac05647db8b46 0x138c0a380cd01e6 0xb4c4a38073001a)) (q (w 0x273c02f82cb059e 0x14ae205830705fe 0x14aa413c73107ed 0x14ae205830700b6) (w 0x102c0bf897905f9 0xfdc0a78a8890ff 0xbdc478c94707f6 0x14ac43f897980be))) (q (q (w 0x281e43f80610816 0xc0c06680d3091d 0x123e205805b1492 0x283e2058aa702fd) (w 0x18402f82f311e1 0x102c295848f141e 0x14ae16783f6891f 0x334069800d128e)) (q (w 0x50c1f548f18816 0x136c2178681141f 0x1c942ce85ab0ede 0x1e5c3bb87c70fc6) (w 0x7d4002876d0ffe 0x2e4065835d0706 0x24ec29786d511a6 0x1c941ae8703070a))))) (q (q (q (q (w 0x52c39983f883eb 0x17c00684e3128e 0x273c18382cf05a6 0x252340c40b05fe) (w 0x374271801b09ee 0xbf40a7814b0d0a 0x102c43f818302fe 0x102c03089788edb)) (q (w 0x1dde2d78a848edf 0x1a6a3cbc939078d 0x136c3ec88010fea 0x1d9c40087a28fb3) (w 0x3723b3c0050456 0x60c0bf80250296 0x40602d81010fc7 0x1fd606185af14ad))) (q (q (w 0x1a06340876f0ed9 0xbcc271814f07e9 0x203c34087e300c2 0xf021fac3770816) (w 0x1c7c39b476d8206 0x24e6368862690ff 0x5fa4bcc0c30709 0x23c49149d393a6)) (q (w 0x168c2b383869247 0x24ac0b48874870f 0x1d862ef876082d3 0x2ae2516c8d31101) (w 0x12443154a7b8b46 0x2a1e4608880950b 0x23f40be4a8f8d1a 0xd7c39288d3015e)))) (q (q (q (w 0x23f40b4888091fb 0x222420880df0832 0x23f62d1873682d3 0x23c6478876f0305) (w 0x16c52481290129 0x24ec43f88829533 0x168c52c4a9b8b46 0x138c0a6800c953f)) (q (w 0xbfa164c2cd0592 0x138c00689a905a2 0x23c20a4c149028a 0x5fc27b814f1512) (w 0x60a166c05b1532 0x21d43b78a0702a2 0x198c4524151859a 0x123a3b7c843059b))) (q (q (w 0x7d4440415182a2 0xb2403941f582ba 0x98414b41498292 0x5440fa88748593) (w 0x104406f81690902 0x2a3c46841519112 0x5fc066815b09c2 0x112c538805b1492)) (q (w 0xf4424084410892 0x222420880df02a2 0x5a634682fe82a3 0x40620881011255) (w 0x123e54d88c110f5 0xbf2468c03d0559 0x52c1fd42db85b6 0x8f411782f3001a)))))) (q (q (q (q (q (w 0x12041ef86810fc6 0x104406f83810202 0x12080c1511112 0x23fc3f546818ed6) (w 0x4040fa476b89b6 0x1f8e06188d283eb 0x4040fa880b10d2 0x11041fa410182a2)) (q (w 0x54444480df0702 0x9406e41f58202 0x5fc0c18307014a 0x29c4247805b0d1a) (w 0xfd62088381089a 0x234c2d180c31029 0x168c176448f9276 0x10441fa848f10f6))) (q (q (w 0xfd60618a5a85db 0x37c176448f9032 0x7d408081511112 0x9427082da85db) (w 0x29406e815b0012 0x29c402d817f0306 0xb6e20884490896 0x206e44187e31035)) (q (w 0xd8c1b0821f1195 0x16c02f814890f7 0x60c0be89cf05fe 0x30c346820b0992) (w 0x234c39c8383015e 0x206c38f888106be 0xf3c17684870ebe 0x5440fa82db0902)))) (q (q (q (w 0x2224208838101be 0x1cbc3ae41018202 0x29020a8c7150293 0x1d7c45041f58b5e) (w 0x144cd878e85b7 0x13263c4806a85db 0x1e2628f80e90a89 0x206e38b84ad0c8d)) (q (w 0x4063bb81011061 0x220e3af85d30bf1 0x18f2478ca190e75 0x1d7c54e48ff8c06) (w 0x5b60b689b69337 0x237a4d4c32b14a9 0x115c0a848df864e 0x260e1b2898282a3))) (q (q (w 0x26724b6c37712d9 0x1c44139499d8caa 0x26de2b78a2884e7 0x26123c4c55d0f11) (w 0x156c4fb49858816 0x25f61bb897c940f 0x292a4a5c3d31295 0x1dc40024a298816)) (q (w 0x163ba80048ee3 0x1aa3bac78700d5 0x1e2c03547838f06 0x136e3f084da80d7) (w 0x1e9a307c7f30c1d 0x20043df47879002 0x1e0e40087828f17 0x25c2340c8030d01))))) (q (q (q (q (w 0x200c30747a79006 0x1efe3ff87d28c1f 0x1dc23d5c7ff0f55 0x1fbc3e647718ff6) (w 0x163f780048f9b 0x136a035c7ef00d5 0x1f1c3be44db8fde 0x1e063e387808efb)) (q (w 0x1e6a3c9c7c70f25 0x1f1c3d0479b8f8e 0x1ede3e387b68f43 0x25f23c4c70f0f11) (w 0x1a5411547c78816 0x291c46587a30fba 0x5560aa800c8fa7 0x192e32586e30c9d))) (q (q (w 0x340aa837f07f9 0xd741d541558e66 0x1f861be83fc8c9f 0x5562c9873302aa) (w 0x167c2d887210fb9 0xfea3f7c73f0e72 0x1fce4958073028e 0x24d23fdc6070da9)) (q (w 0xd4c3f947ff8dce 0x2462400c4030696 0xf404a48038e5e 0x25c639783f6926b) (w 0xfea4bec37708ae 0x232a525c14708aa 0xc0252ac36106c6 0x2042180c37708ae)))) (q (q (q (w 0x204a2b8c5750ae2 0x20422bbc55f0aee 0xc0a2b1c5770ac6 0xfc620183f108f2) (w 0x15de167882709c5 0x1c641fb82cf04f9 0xddc1de83c10dc2 0xd3c1ed84809027)) (q (w 0x280c07c881294b7 0xf4452d84810696 0x1a2a409c4410806 0x1fc2547c6b50c2e) (w 0x172c03f87f18ef2 0x11a439d818b0b0e 0x2a6638f8a4d08d6 0x42a54dc40b11cd))) (q (q (w 0x191a54ec19d0152 0xea2553c7110d6a 0x1b41ab4aa98e12 0x18bc27e849e955f) (w 0x1e342554ab18c66 0x96410682968f1b 0x2ad6249853c9567 0x1d5a55dc2591429)) (q (w 0x28243c484190b7e 0x2aee12e8aba957b 0x134a561c33d08d1 0x1bbc2a5404d809a) (w 0xe52562c4ad0c8e 0x60a563c37501a2 0x1bbc3234ac981b2 0xdcc11a83929597))))))) (q (q (q (q (q (q (w 0x2b3e2df85f8959b 0x15342a8874b1595 0x50c3d982c28e97 0x2b2e29185368f67) (w 0x2b46332849113c9 0x1964569c6030c7d 0x12a256ac70d04c2 0x256256bc7750f7e)) (q (w 0x124431449598e0e 0x2b6e19286ba95b3 0x9ec34181fd0c5d 0x2364323832f0d7a) (w 0x256256ec4ad0c22 0x1a0c35d4adf8e52 0x14343b487e495c3 0x10a4215877495c7))) (q (q (w 0x128c354864695cb 0x2b462b68ad095cf 0x122c242844b1405 0x1c4036835895d3) (w 0x126c334862c95d7 0x10d621a874895db 0x2bbe29085990a6d 0xe42578c4190901)) (q (w 0x2a0c36a4af3848e 0x2bd61b582110c0e 0x1d2257bc9730395 0x10d257cc1890316) (w 0x3c221ac7290326 0xbb628f852305da 0x2bee29085870a6d 0x1ca457c84350229)))) (q (q (q (w 0x2be63f585ca886b 0x2bf619d841d08d1 0x401780f1022d 0x13243e487910932) (w 0x107c2354aff8f06 0xcd414a4b018362 0x1c5c3348adc9607 0x1d2457d85ca95bb)) (q (w 0x2bee39484311412 0x1ea63d487eb04d2 0x13b629b84ed0a71 0x2c1601780190535) (w 0x1262583c4ef0a79 0x230c3e4836b0ff6 0x1b523fdca370ed2 0x139c29e496792ce))) (q (q (w 0xdbc1f044e989d2 0x178a584c3990722 0xf241ca45c38b86 0x182c31f4b0b86de) (w 0x2c3e01a8296961b 0x32588c4211585 0x2c560688b1381b2 0x2c5e14a80110531)) (q (w 0x2c6601881c10235 0xd8c10f88cb15c9 0x64408a4b1b86c2 0xdbc1e48392963b) (w 0x2c861088626963f 0x11ba591ca550fb9 0x1c044c84b25838a 0x2ca62bc8882964f))))) (q (q (q (q (w 0x2cae01881b70235 0xefa596c48d0c69 0x2cbe1b783c9089a 0x27c1f54b318e2a) (w 0x2cd621783aa9667 0x10d259bc1bb0229 0x7c414c44358dfa 0x2cee4658b398536)) (q (w 0xa6a59ec05f0055 0x15259fc02f0446 0xaf417382e509e6 0x185431a44f3841a) (w 0x2d0e0e087749683 0x2d1622683c90909 0xeaa5a3c7a30459 0xa5255dc3a91576))) (q (q (w 0x1f7a5a4c20d04b2 0x1f7e5a488cb005e 0x235a473c8e714e1 0x2c2431a88d7815e) (w 0x1844334862e9697 0x2c863038b20969b 0x21b257dc36515f5 0x2a8c4f788711652)) (q (w 0x44414b4b298e06 0x34068881e8223 0xe4c12682490472 0x2d3e1e4836f1616) (w 0x1c0c4f7875f10e1 0x28ac17c848096a3 0x2d4e58a882c85f3 0x2aec217842d1201)))) (q (q (q (w 0xf9a5aac031005e 0x2d540788191031a 0x245436986c50a46 0x1e4c3e484990a72) (w 0xbc2b78a370ed2 0x103c206881e831b 0x25a622689688f27 0x4625aac0350981)) (q (w 0xbe25abc1b301ce 0xbe602d83c914e2 0x2d6637e84210e8d 0x1f9401a850f0985) (w 0x107c3c18aff0f1a 0x1c0c37f83e50a72 0x2c6436386c50e02 0x13fc45c478d8ade))) (q (q (w 0x1b4c38a89d30dea 0x2d2c31a83e10a3a 0x341b986150726 0x92458480d101b2) (w 0x22b437b883110aa 0x104c42a44ff914a 0x2d6427f88b99062 0x19dc34986790d1e)) (q (w 0x11ba27fc68d0e4a 0x24044e9c3430382 0x13c42ce84ff1602 0x2bf439c873b0b5e) (w 0x1d1a27fc56f0e4a 0x1fea356c4330d5a 0x172c28f891501ca 0x45408d8749005e)))))) (q (q (q (q (q (w 0x24040e5843313be 0x1e842b784350dfa 0x3963d387eb146e 0x148c36a86030f51) (w 0x172e59f88cb06da 0x2cca3d4c5210a69 0x86c4618aff86da 0xa6c2e5869b05c2)) (q (w 0x45c03f8b390532 0x39403480310236 0x28dc37e856f086a 0x136c3fb87dd0f4e) (w 0x13fe27f88888d37 0x1bdc5a78afb10e9 0x2ce414c85cb114a 0x1a4018811b00fe))) (q (q (w 0x1bf421a80e50fd6 0x1d7c45687a70fba 0x172e232856f1142 0x17c3fbc8f90731) (w 0x22940c186f70492 0x60a57dc83110aa 0x27bc419885705f2 0x1ef41a349ef8dfa)) (q (w 0x2cce21887469613 0x2d3c456887516a2 0x2284452875f0dee 0x1a4c33c868f0f26) (w 0x27bc57a4b3f8e4a 0x228451b875f1186 0x2cc0608afb015e 0xfaa2e5c5cb015e)))) (q (q (q (w 0x230c09d836b057a 0x2bc05980c102fa 0x28dc3af88ad0d36 0x172c23288311142) (w 0x172e20788308277 0x13c42ce8b3f0276 0x230439d85af0b46 0xe6a09dc72509fe)) (q (w 0x1f8c43244ff86ca 0x2d2e1078680967f 0x279209dc13b167d 0x12025a7c4970446) (w 0x9244ff48e791ce 0x4ec40c49ff8dee 0x14e40c382ec8277 0x15bc24889c913be))) (q (q (w 0x4ee09d888096a3 0x2d6619d842908d1 0x24040d8842b08d5 0x1b4c2918a0e96b7) (w 0xfa4233811a941f 0x232c0a1802f160a 0x14e436a836b06da 0x1dd42648799141e)) (q (w 0xfaa3c6c56f0f1a 0x304465814306d6 0x1a3c3cc878d0166 0x1dd4264867b0cfa) (w 0x168c2d787251202 0x2bf458085ab0b3a 0x181c465478d93a6 0x1e3444447998fba))))) (q (q (q (q (w 0x277c0c6478d9182 0x6362b7811b022a 0x2cc06084f31195 0x1de40e58337031a) (w 0x28dc3d087810fba 0xaf41b688c289e7 0x45c1f483e7005e 0x6340c38189030a)) (q (w 0xf921f4ca370ade 0xdac15e83eb031e 0xfa405980c11196 0xafc0fd42bd8fba) (w 0x188c465825784ae 0x2d3c36986cf0a46 0x95a15fc5370a7a 0x232c1b582110c0e))) (q (q (w 0x95e15f80b30182 0x46c311807f0535 0x1cea15fc0310a7a 0x10f21f4c7250f1a) (w 0x1b541f686fd0e06 0x50c1b5860d0582 0x1ac3ca86810f8a 0x291c5a342c18f0a)) (q (w 0xfb6367863e86d7 0x21d43c6cb451159 0x2ca436a83650f43 0x1c0c43a47c58f1a) (w 0x27240c389de968f 0xd940738b3493bf 0x2aea5aec7a1166b 0x27325afc365085a)))) (q (q (q (w 0x1e345a349cd86ca 0x10f44b34b618dfa 0xdb429180e3013e 0x8b43d1878b148e) (w 0x22644a8895c887b 0x22a23c5c89f1122 0x2576449889b11b2 0x1e8413088ad0f16)) (q (w 0x10f45828915098a 0x384232856f0702 0xa6412a829b1672 0x1f3424c443d96c2) (w 0x8b417687a50a72 0x9a4355863a85db 0x1e443ea87ad094e 0x14e448a86cf01e2))) (q (q (w 0x15bc1768001160a 0xdb430486d48003 0x1e8c3c38a4704d2 0x13142968b05045a) (w 0xa6c59c856f0002 0x2d7c3d040018532 0x2d443e2422d8d5a 0x1b0c36286fd0e06)) (q (w 0x1e845af890085db 0xbb423280e516ba 0x1262072c56f169e 0x1e7c3e481cb13be) (w 0xbb63d38769031a 0xbc0e58187022d 0x1e9c3cf818d05da 0x6141f342ed8ade))))))))) (q (q (q (q (q (q (q (q (w 0x72c3698189030b 0x634176879f0a72 0x2ca2176c56f0f4e 0x27bc2558b4516aa) (w 0x1e1e3c987010dfe 0x2b442968b290ff5 0x15bc001821113ca 0x232c0188a428007)) (q (w 0x1e3400180e50f42 0x2d3c232869b0fba 0x168c2ce87930ade 0x1a5c34a868f0e4a) (w 0x10d45ae40039182 0x1f7412b890101cb 0x148436282bf0f26 0x1a5c001856f0a6e))) (q (q (w 0xe46086950d1e 0x232a12bc72511dd 0x1f743e8878715ea 0x304059856f0f4e) (w 0x168c2ce8533015e 0x1a5c34a868f0e4a 0xc641888294857f 0x230415f873a886b)) (q (w 0xe12b80030e4a 0xdb415fc5230da9 0x1e4c2b780e486db 0x1e143ca8a0e81cb) (w 0x1e4c232822d0582 0x50c1b283ea845b 0x1e7c35687950f42 0xbc08d81cb15ee)))) (q (q (q (w 0x1e4c2b78465045a 0x10f459980008397 0x45c08d808100fe 0x72c03480750062) (w 0x19e433d867d06da 0x2d8407283810fb2 0x232a000c56f0f26 0x45c170821b15fe)) (q (w 0x1fc0188b390536 0x15bc3ee818d05da 0x16742d580010d26 0x230423287250b46) (w 0x1c9439d800304ae 0x3963c98afa8003 0x2cea0c6c2bd09e5 0x1f740c68031067e))) (q (q (w 0x16742d580e50d26 0x95c23287250b46 0x1cec06080b3015e 0xfa446080030002) (w 0x45a000c7250276 0x6142354003805e 0x440c40e5883e 0x122c1a989508003)) (q (w 0x459f413b890a 0xf841c840019032 0x72e3028164830b 0x23c2000c0011101) (w 0xaf605e822d8b5e 0x22a437b82491699 0x1a34160c8a51126 0x199c32e87250e72))))) (q (q (q (q (w 0x168c39d42ed8cc6 0x34068818286db 0x1cac37a43e980ca 0x5f40a680ab09c6) (w 0x8e4006837501a2 0x1a345a68aed049a 0x1bdc2d788311182 0x2c4445687110c22)) (q (w 0x2294449873b1152 0x1974392888910aa 0x417686630cce 0x8e403a83e88157) (w 0x2d34576818d093a 0x12b42e7418d8c5a 0x226c27185790e2e 0x95c57d80af122a))) (q (q (w 0x1a7c24688fd1142 0xb04319868d0d3a 0x224c39282dd0492 0x229445486110dee) (w 0x1a4c2ce818c8583 0x1cec418868d0d32 0x1bdc39282570e72 0xdb442a88a50c22)) (q (w 0x1c9444988a90582 0x199c331865308ca 0x405588190cba 0xb7412b88b88003) (w 0x1a4c2ce8a368157 0x1ce439d87790d32 0x11bc0d881c115fa 0x22240558855067a)))) (q (q (q (w 0x16bc52c40ab8e4a 0x2ae0558000831b 0x2ac20782571061 0x18b2000c8190002) (w 0x168c51f40ab8dba 0x459f88188583 0x10b43ba40019102 0x6b40b142ed885e)) (q (w 0x19fc36a4163827a 0x10b62ae89f687d3 0x32217cb131045 0x1044423443d849a) (w 0x104441644f39042 0x2bc50e462d909e 0x4ee206813a8cff 0x28da34dc59d0e75))) (q (q (w 0xf9c33e81430f36 0x1b3c29a414387ca 0x1ab624886650c4a 0x592362c32f04f5) (w 0x2b9c3a241658d2e 0x121a383c7070a86 0x1bac2a547878822 0x1c843918a368f17)) (q (w 0xda4340478d8e6e 0xdec006479586ce 0x72a3cfc3790f37 0x9e44d341cb8d22) (w 0x29c4348c3bf0782 0x81413d47a187a2 0x1bc432386510cda 0xddc4a647ad8dce)))))) (q (q (q (q (q (w 0x1f3624684d28f8b 0x8ec1b884070725 0x1fee10182d68fab 0x24561bf814b07f1) (w 0x1fea295c37d0a55 0x1f4425347fb864e 0x6d4235494d8d02 0x10140ab4967884a)) (q (w 0x28e24efc3ff07ee 0x184432649ef8486 0x7841aa848a93ef 0x2b4646187ce941f) (w 0x18ea573c4a50c75 0x3842a64aed8d9e 0x18a401687cc95eb 0x2bee28f85428f9b))) (q (q (w 0x120a508c35b1421 0x103458f4aff9406 0x2ca63648736960b 0x1534379874f0781) (w 0x3b23a7c0fd13d6 0x6ec47249eb8132 0x6c01282b291cb 0x10a421589009667)) (q (w 0x2cfe057838a9677 0x18925a8c68f0fb9 0x29c457f4b559652 0x11ba57fc1e103a2) (w 0x24025aec343038e 0x11bc4b38423038e 0x161c23f4b5f88d2 0xea414383828b0f)))) (q (q (q (w 0x2d862cd87dc850f 0x2d8e39d873909e2 0x166c5b2c7230e75 0xd74143846896cf) (w 0x109c384892c850f 0x1e541d6470984c2 0x2cc060868096d3 0x23125b6c11716d7)) (q (w 0x1e125b7c68f0422 0x168c2f14b718f2a 0x12b43a54b738ad2 0x151c36983ac8e97) (w 0x1c340748561094a 0x41e0d281068ac3 0x23325bac289022d 0x1ce25bbc25d04b2))) (q (q (w 0x17925bcc7210d26 0x2a4a2f2c07d00f2 0x1b1440d4a9383ba 0x1925bdc61111b2) (w 0x1960be81790a06 0x2df60f081d100e5 0xe125bfc2171195 0x1b4446a4b81816a)) (q (w 0x12fc2af84aa91ab 0x1bcc48944bf898a 0xc3431e4b838786 0x15ac4c54b858622) (w 0x6543ba4b878922 0xc3c2f385e30106 0xf4c07c81369713 0x24fe1e9893e9717))))) (q (q (q (q (w 0x2e362b385a51481 0x2e3e35b844f0ea9 0x1ce23d0c7190f41 0x1a5c5c8c3830d9a) (w 0x2d425cac2271727 0x16c639c859f0b62 0x1b341b089811196 0xe2c1c180b5018a)) (q (w 0x260452a85b096a3 0x167c5b245b18d9a 0x1a5434787dd16cb 0xe1405a88cb0fde) (w 0x2d4410b82290b62 0x16c63888b8e816b 0x1fbe2d480bb14ad 0x29c403980f90789))) (q (q (w 0xf161ed8355069a 0x23823ccc6050f31 0x1b3c31248e186ba 0x1a3c39c4b8f8a72) (w 0x286439b4b978e42 0x2dd65ba83ac9733 0x2e6e42482191071 0x243e1ba83d7121d)) (q (w 0x245e37b8239122d 0xca6194832d0411 0x2e7650e86cb06d9 0x25ba1dec9270779) (w 0x8cc006492786e2 0xdec4f8496f848a 0x28ee38f8a3a93e3 0x10b25cfc3790019)))) (q (q (q (w 0x6c09b4ba18b5e 0x674084401b8266 0x7cc18588cc9747 0x7ce0e3846707ca) (w 0xf02185c049056d 0xe425d2c07301fe 0x29c45d24ba78826 0xccc5be4ba586f6)) (q (w 0x2df42404ba98902 0x103c5854bab880a 0x34068882e975b 0x2ec62048394975f) (w 0x250248dc3731235 0x1abc3a34bb381fe 0xb5a5dac7050852 0x1cc3f9819d145e))) (q (q (w 0x9b45d5834f06aa 0x10141e083bf04e2 0x2e8a517c3770882 0xfb42a34ba38152) (w 0x2ede05183c087db 0xad24e8c37913a1 0xefa5dcc2af003a 0x2eba5ddc27108ba)) (q (w 0x2812417c82f01b2 0x602502c6570c06 0x2b4a0c0c40b0296 0xd345be4ad38cae) (w 0xada5d7c483090a 0x152a01ec355007a 0x114c1df4bbd8de6 0x1ca229c37704e2))))))) (q (q (q (q (q (q (w 0x27da5dfca71126e 0x19bc02149f78cd6 0x1554265854e8087 0x2f0638d8ba28997) (w 0xefa468c23d11a1 0xc2a5e1c44106ee 0x1c644fb430b86aa 0x1b5c31749f784ea)) (q (w 0x2bb42a34bc58dc6 0x239e20888e695db 0x6761ff819d13bd 0x13fa2b0c2610ac1) (w 0xb4c1fe49df8836 0x35c1208396978f 0x1b5c3718ab09793 0x180c32b8ad89797))) (q (q (w 0x2f3616583f695b3 0x2dc6018802f16e1 0x325e7c20304f9 0x60c0be805f0296) (w 0x2a9a5e9c40b17a3 0x1cac5474aa78c2e 0x13ce3c984f2951f 0x2c9a3c9c71b13e1)) (q (w 0x1c545dd49f18ab6 0x195e32b89ec964f 0x1a6a468c35111a1 0x19a45bd469b8e46) (w 0x267e2be899e93db 0x15da00fc043003d 0x10143f9404386fa 0x1d2e388874a8aef)))) (q (q (q (w 0x2bb23f9c3cf145d 0x104457f4a2f8e16 0x142e2b9850a95db 0x1a9a17cc40d05f1) (w 0x267a2b9c6a309be 0xcc28546a38e36 0xf6c022812e8067 0x2ae37780aa8a17)) (q (w 0x1a9e398868507fd 0xeb24cfc40b07f1 0x2bfe1ae870d04c2 0xdf430c822f14a1) (w 0x261e4c3839a94a3 0xf024b9c9730391 0x83c4654b7b87a2 0x3545d84bbb843e))) (q (q (w 0x2f5632c81649763 0x29ca540c5291501 0x122c2428323011a 0x2f5e02b818294e7) (w 0xfe2342c685104d 0x1f82413c733029e 0x1ac3fe47e18e62 0x2f6e018811897b3)) (q (w 0xc6c3a24bdd8386 0x8e41cc4bdf8e92 0x2f8e113838a97c3 0x2e3a5f2c5a30a79) (w 0x2e3e33084910ad6 0xfea5f3c68d132d 0x111c4b84be98886 0x2fae0598aca92e3))))) (q (q (q (q (w 0x14da5f6c0c1169d 0x251c4ad4bef8186 0x256e205814f0e66 0x297a062c0c514a9) (w 0x10c45544a5f89be 0x2aa640084608863 0x102c1be832905fa 0x19644544bf1859e)) (q (w 0x2aa25f9c843114a 0x1a7c2714aa98646 0xcc417d868a97eb 0x67c3e384610652) (w 0x259430d87e10e62 0x18402d84e31256 0x244ad840b06fa 0x1a745fa42fb859e))) (q (q (w 0x256638f895897eb 0x4c409c83b31539 0x248c1918073011a 0x2fd418243b3833e) (w 0x1c2443a4237846e 0x22b443288891152 0x2a7650b88748e13 0x26744544bf790ca)) (q (w 0x24c443a4bf9914a 0x11a44444bfb90ca 0x210c0b9886497fb 0xd225ffcbf902e7) (w 0x29421a4ca5306a2 0xbec0214a5184de 0x244ad840b00c2 0x2cfe59f818285f7)))) (q (q (q (w 0xea2192c3250d79 0x151a35ec6d10d86 0x5fa600c51f01d2 0x15746004c038a02) (w 0x10c5478aa89803 0xc0c004895b09c6 0x2aa616782fb0816 0x228440c80c3070d)) (q (w 0x82c0f281dd10ca 0x200417d82fd046a 0x210a602c40b059e 0x21d445288651426) (w 0x301e06f88649427 0x301423280af0306 0x102c40082fd046a 0x2fea604c2cf05f6))) (q (q (w 0xbec17e82350416 0x302420582cf1002 0x3744e5818297f7 0x2fec22088130086) (w 0x200417e8235180a 0x244ad840b0016 0x21925fdc2fb059e 0x186413b8209046a)) (q (w 0x1cea602c2cf06fa 0x23541c586290a66 0x25f4456871f059a 0x256c17d82370416) (w 0x186413b82090012 0x301420582cf06fa 0x256c17d8237114a 0x210c20582cf0012)))))) (q (q (q (q (q (w 0x5cc54e88d594a2 0xb3c17d82370702 0x2944205800912b6 0x8241908358953b) (w 0x2bc5cc435985fa 0x168c2b38a5f0306 0x1df43c64c058bbe 0x18943568495006e)) (q (w 0x1ab65948299162e 0xe9e1d786c7074d 0x11b41d381130531 0x17a42f887528227) (w 0x22ac32b8894875f 0x16fc2ee8a4d0af2 0x224a2eec5fb0bfe 0x1ab42a5856b095a))) (q (q (w 0xecc08682cd0ba6 0x16dc36e83af07c2 0x60c1cc83910b2e 0xcd442188a508ca) (w 0x44a1d7c7111246 0xebc06a88190cc6 0x1cc443a8bf10502 0x210c341868d0832)) (q (w 0xca411b8173114a 0x95402182fd066a 0x82c1ac80750412 0x1f840a3834908ca) (w 0x244ad84e30c36 0xdf420582cf05f6 0x22842a985fa875f 0x1c7c37e816d180a)))) (q (q (q (w 0xec445687630722 0x1a3420c83af12fa 0x24c104823702e6 0x51c1a4846506b2) (w 0xdf4271861b0fc2 0xbec10582fd1246 0x244ad8043059e 0x2a745fc40938816)) (q (w 0xb3c17d823710ca 0x5b6205800912b6 0xbf4104833513d1 0x24c166816d046a) (w 0x186c11b837d1086 0xb3c3f081470692 0x138c346840b05f6 0x2222049c00912b6))) (q (q (w 0x210a049c09317f6 0x51c17d816d8692 0x244ad84e30fc2 0x2aa21d7c2cf0816) (w 0x138c3f0814711aa 0xb3c205800912b6 0x26fc45243b18126 0x1afc4be88a910ea)) (q (w 0xcd419183af0762 0xc14181868b0416 0x10c30d87310126 0xb3c17d823709c6) (w 0x10e205800912b6 0x224a049c3210501 0x98408942818ac2 0x222445488751032))))) (q (q (q (q (w 0xcd420c828517e6 0x256c16782fb046e 0x21aa191c40b0012 0x11a44428887137e) (w 0xb3c17d82370416 0x1064205800912b6 0x5cc4df43af866a 0x2294454887501aa)) (q (w 0xebc18285010306 0x8dc19a89230646 0x244ad82cf05f6 0xc8e14280430816) (w 0xbf4105823517ed 0xebe20582cf05f6 0x1cbc10482350e11 0x24c191852b0dd2))) (q (q (w 0x102c1be8285075e 0x51c0b64093859e 0x102c16782fb07f6 0x294c421416d8126) (w 0x1064234883c8647 0xbec0498323066a 0x300a1d7c16d0816 0x8bc1a48305028e)) (q (w 0x5b41918923075e 0x102c16782fb0126 0x4a406e40938086 0x15dc5be80950306) (w 0x240058ba90666 0x10c18184f71396 0x200417e823503fa 0x4a6167840b05f6)))) (q (q (q (w 0x7840c180af1425 0x8d435c81291256 0x25c452982fd1396 0x8dc1be80931002) (w 0x244ad82cf05f6 0x24e02184df0816 0x2ff2094c4410251 0x2ffc3468303066a)) (q (w 0x6ac236416d8816 0x1c7c47e88a10bba 0x229445488ad0e0a 0x140427b87631112) (w 0xbf418283350d1a 0x1ae4094816d046a 0x137c004895b046e 0x292c1a4897d0086))) (q (q (w 0x102c17d82cf0126 0x2c09080dc82db 0xb0445040dd8012 0xbf411a88651032) (w 0x60c52488b7059e 0xf1c199807301ba 0x272c0fe8235077e 0x25f435c837d05fa)) (q (w 0x106429586e109be 0x10c0498a4b02da 0x37620582cf05f6 0x219423781ab167d) (w 0x5ca090c3351112 0x8dc0498a4b0692 0x102c004895b05f6 0x258c09042c1859e)))))))) (q (q (q (q (q (q (q (w 0x1064295871d0582 0x1ae409480dd02da 0x25f417d804309be 0x37620582cf0126) (w 0x167431e86ab1201 0x10a4382842b10fe 0x22a445688890c06 0x1a3403a8255114a)) (q (w 0x8d418283590412 0x106429586e901ba 0x2fcc35c816d0252 0x24c4be8a4b0692) (w 0x10c27284df06fa 0x256c16782fb046e 0x60a049c40b0012 0x23c06ec81901aa))) (q (q (w 0x22241ac84270226 0x95443a8843115a 0xc1410483350a02 0xdf4432823505fa) (w 0x102c16782fb0086 0x23545fd8a510c32 0xe4a090c093153a 0x14ac06a86d907c2)) (q (w 0x198c41b41298306 0x23c094416d90c6 0xc841ac8aeb08c2 0xbf418282090a02) (w 0xdf4090816d046a 0x256c16782fb046e 0x1864021840b0012 0x2a7446a8bfb14a2)))) (q (q (q (w 0x8dc3b7408f8126 0x24c528800912b6 0x48620582cf05f6 0x140412a811301b9) (w 0xc1410483351246 0x2224432823505fa 0x1064090884310ea 0xdf4047872f07ee)) (q (w 0x102c16782fb0086 0x23545fd8a510c32 0x1cfa021c093153a 0x24ac5d7408f8b46) (w 0x10c2049c405141e 0x38c1d640dd86ca 0xf2c1c9411386d2 0x4a61a089008243))) (q (q (w 0x28e20b6c26101b9 0x9841d342378476 0xbee2488a648583 0x92451a43058b46) (w 0x1c6c4f043238dee 0xdbc1e683948693 0xdbc1e6839686b3 0xec643d89ba875f)) (q (w 0x9ea1d9c0e10a91 0x181c0fd44298406 0x118606a8a2a8863 0xd62236c0d70721) (w 0x3141c5454981aa 0x154e0ee8480818b 0x2f041de456187a2 0x2ddc1d64577877e))))) (q (q (q (q (w 0x17a637b89f28bbb 0x1522303c0eb0d01 0x7c446645498826 0x1866252854283e3) (w 0x18ea30dc34f0201 0x77452d44b7896e 0x1a0e46187d68caf 0x1a2e12a80e10779)) (q (w 0x2762356c7bf094d 0x3235fc71b06ee 0x5cc1c146e1893a 0x41c2a547058d8e) (w 0x1c260f7800c820f 0x1d4e12a84190779 0x224a3c6c1910231 0x15e454647e18cce))) (q (q (w 0x21ae1bb8954907b 0xf1a43dc7011135 0x224a442c45706ee 0x1e7a443c8a50cc2) (w 0x1942455c2751772 0x1922466c6b50c2e 0x1f1a46ac6511332 0x19ac00f49559492)) (q (w 0x2ccc491812e803f 0x9d41de83c31156 0x1ca455c03f07a6 0x6d40f9495b808e) (w 0x1a46535869083e7 0x2d2a361c6c30c51 0xe141c180150172 0x16fc3ac49638d8e)))) (q (q (q (w 0x26fe535894a9333 0x27660398a6b126d 0x2556397840b12a9 0x1bac1e087510a9d) (w 0x1b041b647518dda 0x27a60ed807293c3 0x135c13780f70dc1 0x12b402588d90e96)) (q (w 0x2cf2370c66b0afa 0x754039474b81a6 0x13ec2db48d983ce 0x284e397891493e7) (w 0x28e613a83c50569 0x2502525c2750789 0x9d41de494181f2 0x1e7c1e14a5187a6))) (q (q (w 0x22ae1e982751156 0x247a529c6fd1159 0x247e1e888d904f2 0x39457e89630f09) (w 0xe0a52dc6c10d8e 0x76c0984a8d8d8e 0x228201dc0d30076 0x27844384a9d93c2)) (q (w 0x1d452d88809553 0x1bac3cb845714d6 0x3f4489854d0de6 0x1bec529887b0ba6) (w 0x2ac24d84e29227 0x19a42e7854b154e 0x2fd2055c5d3095a 0x2ae25680ab0b9e)))))) (q (q (q (q (q (w 0x1f5c29984ab0981 0x4e4461873b005a 0xe140ef80af0172 0x199c52e856b1046) (w 0x87c10780ab10da 0x244c1ee8a8d1736 0x1bfc1c086c10d8e 0x2a7443d82850e02)) (q (w 0x1bec3818a53091e 0xa141c087048157 0x143a055c8890156 0x14cc25584bd131e) (w 0x1cec3e887e709e2 0x199c1c289630e72 0x15f44f0888f07bb 0x1bfc36086c7091e))) (q (q (w 0x21ec05585570e02 0x15e41ee88108b9f 0x21ec2e785df0af6 0x1b0436380ab0aae) (w 0x2ae38086ff07ea 0x20521eec0270c65 0x18b22e7c3f513c2 0xa6419a848106da)) (q (w 0x32409788e3005a 0x1b043638385015e 0x1bcc12a86a30fc2 0x3f45bd83bd123e) (w 0x1bec22683d110f6 0x2d1c2e780ab14a6 0x25842bd87508b9f 0x37c441462d81fa)))) (q (q (q (w 0x2a8c405857b03d6 0x173c232870307ea 0x226a382c0ab14a6 0x113440c83d10c5a) (w 0x2ac2e7875f0e0a 0x294c38083f50df6 0x11ac0f983828157 0xe1406580b908d2)) (q (w 0x1e7a0f9c6c10d8e 0x1b7c3788275003e 0x2344113884e803f 0x227c2488a6b0d86) (w 0x9d4529888f001a 0x173c0f988808b9f 0xf4c52984570832 0x2ac4f0883e83e7))) (q (q (w 0x221c0f988888b9f 0x1bcc1bc801f0d46 0xf4c52887930786 0x21ec37d848f01fa) (w 0x20620f9c5cf04ea 0x11341e783bd01fa 0xfd42e7827503e6 0x1c0c554887b14a6)) (q (w 0xfd60a580ac83e7 0x2e0a055c0ab1085 0x123c07e83d30af6 0x2ac13a887b0ba6) (w 0x21d40f98a530df6 0x1bfc45440ab8e06 0x91c00640ab8156 0x34c00641f3846a))))) (q (q (q (q (w 0xfcc13c83be891f 0x1c641bb87c700e6 0x11fc3a243f3828e 0x7402845cf97be) (w 0x1b40cc812f00a3 0x124455289e28333 0x31606283828c5b 0xe12351c67908fd)) (q (w 0x2864f580ed0142 0x312076c3631701 0x6f43ba40c59776 0xd0c57246c3835e) (w 0x1b0e361846f08d6 0x1d1a363c03f0019 0x17144f846fb8e3e 0x6bc0de87788e0b))) (q (q (w 0x2d945bc89fd146e 0x10f611c843c835f 0xf1c1fb832704f9 0xf1c10183f68ea3) (w 0x52c55080728faf 0x205625288289017 0x25ca3a8c7d70ea1 0x2d64215829b00f2)) (q (w 0xcf4561821913fa 0x16962d28a9690db 0x2863d3878f0141 0x25ca43dca9f10cd) (w 0x220e234846b0686 0xefc447c327179d 0x27a244fc37707ee 0x76c09748d1839e)))) (q (q (q (w 0x73c0394913808a 0xfc0698913025e 0x1d243a9863e839f 0x1d4e2a186cb0d9e) (w 0x22824b1c0d7072d 0x278e45689e1953e 0x253a4f4c7f90d65 0xddc3a8494f8a12)) (q (w 0x4cc04589208ea3 0x1c6c07e808b826a 0x27ae3018bd4826b 0x312361cb590d85) (w 0x3b636180c581da 0x4da361c03b00e5 0xecc3a94a1b9436 0x1d4e30181648767))) (q (q (w 0x24fe335896f127d 0xece32d84a50765 0x92e24e824b0e95 0x12761b180b90709) (w 0xfd23a5c0f50019 0xd0c58b43f58a52 0x10f41cc44c98992 0x245437580ac92df)) (q (w 0x164c4f94a518296 0x17c0c181790056 0x27ce24b86288b27 0x1e3c3c884c90d01) (w 0xda40c986af01de 0x261c16088b106ce 0x132621382610736 0x261c16086bd157d))))))) (q (q (q (q (q (q (w 0x1b12357c2610cba 0x191e326864703fa 0xfd2341c6830951 0xfd6066837f01ee) (w 0x92a362c6e71779 0xc641d4424b8082 0x261e12383988f1f 0x18fa4f9c22313e5)) (q (w 0x1536070854d0946 0x18a24a4c2351291 0x296e2998a538f32 0x153247fc26111fd) (w 0x98432e82c10d7a 0x23a42518af48a9b 0x2a36130865d0c82 0xdfc0a58bc709c5))) (q (q (w 0x2a861b88bb0953b 0x2bca143c427050d 0x67c0ab4aa381ae 0x2a9605c8aca833f) (w 0x67e1fb819f07f9 0x109c32e86af0991 0xbcc0aa85b68993 0x5560bc817d00c2)) (q (w 0x84e52a82130705 0x1abe1ba80cf072d 0x7c2554c7d10951 0x11ac496807f061a) (w 0x2aa453141f188d2 0x22cc236800c925b 0x11b61ec891b1222 0x7c2554c67b0e71)))) (q (q (q (w 0x26600a864f0132 0x259c5bc812916bd 0x259e06a8ba683e3 0x2c8a55fc6130c5d) (w 0x2b2e52b83850b3a 0x2b2a572c02f0235 0x8643ec4acb96f2 0x179408c4af58442)) (q (w 0x4a65bc81288bcb 0x143401c877d0fd1 0x46c03e84e90972 0xe62b4853d0bce) (w 0xe5203ec3170c79 0x2c5225cc36f0796 0x2d4c1ca44e98086 0x14361b783cb1236))) (q (q (w 0x1cda2b4c6950e6d 0x199c14d477d8d1e 0x40c2a747e9806a 0x3045724b238a52) (w 0x5c60b8830695cb 0x2ca620382490725 0x4a211cc23912e9 0x1b5c1e049758672)) (q (w 0x2cf61b780f51222 0xefc1fb82030019 0xe4436b86d901ae 0x2cfe59e836f0726) (w 0x7ce45981f31069 0x5ba4fcc71913f1 0x19020b7c4e10e62 0xecc32d84a50e86))))) (q (q (q (q (w 0x12943a18a2e968f 0x18621d9c3b30cb6 0x259a2acc51f0ab2 0xfcc0be46198476) (w 0x284436a43f39492 0x4e2508c60315a6 0x2dc29d4ad3808a 0x2b1638b8ac49697)) (q (w 0x2b607f81450159 0x138c07fc5b50305 0x2fcc3a988a4828b 0x2d7e012800c8ea7) (w 0x2d64235818b1105 0x2b1c48b8b5e9107 0xdc42048393072a 0x2a265448a9c9703))) (q (q (w 0x2a2254ec5b30b6a 0x18402d89570e66 0x52c54e818102fa 0x2c5451a8247001a) (w 0x25e458d89ba8303 0x6452a495793a6 0xec61d8897894ab 0x2f42544c0350531)) (q (w 0x102c1f94a9d8086 0x1024021818087e7 0x6c45a1418186e2 0x25ce0c589729637) (w 0x11ac5ac83b11635 0x2d0e1ae89788763 0x28462528a451421 0x63442a85491061)))) (q (q (q (w 0x210c3a988651032 0x53446d4a458c72 0x5f4514857f001a 0x3544498247046a) (w 0x165c508896703be 0x21541e688311172 0x20642ad818d14b2 0x1be442188a50ea6)) (q (w 0x226c28f8a450dae 0x53638f863913c2 0x3540bec8ef1061 0x15ec1e681350ea7) (w 0x534432881906de 0x4ca0a6c71f13c2 0x1c6c4e148db81aa 0x210c26488749387))) (q (q (w 0x16745ad414d829a 0x29644e98b970d2a 0x15a2508c71f0e72 0x22dc0a245698b56) (w 0x22945da8a10828b 0x5360a6871f1086 0x15244408b1110a9 0xf3447788311702)) (q (w 0x206426486f710ea 0x53438f884310ca 0x2cec56187d88993 0x274c52c84f10b3a) (w 0x2202508c71f0e72 0x21543a381810842 0x1ce450886930cf2 0x219437b818d1062)))))) (q (q (q (q (q (w 0x18744f0871f1086 0xfca0a6c14d0992 0x21d41e68a590b2e 0x35421084271102) (w 0x1326441874887e7 0x20c442a81df07e6 0x177c45288ef127a 0xfce40c871f13c2)) (q (w 0x2a84441c18d1061 0x109c4408875079a 0x23bc2644a118842 0x284438f89e10bbe) (w 0x206442183f30dee 0x3402f814487e7 0x2c5436c891512da 0x10c0c08827102e))) (q (q (w 0x109c440887506e2 0x11fa0a2c4190842 0x2e5c52c8b590b3a 0x5143a3871f0ad2) (w 0x229449e88551172 0x634418871f13c2 0x6060c0885488ff 0x108459d88810d26)) (q (w 0x205c3518746902f 0x2d644cb85ab0b3a 0x11fc37b89d314b2 0x22a41f9818d1062) (w 0x278438f884310ca 0x16d44eb414d829a 0x10c5138a9c87e7 0x296442a85970816)))) (q (q (q (w 0x11fe40c883110da 0x9e400684d10d85 0xfd425680fd04ee 0x15fc454889b12ba) (w 0x165c567870687eb 0xfd428f855b14b2 0x22a42bf86110e32 0x1dbc32e87e10cce)) (q (w 0x20640ef847f0ca6 0x20c438f89e10bbe 0x210c143887501da 0x1d042328763029a) (w 0x210c210888112ae 0x177c2644287829a 0x210c076871f13c2 0xa1c1d88287029a))) (q (q (w 0x1862076c14d1086 0x2744417414d87b2 0x1f541c886d70dee 0xa1e203823b0796) (w 0xc1a1d8c0e114c5 0x1bdc5c043f5930a 0x215449e88a508ff 0x6344188409028a)) (q (w 0x109c44088750796 0x51607689e10842 0x17241888129117d 0x29343a3846908d6) (w 0x29642ce85ab0e3e 0x11a41888a988253 0x1d1c4f085df0252 0xa140a281298e3e))))) (q (q (q (w 0x1afc43a414581da 0x106421084271102 0x19e405089908993 0x2d1a050c55b0e86) (w 0x15fc44983b30d16 0x2843a285bf0bf2 0xf4c2ad89f91152 0x220443a889b06ee)) (q (w 0x1084213842b0992 0x1d0423287630832 0x16ac2cb899701da 0x5144328a590b3a) (w 0x20c44f0881903be 0xa14094871f11de 0x2b2c3b340a181da 0xe2c4ea86230032))) (w 0xe14369836106c6 0x16ac05080c30ade 0x514432899714b2 0x50c0ed050a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117405154332609019945),(1,3246811618302975180805),(2,222653386473476),(13,7969822190145161576581),(15,8523427187535832834217),(25,3837359656632313913361),(28,29319845506725899002871812),(29,7969700589106730508421),(30,70124818809616195195641989),(33,102815948365981),(38,4381515518200931758853165467959428),(40,900812295524974729),(41,1866127774364896639550436046700560),(49,4787153799196942057399004414738564),(50,465517444485211665817465389188),(53,222654191878160),(62,35667370430758769427734575),(69,609131788111892360949530804372),(71,884833),(73,9445602263284059545757),(76,292173496603562474859313479701),(80,8523792449),(85,974901),(86,63475357839827164751626387),(90,6778429469),(98,218256615219229),(110,69822948237350),(111,14831583285),(114,549474892626935839),(127,68009641365157813406564492),(128,792728652910952501),(131,4990007617582793537179848369430674),(136,31433584114150981452881941),(137,531454995149824019),(144,73751411796522344006361252),(146,455615133428830169469295992983),(154,65289927187904619238072468),(157,77380661164109754352902304),(159,1026915284316102803),(161,20272937941218944043462400363630657554),(164,9408947493956987895995),(166,815246651652546713),(168,1148548761762881719),(170,37222197438024997777923061881699991684),(177,3394466638984948949012),(178,468429893160771625),(180,6936768500368374268013),(182,572013781484757033),(183,581889249377378466800635969682),(184,584364524550254504175654379669),(185,125356406538277),(186,77380661362296176107815099),(190,1278074),(192,9003024520702904737836),(194,475425801314537999865289572500),(198,1040413),(204,4056954869442127651517530127909012),(206,5071142201107727433211534411751570),(207,619035913036677177452637946002),(215,2804197858471418601501),(223,53330676416541),(229,481942341511651369),(231,55617007930405251917725829),(248,29319771881897334705340461),(249,815242252061605928),(250,5906014237),(265,1787958192144408580),(278,5905817620),(283,7121289988699246108820),(284,9003074085041038860451),(293,8449514104402369257605),(295,53330676531229),(296,50581091942425),(299,483357),(313,9408884439714182324393),(320,7379161548077886939161),(323,470473738962835066004932689948),(350,5905817625),(351,549504032302317587),(352,463904850170945558),(356,3837386668332527419400),(358,15301681193),(365,141304358510688),(374,1783460091014864912),(380,477900170198904720785665065101),(381,55531511939145),(384,1148520721598988442),(386,55531847483465),(389,70125113998062017867710609),(401,1031427131153162388),(402,139654017663153),(404,8338788606713825362083),(420,7932955736791659724953),(428,9002857885317668741268),(437,30225064149928122012286980),(438,999521),(451,53329871011860),(456,846777897163456660),(461,463904850171019305),(467,34088551759894),(471,9002835366218879410324),(472,680108420825276486),(478,855785096552431766),(482,74356059173768196061970585),(494,73753035317191151377883269),(500,4501537039771236974642),(502,292185285143085369019565654038),(504,636372513937346227216120504460),(505,68009641365164960433545364),(506,4969774717419615381783467978424477),(509,855787295844155546),(532,819750801170038951),(534,50583373553684),(535,55012803243485373355442204),(536,3726467505962992566307),(538,499956736397221924),(542,125906229436562),(553,9076640358562769789097),(560,7121271974300132548761),(566,1098981675319500953),(571,7416460417374964883593),(575,1031427131354554525),(583,729669461565677714),(590,434195),(603,292187098568775839152672907273),(604,9002857885317668872340),(607,98531291680770756681695240),(613,74357535088955371766227094),(621,222658218901580),(628,842272647731716245),(630,48384015179796),(633,869298635421351964),(639,463904850439495721),(645,58336906516562834594365585),(646,604182445953964023348300873756),(661,9224227824150619988131),(676,9002835366219483422873),(678,549710667369599465110792233001),(681,58337681405931764137042073),(684,531481387187494985),(688,58337681405931214381228185),(689,117661167190105),(692,8188108877),(696,109961364119641),(697,15906668716),(699,57430765657770610398552216),(707,33551602663468981058895918),(711,9076793500193768792262),(712,8154447273364238590130),(713,4543725268964838428998696873033861),(722,53332152852509),(728,9445881521098727104687),(732,27202085455049552476389380),(734,617050326306177060),(737,3579082731499056005151),(741,106115557138460),(743,314473646569893875051563532364),(750,2393460521748304015173008079585284),(754,29319919509874975954878481),(756,8449455562006669402260),(771,14499532685342140456964),(775,14499618279578013556770),(781,7121222428106892509237),(790,31435797989182995167780900),(792,1062977070777794724),(795,67626139844676),(803,609136625549358428175966994597),(805,1071984270166769830),(807,531458844581601302),(811,58337681405925716353327257),(831,81920126550098),(832,216056316706820),(833,3763460089244863840260),(834,8744815141316982169778),(835,633902377326325287181832536233),(840,631423777496674764895307374736),(845,91),(851,8744815141316914987162),(854,218258830065735),(855,9002839869818506780819),(862,54429986775078),(866,999917878962077875),(867,761197407736316041),(880,636378257737113098487508312217),(893,69826908110910),(898,69825498636310),(900,9798975523),(933,824247802519543940),(935,5213210691915422711016962789925017),(936,5071211536932491250450796930990230),(937,99516071190650),(940,1153061708313116862),(941,62870636635070971071570060),(944,17249058913),(948,213862125879372),(949,192971404951628),(950,74356870862036485904154771),(952,220454363217924),(953,220459195646028),(954,217706389553168),(955,434205),(956,224853215133712),(957,3252489),(958,67077390770268),(960,3350797),(961,213858098855952),(962,215507366297616),(963,77378373754329416902901917),(964,51682885427225),(965,9261373532570816012486),(966,3246910701343672049672),(967,4353931535042644164655),(969,968375087236694163),(970,216057726263300),(971,42374213577181429352155366463240552598),(972,3726688208735562776580),(973,100617327755396),(975,12282388612),(976,8523265057399155925136),(979,216061149134924),(980,50583642505284),(981,3252519),(982,71939609568164878675763374),(984,3219755),(985,17614096474918247351157474233877225490),(987,3350827),(988,1807988108998335512592),(991,3252551),(993,38083524784860919274651664),(994,9076667381809868628118),(995,9224214310602019152016),(997,3252549),(998,4381515518200931344485162485579785),(1001,2211045117288815011800500217724932),(1002,9002853382267797348521),(1003,5071211524843159262822411359510678),(1004,4021867644610805334060),(1005,794683),(1006,217710416576588),(1007,982955825293259964260374749202),(1008,13422633001),(1009,3959857177),(1012,328789163828871193),(1015,53329870954521),(1016,192967377928208),(1017,9076667381809801404573),(1018,3557007385),(1019,9002857884217016221828),(1021,128654404575399),(1023,1112493574183149722),(1024,7121285482900595490973),(1025,9408708775686597656730),(1029,3813556047655863219273580453986451),(1031,8670825501389309190301),(1033,7121285486199130292377),(1034,7379400247656378327068),(1037,8781695141208057897161),(1043,8080529691580627828893),(1047,8412530538214551486492),(1054,74357461315493724436447433),(1077,9408947465916891193494),(1084,65289410679062857581273236),(1085,139650057117748),(1087,8523710556),(1089,1278079),(1090,9408947465916823945366),(1091,15302459497),(1093,9371810715761507786807),(1095,126455314186407),(1103,5071211536932491250450796998221992),(1109,74357498235982026055557270),(1111,15436906601),(1112,4058752127206357917737),(1113,99517145063570),(1114,10469433397),(1115,123706736386205),(1116,103915995889692),(1117,17114816716),(1118,584365431650461100515561529484),(1120,884795),(1121,224852409729028),(1122,3911115109376611991556),(1123,3691421716),(1124,3959857188),(1125,218255339962372),(1126,9408947492308324499622),(1127,53330676531225),(1128,95668317429913),(1129,3959857172),(1130,74357719596934553090203814),(1131,108311895277650),(1132,106114550341785),(1133,65288783476248604570755222),(1134,123708011561121),(1135,126456052408487),(1136,55529028624429),(1137,29140413947945),(1138,436900846807261209),(1139,4787126566934298380170235278000285),(1140,4058752127205888016406),(1141,73751374894025347125452948),(1142,5838708756),(1144,6174736404),(1145,35667370430758769427669033),(1146,1004372544080232558),(1147,100065961246871),(1148,12148170884),(1149,9076870067985375895718),(1150,8188166241),(1151,35667370430758769628995625),(1152,3911115109377417396240),(1153,1004422574141300882),(1154,9003056068991047327908),(1155,8191327264457341984921),(1156,69218419556783805007446152),(1157,97318120980524),(1158,7121258459103539544200),(1159,9002880406064584663187),(1160,9002857885867424555155),(1161,55616823408919120069165201),(1162,9224227824150619857043),(1163,1031427681110368419),(1164,77078245241767559389659290),(1165,9002857885867424686243),(1166,106114751733918),(1167,8523265057398015074454),(1168,74355727132375418508853392),(1169,12819243169),(1170,7010591510957722460310),(1171,9224227823600461521050),(1172,869295345141883030),(1173,106115691405456),(1174,118479084213250600917860374),(1175,34088551882790),(1176,30240126828564),(1177,9076626847213192241302),(1178,62870636635070970534658181),(1179,7932955736791659724959),(1180,486445941139071012),(1181,753723),(1182,8523653165),(1183,69823915515782244624121992),(1184,9408668240540568117401),(1185,73751411787513495148585108),(1186,105014837387408),(1187,12550824068),(1188,71333560175307484032245923),(1189,74355948493304303560368272),(1190,3173164278886158188548),(1191,114905475383328),(1192,140200686117008),(1193,6778748973),(1194,631415917855529282220636446868),(1196,69825498636350),(1197,905319193217540233),(1198,1031415580978757704),(1199,842268798367260816),(1200,9445881521098324631742),(1201,73751264213560904868110469),(1202,140200551866512),(1203,6789217065776431997081),(1204,9408708773487305965718),(1205,73752924434039987816964244),(1206,9224218816401341014189),(1207,73752924452054386326274194),(1208,9408708775686597656746),(1209,29017724759308831687901200),(1210,3320756242576816054302),(1211,7932955736791659724950),(1212,3557179417),(1213,75564800543959785789448349),(1214,1148521271623344298),(1215,14362542169),(1216,753715),(1217,69822948237334),(1219,73751411787513495148462213),(1220,571991241496346666),(1221,48383075459092),(1222,40136738250777),(1223,3837319124235667931153),(1224,531476438982516758),(1225,499958389490360388),(1226,32439150084116),(1227,1040492),(1228,1153061708312854623),(1229,77077322904563323418026144),(1230,59380540940324),(1231,75564874330933331513024666),(1232,32040223973968167777640452),(1233,131403519107230),(1234,10805059646),(1235,824254399589310608),(1236,131403183644834),(1237,97318457319582),(1238,50581092016169),(1239,38083487868852574695440400),(1240,9002880405515030405284),(1241,8449478083303542390937),(1242,9445602264932320223377),(1243,29139205824520),(1244,9224241334949502181530),(1245,3557064729),(1246,470474041341850409802881228946),(1247,77078097622773474673238160),(1248,59380608049188),(1249,7932928714643804045465),(1250,32439150157865),(1251,71335294173757310690951308),(1252,328785314464317460),(1253,8154384221869138354346),(1254,531457195314110505),(1255,71334187369106840803901597),(1256,9076653869361651851427),(1260,77076953929147253691629712),(1261,66498041368780108373065868),(1262,3246955742287815188500),(1263,463906499706937385),(1265,2080992),(1266,3837377679277026476052),(1267,454916893577748509),(1268,1765480330611736622),(1269,56631627194409),(1270,69823915659915026832359586),(1271,8449478083853298245780),(1272,6308945942),(1273,468429893160738821),(1274,8449478083853298319529),(1275,1040457421293019305),(1276,8523251547150365376681),(1277,1004422576154566802),(1278,35737148137504),(1279,8449478081654275063981),(1280,8523395679932774949014),(1281,106114751766686),(1282,4353895527688249614374),(1283,6174728212),(1284,391847256133091353),(1285,752158315597078536),(1286,50583440875540),(1287,77378373745326615426211985),(1289,9408695264887715373203),(1290,16624427273292065200537604),(1291,3691421732),(1292,67626139844628),(1293,4381456086801774447661337595478057),(1294,53332220198932),(1295,73751374907537796214587549),(1296,55531176271892),(1297,7248511027),(1298,729669461565677700),(1299,89070979195029),(1301,7121271974300132548756),(1302,12482682900),(1303,33249297426088779860983830),(1304,3854113441943309170948760694587529),(1305,531454996156563478),(1306,9002853380617992962196),(1307,224307486343244),(1308,4990047236499126695458811828969608),(1309,8523620381),(1310,6510043165),(1311,6174449689),(1312,50583440891933),(1313,3246874668697624141832),(1315,213857293451268),(1316,66497856833785376866992273),(1317,74357461171357093333377177),(1318,69826907979838),(1319,66497856896837421186056339),(1320,470474041341850402655652970643),(1321,257522056869060610790890029060),(1322,1787966988774432805),(1323,6174449684),(1324,1040476),(1325,2109620690778555433172804086939652),(1326,3557179421),(1327,15772418269),(1328,15301713965),(1329,531473140380385302),(1330,6174736452),(1331,77380661420849020725108880),(1332,65289927187904618030112904),(1333,140200551833744),(1334,30240126902313),(1335,1144019321196298385),(1336,106115691372688),(1337,77378373745326614822183049),(1338,1076465322825826422),(1339,2080860),(1340,810738653106184338),(1341,1523809),(1342,74355948497810652570968233),(1343,1810559),(1344,9076798002144061104275),(1345,468429892154064917),(1346,486445941139251236),(1347,1523820),(1348,3837251556495415623705),(1349,6174728260),(1350,549710667369599468961834393641),(1351,1148547663124029610),(1352,55529028624425),(1353,77378373745322217379700889),(1354,3691421725),(1355,50583373783069),(1357,71333523232275341860118673),(1359,1040481),(1360,9002853382267797217433),(1361,6936804533563640979589),(1362,50583440891923),(1363,1148547113166889158),(1364,8188158051),(1365,463904850171043881),(1366,130307162087642),(1367,797232803100295327),(1368,73753035317191153793925252),(1369,3837170490052855488520),(1370,414379549128818693),(1371,29620711947609596695445539),(1372,1523804),(1373,292172589650920822259486687236),(1374,633902378359595103553795276825),(1375,9003074086690508021924),(1376,1810618),(1377,35738289020969),(1378,71939646596774211337511113),(1379,9002857885867424587923),(1380,66497856869815823421767813),(1381,342302711758356484),(1382,9002857885867424719011),(1384,178672921362436),(1385,65288783422205408773832849),(1386,463926291654434857),(1387,3763460089245669244944),(1388,56631627423780),(1389,131407344877745),(1390,628947292955396876607883231400),(1391,572010484828979259),(1392,131407546204334),(1393,3911115112128210075664),(1394,396339309344661509),(1395,35667370430758769427931209),(1396,77378373745326616365867168),(1397,105564995911839),(1398,77378373727311667429384349),(1399,53332421574676),(1400,7121289990348714803263),(1401,6936804533563640938629),(1402,32947139699608022897991717),(1403,29016581061176261829951504),(1404,14462679751585358856222),(1405,531476438982516806),(1406,35738087710761),(1407,463901001746030614),(1408,35738087579673),(1409,797194311400996900),(1410,9002880403315805757604),(1411,490942942824472596),(1412,14905257468874591666192),(1413,9002880406064719110292),(1414,4353900032386247475235),(1415,3837251552646923583513),(1417,815240603533222034),(1418,99516675235989),(1419,468400752277372933),(1420,3246919713490326421521),(1421,1783461189653897241),(1422,3246910701343672049684),(1423,9002880406064719110308),(1424,486445941138989091),(1425,9076798002144061350035),(1426,53330676416537),(1427,9408668240540568248489),(1428,73752924447552436167917741),(1429,3246811620502199762961),(1430,9003074083391569952837),(1431,9408947469215358951590),(1432,1148524020133961894),(1433,8560118005452541960325),(1434,531457195313979417),(1435,3579064683011458121748),(1436,468400752277348360),(1438,57430913236229549488021651),(1439,470474041341877438549148860569),(1440,9003074083389556687011),(1441,3691421721),(1442,77380661164111953510441120),(1444,3837170491702391414819),(1445,414376250258464787),(1446,9003074084491283210404),(1447,3837377679275214405637),(1448,55528894267421),(1449,8264956585624875040796),(1450,486445941139406916),(1451,3579064697305511960584),(1454,53330676359185),(1455,90720582148242),(1456,1783483733065310284),(1457,217711490449505),(1458,745501),(1459,794715),(1460,14499672296930857369604),(1461,216056316764181),(1462,14499537177396291747848),(1463,269901457261914398696541405188),(1464,16624611794784794387357705),(1465,53332622442521),(1466,2393542227302386215730607370190868),(1467,16624242828372074685399044),(1468,876589),(1469,74356059205296692592320662),(1470,106114550341789),(1471,14647169687227289714692),(1474,4353900032388126613551),(1475,55530236583956),(1476,119687235224578136406892576),(1477,65288746528717261757423752),(1478,6509994013),(1479,59380406493204),(1480,7248191524),(1481,55528894341156),(1482,6778429485),(1483,876645),(1484,59379802636308),(1486,6510280724),(1487,100617327624324),(1488,47830702170132),(1489,117658147291287),(1490,74356059178275094559613072),(1493,58337681401428164509810845),(1494,9002880403315805626516),(1495,77378373754336014710939805),(1497,9408668240540568117395),(1499,74355948497810652570755219),(1503,64986884076261718724296848),(1505,9076667381809868628134),(1506,1112518865903722660),(1508,73751264213560905203654789),(1509,9113736533433572950148),(1510,75564874335441879278411949),(1513,66497819940299978696794260),(1515,66497856775238581375606917),(1516,201763470950416),(1517,3246811622151467221009),(1518,3579064689608527888401),(1520,73752924452054386326397076),(1521,55528894341140),(1522,53332220084244),(1523,1941631),(1524,7121289991997915218074),(1525,50583440662547),(1526,3837377679275214446597),(1527,414379549733068825),(1530,130307497607341),(1536,531472589483597849),(1539,14832533568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450098,get4 s2450098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ba076c7950755 0x4140394129837a 0x516367853a820b 0x11820dec3270851) (w 0x103411b43b387ae 0x108638888cc846f 0x2212214c71510d5 0x1bdc11c442b8e2a)) (q (w 0x118638d8b228473 0x142a264c0ab0c9d 0xf645e444d183ce 0x14ee20389488a17) (w 0x25ea30cc70b1409 0x1c2c2ac464f86ee 0x1a2e1e68b3c8ab3 0x2b2351c6f71651))) (q (q (w 0x2ac51940ad86f6 0x1a4638c86908d7f 0x2942361c7191495 0x196447f437f86fe) (w 0x1c1e1e68b3e8cb3 0x1d3a000c2850001 0x10c5e9474f8e36 0xc162b283048ec7)) (q (w 0x6623b3c66b1155 0x102c40541998346 0x1f5e1bc87d68edf 0x1e5a405c3cf1471) (w 0x159c5ce47978e2a 0x1a8e1b886a2902f 0x1962435c715137d 0x1c643b346598e1a)))) (q (q (q (w 0x21b63308a848ecf 0x18b2405c7191015 0x1c34546462d8aca 0x11a403f8972910b) (w 0xf7455848ab88d6 0x23361e58976917f 0x1892477c3cb13f1 0x1bf405048ff8d2a)) (q (w 0x196c32a88908143 0x35c12683969293 0x50e278814292af 0x4a2014c0290019) (w 0x182431d41298686 0x1a4c51b49738cf2 0x124c56549778d32 0x287a4bdc0c3131a))) (q (q (w 0xddc37b82430796 0x1024203881e930b 0x20842058846931b 0x8d442a4847931a) (w 0x16ac3ec49bf801a 0x9941318a1493a7 0xd22132c3a90756 0x173a4eac36f079a)) (q (w 0x1d8a2e7c7a715f2 0x16743d449d7891e 0x275e02189d68f53 0xe2a109c2131195) (w 0x278610980cb044a 0xdfa179c2f30731 0x1ec3dc437f81a2 0xfec36c82f2940b))))) (q (q (q (q (w 0x1892179c371124e 0x1ea43cc862916de 0x9ae13582088c53 0x138a3d4c2191375) (w 0x209c407818300c2 0x203e40e8839106a 0x208a493c5ab1201 0xbcc508c2cb12be)) (q (w 0xe4418382ff0796 0x29544dd42f38476 0x1cd43cc86d4943f 0x257c4184a298fb2) (w 0xfdc42a82cb12bf 0x28a439c871d07f2 0x7ea514c0750a5e 0x1cfc36487d90c46))) (q (q (w 0xd9c5148a650e76 0x230c21f82c5074a 0x1e9c51b87c10f6e 0x30405983e30832) (w 0x261442447b78ade 0xbcc428c81f10a2 0x19ec29786d50742 0x1c8439c873b0d1a)) (q (w 0x2bc4c68419172e 0xdc42d587b685e7 0x28a603a82f3131a 0x299439f84ef0f6d) (w 0x15bc4c683711452 0x46434d807505e6 0x284237833500f6 0x23bc42942f38ade)))) (q (q (q (w 0x28441fb47b79092 0xe4436c83cb07f2 0x1c0c3db823b146a 0xdc420c82f30dfe) (w 0xbce03a80af131a 0x284c3e381f30309 0x207442288350e5e 0xd0c2374185931a)) (q (w 0x43403a82f3030a 0x2bc20c80a108ca 0x2ddc30681fa83e7 0x2cc4808b6b0f2a) (w 0x16ac179c7850182 0x26341fb82b90416 0x13bc17947b786e2 0xae43db8a650e7e))) (q (q (w 0xe5410586d907ee 0x1ee414283e10722 0x11bc4d7839d0d36 0x10640508465021a) (w 0x2bc4c6837107c6 0x21ca0f9c1f30ade 0xa1e1b885e9050e 0x21541438b970f4d)) (q (w 0xa144c683450f76 0x2634143885085e7 0x2bc34d82f2850f 0x1ede24a8a6485e7) (w 0x2bc14382f30b56 0x20fc0f1880e850f 0x26341b8881d030a 0x21542f488a4830b)))))) (q (q (q (q (q (w 0xa4452981e386e2 0x165c2998185051e 0x616057898d08ca 0xd14311828b0861) (w 0x1ef446582b903c6 0x1c8426d87dd07ee 0x1cec4c0873f0e3a 0x26341b8818514ca)) (q (w 0x616143869b015e 0x16ac532849503c5 0x11bc08c8b73030a 0x2bc4c680a1021a) (w 0x6542b780c10166 0x7cc03384250322 0x13bc3b940678832 0x1cec39f8a650e42))) (q (q (w 0x7ec46241858d36 0x46a0f9c69b1302 0x19c2b7846f140a 0x2e5c162843083f7) (w 0xa1c41781e2850f 0x1ed442a81ef0d46 0xe941d0828f142a 0x45408d8ae500d6)) (q (w 0xe7423783e10686 0x26341f18465021a 0x15bc0fd828500ce 0x2840fd8b19135e) (w 0x2c742b7806707c6 0x1cfa033c0670ade 0x2e5c48085ab0d2a 0xc3c23741fb8d36)))) (q (q (q (w 0xaf2033c067050f 0x19e033828b8ade 0x25d2147c341124d 0xa3c532873f09de) (w 0x15bc212869b16f2 0x21cc1e58840851f 0x8541cc83910dee 0xfdc15c82eb0416)) (q (w 0x1024418421586e2 0x1dfc02a82148523 0x1cd43ee87691196 0x20c44c28874842b) (w 0xbae42182bd94c2 0x1ce2179c985114d 0x2de4148821505d6 0x1a6c05780b30182))) (q (q (w 0x8562b781150b56 0x21dc419869705e5 0x1c743978739108a 0x26bc0c8821485d7) (w 0x85617583e30832 0x99c35984bb096d 0x1ebc3fe87cb0932 0x136c3ee800f03e6)) (q (w 0x64408c811517d6 0xb8c16f89af14ca 0x1b0436486990d2e 0x2de410a873b0e7e) (w 0xa3c2b783e30d36 0x19c0508341067a 0x1cfa033c28708de 0x16ac0c241f38d32))))) (q (q (q (q (w 0x17343f587ed0f4e 0x8563b585cc830b 0x99e05084250f12 0x1fea033c28b00cd) (w 0x26a43aa42878d12 0xb9c0098054851f 0x184564401385d2 0x156271800d0b6a)) (q (w 0x1d8c0bf80a51625 0x138c02185b500c2 0x1ccc45188571066 0x1864c6872f0e62) (w 0x2404173c5ab03e5 0x108c175c69b16f2 0xbce03381c10362 0x194c44386f71561))) (q (q (w 0x123401a84be8683 0x141c28788931086 0x1e04009868d057a 0x1e9c51b87d10fce) (w 0x15e41a0869b16f2 0x16d402e85150bee 0x138c31c807309ca 0x1aec00481ff040e)) (q (w 0x1d7419586891352 0xfdc15c82dd0ba6 0xdc41fc8147104e 0x297c5eb40138e26) (w 0x17616b8b53001a 0x81e20c80131141 0x36402b85eb0305 0x3403981510eaa)))) (q (q (q (w 0x1f5c18482b99352 0x225c5d18715135e 0x24540a3820710de 0xfe416e83e3021a) (w 0x20c41b8841907ee 0x6c40dc81ab0142 0x19c23381c50382 0xa4405088ad05e6)) (q (w 0xae2103c0670372 0x6ac43a87150fae 0x14fc5d183f705ba 0xfe40a38915021a) (w 0x1f5c02e42b986e2 0xae443880730e2a 0xb740d58915028e 0xdc41fc8ba307ee))) (q (q (w 0x6e4418810d0a7e 0xa4405088ad038a 0xb9c13389af0612 0x284103869b16f2) (w 0x6c40dc83e30832 0x17603381c50382 0x22b2103c6671511 0x28402e82678e5e)) (q (w 0x2d4c0fd81e280bb 0xfdc169852b00aa 0x1844c68915104e 0x6c442a883106e2) (w 0x6ac0dc81c50382 0x19c20c84230142 0x10bc1f9405580ba 0x3fa0f1c87109c6))))))) (q (q (q (q (q (q (w 0x16c00684e301b2 0xfdc16981e30f8e 0x263441389150a56 0x2a6a07fc06106e2) (w 0x91c5568593011a 0x3fc5a9800d0306 0xb4c0f187c700b6 0x209c48a88550a56)) (q (w 0xdc4030898d07ee 0x6e40e280a11062 0x19c02e80550356 0x3644c340558832) (w 0x1862ca890280bb 0x2332033c70115f5 0x15444040ff8206 0x40c20d88748207))) (q (q (w 0x8ec58a839083c7 0x5c2148c3cb13a2 0x7ec45285e90492 0xa4442183430002) (w 0x20c44ba88551172 0x1a3434d833506de 0x1cec39c85970b56 0x1c9438a810d04ae)) (q (w 0xa44421417188de 0x25dc00088551172 0x1a6c39d87390b2e 0x43438a88310ef2) (w 0x7040dc81ab0e4a 0x107420f817182e2 0x15420c81e30206 0x40e05088ac80ab)))) (q (q (q (w 0x2d0c432405580aa 0xa4643a805503c7 0x219215cc69b1189 0x62458e405580aa) (w 0x25ec103822a857b 0x10fc24c8317061e 0x291c3e087a50f92 0x643118681000a)) (q (w 0x26ec15e898b0e72 0xd7c1b083630b56 0x15bc1c28a570d9a 0x30c148839d0142) (w 0x174006405580aa 0xa462908536840f 0xaf6344832b0d75 0xb4e173869b12e9))) (q (q (w 0xce417542f388d2 0x6c40e0885505d7 0xc2602a846b08d2 0x2454184852b040d) (w 0x602103c83106e2 0x11ac0e081b105d6 0x552184c05508d2 0x16c54d8b53117a)) (q (w 0x2594427804300ba 0x6ac1b8830905a6 0xcd423581c50362 0x556418805508d2) (w 0x81a184c055119d 0xc34480415582aa 0x16ac36687210752 0x1cfc39c81b10382))))) (q (q (q (q (w 0x1c0c23584690d36 0x55443a868d00aa 0x1cbc44041559102 0x154235415582aa) (w 0x19f416f87b2840f 0x1ce4071830d03ee 0xf9c1f284690d36 0x1c0c59a83ab0752)) (q (w 0xb7e1b2872500aa 0x5560aa831790ea 0xe9c2e6830d0fe1 0xc3643a80e90f12) (w 0x22ea1a0c6151659 0x269400043438b6a 0x246c58a43438686 0xd1642183cb0972))) (q (q (w 0x2090c23b0241 0x117445b83a19582 0x1d400943e188ae 0xcac19e88b700e6) (w 0xe74327897d0302 0x174c3ae83450bbe 0x2bf40b840138e2a 0xd1400988811602)) (q (w 0x43439783428027 0xf84009417180aa 0x43444d834502e2 0x4861b781208027) (w 0x20fa009c0131061 0x4c45041718a1a 0x48440f40138612 0x11a41a2881d05a6)))) (q (q (q (w 0x48602a846b0362 0x1cfc27787211201 0x42cb8a8b0e76 0x60441843438d36) (w 0x484561833b0686 0x6c40d58469021a 0x48602a846b0382 0x1cbc22b89150019)) (q (w 0x213c1a1805d0086 0x20b40b882d30676 0x6ac0d881c10242 0xc24009846b08d2) (w 0x5541b78055021a 0x102418b88808027 0x2094179884680bb 0x208c23582df0362))) (q (q (w 0x1761c0805500ba 0x82424f84df05b1 0x8e430a866f0c6a 0xe5c06c8b1504da) (w 0x1ce43468a610486 0xdbc42183cb164e 0x102445c88810e4a 0x15456141218826)) (q (w 0x17441881211172 0x115c1df40138026 0x4860f1887480bb 0x182439d89d30e71) (w 0x55634d86c90c06 0x3c607889c90455 0x1e8c115833b1635 0x6450f8623148e)))))) (q (q (q (q (q (w 0x26ec4c5873905d6 0xd8c23581b10382 0x25e423486cd06c2 0x15443280c30ade) (w 0xaec18e40138026 0x606463887482e3 0x4c0dcc1b9040d 0x155426584b08027)) (q (w 0x82605e8ba083c7 0x8ae36e86d71079 0x7042348b8503f5 0x180c32a82070362) (w 0x12f20fdc0550dfe 0x1efc3f284ab0a1e 0x2e5c0e087dd0ed2 0x1a6c53285ab08d6))) (q (q (w 0xc2402a84910cc2 0x22a4115856f1126 0x14fc2e988a503f6 0x2282115c0130dee) (w 0x1262115c22b0612 0x1f3c3c887a501e2 0x644618771000a 0x70417589bb1316)) (q (w 0xd841b185ab0362 0x25e42348a3f040e 0x18741ce88650186 0x1542b786f90242) (w 0x226c115853f0026 0x11a434d830d000b 0x28410381b10382 0x229200cc30900aa)))) (q (q (q (w 0x19a078c8650dee 0x1efc3f584a90b9a 0x13b451087dd0f4e 0x6144f840678a3e) (w 0x1a6c5cb8067021e 0x2840fd82070362 0x1407883090ade 0x102c1fa40058026)) (q (w 0x82c34688311102 0xbac4dd873910aa 0xd7c19a81b10382 0x6e423482070d9a) (w 0x4c00c805512f2 0x1605088ad000a 0x11641fb832b0eb9 0x6636983a88027))) (q (q (w 0x1562d0859914b5 0x2d8a033c22916fd 0x1a92078c7dd0e46 0x2ec463410f8a02) (w 0x6161bd876c8243 0xc020d8c69d157d 0xa3c18041b985ae 0x11a20e0c7150e5e)) (q (w 0x1aca0fdc4230672 0x6243c6420797b2 0xdbc1e483be8457 0x129432d863e851f) (w 0x7a44f142bb8e02 0x212c4a9887c85a7 0x210a16cc73b0e4a 0x1a5c4e042df867a))))) (q (q (q (q (w 0xbce331821d05d7 0x3fa184c7110c8d 0x15431640ff86de 0x19844f280b90196) (w 0x240202ac4910aca 0x13ac39081950106 0x1cfc39d88e50bce 0x16a4592830f16ca)) (q (w 0x1a0a0e2c1c50aea 0x147c4f8854301d6 0x12a42a3430d8ab6 0x1f7446287bf01d6) (w 0x156c28f830d0b8e 0x94c067812e862f 0x94e003800b01e6 0x10cc1f283150e8d))) (q (q (w 0xc04447842a862b 0xdbc1e5896a863b 0x2df41658be88673 0x110c5e643438816) (w 0x1f621a2c6d90dbe 0x1ce439d84f112e6 0x17638a805c87c3 0x1cbc1fb82bd0ea9)) (q (w 0xfd6390877c87e7 0x250a20ec0a507f1 0x197c544441f86e6 0x10c60608ab4885f) (w 0x10ce1b28b350bb9 0x12a40188b6d0fa1 0x98412e819515ae 0x1e241d68a0904b2)))) (q (q (q (w 0x10fe074851f0a8e 0xeb41d4819101dd 0x120c0f3892a81df 0x3d45bd445d8916) (w 0x3dc2a84467889a 0x91401e40f78a52 0xd7c39486d4893f 0x16544fd44b78156)) (q (w 0x83410d88c48973 0xb9c34d87dc8977 0x32c10984bd96f2 0x162436a44bf893a) (w 0x12c33682b289d7 0x55429786d48567 0xae624e82b889db 0x18a2283c67b0da9))) (q (q (w 0x2bc40b450d8922 0x14562ef89e28a1f 0xc42f380830535 0x29ac34545438386) (w 0xae429785068a8f 0xd7c39d84f10156 0xd0c0bf450791a6 0x57c0a1452f8816)) (q (w 0x1ce439d809f0b16 0xeac1f380e508d6 0x1c9420d83650e06 0xdec489886a813f) (w 0x93a072c3d301ea 0x1a841834143838a 0x5bc0ab82d709ba 0x27440c289b9137a)))))))) (q (q (q (q (q (q (q (w 0x1c6c1e08937123a 0x1214225891c82bf 0x125c01c416f8916 0x1bc445f41c58a7a) (w 0x2582127c3910726 0xb5e223872f0ebe 0x45607381ad0229 0x24620d6c1b717b5)) (q (w 0x25c20dbc371029e 0x7404a439386e2 0x1c8c2cd87368acb 0xfae1af83ea8b13) (w 0xd0c16581670605 0x11042b0434396fa 0x8845c94561880a 0x12141a9892a8b17))) (q (q (w 0x15f453445938916 0x166603387dc8b2b 0x166e02583db056d 0x49e46c81271251) (w 0x2564070841916f5 0x204a2d0c5c50a8a 0x167c52b45c591b2 0x171e2d78a968b3f)) (q (w 0x141a25fc4bf0709 0x1c944648739041e 0x29605284b88b9b 0x210c44d828110e9) (w 0x70c2f242819032 0xb2601a82c88bbb 0x1ee14a807b052d 0x29922f2c6cd11f9)))) (q (q (q (w 0x13e428c46158b46 0x61e0c3846a89f3 0x200a235c59d0521 0x19d228cc3710802) (w 0x18e4258462d8c72 0x191e31c86708963 0x9fa327c6390ce5 0x18e4259427f8c72)) (q (w 0x184630888a88967 0x22ba30bc6171151 0x18e435c46618c72 0x193632688a88ce3) (w 0x22a2324c6491151 0x1944454464b8c96 0xa0e31c82828ca3 0x9f2339c6390d75))) (q (q (w 0x18e446f427d8c72 0x19a633488a88ceb 0x22a2341c7191151 0x19ac454466d8cda) (w 0x1a2e38b88a88cd7 0x22a234ec7111151 0x9d445446438c86 0x1ad635a88a884eb)) (q (w 0x22a235bc6b71151 0x9dc45444ad895a 0x9be13788a884ef 0x22a2322c6451151) (w 0x9cc454427984f2 0x1ae656e88a884e7 0x22a235dcaa71151 0x2d3445446c1951e))))) (q (q (q (q (w 0x1c463d088a88df3 0x22a238bc7ad1151 0x206c454471993da 0x16c62d888a88e3b) (w 0x22a23b5ca011151 0x1d9c454476d91aa 0x1dc640588a88ecf 0x22a2210c4211151)) (q (w 0x247c45447798f2e 0x7e00f88a88efb 0x22a23bfc8fb1151 0x1a4445446e18dc2) (w 0x1b0e36188a88d23 0x22a23a8c6390ea1 0x18e444f4781927e 0x1e5e4fb88a88f1b))) (q (q (w 0x22a23d0c9f91151 0x18e40f147a3958a 0x1e9631c8ae083c7 0xfca159c2b31151) (w 0x18e418e43f38c72 0xc2618488a8863b 0x2b6a15ec6390579 0x288c1c446398c72)) (q (w 0x15421c4c5af0192 0x2fac4624107820e 0x2c323d6cbed08d6 0x2bac03147af894e) (w 0x240fe815700da 0x1e9413e84df09c2 0x18e15e832f0ce6 0x1c0c432836f10e9)))) (q (q (q (w 0xf4400d41fd8156 0x21b2197c79f01fa 0xbd438347a5843a 0x1a1421487fb1746) (w 0x14641c983c9051e 0xbd638a83770802 0x25f43fd83270b89 0xddc1e8805d0d0a)) (q (w 0x210c10c8b9080bb 0x2f0c14783cf10ca 0x1c5434688550ff6 0xc9e4be83770d0a) (w 0x1fbc4188b7d0201 0x1cbc4b6805d1032 0x25f4444832705e2 0x171646e899a80bb))) (q (q (w 0x61435084dd02ad 0xbd44ff8bab126e 0x1c5402e88650792 0x22844dc83770d0a) (w 0xbc4397896d0b8a 0x176444897d064e 0xf3c42182190711 0x215434680a90852)) (q (w 0x20c4201840110ca 0x11ec2144185880a 0x614030819d0eae 0x1c541bb872f07de) (w 0xb5c0844185880a 0x1fbc0d2800b1142 0xf443ab81c11032 0x1fec5e1842b08f6)))))) (q (q (q (q (q (w 0x1a9426e81850602 0x219420187150e5e 0x42620288310802 0x42427081850d4d) (w 0x176444837700ba 0x100420288b510c9 0x2224223805d10ea 0x16bc39f41099102)) (q (w 0x67654a8874830b 0x696444844700ba 0x684095891d07bd 0x5fc0c185ff0bf6) (w 0x121c352850509ee 0x1d7c0f28175090a 0x111c346808f1142 0x7944cd41758702))) (q (q (w 0x7745f788188343 0x159c47e81010d96 0x280c0d088a10b46 0x3402f852f028e) (w 0x284c06f81750a56 0x1cbc34681a51062 0x5d6444844700ba 0x686450868d011d)) (q (w 0x69617882cb0b89 0xf5c2df87891031 0x1d7c46e84850bf6 0xa04003804c8383) (w 0xf5c0f280610bda 0x120c24387590966 0x1bc18f832b0b62 0x27d427b84fd0382)))) (q (q (q (w 0x6942b9810f0d4a 0x6843af82d71136 0xe4c28c88750e5e 0x219422383710d0a) (w 0x2224223805d02ea 0x17615e869c809b 0x13644081090099 0x602084cbe71159)) (q (w 0x10c0cf410f815e 0x15ca0bac00b059e 0x2c20f8399087a 0x42602681088017) (w 0x67e1be82d504d5 0x68606b890f0019 0x164c22e81d51405 0x12b4600889a834b))) (q (q (w 0x65c4d541c18946 0xefa0cbc4850642 0x61c04c421994ea 0x61e1e987a08133) (w 0x12041fc81471239 0xa0607c83bc84d7 0xaf61ed8479123a 0x9541538af10751)) (q (w 0xb565388488854f 0x4da16bc92b07f1 0x11409b42f191b2 0xf341b7895685eb) (w 0xc8625680f6863f 0x280c17781470a5d 0x13d426c43279002 0xc6c359432b89f6))))) (q (q (q (q (w 0xfbe3768b7a8713 0x107e336804b0ee1 0x23645388a31025d 0xdbc1e6892909a2) (w 0x79e0f38ad288bb 0x2cba23dc26f0565 0xe5a13bc69d04ee 0x1dd2268c36f0792)) (q (w 0x13de3ef82990062 0x1a5c282c5af1731 0x16c63418bc28a5f 0xf2e1b783cb072d) (w 0x2e5c39f85ab0571 0xae650b8217002a 0x285c1c280990755 0xfca04cc35d0156))) (q (q (w 0xfce1bb84570e2a 0x236413881251251 0x17340658384824b 0xf5c55145c586be) (w 0x8861108b508b9b 0x1f620d2c4030349 0x53c4cf45998b32 0x23242cc88c08bdb)) (q (w 0x2e242d38b608d0b 0x7960f288a08d4b 0x22822f8c5f11141 0x144445041df83be) (w 0x16d62da88a08a23 0x22822f5c5eb1141 0x174445045d38ba6 0x175e2eb88a08ba3)))) (q (q (q (w 0x22822f7c5ef1141 0x145c45045d58baa 0x17ce2f988a08a2f 0x22822bfc57f1141) (w 0x15ec45045798af2 0x7ae0f588a08af7 0x22822d9c5b31141 0x75c45041d983b2)) (q (w 0x74e0e988a083af 0x22820f6c1ed1141 0x17fc45041e983d2 0x17d62fa88a08bff) (w 0x22822fcc5f91141 0x17dc45045fb8bf6 0x17f62fe88a08bef 0x146a2edc5df0bb5))) (q (q (w 0x177c3b2451b8bbe 0x16de2ef85b68d4f 0x16022c2c5df0b09 0xf3c0b745818bbe) (w 0xc862be832082df 0x4920f3c3db03cd 0x197c164412587b6 0x177e232861a8593)) (q (w 0x99218ac7290629 0x1c3c18642658e1a 0x17e404885f4861b 0x149c27e84e28123) (w 0x152c184862f0c66 0x1b8433486110d76 0x1aba184c713095a 0x7b42fe44fd8486))))))) (q (q (q (q (q (q (w 0x127c006461b8a2e 0x2c9c4ec80ff114a 0xa3c136836f07aa 0x194c32a889b0e2a) (w 0xb662d182d8893f 0x2bc05e8a2b1061 0x14f427787a68cab 0x1f4432a846b1732)) (q (w 0xf432384b5094e 0x18fc40c800d1166 0xfd41a489d901fe 0x168c452889b0c06) (w 0xf5459386ff0ace 0xa3c12a826d06de 0xce201ec49f0e2a 0x21d401e86f70a1e))) (q (q (w 0x168c2008ab8807b 0x25c27388c481ff 0x19dc00685e70c16 0x1aa433981ab0c7a) (w 0x90414e875d0902 0x5c58583910db2 0x14d42df85c1015e 0x95433089f1143a)) (q (w 0xa3c13689f501c2 0xdbc38a8969164e 0x168c2b383d50dfe 0x3fc01e88750a3e) (w 0xd0201ec875089a 0x16bc282853d0d1a 0xd0600288188673 0xf0a24fc15b02fd)))) (q (q (q (w 0x46c070807f1416 0x2ba2273c031022e 0x140424f45c195da 0xbf416886a109ba) (w 0x12042258a7100b6 0x1eb2168c04311ce 0x168c50c83f50ad2 0x134a17ec6630ade)) (q (w 0x1c4557449f8a2e 0x198613a877e8cbf 0x2b1a33bcb2b1201 0xdc420a46b3881e) (w 0x9361268963049e 0xcbc0238a710691 0x3f41e881eb026e 0x13c433c87d8849f))) (q (q (w 0x19863418660882b 0xd8c36a809d0709 0x19e05580670c42 0x1f1a04ec0490561) (w 0x26c2dc42b18e5e 0x19f41f583e5031e 0x5600a820f15ea 0x26e38985d30ead)) (q (w 0x28520c7c1e5090d 0x2acc10d8337067e 0x98401a82c9085e 0x7640f6807287cb) (w 0xfdc02e875887d7 0x69202ec72f0eae 0x12b42c741a587ae 0xf242e0458f8d16))))) (q (q (q (q (w 0x138435044138826 0x3544ed44dd89ba 0x16ee27d85ba8b73 0x24722e0c20b1381) (w 0xf54241848503b2 0x24740f6848a83b3 0x14a0f6c45112a2 0x1d41324053839a)) (q (w 0x9963e6829a839b 0x194233ec36f1281 0x161a350c2550c02 0xea43a38a4d04ba) (w 0x4e22c3c71f0dfa 0x181c47446bb83be 0x109403c82070f0a 0xa6458b8b4916f2))) (q (q (w 0x9842378ac303f6 0x26219ec33d0cba 0x196c57340998836 0x1d9c07a878088df) (w 0xe0c25f85988c0f 0x1cfc4c0872109de 0x127434d873b14ca 0x12f424e89e08dc3)) (q (w 0x1c362048a4e8e0f 0x13f637b83d909f9 0x1ca387c56b0dc1 0x3d40668913015a) (w 0x168c2b386e0815b 0x33c07a845c8ebf 0x1d963d389e888bb 0x165407e82d31241)))) (q (q (q (w 0x165606a86ba85a7 0x64c18c8993040d 0x298c30c863b131e 0x129430184910ab2) (w 0x22cc58a8a2a8327 0x103c1ea86b31236 0x5ac10183fc8ab3 0x12428b8095055a)) (q (w 0xd540a382d68093 0x29f45df4095923a 0x11ba0b5c71b14e2 0x2252101c67b0cf2) (w 0x1f4c15c446f8096 0x1bcc1ba81068573 0xdd6566800c820f 0x2312153c2a7056d))) (q (q (w 0x1b2431289f3092a 0x12561fa8b210e6e 0x1e641088367156d 0x5144f9463b9196) (w 0xea20a2c0c7092e 0x7e412c82c50626 0x1f7446287b50c76 0xfd424a869509b6)) (q (w 0x38c12c868083f3 0x38e3ca80ed0752 0x216044808509a9 0x1dd450a87bf0f5d) (w 0x24c2076c0e901ce 0x16c2162c21f017e 0x17821d4c3cf04ea 0x19ac42145b18102)))))) (q (q (q (q (q (w 0x18ee308862e8bc3 0x10722d8c5b10bc5 0xd3446c40a7814e 0x10761eb8552869b) (w 0x149629280eb0a89 0x20c442a83271101 0xfa639383e88aa7 0x4622f1c57f10f1)) (q (w 0xd419b833f15ee 0x10dc1d3466b8fd2 0x45c5ba8b710512 0x19ac1058399015e) (w 0x116c0ed876e8513 0x33448a896508b2 0x22020edc72f0816 0x127415c40998132))) (q (q (w 0x2a444638b970d36 0xd741c18229042e 0x77c3b14217914a 0x224c38785970b46) (w 0x76c057800d0496 0x10c05088ad118e 0x1440c821710aa 0x26604c8a951062)) (q (w 0x17f210bc5170bfd 0x2302114c1e90a2e 0xd7c1c280cb0a0e 0x92e0f780cb8e4a) (w 0x33407285c51085 0x28445680051032 0xae61af8a5d1062 0x167436a860d0d09)))) (q (q (q (w 0x1b8406580b90b56 0x2ac2ad851f070a 0x1de2055c72506be 0xec0208a6b0962) (w 0x92c00680d30262 0xd7c52e883103be 0x153c37989070572 0x1c543ed857b0ba6)) (q (w 0x226c07e80a1115a 0x206404c88750156 0x3f42a786eb000a 0x2ac44d857b0ba6) (w 0x1c5400288190fb6 0x284456809910ea 0x1d4420580628157 0x2a044838779063a))) (q (q (w 0x1cbc1bb84570e2a 0x10a41e9842b02a2 0xac401d800c80c7 0x20c401dc1db0086) (w 0x1194031889b0b8e 0x28445680051032 0x220404c887510aa 0x77c4eb40638156)) (q (w 0x171c37088310b2e 0x3d407e889b0ab6 0x21d442a80051032 0x2e605588810132) (w 0x1b843b185af1061 0x4ac09685570be2 0x1a9c05c842900c6 0x1440c84650eae))))) (q (q (q (q (w 0x21d422b871510aa 0x2ac440872f0132 0x10a2031c0a1115a 0x20c405c89550256) (w 0x1b842cb85af0b46 0x22b400288190aae 0x26443a88550142 0x226a065c0ab1102)) (q (w 0x22b42e38b8d0ba6 0x176c05c412d8142 0x17b401d806d01fa 0x32c09688310562) (w 0x115c1bb872f00c6 0x26443a80ab1102 0x22b4002881910aa 0x220201dc7070142))) (q (q (w 0x75c0394063813e 0x894462406d83d2 0x2ae46488808133 0x12bc02283310209) (w 0x19843b3801f0f42 0x221c32d87970c0e 0x270c44d40b987a6 0x1bfc38081fd04ea)) (q (w 0x279c41840cb87a6 0x229419781cf0af6 0x24a43be8865001a 0x1e4c1b78379003e) (w 0x9d41e989c301fa 0x8f41758854825b 0x3401f82ad0416 0x9d41e9837b06f2)))) (q (q (q (w 0x12bc3cb88a50d86 0x2e644980b9025a 0x1db4300851f0da9 0x1d1c43286a906be) (w 0x22b415687291166 0x1064226804501ea 0x2e40c387110786 0x1b0c440812d1136)) (q (w 0xf4c34182750752 0xb5205cc8930196 0xf4c1568125008a 0x2e620f80b88197) (w 0x4b6431899510f9 0x4c61bd83790d8d 0x242c418852f1149 0x123c057855708ca))) (q (q (w 0x75e013879e830f 0x4bc0eb8633030d 0x75407c82a51716 0x1bc41e9891d078a) (w 0xde41bd86e70dbe 0x15fc32341878262 0x20ca0eac0b90a1e 0x2bc4cb822d144e)) (q (w 0x1a342ab850f05b6 0x4bc0eb81d50c6a 0xedc1da8489026e 0x61c15682b7024a) (w 0x1bc436f83790262 0x16342ed413187a6 0x225449e884c830f 0x2b400641d59122))))))))) (q (q (q (q (q (q (q (q (w 0xf0449281cf0dca 0x298c41880e11252 0x2e437f83d3094a 0x29642d7889b015b) (w 0x75e1e98349115a 0x155c2c082db1126 0x4c41e984730692 0x20c42d2886483fb)) (q (w 0x15c006403d807a 0x15c01e889a80af 0x21ac4b4875b01ea 0x133c156826d0ec2) (w 0x7f4025857f0b36 0xe7423e84730692 0x2e4093813107a6 0x12042268760807b))) (q (q (w 0x15e01e812707a6 0x15c1aa886b0ec1 0x23b405640578262 0x2f2a056c8931136) (w 0x2bc05641fd87ba 0x11e407c82a3025e 0x4c41e9891d057a 0x15fc2bd81270aae)) (q (w 0x23b440a40ad80ae 0x92e4768830844b 0x2bc010889b144a 0xab413683b9025e) (w 0x120453880450eb6 0x15c2bd85f3015a 0xf609383d3007a 0x224c02bc55f03ad)))) (q (q (q (w 0x12c022886b14e2 0x4c41e982bd055a 0x4c41e989c31136 0x79c4d38132815b) (w 0x226a156c8d907a6 0x2e1c44c42b181fa 0x218437186d71562 0xaa4538816b1296)) (q (w 0xac409b801b008a 0x236409883d3096a 0x2b413882ad015e 0x5ac44642b9807a) (w 0xaf61e9804b008a 0x9c26987610a2d 0x12cc4468027801a 0x2e2c07a80fd00e6))) (q (q (w 0x2e41e982bd026e 0xab446c826d0262 0xc7601e80ad04e2 0xae400d845d0019) (w 0xf41e9831d0562 0x2b413888d904da 0x4c402b42b18e82 0x11453882b10e82)) (q (w 0x23641e9803d026e 0x12c44980ad04e2 0x9c446c83d3026e 0x89202bc03d015a) (w 0x17dc28b800d01a6 0x1c1450385bf0b2e 0x2bc2ad83ed1322 0x95407a80e10dfe))))) (q (q (q (q (w 0x1cc05c82b104da 0x247415b865311b2 0x15c08f83d301f2 0xf40568271055a) (w 0x196c37f83ec80af 0x229a112c55f094a 0x29c44a58bcb0326 0x4dc00d80450552)) (q (w 0x157c11280e112d2 0x4c41e984b50cb6 0x2b413888d904aa 0x15c05c86ff007a) (w 0x25a423781368037 0x12cc013419387a6 0x143c16d40278a7e 0x3d405c826d004e))) (q (q (w 0x64c08f80f900e6 0x4c446c80570036 0xf40568271055a 0x225440b82da804f) (w 0xab4057801b004e 0x15c01e80ad04e2 0xf4c3a7889a8037 0x3f417a816a804f)) (q (w 0x9c44e411f87a6 0x47c25980570036 0xf4056827111b2 0x247200dc0b90262) (w 0x11344da40279716 0xf600d813110d6 0x9e1e980270911 0x1ca02bc34d0249)))) (q (q (q (w 0x2b607c83b9136a 0x32c48e84710501 0x6c02b816f07a6 0x9c400d80ac8197) (w 0x2b7c44040ad8196 0xf428a411f915a 0x12c2bf8136824b 0x11415182d482d7)) (q (w 0x32c02b801b07a6 0x1b5c37181fc8327 0x224c30c88a483fb 0x12241e082a503fa) (w 0x14c16141fd84aa 0x24043d8879d0b5a 0x4f418a87850f06 0x18244c483e70282))) (q (q (w 0x43415d86d10c16 0x1d420c870b08ca 0x5ac0fe80af14e2 0x6c098812f024a) (w 0xf4c05680570326 0x1ca405c80cb04aa 0x73c51240539062 0x64c097826d04e2)) (q (w 0x15c1e980cb015a 0x22040298892827b 0x4940b581fd0882 0x32c0568193025e) (w 0x2e4098801b00ae 0xf4456813d07a6 0x4dc40b857a8037 0xf4c0c9812f015e)))))) (q (q (q (q (q (w 0x6c44d8057015a 0x11453883bc8037 0xf600d83d3053e 0xf4c49488d9025d) (w 0xf4c49482f080a7 0x2b6225828080af 0x5ac0eb818d1129 0x236409b85570ebe)) (q (w 0x20a2065c3d304e2 0x5ac0eb800d019a 0x9c446c802504da 0x20ca092c01b07a6) (w 0x9b40928a27153e 0x5ac0eb885e824b 0x155c09280cb10f6 0xa74240838d026e))) (q (q (w 0x14c13888d907a6 0x9b43cd40cb8036 0x32a092c01b004a 0x14c1e9812512d2) (w 0x49622688ac8197 0x940658a251106 0x32e136801b00a6 0x17cc00680231269)) (q (w 0xf4c244801b0ec2 0x56c2db817a8047 0x12e40c3817a8263 0x138439686730eba) (w 0x135404285130262 0x1fcc01182db0b02 0x236424483bb0542 0x1cc05c84b30246)))) (q (q (q (w 0x3d4014827101f2 0x32c07e83b904da 0x2161e9801b053a 0x8f403081b9082d) (w 0x1cb400686730eba 0xa1c0a8412389c2 0x105a098c8130602 0x176c0ab81310202)) (q (w 0x9b405c84650246 0xf4c13888d90902 0x8c1c0801b053a 0x9b4138807311b2) (w 0x8a091c01b053a 0xeec042812305b6 0x3e4039826d01ea 0x32c1dc848901fa))) (q (q (w 0xa741e9827111b2 0x2d7c15640238036 0x9c4065826d01ea 0x90443240858036) (w 0x3d40428023001a 0x8e00d826d0196 0x8f442a82eb1149 0x6c105800d048a)) (q (w 0x2b448e82b50ca6 0x1d82042c02307a6 0x32e4e884890e2a 0x1134220811f1135) (w 0x191c2bf80cb0832 0x2b448e82b50172 0x8cc093802307a6 0x92c44d411f8036))))) (q (q (q (q (w 0x3d402980af019a 0x15a042c11f010a 0x7ac09c80250e96 0x9600d808507a6) (w 0x22b443284b71101 0x82c16d812d0c06 0x158411980af0172 0x15c07a823114f2)) (q (w 0x247400d81eb0272 0x147c01183d3015a 0x29c40bb8216823f 0x7ac09c802702de) (w 0x47c44d402787a6 0x941188a79004e 0x7ac09c805701ea 0x191c1e9801b010a))) (q (q (w 0x6c05c80250466 0xf4c056891d056a 0x191c05c40258046 0x247415a801b0466) (w 0x9e01183d3015a 0x113445687051135 0x15c070811d0196 0x2b448e8025010a)) (q (w 0x134a065c02307a6 0x19c426f84a10a36 0x79c2248b270666 0x8cc01380cb055a) (w 0x6c00481ff0402 0x8c1e980ad123a 0x9404280b90966 0x191c4a784d28013)))) (q (q (q (w 0x8c056891d056a 0x942b380b90966 0x15c07a80090052 0xf4c09c81ab0036) (w 0x9140064025810a 0x15c07a801b004a 0x245af8009010a 0x6c042805701ea)) (q (w 0x14c4998b5e8013 0x2407e871b0f26 0x2600d83d30046 0xf407a801d0019) (w 0x75200ec01b0012 0x8e2ad8a2f094a 0x8c15e8ad91131 0x7fc19986a90416))) (q (q (w 0xa7c0568073164e 0x74100822f0466 0x6c155804514e2 0x12c01e80e101fa) (w 0x25241e980b90012 0x24025801d0466 0xe12004c0b90036 0x7a409b401b86b6)) (q (w 0x8e3ed885a803b 0x961e6867d0205 0x9e1e6836f0115 0xcb4039895b0039) (w 0x128c1d8401d8772 0x256c0f4849f026e 0x15ec09a402980e6 0x1ffa01ec3cd06de))))))) (q (q (q (q (q (q (w 0x1d841f540538aee 0x122202bc4810906 0x72042c2db07d6 0x2474042401d8afe) (w 0x2e60cb84828117 0x2c7c1c886d7176d 0x235c09c40cb86f6 0x15fc03780470052)) (q (w 0xfd446241038a3e 0x47e3338b0e823b 0x2c1a091c18d09e5 0xda415f41278b56) (w 0x1c0c32e88f2825b 0x4d619a82988263 0x4f648e82ab04a5 0x27cc39a812d0c51))) (q (q (w 0x5062d586030c4a 0x1b3c29188ff0c51 0x1c8439187dc82a3 0x5ae0d985c282b7) (w 0x1e3a0bbc6b50eb9 0x8a44b2417b8846 0x188427587dc830f 0x1a541c18a5900ce)) (q (w 0x19e38f89970d1e 0x8441d6807b01d9 0x38c34087950636 0x2b5408984a70fa2) (w 0x198c38182610cb2 0x15fc0f5813881c7 0x26c30d89508327 0xfda0cbc5790ba6)))) (q (q (q (w 0x1bbc3758651037a 0x6ce345854b0d8a 0x1e1203ec31b00f9 0x12520dac1b5038e) (w 0x6e62d18beb0b12 0xb020e3c61b14cd 0x1ab43ba41cf8832 0x73e07081ce83ab)) (q (w 0x1d5a0ebc4030689 0x29ac1df4187830e 0x7a6201885483cf 0x7f639784470ea9) (w 0x22a0ffc5090bf5 0x54429a408b8bae 0x19942b6849117da 0x1bf42e487488403))) (q (q (w 0x25a423b82d2842f 0x1b5c36f83d116f6 0x169c0f940fd81fa 0x7c65b381fb03e2) (w 0x7ce0f582db0911 0x1a0c13a801f0431 0x190c269401f8cc2 0x3210cc4fb0656)) (q (w 0x2b52112cb1515e6 0x8fc42a422f8946 0x8ce15382ae8463 0x8f6333895d0599) (w 0xb6c39685d1038d 0x17f42eb895a838f 0x1b424d851109b2 0x157408b42418afe))))) (q (q (q (q (w 0x1acc21e411781d2 0x2f445288310caa 0x954130823c848b 0x10f40d08390847b) (w 0x6861eb890f122e 0x94e0748b6b1259 0xfa4358860f0ff1 0xe941d187470daa)) (q (w 0x183a136c71f0e06 0x1d1c1cf86d51552 0x12a432587d10d52 0x1c7c1368a630946) (w 0x147c3818255115a 0x71c27142758ab6 0x70440c82410afe 0x1ad434e888905b6))) (q (q (w 0x13bc04741c78d6e 0x5c46187cf0932 0x2a2c5318a1d01d6 0x192425181c70b46) (w 0x97413a869d0c9a 0x198c333870304b2 0x1f842ad851f0c22 0x8f412a82610ca6)) (q (w 0x298c1d2846881d7 0x22b434e864d0946 0x18442ad80eb0142 0xa34329826104aa) (w 0x3ae166823d0e06 0xc9c34683430201 0x1920e3c0df11fa 0x21e0bc8a03010e)))) (q (q (q (w 0x8f6337823f0b35 0x1c8427780171341 0x1cec39f8a6511e2 0x5d42b940178d36) (w 0x19b40de827b0d82 0x12b438e84210e2e 0x90635a861709c2 0x54e0a9819f00e5)) (q (w 0x7620cfca710905 0x20420ecc2db03da 0x23d444241ed8ad6 0x1b241b642758e3e) (w 0xdcc5f0427b8262 0x4c447181548503 0x2c5c4a6428d86ba 0xcfc0ea429d885e))) (q (q (w 0xa74187815507ca 0x190430580e901ce 0x44c09888b111d2 0x2064130865d0e06) (w 0x1ae0358b0882ab 0xecc20e820b1605 0xc3c03541d5881e 0x22c214fc29500f6)) (q (w 0x129432042a18cba 0xa9632c88a48547 0x4cc05780d50495 0x4c436883ad01c2) (w 0x224c432857f07ae 0x1c0c32e82610546 0xa340aa827b03d6 0x1d4c191424b9136)))))) (q (q (q (q (q (w 0xcf409888550d92 0x27c1508881084e 0xa340aa88651112 0x4c6152824b1136) (w 0x21209dc3d70275 0x1c603884510cbe 0x21609b80a30271 0x22b2051c41b1115)) (q (w 0x4c42bd870304ea 0x18e2125c15504f6 0x26c0f987590e56 0x174c1eb84ff0832) (w 0x5542bd888483e7 0x9ec098824b0ba6 0x271427688d28263 0x75443381559276))) (q (q (w 0x37432e80a31066 0xd941cd841904c2 0x28e12b87030e4a 0x2192125ca030f0d) (w 0x208213ac855138a 0x9d4501824b0202 0x7ac16d87590bae 0x55442e424b84ae)) (q (w 0x22220aac7250496 0x754418424b93be 0x197405181550496 0x277c09886a904c2) (w 0x1c0c1b2839b0832 0x1a6c3b240a384ae 0x20aa0aac2e716f2 0x63a0eac80501d2)))) (q (q (q (w 0x175c50181d50822 0x222416d87590ba6 0x55442a88ad0d52 0x4c405182570832) (w 0xeb406e89cd13be 0x1c0c1b2839b04c2 0xc6c49740a38fb6 0x33c11b41558632)) (q (w 0x7561658854831f 0xe42125c36f164d 0x7c443a42759166 0x53442a824b04f7) (w 0xec0508865115a 0x92e0ee88d11112 0xa3648d89110019 0x21542d1869716a9))) (q (q (w 0x2bc2150c865029a 0x215448584c90822 0xec4448055044e 0xa8202ac4910542) (w 0x21d400488890076 0x221c449849100aa 0x4cc09c80e10096 0x219202ac61d0496)) (q (w 0x195a113c8890076 0x238442a424b8822 0x92e26484190496 0x22b443a88f910d5) (w 0x103c44480a1013e 0xa365508881051a 0x27c456886b10e9 0x102444488810142))))) (q (q (q (q (w 0x2a445942a1881e 0x1b7c150839100ca 0x4cc432814d051a 0x77c09c8045007e) (w 0x92c43a404580aa 0x11401d88890012 0x1540ef813301c2 0x12fc2ef8854808b)) (q (w 0x2443a835d00ab 0xec032c88903ba 0xdb401f85948497 0x22041b98725001a) (w 0x90c23f86f7072e 0x2294125886509fa 0x65410a403f808a 0xdfc13a40459156))) (q (q (w 0x2204489840912ca 0x1142a2809f01c2 0x7ec34d82e716f2 0x4340ae80a1115a) (w 0x21940a688550aae 0x226c28f87010076 0x2a1a01fc03f0af6 0xe4437b840914c2)) (q (w 0x22b407288b30796 0x215401f80a110ea 0xfe01d8865029a 0xe4437b840905b1) (w 0xec432814d0796 0x24f44564045807e 0x22cc45280e503f7 0x53442a80450486)))) (q (q (q (w 0xfc13d803b10ca 0xec432814d10aa 0x1d842238a86807f 0x1140ec81fa808b) (w 0x298409e841d1526 0x21544f788b3114a 0x7740a6840f0766 0x192022c03f1112)) (q (w 0xfe0228865007e 0xec4448009021d 0xfe01f80d510ca 0xfc1ec83db044d) (w 0x1160028888807f 0x39601f80659032 0x206406183cf0301 0x3941ea8865007e))) (q (q (w 0x43e01f834081cb 0x1b5c36c801314f5 0x2dcc2df85590dbe 0x22245be81e5081e) (w 0x6ac01f8819021e 0x26dc00880388027 0x4606183870b46 0x219401d888903ca)) (q (w 0x206414281ab0026 0x111c1354013807e 0x22043ed81d88073 0x156436f86d90072) (w 0x20640028889081e 0xe60728013007e 0xb6c2d18a0d00a9 0x1540498a2c80ab)))))))) (q (q (q (q (q (q (w 0x222401c88650186 0x206400980050ade 0x2152009c0e5007e 0x79401cc5df0e0e) (w 0x234c44080930ec2 0xfc40c80e50186 0x298446040558026 0x15443285590dee)) (q (w 0x132c027890c821f 0x374119889b04aa 0x68c0d383651412 0xb44231887514de) (w 0x34406c84190652 0x8dc11d8481162a 0x220408788551216 0x1bf4072803f1032))) (q (q (w 0x1b6c2078465115a 0x1bdc36e86d70dbe 0x4c02a88650ab2 0x21942748236809f) (w 0x12444940d180aa 0x2bc58a838f171e 0x254240892b114a 0x103c07286d90dbe)) (q (w 0x13c068885514c2 0x21942ac86f703ca 0x1c34459404980aa 0x1cdc2cb80491456) (w 0x13c068885514c2 0x1c7c37b80e503ca 0x22b402a88650ab2 0x8ec0b440498026)))) (q (q (q (w 0x2514087885511fa 0x283c440804f1246 0x1243b08093175e 0x154432840f0e3e) (w 0x11400988ad01ca 0x2202009c03f1032 0x4c01fc83104ae 0x2c9c04586868093)) (q (w 0x13e16d83cf089a 0x24aa02aca610e79 0x27d2045c419039a 0xdc400288890802) (w 0x2ec0c040938092 0xe2c5b28098812b 0xd8c1b086990d26 0x60204cc385132e))) (q (q (w 0x4c41880bb009e 0x22b2068c03b1112 0x2ec3f780d10132 0x6c009883110ca) (w 0x4c41888650176 0xddc02780568037 0xb2c0c083cf0882 0x1fbc1f1810905fe)) (q (w 0x100c00988310176 0x124432803b1112 0x6c42a890b047e 0x6e04988650076) (w 0x13e00980951061 0x26e4010815f1745 0x1b6406d87c508a6 0x26c41c880cb0dae))))) (q (q (q (q (w 0x86220840106e2 0x29842b780bd0a09 0x4c418823b10aa 0x36c0f18b3280af) (w 0x29c33a88f700c2 0x125c04583f707f2 0x226c29b853d0da6 0x21d42b785af140e)) (q (w 0x1b5c36c86dd015e 0x15c4d883910042 0x4c41883d50802 0xdc400d88a5021a) (w 0x13a010c0450092 0x1fbc45682db07e6 0x2ec5f188550806 0x4c418801b114a))) (q (q (w 0x84432803b1112 0x167c2cc40458092 0x2d441b186950d1e 0x2f8c0228067132e) (w 0x229401088650176 0x1bfc00988310036 0x21d400988b48037 0x8601d88890012)) (q (w 0x56a022c01b1032 0x32027c6990426 0x242c0c785cd0a76 0x10044fa8a6110aa) (w 0x1241b8868d08ca 0xff41a8815280af 0x3416781750a76 0xe4436d86d9019e)))) (q (q (q (w 0x101c11d8aa30faa 0x186024837107b2 0x1234449856b14c9 0x8e45a085af0cde) (w 0x1bdc121850b001a 0x18442a8a6109fa 0x1a34022886506e2 0x206402480131062)) (q (w 0x614418401b8036 0x23a00dc01b0026 0x116010886500ae 0x1140ec887f1159) (w 0x20c420080570b5e 0x219402483d90026 0x298439f40458042 0x16bc39786f50c22))) (q (q (w 0x222405088ad0d3a 0x4c418801b008a 0x1243ea885506e2 0x15e010886507b2) (w 0x2141c6847b0019 0x12c139806d0bc6 0x21941ec801b0cda 0x2bc116404b8042)) (q (w 0x20c41ec88b3072e 0x219402483710026 0x221c2e040678042 0x13f435788a514c2) (w 0x12c449856b00ce 0x142c42a80570dde 0xdc41ec846d0faa 0x11444480a1115a)))))) (q (q (q (q (q (w 0x15e024802110ca 0x194c2f1827300d9 0x298443689c11126 0x6c105823b10aa) (w 0x33c37b88a50db6 0x21941ec80a1115a 0x19e02288890042 0x224c042c56b05f5)) (q (w 0x33c03383910096 0x22b42d783d9000e 0x20c402288890142 0x1bdc45286db0026) (w 0x12e010886500ae 0x1b400680d70bc5 0x19b4159827304de 0x219445983d90036))) (q (q (w 0x93455840678042 0x178437b82430d46 0x16bc04288a50c22 0xf6400d8049050a) (w 0x21940098831008a 0x1e82042c4b50042 0x15fc02b408b88ae 0x224c3ea885503e2)) (q (w 0x22b40458875010a 0xdc402288890142 0x6c010886507b2 0x12c03340578092) (w 0x22b404288930afe 0x1b6c02288890142 0x1a34030404b80ae 0x12c0f8808f10aa)))) (q (q (q (w 0x284456808b10ea 0xf6400d80451112 0x84432804906e2 0x229405e81c48043) (w 0x6ec2ba82850dee 0x20643f788650b52 0x11600988310042 0x1f5442a8a61011d)) (q (w 0xdc41ea840113ea 0x8440c87ef10ca 0x11402480131062 0x1140a18888808b) (w 0x8440c80131062 0x12e0108340808b 0x229445683f50b9d 0x11ac50c89f503b2))) (q (q (w 0x100408a88ed024e 0x21945cc837107aa 0x15bc05e85af118e 0x22241d488750e06) (w 0x8440c80450096 0x4c41880490036 0x6e223805c8027 0x15e4256878b032d)) (q (w 0x1a02010c69d0ba6 0x94c3e88117005e 0x298c1b383690952 0x273a022c0e9087e) (w 0x10c501800d048e 0xb34271816510aa 0x6f44ae8421114a 0xe4c0db8915028e))))) (q (q (q (q (w 0x13439784470a32 0x210c36883651102 0x2224207839d0026 0x8616d80208093) (w 0xfd4462816b16ed 0x22945f68bdd0f6e 0x954075825912ba 0x2fac0098843075a)) (q (w 0xa7c55d404b8b46 0x2984311854316ee 0x2fb43db81b90c52 0x210c00288a5059a) (w 0x168c5f587030026 0x143c005404d8ade 0x19a438c83730472 0x12c073804d0dee))) (q (q (w 0x11444d80490042 0x210c2b784b50382 0x103c381839d0026 0x25ba005c0051112) (w 0x1bdc28e85290cfe 0x177421988808093 0x15442df872f01c2 0x41c024854b0dea)) (q (w 0xe7408680131086 0x83403540498dee 0x2aec1d6830f142a 0x82c31a868d0bca) (w 0x12345bb811f0532 0x12425184c10066 0x10c445286110dee 0x16145ab8beb0402)))) (q (w 0x1c0c2b7810d0b46 0x1a740028889081e 0x2c44980350fc2 0x4c421828b1062) (w 0x67 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990894183341555753),(1,3246811618302975180805),(2,532505),(4,106115154387097),(5,77076437406788092189663257),(8,436878303597690905),(9,169),(10,166075907614465588697128258145053869047829),(11,54981756125256),(12,531470389923471398),(13,77380661294719091818848434),(14,497709628789835538729289326688),(15,567032155332675947987733495910),(16,9408807862025627418720),(17,102266661773364),(18,824258248282677313),(19,74356907723997784650727572),(20,294037365848892825287949805487543343054935),(25,77076953915591919151800345),(28,106114214789173),(29,532533),(30,7932924209942987178080),(31,1523868),(33,102815948365981),(34,292184680126768727646720565273),(39,4538389963632011264004),(40,900812295524974729),(41,5010225646143304472153520015196312),(42,125352513601581),(49,12482781239),(50,1573016),(53,2361403943108284235792),(54,95668317397088),(56,77076142272401962486194272),(61,468396903785332753),(62,4353900032388126728239),(67,3914970572460414882511172729471108),(72,9445732885817342435424),(77,9445881521097653338208),(78,70125113921492577663877265),(79,4362559543),(80,1040449),(81,56628808704041),(82,122608030015637),(85,12482682916),(86,7121271975399778410649),(90,6778429469),(92,77378373754336014710923415),(98,218256615219229),(111,14831583285),(113,255046176642897876106415906820),(117,57728051781671),(118,160630559239894627827267003932194306654212),(119,688330328327437770552456183826),(120,217710416633932),(123,9076770979995400216723),(126,9039872980551437050009),(127,106115557138529),(128,792728652910952501),(129,33400585753651654000619397882621657175),(130,968374536876777616),(136,31433584114150981452881941),(137,531454995149824019),(139,391843405828882440),(142,30528771551544699405877252),(143,328785315336847385),(144,30240126771225),(145,869298640454582316),(146,106115691372670),(147,59929289924628),(148,35736879603729),(150,549504032302358547),(152,60480052191273),(154,797194311400996872),(157,77380661164108104548483225),(159,1026915284316102803),(160,2393581855892634985385693668630569),(162,3837377681474237734917),(164,9408947493956987895995),(168,31435797948645649376681988),(170,61026586763311),(177,3394466638984948949012),(178,468429893160771625),(182,572013781484757033),(183,9445602263833748250784),(184,33247747701406211737231398),(185,125356406538277),(186,75565907353110007013286051),(187,77078245480484180512456806),(189,4353931536691911606319),(190,1278074),(195,42540468498610615880803626381877649504),(198,1040413),(201,60755643707594021924831328),(204,495233748711197223085636001940),(206,12214247453),(207,77378373745326616365891728),(208,9003042538400419061913),(210,9445602263283858251929),(214,3246811620502199779345),(215,2804197858471418601501),(216,9003069581441411424420),(217,323985703767149297087097912463479293673574),(218,1765464384605634593),(223,53330676416541),(227,3914970575483209042370817207828533),(229,481942341511651369),(231,860270548868325417),(233,88521357631584),(234,102816082649132),(235,1103488024128643245),(237,9408681745840482754707),(239,88521223381088),(242,106113677893728),(243,77078097627279823683764368),(244,106115557187628),(245,106113677860960),(246,109961364054040),(248,53330676473901),(249,348491517230602595129756209967014588375081),(250,5906014237),(252,160630559199379336800078798352710310707204),(254,9445881518900173611195),(255,9445732885813583937617),(256,454914144798580761),(257,4353922552585622577225),(259,4649079464410648657936),(260,5838708761),(266,38085074460002242498494494),(267,572024228724326431),(268,591802139899875780942135099494),(272,55528894308381),(274,56826302738953347508969618),(275,1573044),(276,77379443782593024921575520),(277,396351403905458184),(278,5905817620),(279,896272957474005033),(280,125905424130092),(286,69218419633346648208646297),(288,347129557401156333856906268767491267608678),(290,73751596268466675493576725),(295,65289927264471310797054048),(296,50581091942425),(299,483357),(306,35893375125102029574022451082675167268),(307,16845856894),(310,2576118589657947365534468959125527),(315,9408708772937415811174),(316,100617059360870),(318,783718705347706983),(319,819747502366670951),(320,9003042535651170082964),(321,819750800901554279),(323,131403183644839),(324,100385219867263568741430372746894650187452013447738141611951071254),(325,237593),(327,9076667383459068944550),(328,50583642505236),(334,17282053246340229431258824854869319698),(352,463904850170945558),(354,247727119315181573),(356,3800358072196287201305),(358,15301681193),(363,75564985015906321535549584),(365,141304358510688),(367,92363339210797),(371,630829),(374,1783460091014864912),(377,6778363945),(380,477900170198904720785665065101),(382,3726679174595454640148),(386,6778789961),(388,349852647286565371566151143335132010848358),(389,70125113998062017867710609),(390,30831076779911655041810436),(395,21103888019892889526434536163423567876),(399,9003042532902390931589),(400,9076766468696171503718),(401,1031427131153162388),(402,139654017663153),(412,73752924343958093623959572),(416,1245249),(428,9002857885317668741268),(437,30225064149928122012286980),(438,999521),(442,73751411801025943297998980),(452,1648386740300103743),(456,846777897163456660),(461,463904850171019305),(464,102265320046633),(467,34088551759894),(471,9002835366218879410324),(473,869294244891959449),(496,302093036734698111710867800108),(498,257522660704686531363129729047),(501,106114550341728),(503,75869171848201439781527702),(504,636372513937346227216120504460),(506,7181475932),(509,855787295844155546),(521,9445602261084834996381),(522,4095668131704727093292),(526,58337681405930114869600409),(534,50583373553684),(535,3800358068347996520473),(536,414379549128859653),(537,2393470426779775550215495604109316),(538,499956736397221924),(542,125906229436562),(553,9076640358562769789097),(560,999917878961954963),(563,77078097667812220329992339),(565,6107627540),(591,65289410742128094764662880),(598,118210990497894),(601,14362927207),(604,122608030015634),(605,32039854976019254292553746),(606,3244077),(607,3557179437),(616,9002880403315805683860),(621,222658218901580),(622,15906668763),(627,40877493286893090413891211649672708113),(628,842272647731716245),(635,17281079596588255268336518619606491154),(636,114912388055181),(642,59379533717524),(646,257522056795273637245166436356),(647,1220705),(648,114912724066400),(650,2080865),(651,114912455172192),(658,4353854988144777551891),(661,9224227824150619988131),(675,77075957800462572558901392),(676,9002835366219483422873),(678,549710667369599465110792233001),(681,8117436684470956949532),(689,117661167190105),(690,62870636617056572025176197),(692,8188108877),(696,109961364119641),(700,119311441666144),(701,119311441272928),(703,119310501748832),(707,2576128493783130481337993691283497),(709,55528894341161),(711,8154447287659701805158),(712,8154447273364238590130),(713,77378373745328265700417696),(714,65288783476246955034738784),(720,334869920387723469511734305750776665530450),(728,436900847076179985),(729,121510732996704),(730,121509793472608),(731,121510666272865),(732,66498041368793302781075596),(733,121510666215580),(734,617050326306177060),(739,5838905373),(741,106115557138460),(742,7121289988699245977733),(743,21103969179243074555277377280701726750),(744,140202699612256),(745,140202699579488),(746,122609976205408),(747,140202699120736),(756,8449455562006669402260),(757,141302211256416),(759,141302211158112),(760,141302077005920),(762,9445732885817342951520),(763,8191345279406278180960),(764,9445732885817342558304),(765,9445732885816805687392),(776,15369789542),(778,6510280772),(781,77379443782593027605930080),(788,257522056795273634496387366916),(790,128106527785063),(792,1062977070777794724),(795,67626139844676),(796,131407344443495),(797,9003074085041038721126),(802,131404995551334),(807,128108406833255),(808,9076870065234516426854),(810,7121271974300131467285),(815,97318323159199),(820,128108474212454),(826,100067035111527),(827,17614096578914882168398323998517305364),(830,9408668240540769443993),(832,216056316706820),(833,16577388646),(837,16577650790),(840,77075810226508333615022182),(845,91),(846,17114783846),(848,9076870049834910638119),(850,119687567288489461315674144),(858,140203773485158),(859,140203772993638),(860,628947292881546842220405260390),(862,54429986775078),(863,30240126844950),(892,9003074083389892231270),(893,69826908110910),(899,434221),(900,9798975523),(904,7121267469050499432550),(936,5071211524843159262822410688315495),(940,1153061708313116862),(943,794677),(944,17249058913),(945,8117409660681015500948),(948,213862125879372),(949,8191327264457543041126),(953,220459195646028),(954,217706389553168),(955,434205),(957,3252489),(964,51682885427225),(966,5071211524843159262822961450909799),(970,216057726263300),(977,71939646556238516089069670),(978,486444289992532009),(979,216061149134924),(980,29140078370841),(981,3252519),(987,55531511939149),(991,3252551),(993,38083524784860919274651664),(994,9076667381809868628118),(1004,4021867644610805334060),(1005,794683),(1006,217710416576588),(1008,13422633001),(1009,3959857177),(1012,328789163828871193),(1018,3557007385),(1019,9002857884217016221828),(1033,7121285486199130292377),(1035,794644),(1078,59380406493220),(1087,8523710556),(1116,103915995889692),(1117,17114816716),(1120,884795),(1122,3911115109376611991556),(1124,3959857188),(1125,218255339962372),(1129,3959857172),(1133,65288783476248604570755222),(1137,29140413947945),(1141,73751374894025347125452948),(1150,8188166241),(1154,9003056068991047327908),(1156,69218419556783805007446152),(1159,9002880406064584663187),(1163,1031427681110368419),(1166,106114751733918),(1173,106115691405456),(1176,30240126828564),(1180,486445941139071012),(1181,753723),(1182,8523653165),(1187,12550824068),(1192,140200686117008),(1197,905319193217540233),(1199,842268798232952860),(1202,140200551866512),(1203,6789217065776431997081),(1204,9408708773487305965718),(1215,14362542169),(1216,753715),(1217,69822948237334),(1227,1040492),(1228,1153061708312854623),(1230,59380540940324),(1233,131403519107230),(1238,50581092016169),(1240,9002880405515030405284),(1241,8449478083303542390937),(1244,9224241334949502181530),(1247,815242252062326828),(1249,7932928714643804045465),(1250,32439150157865),(1251,71335294173757310690951308),(1252,328785314464317460),(1253,8154384221869138354346),(1258,968378385771700377),(1262,3246955742287815188500),(1269,56631627194409),(1273,468429893160738821),(1278,35737148137504),(1279,8449478081654275063981),(1281,106114751766686),(1283,6174728212),(1290,16624427273292065200537604),(1292,67626139844628),(1293,4381456086801774447661337595478057),(1294,53332220198932),(1301,7121271974300132548756),(1309,8523620381),(1310,6510043165),(1312,50583440891933),(1313,3246874668697624141832),(1316,66497856833785376866992273),(1323,6174449684),(1324,1040476),(1328,15301713965),(1330,6174736452),(1334,30240126902313),(1336,106115691372688),(1337,77378373745326614822183049),(1339,2080860),(1343,1810559),(1345,468429892154064917),(1349,6174728260),(1352,55529028624425),(1354,3691421725),(1359,1040481),(1361,6936804533563640979589),(1362,50583440891923),(1365,463904850171043881),(1369,3837170490052855488520),(1373,292172589650920822259486687236),(1374,633902378359595103553795276825),(1377,35738289020969),(1384,178672921362436),(1386,463926291654434857),(1393,3911115112128210075664),(1394,396339309344661509),(1396,77378373745326616365867168),(1399,53332421574676),(1407,463901001746030614),(1410,9002880403315805757604),(1418,99516675235989),(1419,468400752277372933),(1424,486445941138989091),(1432,1148524020133961894),(1435,3579064683011458121748),(1436,468400752277348360),(1442,77380661164111953510441120),(1445,414376250258464787),(1447,3837377679275214405637),(1450,486445941139406916),(1454,53330676359185),(1458,745501),(1460,14499672296930857369604),(1461,216056316764181),(1467,16624242828372074685399044),(1468,876589),(1469,74356059205296692592320662),(1470,106114550341789),(1478,6509994013),(1482,6778429485),(1484,59379802636308),(1487,100617327624324),(1489,117658147291287),(1490,74356059178275094559613072),(1494,9002880403315805626516),(1497,9408668240540568117395),(1506,1112518865903722660),(1518,3579064689608527888401),(1522,53332220084244),(1525,50583440662547),(1526,3837377679275214446597),(1530,130307497607341),(1539,14832533568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd6c1b2801b1101 0x121c5bb81348037 0x12655d84190456 0x2ce416e850d06d5) (w 0xcd41ab84e50fd2 0x26c24386b71176 0x12403a89510eb2 0x210c01a87030ade)) (q (w 0xb6c2e9801b0026 0x290a024c0051112 0x165c0ff404b8166 0x1242498431098a) (w 0xcc0f282db0ba6 0x14444840f0702 0x224c01a804b0fc2 0x210c14588310016))) (q (q (w 0x22ea019c56f0026 0x6c2fc8abd0b6a 0x16fc002888905b6 0xc3c3e1401b8f12) (w 0x2ddc2198299074e 0x6ac0c5801b17ba 0x1e2408b81190182 0xcc44d858301d2)) (q (w 0x224c3f080350096 0x4343a0869d0016 0x1c0c00988430ade 0x22241458831081e) (w 0x1bdc35c400b800a 0xce00585148037 0x1d8a024c00b14ed 0x10e42e7404b89d2)))) (q (q (q (w 0x72c3688587009b 0x6c45282cd02ca 0x15bc25a80451136 0x22b438f8703073a) (w 0x16ac2ce80131086 0x229453087a4808b 0xa2202bc0131086 0x1763818439074a)) (q (w 0x14b4299826d1391 0x1aa432884a30982 0x95412e805d0e8e 0x1c7c381856f000a) (w 0x1ce2030c0351566 0xd408f829905c6 0x3a410b828880cf 0x174030868b1136))) (q (q (w 0x187430886f700ce 0x11444987e100ae 0x41b8804b10aa 0xcc0f280490b2e) (w 0x103c00588ad0e3e 0x15bc086828b1062 0x1444480131086 0x8ac3ba400b8e06)) (q (w 0xb0419f83371196 0xf942178ab30436 0xce13080350592 0x1e243a181950875) (w 0x1b441b2863f094e 0xc6c3e087d1000a 0x285419f84f6808b 0xc6c02283ad01ce))))) (q (q (q (q (w 0x984089821b0d02 0x3a42534049841a 0x12435e83a70c7e 0x86c10686810fa2) (w 0x112024c2610226 0x3b416083ad0f2a 0xa5c03d8435005e 0x4c42b780330092)) (q (w 0x1c0c130865d0226 0x2dac00186808067 0x44c1d68367008a 0x1fc035400384c2) (w 0x1160028ae5162e 0x2bc19180a31101 0xc414c807f0236 0x11407180ed114a))) (q (q (w 0xc6c00180e901ce 0x98432e81310ade 0x210c01988550e06 0x11434040038026) (w 0x129c14e87d10622 0xd9c31f80e901ce 0xc1cd86bd074e 0x197408981310ade)) (q (w 0x210c019870304c2 0x12440a040038026 0x24142f440458402 0x277426280af091a) (w 0x1bdc01a807f0106 0x39c11582c08093 0x114452804900d6 0x10bc316820b0622)))) (q (q (q (w 0xc25a80350592 0x4c40198855081a 0x1c0c005865d04c2 0x222400988430ade) (w 0x54429c4003800a 0x79402180008017 0x165c2d78831162a 0x222408680131086)) (q (w 0x188c5cc8035800a 0x19541c882fd0016 0x2fb4206820b0422 0xf241b789ff114a) (w 0x14444800310ea 0x4c421865d0ade 0x231401a8bea808b 0x2294009884305fa))) (q (q (w 0x10341c8836f13fe 0x21d41e4865508d6 0x15bc00288890006 0xa5421a83468093) (w 0x12412d863d00bb 0x11ac27387a70f76 0x180c58286550dae 0x1a54347856f17da)) (q (w 0x1bfc32e8045133a 0x27fc45280131086 0x21d41e4836f10aa 0x12600288890006) (w 0x96c31e807b00b9 0x19743d388c50f76 0x3404b869b0dfe 0x1a540248235048e)))))) (q (q (q (q (q (w 0x2fb4022899d0d1e 0x21544ff88a50c06 0x1444483c90ade 0x1974001887506de) (w 0x20c2022c0131086 0xe5458a8049845a 0x22241e4856f122e 0x17637b836f000a)) (q (w 0xcdc12f807d02e1 0x12ec3678677086a 0x2fac29b86930d32 0x22042d7850502c6) (w 0x17420784011062 0x229437b824508d6 0x197437f804513d6 0xf2400988430ade))) (q (q (w 0x14444800310ea 0x17417988a4808b 0x22240098843081e 0x1262b78049000a) (w 0x18ac36485330e6d 0x22941668a6102ca 0x20c41058bad0dee 0x12405780bd0caa)) (q (w 0x22241e480131086 0x21c2404049800a 0x2df40038bb30152 0x9dc13c8225162a) (w 0xf2422689691662 0x1aa003c40d06de 0x1ec14a87470622 0x226c12a8419042e)))) (q (q (q (w 0x2a423083c30782 0x60c11285f10bd6 0xbe4105823502f2 0x27fc166840d1456) (w 0x4c42183c906de 0x1c7c37e88550826 0x47202ec88903ca 0xd423581ef17d6)) (q (w 0x15a402e80af162a 0x1c45687610e3e 0x15bc5f686830826 0x21544ff82cd114a) (w 0xf241b780450092 0x14444800310ea 0x22b2003c0131086 0x38459b4035831a))) (q (q (w 0x224c01a89690042 0x16bc10482011136 0x15bc0038831017a 0x12442a89ff114a) (w 0x21d41e4836f008a 0x210c00288890006 0x17341ba40038026 0x5a002c3d7121e)) (q (w 0x199c33185a30ace 0x21d2003c0131086 0xc7c00bc32300c6 0x22e201ac6f701ae) (w 0xc8c3fb8881147a 0x11642a82490dee 0x2bc06a8a1902f9 0x215401a80448093))))) (q (q (q (q (w 0x22042048358806b 0x6fc3ed88751062 0x1bdc01a81f105be 0x159c2d180130092) (w 0xdc19d829a806b 0x1e9c3bd85e7036a 0x3c45718623092e 0x1cfc5328b5d0d36)) (q (w 0x168c1fa87b7060a 0xac0208892806f 0x2292015c48d0922 0x210c0038035006e) (w 0x1e2b388190026 0x1bfc38083211135 0x119c2d088ac806b 0x21d201bc6d70dbe))) (q (q (w 0xc842be80f7045e 0x1b5c009884301fa 0x17634d81f8808b 0x226c01b88750fb6) (w 0x26fc04b8035008a 0x125c05785310722 0x173430a84911126 0x215420680050dae)) (q (w 0x210c166873f14c2 0x168c1eb88a50026 0x1c2201ac8190ace 0x1f7429188cb008a) (w 0x281c57785371136 0x103400285cd006a 0xfd439f8a6110aa 0x224c24b85a30f6e)))) (q (q (q (w 0x159c40c86150922 0x1bdc0d04035914a 0x222401a80ff006f 0xfa003c819000e) (w 0x2bc19c40358802 0xc7c21e800d09a2 0x16bc39280550dee 0x103c20088311102)) (q (w 0xdbc38a8b4508ce 0xfe0f5813b10aa 0x206401b840f0069 0x254435b8998806b) (w 0x226c0818029061a 0x842bf848d092e 0x27ac4498b210c56 0x1c0c02b8a61043a))) (q (q (w 0x4ec038887510aa 0x7ac1eb82db007e 0x4c42182cd114a 0x161c18b804c807f) (w 0x21b449c84970c0a 0x82c315899d0c4e 0x16bc2ce88310766 0x1c7c37e8b2110fe)) (q (w 0x1ca022c0131086 0x26fc02380f303ae 0xe440c981331102 0xa4436a80af06ca) (w 0x7ac1eb859d0a42 0x15fc42a85cd000a 0x1b5428f80ee808f 0x23143c8836704b2))))))) (q (q (q (q (q (q (w 0x224c09680470ee6 0x210c24b84910c3e 0x11e34788190026 0x25c05789bf0721) (w 0x4c42186290016 0xcd420c841c8017 0x14d4418829b0b0e 0x31c00786d10c06)) (q (w 0x2d3c4f982231506 0x48c2e680470016 0x114530868f10aa 0x210c16683d70702) (w 0x22942b486fd0026 0xd401f88ad0e3e 0x17c4013400b9032 0xbe44df85b901ea))) (q (q (w 0x95c41880d50766 0x204c57486d71102 0x215420680050b9a 0x21d449e81eb07ae) (w 0x229401f88ad0016 0x1640c8007006a 0x2a8c5248547137d 0x20c445c80d512ce)) (q (w 0xf3442a85970b5e 0x9542de84d68017 0x1a440f3864f0966 0x224c2bf802900de) (w 0x2a2c24684910c46 0x1cfc01e889b0e02 0x1c5433e800b0092 0xbcc166836f079a)))) (q (q (q (w 0x2e0098843114a 0x16bc41881df0095 0x271c271400f8b2e 0x16cc2da824700be) (w 0x10c0ed804b001a 0x172013c40703be 0xa60a2822d016e 0x91c02f802b16a9)) (q (w 0x76c013800d0d1a 0x12401488310086 0x1c0c04f8881001e 0xbcc42a800b10ea) (w 0x4c42188a5059a 0x3542a480168017 0xc8c440400f8dee 0x20c42d782570092))) (q (q (w 0x12ec172400f801e 0x8b405b81610626 0x27f41738ac3035e 0x9a200bc69b16f2) (w 0xb9432e80eb03ee 0xb1a013c29b0526 0x224a014c2e11182 0x1be425586530986)) (q (w 0x1c0c09885250c76 0xba434683af10ea 0x82c10684bb0052 0x1e403b8081004e) (w 0x20c40e480d500d2 0x1ed43fe8389002e 0x1da426d82150f3a 0x1a6c3df87ab0312))))) (q (q (q (q (w 0x12f417389fd16f2 0x3c42a82df1586 0x284456800b0dee 0x4c42180051112) (w 0x23aa002c0071032 0x2b54256400b86e2 0x1bdc2a588a50946 0x27c440800b0dba)) (q (w 0x28445685d30e26 0x82c06a83b31112 0x7e2005c0131086 0x298411186231696) (w 0x16bc0098843114a 0x5ec2128206801f 0x1bdc18481310736 0x26043658721001e))) (q (q (w 0x4a434d873b0e7e 0x1c0c0098843073a 0xc22007c8ad0b5e 0x3c32e82cd0dee) (w 0x174c389872f030e 0x4c42180a1115a 0x22040058831073a 0x137423c82fe801f)) (q (w 0x6940ba852b059e 0x33c06b8855001a 0x22941c886d9043a 0xf5c4d984011362) (w 0x22041b8800f1112 0x3e10580131086 0x3a00bc0210035 0x155c005883104ae)))) (q (q (q (w 0x156c44d856b1126 0x2224012801c8017 0xf344ea824f1386 0x28c3b5400f86de) (w 0x210c22d80fb1102 0x16ec24f401b8026 0x52200ec4ad0b1e 0x28c09888810d52)) (q (w 0x17da012c0131086 0x1444036895b0432 0x1d740bb84e30d6e 0x152c07d86eb0a4e) (w 0x174c01284ad0ed6 0x90427140258e26 0x1e8c20485b50cd2 0x256c397801d0b1e))) (q (q (w 0x116403685170bee 0x22044b282290e9a 0x942e9801b013e 0x3c43a80a1115a) (w 0x15ac449855b1136 0x206400380050aae 0x9420c854d0006 0x210c05088ad0ba6)) (q (w 0x3c43a87030026 0x15ac449855b1136 0x206400380050aae 0x7cc440401b8006) (w 0x210c16d871303fa 0x73c09b40258026 0xa5c19a802d0902 0x5b44408401052a)))))) (q (q (q (q (q (w 0x4c43548025115a 0x4c421865d04c2 0x17da012c1eb07ae 0x145c2df8595003a) (w 0x24ac222874912b6 0x7ac1eb84190886 0x9943508294803b 0x6cc24283350bde)) (q (w 0xf5c200801d0902 0x9e256868b03d6 0x260c41880e111b5 0x1a241fb402984ae) (w 0x9c24083250e62 0x22041b88401003a 0x2294166871f0052 0x940108017115a))) (q (q (w 0x6c44483d703d6 0x3c43a87030016 0x15ac2ad88931136 0x206400380050aae) (w 0xe00988430006 0x2152002c40d10a9 0x104442a40078816 0x3e1a988548017)) (q (w 0x215200bc2dd082d 0xbfc42a401b860e 0x8634f8854803b 0x2152012c30310a9) (w 0xb3c42a4027869e 0xae02f88548053 0x2152016c34b10a9 0xbdc42a403585de)))) (q (q (q (w 0xfe02c8854807b 0x2152021c05b10a9 0x40442a40459212 0x1264098854808f) (w 0x2152025c9cb10a9 0x280c42a404d87e2 0x15e16e828680ab 0x4fa02cc1b110a9)) (q (w 0x75c42a405b85ba 0x17e2c9885480bb 0x2152030cae910a9 0xb7432f406382ea) (w 0x1a65fa885480cf 0x2152035c1c710a9 0x4c421406d847a 0x1c646582ec80df))) (q (q (w 0x1eea03ac35d10e9 0xbc1a380ed16d2 0x10d414b807b052a 0xbe32e82610e06) (w 0x4600881ab008d 0x20c2036c02700d9 0x1bdc140407783ca 0x24c408886be80f3)) (q (w 0x20c203dc20f04b2 0x29cc099400b8016 0x219401d8c0680ff 0xc113403b8006) (w 0x20e53f80008103 0x230434d85ab0029 0xd7c46988c91276 0x11c00ac7770aa6))))) (q (q (q (q (w 0x21e0c18830810b 0x1c7c51d806b1061 0x174c456406b88ca 0x1e00388308117) (w 0xf02047c75f10c9 0xf241b7828f0172 0x2562e888ac8127 0x5ca044c08909f1)) (q (w 0xf4405640978026 0x17e0f4805e8133 0x18a04dc57f049d 0x1c04101406386fa) (w 0x29e38a88ac813f 0x22b2054c7131159 0x1cb445640ad8e56 0x2de34e88ac8167))) (q (q (w 0x22b205cc4571159 0x176445640bb888e 0x32e22f88ac818f 0x22b2067c44f1159) (w 0x116c45640d188a2 0x36622c88ac81af 0x22b206dc6b51159 0x175c45640dd85b6)) (q (w 0x3963ac88ac81c7 0x22b2073c7551159 0x1d043b040e98eae 0x3b60a5883081d7) (w 0x20c2077c1671061 0x53c41840f1828e 0x35606a883081e7 0x20c2066c0cd1061)))) (q (q (q (w 0x77441840f7880a 0x3f60f0883081f7 0x20c2069c0d31061 0x10c418402b8056) (w 0x3fe0e888308087 0x20c2080c1d31061 0x5e4418410382fe 0x4260ae8158820f)) (q (w 0x5a086c15d02ad 0x224043401782ba 0x24408080728113 0x3c40d440918bf2) (w 0x32c074410188aa 0x4e2065c6d90dae 0x392020c04101a6 0x3cc1fe410f8d52))) (q (q (w 0x18e003802900c6 0xfea088c0b901cd 0x89a01ac103006a 0x10c08141158702) (w 0x29c09280e8822f 0x4bc2bd810a8233 0x33c039410b8272 0x172c245411b81a2)) (q (w 0x15bc0f6411d80ee 0x4460538110823f 0xddc138805308a5 0x48e0ea83f680a7) (w 0x34e01580d3010d 0x4a609280dd0911 0x140427a85650035 0x22c074403f807e)))))))) (q (q (q (q (q (q (q (w 0x4be050885c825b 0x4ce00380f107f1 0x36613380d90245 0x35e13380d70265) (w 0xfaa02bc057077d 0x48e2418485005a 0x67a099c0fd00e5 0x18407f80fd00aa)) (q (w 0x494053809280c3 0x4d64af82d68127 0x64a09bc0fd0901 0x1fe0f5857f00fe) (w 0x462028c08d00a1 0x2ec073408d812a 0x24ac01e83fa812b 0xf607981170206))) (q (q (w 0x152031c37d00c5 0x40e074848701c6 0xd209cc475008d 0xf3c240403581e2) (w 0x34402a413b804e 0x4f624580d1890a 0x12c01f80290019 0x41c07980ed0b6e)) (q (w 0x251a014c043010e 0x1c08383f90056 0xfe13381108057 0xfc05c805707fd) (w 0x1ca01fc0a704ce 0x1e00380d701b2 0x182025c0e30195 0x144085405787a2)))) (q (q (q (w 0x1fc242805b0332 0x3541eb8391023a 0x462028c5cb00ee 0x15407180f907de) (w 0x38c0d4405b8252 0x1fe002809280c3 0xfc04680f50219 0x19c13383770f8a)) (q (w 0x122424280a7002e 0x3740f583d1024a 0xfe071810e802f 0x33409584b90121) (w 0x19e0218087022e 0x22940378a9110c9 0xf5c09e40918006 0x1600280dd03d6))) (q (q (w 0x2dc05680db01cd 0x2e609288748127 0x2e409183d110e9 0x32e04080dd0016) (w 0x1c4407186ed0231 0x32c1108864819b 0x1604088a5000a 0x32e03b800b090d)) (q (w 0x1604880051031 0x4941e881eb00b5 0x37441c8807014e 0x9f41bc8b7a80b7) (w 0x16a06bc0f90132 0x160488081000a 0x16e04880b90101 0x2292028c05110b1))))) (q (q (q (q (w 0x172c43240b98b16 0x2e402883d1090a 0x2040f5809101ba 0x5a028c05b000a) (w 0x24402888750006 0x20640378081000a 0x1460018864800b 0x14202dc20910c1)) (q (w 0x24645288751522 0x1fc04580b500b5 0x49407180550196 0x1404888a501ba) (w 0x25c05540058102 0x1408c826710ca 0x20406e809100fe 0x2e54028400580de))) (q (q (w 0x16002805b914a 0x10c08b80a5010d 0x16009800480ff 0x12043c0a90259) (w 0x1a002c003011e 0x66c4d1408f8de2 0x25407484850906 0x24613380bb01ee)) (q (w 0x4da04ac0f70f19 0xddc0788135123a 0x29c1e784531372 0x25e07b80bb04ce) (w 0x120c24580fd0235 0x46c07f8484814b 0x2d607f81328157 0x34202bc00b00ad)))) (q (q (q (w 0x154a05cc0a501f6 0x34602380df1276 0x1c00780fd008d 0x2ac02a400786ee) (w 0x29600580a5001e 0x3a2055c0ef07f5 0x2a605480b3018e 0x31e03981d507f5)) (q (w 0x1206cca9f0009 0x75419940db94b2 0x36e2d780da81cf 0x1c7c01d808500a1) (w 0x1bc00280a100b6 0x1604080db00ee 0xd6005803500a9 0x1b7c36c805d0269))) (q (q (w 0xd4065405b8016 0x36400240a180ee 0x366021892a800b 0x1cc0ea80ab0049) (w 0x3fc07e80551256 0x187400240258016 0x142e5803680e7 0x374059808c806f)) (q (w 0x2ae3378004811b 0x12059c49b0009 0x184c00240db8dee 0x3b6318800481d3) (w 0x12077c6350009 0x8400240f18c5e 0x3d603984988043 0x12085c6330009)))))) (q (q (q (q (q (w 0x1cc3ec4045808a 0x43e5e28004821b 0xf8202cc0590009 0x1cc20a411180e6) (w 0x1a6034800480e7 0x1200fc01f0009 0x8c4002406d80da 0x1603c8004823b)) (q (w 0x1e643a81211031 0x1ba03ac07511c5 0x7a4081412194da 0x40e06e82670176) (w 0x2202091c12110e9 0x2194096c06f138a 0x3fc49580c68267 0xf6079803d01fa))) (q (q (w 0x7a454a8a3d10b5 0xf403440c78016 0x22042a98047004a 0x31c09ac46501be) (w 0x168c3bb893b097e 0x3b2063c86506ba 0x31c43a40b38166 0x168c31b88fc818f)) (q (w 0x3c4246868d0ace 0xc06340f18216 0x364083410b8102 0x2c39980f30056) (w 0x3c49580348057 0x36606f8047006b 0x37c38f801500dd 0x119403b804708ca)))) (q (q (q (w 0x2194091810b10ca 0x41c08a812e820f 0x15408d80ca820f 0x1dc06e80e300fe) (w 0x4ac044407f8016 0x37403f85f88113 0x15fc044411580ee 0x37c03f81150bf6)) (q (w 0x40c00580a507be 0x1dc06e8465016e 0x41c00981230216 0x1440ce808110ca) (w 0x2de0ce80508113 0x45a044c0030111 0x12044958043009a 0xd602f81e9006a))) (q (q (w 0x36200fc3cf003d 0x1dc1a088650e0e 0x13604188368087 0x440387e31075) (w 0x132041c34101be 0x1dc37e871f003e 0xe4041401f8086 0x22403b8043003e)) (q (w 0x7e0c68065153e 0x4d2003c465000d 0x24ec38380398016 0x138a021c5a310ca) (w 0x40c03f85fb0a22 0x2062026c07701ba 0x20e03780658f52 0x24c43280df009a))))) (q (q (q (q (w 0x1a0c021808d01ba 0x22400f812508ca 0x168c49d8038809b 0x19142aa403990ca) (w 0x41437686eb078e 0x1fc2c1811901ca 0x40c016800f022a 0x22409286830196)) (q (w 0x37c041807701ba 0x119402688650086 0x1fd440c401f803e 0x7e040801f10ca) (w 0x3c3888ba5173d 0x11943418047005a 0x3ec00580d307a2 0x2194383846501be))) (q (q (w 0x1ba021c01f0112 0x10a026c5a3135a 0x33402a407f831a 0x3740f58129001e) (w 0x20e1e880c9102e 0x24041804d002d 0x224021807f10ca 0x7e0018081003e)) (q (w 0x10e08480f900c1 0x216a026c0e909c5 0x7c42c88370146 0x26e45d1875080c3) (w 0x13a03fc01f01ee 0x1cec40380b1017e 0x13e4d68a570e7e 0x27203fc26700fd)))) (q (q (q (w 0x1aac21d40838506 0x70c3e082990d4a 0x285434088cb0062 0x2bfc08981550322) (w 0x1ec13081311556 0x7c37f865d058a 0x2ac01080b28063 0x20c02d4021823a)) (q (w 0x47401380ab00ba 0x19d404e407b803e 0x13407983fd05ae 0x3dc07886e90de2) (w 0x1ea026c01f0156 0x8402686d900c6 0xd2010c027023a 0x13607b803d004a))) (q (q (w 0x2d4495805501cd 0xaa031c0fd01fe 0x3c047402b8a1e 0x13ec00d80ef01d6) (w 0x1a401a85b70a06 0x6e07b805f0056 0xf413f82050b21 0x94031892b00d2)) (q (w 0xae00f80f701fa 0xac00d820b005d 0x202441b81310d52 0xf7c25a846510b2) (w 0x9200dc01f0042 0x37c06c804d00d2 0x6450e402588ca 0xa424080af0832))))))) (q (q (q (q (q (q (w 0x17402d80b5001e 0x216441b801b04c2 0x3dc01083df004a 0x6600f85670dfe) (w 0x3dc432806b000d 0x1c1c43240078032 0x202401988368033 0x13a00dc01f10b2)) (q (w 0x4c00d80218b46 0x3ac0b7401b800e 0x25c1e78053016a 0x142012c44101ee) (w 0x1c00d80250042 0x16c41318070800f 0x3842df83ad0756 0x30428e85510a96))) (q (q (w 0x14d426684c710c2 0x12340228a8b17ca 0x74076810f0cea 0x2fac39288fd0d1a) (w 0x2164404885b06ca 0x159c37f811d0156 0x203200dc01f0b46 0x168c00d893b0022)) (q (w 0x2c013828508ca 0x2034018883a8023 0x168c030893b10d2 0x1c23280110ace) (w 0x1c9425f885a8023 0x1c008836d0d9a 0x29c405a813a8023 0xf3c157830b04e2)))) (q (q (q (w 0x2c0558027023a 0x83c56880f48037 0x2e645f28127043e 0x203441d80c304a2) (w 0x168c0288aa51276 0x1c2b3801b096a 0x1c01140118022 0x1e00180110e0e)) (q (w 0x3ec23280d910c9 0x4406880608023 0x168c03680fb08ca 0xb406b80548023) (w 0x3ac05381250902 0x1b407d83d100ae 0x4400f800b000e 0x26b44324011800e))) (q (q (w 0xdc00885a300de 0x3640004007800e 0x2194000c46501be 0x194432401180ee) (w 0xc003806f0022 0x5b409a88648023 0x28200dc01f0016 0x219401d81150272)) (q (w 0x2e406e807708ca 0x1bc2bf801b01ba 0x21d400380110016 0x26407c8a1a803b) (w 0x2194023833500aa 0x1dc232801d07a2 0x44037865d0afe 0x7600c801f000e))))) (q (q (q (q (w 0x243c00280410019 0x36c2e580d507ae 0x1dc008857f003a 0x10b44304005800e) (w 0x2e340284007817a 0x7a43c6400d800a 0x7c09280a704ce 0x762d780048023)) (q (w 0x8602885c71135 0x17d200ec01d14b1 0x2b427185110076 0x186c08d80a9010e) (w 0x3406e85790116 0x1400388088047 0x16bc011897f1482 0x1e001801d000a))) (q (q (w 0x34002809b016d 0x1600380050042 0x3c02a8ba50085 0x2340948049005a) (w 0xf440928017014e 0x2192003c1eb0012 0x142b8803903ea 0x1c9400a400d8032)) (q (w 0x124240888101be 0x3ec1e884650016 0x99c04a401580de 0xf440048015025a) (w 0x5600f80a7024a 0x26b451e80111101 0x219400a806f0b52 0x34063800907a2)))) (q (q (q (w 0x6c43a4009953e 0x36432806f00f2 0x462328077008d 0x4142ea81010741) (w 0x44016800f00aa 0x2444d818d00ee 0x1c1c006886500de 0x1dc000400d90ca)) (q (w 0x6432806f0012 0x17242a081ad0ee9 0x1d14408807d018a 0x1cc04f867b0df6) (w 0x2d94278810d0222 0x1bfc00089970e76 0x158c037865d0e3e 0x2194002800d0a7e))) (q (q (w 0x64328707003e 0x1194432803b0109 0x2400c871f03d6 0x1fa000c00100de) (w 0x292006c0a7024a 0x219403a80dd00f2 0x4037828507be 0x16431c400f8012)) (q (w 0x38c025820b01ca 0x32c19a80550fd2 0x4600f812501ba 0x4b413380870019) (w 0x224c40c862d0022 0x24037828501ba 0x40078125000a 0x21940fa801f10ca)))))) (q (q (w 0x4c2002c005023e 0x32c0378055007e 0x19a006c01f01ba 0x2ec08d80cf01be) (w 0x2940058875001a 0x2a540f580dd08ca 0x2194090800b90ea 0x3403a8838801b)) (q (w 0x443280130016 0x4ca005c009000a 0x29c00380570122 0x1400580dd07a2) (w 0x20400180090002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450098 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z845 65),Z1527,Z2488⟩,⟨⟨(R u7 Z343 7),(R (R Z4061 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z968 u67 67),Z1653,(R u37 Z2719 37)⟩,⟨Z532,Z1125,(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z703,Z1288,(R (R Z2270 u106 106) u124 124),Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3962,(R u65 Z66 65),(R u65 Z66 65)⟩,Z879,Z1557,Z2548⟩,⟨⟨(R u1 Z401 1),(R (R Z4149 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1000,(R (R Z1763 u97 97) u106 106),(R (R Z2800 u120 120) u126 126)⟩,⟨Z575,(R u71 Z1161 71),(R u57 (R u42 Z2070 42) 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z746 71),Z1353,(R u42 Z2340 42),Z3475⟩⟩,⟨⟨⟨Z182,Z3993,Z182,Z182⟩,Z904,Z1580,(R Z2619 u179 179)⟩,⟨(R u42 Z455 42),Z1041,(R Z1842 u164 164),(R u57 Z2919 57)⟩,⟨Z609,Z1196,Z2188,Z3211⟩,⟨Z775,Z1390,Z2383,Z3608⟩⟩,⟨⟨⟨Z293,Z4026,Z293,Z293⟩,Z926,Z1604,(R u60 Z2661 60)⟩,⟨Z493,Z1083,(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨Z663,(R u57 Z1244 57),Z2232,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z798,(R Z1445 u124 124),(R (R Z2456 u64 64) u176 176),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,Z1532,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4075 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,Z973,Z1657,(R u101 Z2742 101)⟩,⟨(R Z541 u67 67),Z1129,Z2011,(R u57 Z3012 57)⟩,⟨(R u7 Z713 7),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1562,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z424 65),(R (R Z4158 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1006,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2806⟩,⟨Z586,(R u71 Z1169 71),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨Z754,(R (R Z1363 u28 28) u155 155),(R u62 Z2345 62),Z3500⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,Z908,Z1584,Z2642⟩,⟨(R u42 Z459 42),Z1050,Z1851,(R u57 Z2923 57)⟩,⟨Z629,Z1209,(R Z2195 u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨Z780,Z1421,Z2401,Z3632⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4034,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z943 u3 3),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2676⟩,⟨Z503,(R (R Z1100 u30 30) u150 150),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨Z682,(R u57 Z1251 57),(R u42 Z2236 42),Z3318⟩,⟨Z802,(R (R Z1471 u30 30) u157 157),Z2462,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,Z1540,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,Z989,(R u42 Z1726 42),Z2760⟩,⟨Z548,(R u7 Z1139 7),Z2048,(R u121 Z3036 121)⟩,⟨(R u7 Z722 7),Z1335,(R u101 Z2310 101),Z3427⟩⟩,⟨⟨⟨Z158,(R (R Z3976 u56 56) u120 120),Z158,Z158⟩,Z892,Z1566,Z2590⟩,⟨Z443,Z1019,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2829 u39 39) u56 56)⟩,⟨Z594,(R u71 Z1175 71),(R u42 Z2126 42),(R u121 Z3149 121)⟩,⟨Z764,Z1372,(R u62 Z2349 62),Z3519⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4011,(R Z190 u67 67),(R Z190 u67 67)⟩,Z914,Z1589,Z2646⟩,⟨Z472,Z1056,Z1863,(R u57 Z2927 57)⟩,⟨Z637,Z1220,Z2220,Z3253⟩,⟨Z787,Z1426,Z2411,Z3644⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4043,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,Z1634,(R (R Z2694 u120 120) u124 124)⟩,⟨(R Z519 u3 3),Z1106,(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨Z689,(R u121 Z1268 121),(R u60 Z2240 60),Z3323⟩,⟨(R u1 Z814 1),Z1487,Z2473,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3956 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z875,Z1553,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z995 u28 28) u148 148),(R Z1735 u33 33),(R u62 Z2773 62)⟩,⟨(R (R Z571 u28 28) u140 140),(R u7 Z1148 7),(R (R Z2060 u103 103) u120 120),(R u121 Z3040 121)⟩,⟨(R u71 Z739 71),Z1339,(R u42 Z2330 42),Z3446⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3982,(R Z164 u3 3),(R Z164 u3 3)⟩,Z899,Z1572,Z2594⟩,⟨(R u42 Z450 42),Z1023,Z1831,(R (R Z2853 u103 103) u120 120)⟩,⟨Z598,Z1184,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z770,Z1384,(R (R Z2378 u106 106) u126 126),Z3545⟩⟩,⟨⟨⟨Z285,Z4017,Z285,Z285⟩,Z919,Z1594,Z2651⟩,⟨Z483,(R Z1073 u69 69),Z1870,(R u121 Z2931 121)⟩,⟨(R Z650 u69 69),(R Z1233 u120 120),(R u42 Z2225 42),Z3261⟩,⟨Z794,Z1434,Z2420,Z3661⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4057,(R u7 Z339 7),(R u7 Z339 7)⟩,Z961,Z1641,(R u37 Z2703 37)⟩,⟨Z525,Z1114,(R u101 Z1935 101),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨Z699,(R u121 Z1276 121),Z2254,Z3328⟩,⟨(R u1 Z828 1),Z1496,Z2484,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z849 65),Z1528,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z969 u67 67),Z1654,(R u101 Z2729 101)⟩,⟨Z535,Z1126,(R u101 Z1940 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z704,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2273 u106 106) u124 124),Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,Z880,Z1558,Z2560⟩,⟨⟨(R u65 Z415 65),Z4152,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1002,Z1765,(R (R Z2801 u120 120) u126 126)⟩,⟨Z576,(R u71 Z1163 71),(R u57 (R u42 Z2074 42) 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z748 71),Z1355,(R u62 (R u42 Z2341 42) 62),Z3488⟩⟩,⟨⟨⟨Z183,(R (R Z3995 u56 56) u120 120),Z183,Z183⟩,Z905,Z1581,Z2626⟩,⟨(R u42 Z456 42),(R Z1046 u5 5),(R Z1843 u164 164),(R u57 Z2920 57)⟩,⟨(R Z621 u5 5),Z1199,(R Z2191 u171 171),Z3231⟩,⟨Z776,Z1391,Z2386,Z3610⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4028,(R Z295 u69 69),(R Z295 u69 69)⟩,Z932,Z1605,(R u60 Z2662 60)⟩,⟨Z496,Z1089,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2936 121)⟩,⟨(R (R Z675 u30 30) u142 142),(R u57 Z1245 57),(R u60 Z2233 60),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z799,Z1447,(R (R Z2458 u64 64) u176 176),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,Z1534,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z976,Z1658,Z2748⟩,⟨(R Z545 u67 67),(R u7 Z1132 7),Z2029,(R u57 Z3013 57)⟩,⟨(R u7 Z714 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),Z3388⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,Z887,Z1563,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z431 65),Z4161,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1008,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2817⟩,⟨Z588,(R u71 Z1171 71),(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨Z758,(R (R Z1364 u28 28) u155 155),(R u62 (R u42 Z2346 42) 62),Z3501⟩⟩,⟨⟨⟨Z187,Z4001,Z187,Z187⟩,Z909,Z1585,Z2643⟩,⟨(R u42 Z460 42),Z1051,Z1852,(R u57 Z2924 57)⟩,⟨Z631,Z1210,Z2217,Z3245⟩,⟨Z782,Z1422,(R Z2404 u39 39),Z3635⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4035,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z944,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2677⟩,⟨Z509,(R (R Z1101 u30 30) u150 150),(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨Z683,(R u57 Z1253 57),(R u60 (R u42 Z2237 42) 60),Z3319⟩,⟨Z803,(R (R Z1472 u30 30) u157 157),Z2464,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3952,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1543,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4110 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z991 u28 28) u148 148),(R u42 Z1727 42),(R u62 Z2762 62)⟩,⟨Z551,(R u7 Z1143 7),Z2050,(R u121 Z3037 121)⟩,⟨(R u7 Z723 7),Z1336,(R u101 Z2311 101),Z3430⟩⟩,⟨⟨⟨Z159,Z3979,Z159,Z159⟩,Z894,Z1568,Z2591⟩,⟨(R u42 Z444 42),Z1020,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2830 u39 39) u56 56)⟩,⟨Z595,Z1177,(R u42 Z2135 42),(R u121 Z3150 121)⟩,⟨Z765,Z1373,Z2359,Z3522⟩⟩,⟨⟨⟨Z264,Z4012,Z264,Z264⟩,Z915,Z1590,Z2647⟩,⟨Z477,Z1058,Z1866,(R u57 Z2928 57)⟩,⟨Z641,Z1222,Z2221,Z3258⟩,⟨Z788,Z1428,Z2414,Z3645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4044,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z950,Z1636,(R (R Z2695 u120 120) u124 124)⟩,⟨Z520,Z1108,(R u37 Z1915 37),(R u121 Z2944 121)⟩,⟨Z691,(R u121 Z1270 121),Z2241,Z3324⟩,⟨(R u1 Z817 1),Z1489,Z2478,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,Z876,Z1554,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4143 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z996 u28 28) u148 148),Z1750,(R Z2776 u56 56)⟩,⟨(R (R Z572 u28 28) u140 140),(R u7 Z1149 7),(R (R Z2061 u103 103) u120 120),(R u121 Z3041 121)⟩,⟨(R u71 Z740 71),Z1340,(R u62 Z2332 62),Z3449⟩⟩,⟨⟨⟨Z178,Z3983,Z178,Z178⟩,Z901,Z1577,(R Z2615 u179 179)⟩,⟨Z452,Z1025,Z1834,(R (R Z2855 u103 103) u120 120)⟩,⟨Z599,Z1187,(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z771,Z1387,(R (R Z2380 u106 106) u126 126),Z3546⟩⟩,⟨⟨⟨Z287,Z4018,Z287,Z287⟩,Z921,Z1595,(R u60 Z2655 60)⟩,⟨(R Z488 u106 106),(R Z1075 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2932 121)⟩,⟨(R Z651 u69 69),Z1235,(R u60 (R u42 Z2226 42) 60),Z3262⟩,⟨Z795,Z1437,(R Z2430 u103 103),Z3663⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4058,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z964 u67 67),Z1645,(R u37 Z2706 37)⟩,⟨Z526,Z1121,(R u101 Z1936 101),Z2999⟩,⟨Z700,(R u121 Z1277 121),Z2256,Z3353⟩,⟨(R Z833 u145 145),Z1497,Z2485,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3939,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z851 65),Z1529,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z361 71),Z4073,(R u71 Z361 71),(R u71 Z361 71)⟩,Z970,Z1655,(R u101 Z2736 101)⟩,⟨Z538,Z1127,(R u101 Z1941 101),(R u57 Z3010 57)⟩,⟨(R u7 Z707 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2275 u106 106) u124 124),Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,Z881,Z1559,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u65 Z418 65),(R (R Z4154 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1003,Z1773,(R (R Z2803 u120 120) u126 126)⟩,⟨Z577,(R u71 Z1165 71),(R u57 Z2080 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z749 71),Z1358,(R u42 Z2342 42),Z3495⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z906,Z1582,Z2639⟩,⟨Z457,(R Z1047 u5 5),(R Z1844 u164 164),(R u57 Z2921 57)⟩,⟨Z626,(R Z1205 u56 56),(R Z2193 u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z777,Z1392,Z2388,Z3611⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4030 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z935,Z1606,Z2663⟩,⟨Z497,(R (R Z1097 u30 30) u150 150),Z1905,(R u121 Z2937 121)⟩,⟨(R (R Z678 u30 30) u142 142),(R u57 Z1248 57),(R u42 Z2234 42),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z800,(R (R Z1469 u30 30) u157 157),(R (R Z2460 u64 64) u176 176),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3944,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z865,Z1537,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z366 71),Z4106,(R u71 Z366 71),(R u71 Z366 71)⟩,Z977,Z1712,Z2753⟩,⟨Z546,(R u7 Z1135 7),(R (R Z2034 u39 39) u56 56),(R u57 Z3014 57)⟩,⟨(R u7 Z716 7),Z1331,(R u101 Z2304 101),Z3390⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z889,Z1564,Z2588⟩,⟨⟨Z436,(R (R Z4164 u56 56) u120 120),Z436,Z436⟩,Z1017,Z1799,Z2821⟩,⟨Z591,(R u71 Z1172 71),(R u42 Z2122 42),(R u121 Z3143 121)⟩,⟨Z759,(R (R Z1365 u28 28) u155 155),(R u42 Z2347 42),Z3503⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4005,(R Z188 u67 67),(R Z188 u67 67)⟩,Z910,Z1586,Z2644⟩,⟨Z467,Z1053,Z1859,(R u57 Z2925 57)⟩,⟨Z632,Z1213,Z2218,Z3246⟩,⟨Z783,Z1423,(R Z2406 u39 39),Z3639⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4038,(R u71 Z320 71),(R u71 Z320 71)⟩,Z945,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2683⟩,⟨(R Z514 u3 3),Z1103,(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨Z685,(R u57 Z1254 57),(R u42 Z2238 42),Z3321⟩,⟨Z804,(R Z1473 u157 157),Z2468,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R Z1550 u126 126),(R u121 Z2523 121)⟩,⟨⟨Z386,Z4113,Z386,Z386⟩,(R (R Z992 u28 28) u148 148),(R u42 Z1729 42),(R u62 Z2770 62)⟩,⟨(R (R Z569 u28 28) u140 140),(R u7 Z1145 7),Z2052,(R u121 Z3038 121)⟩,⟨(R u7 Z725 7),Z1337,(R u101 Z2317 101),Z3443⟩⟩,⟨⟨⟨Z161,Z3980,Z161,Z161⟩,Z895,Z1569,Z2592⟩,⟨Z446,Z1021,Z1818,Z2843⟩,⟨Z596,Z1182,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨Z768,Z1378,Z2370,Z3524⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4013 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,Z917,Z1591,(R u60 Z2649 60)⟩,⟨Z478,Z1060,Z1867,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z644,Z1225,Z2222,Z3259⟩,⟨Z790,Z1431,Z2415,Z3647⟩⟩,⟨⟨⟨Z334,(R (R Z4046 u56 56) u120 120),Z334,Z334⟩,Z952,Z1637,(R (R Z2698 u120 120) u124 124)⟩,⟨Z522,Z1109,(R u101 Z1933 101),(R u121 Z2945 121)⟩,⟨Z696,(R u121 Z1271 121),(R u60 Z2242 60),Z3325⟩,⟨(R u1 Z821 1),Z1494,Z2482,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,Z877,Z1555,Z2541⟩,⟨⟨(R u1 Z396 1),Z4146,(R u1 Z396 1),(R u1 Z396 1)⟩,Z997,Z1754,Z2786⟩,⟨Z573,(R Z1151 u151 151),Z2064,Z3105⟩,⟨(R u71 Z742 71),Z1341,(R u62 (R u42 Z2335 42) 62),Z3469⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,Z902,Z1578,(R Z2616 u179 179)⟩,⟨(R u42 Z453 42),Z1028,(R Z1839 u164 164),(R (R Z2856 u103 103) u120 120)⟩,⟨Z602,Z1193,(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z772,Z1388,(R (R Z2381 u106 106) u126 126),Z3550⟩⟩,⟨⟨⟨Z288,Z4019,Z288,Z288⟩,Z922,Z1597,(R u60 Z2656 60)⟩,⟨(R Z490 u106 106),Z1076,(R u101 Z1891 101),(R u121 Z2933 121)⟩,⟨Z652,(R u57 Z1239 57),(R u42 Z2227 42),Z3263⟩,⟨Z796,(R Z1442 u124 124),(R Z2434 u103 103),Z3665⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z966 u67 67),Z1647,(R u37 Z2710 37)⟩,⟨Z529,Z1123,(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z701,(R u121 Z1279 121),Z2258,Z3359⟩,⟨(R u65 Z840 65),Z1498,Z2486,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3940,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z856 65),Z1531,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z363 71),Z4074,(R u71 Z363 71),(R u71 Z363 71)⟩,Z971,Z1656,(R u101 Z2740 101)⟩,⟨(R Z540 u67 67),Z1128,Z1957,(R u57 Z3011 57)⟩,⟨(R u7 Z710 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3965,(R u65 Z70 65),(R u65 Z70 65)⟩,Z882,Z1560,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z421 65),Z4157,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1004,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2805 u120 120) u126 126)⟩,⟨Z579,(R u71 Z1167 71),(R u121 Z2102 121),(R u57 Z3116 57)⟩,⟨(R u71 Z751 71),(R (R Z1362 u28 28) u155 155),(R u62 Z2343 62),Z3498⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,Z907,Z1583,Z2641⟩,⟨(R u42 Z458 42),(R Z1049 u5 5),Z1848,(R u57 Z2922 57)⟩,⟨Z628,(R Z1206 u56 56),(R Z2194 u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨Z778,Z1393,Z2394,Z3613⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4033,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z942 u3 3),Z1614,(R u60 Z2667 60)⟩,⟨Z499,(R (R Z1098 u30 30) u150 150),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨Z680,(R u57 Z1250 57),(R u60 (R u42 Z2235 42) 60),Z3317⟩,⟨Z801,(R (R Z1470 u30 30) u157 157),(R (R Z2461 u64 64) u176 176),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,Z866,Z1538,(R Z2511 u33 33)⟩,⟨⟨(R u71 Z368 71),Z4107,(R u71 Z368 71),(R u71 Z368 71)⟩,Z982,(R u42 Z1723 42),(R u62 Z2758 62)⟩,⟨Z547,(R u7 Z1137 7),(R (R Z2035 u39 39) u56 56),(R u57 Z3015 57)⟩,⟨(R u7 Z719 7),Z1334,(R u101 Z2307 101),Z3424⟩⟩,⟨⟨⟨Z155,Z3974,Z155,Z155⟩,Z891,Z1565,Z2589⟩,⟨Z440,Z1018,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2824⟩,⟨Z593,(R u71 Z1174 71),(R u42 Z2124 42),(R u121 Z3144 121)⟩,⟨Z761,(R (R Z1366 u28 28) u155 155),(R u62 (R u42 Z2348 42) 62),Z3505⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4010,(R Z189 u67 67),(R Z189 u67 67)⟩,Z913,Z1588,Z2645⟩,⟨Z469,Z1054,Z1861,(R u57 Z2926 57)⟩,⟨Z635,Z1219,Z2219,Z3247⟩,⟨Z785,Z1425,Z2409,Z3641⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,Z947,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2689⟩,⟨(R Z515 u3 3),Z1105,(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨Z687,(R u121 Z1265 121),(R u60 (R u42 Z2239 42) 60),Z3322⟩,⟨Z811,Z1481,Z2469,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,(R Z1551 u126 126),(R u121 Z2525 121)⟩,⟨⟨Z387,Z4140,Z387,Z387⟩,(R (R Z994 u28 28) u148 148),(R u42 Z1732 42),(R u62 Z2771 62)⟩,⟨(R (R Z570 u28 28) u140 140),(R u7 Z1146 7),Z2055,(R u121 Z3039 121)⟩,⟨(R u71 Z736 71),Z1338,Z2329,Z3445⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3981,(R Z163 u3 3),(R Z163 u3 3)⟩,Z897,Z1571,Z2593⟩,⟨(R u42 Z447 42),Z1022,Z1822,Z2850⟩,⟨Z597,Z1183,(R (R (R u42 Z2140 42) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z769,Z1381,(R (R Z2376 u106 106) u126 126),Z3525⟩⟩,⟨⟨⟨Z284,Z4016,Z284,Z284⟩,Z918,Z1592,Z2650⟩,⟨Z480,(R Z1072 u69 69),Z1868,(R u121 Z2930 121)⟩,⟨(R Z647 u69 69),(R Z1231 u120 120),Z2223,Z3260⟩,⟨Z791,Z1432,Z2418,Z3651⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4049,(R u7 Z336 7),(R u7 Z336 7)⟩,Z958,Z1639,Z2700⟩,⟨Z523,Z1112,(R u101 Z1934 101),(R u121 Z2981 121)⟩,⟨Z697,(R u121 Z1274 121),(R u60 Z2243 60),Z3327⟩,⟨(R u1 Z823 1),Z1495,Z2483,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3961,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,Z1556,Z2547⟩,⟨⟨(R u1 Z398 1),Z4147,(R u1 Z398 1),(R u1 Z398 1)⟩,Z999,(R (R Z1760 u97 97) u106 106),Z2798⟩,⟨Z574,(R u71 Z1158 71),(R u57 (R u42 Z2067 42) 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z745 71),Z1352,(R u62 Z2339 62),Z3470⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,Z903,Z1579,(R Z2618 u179 179)⟩,⟨Z454,Z1034,(R Z1841 u164 164),(R (R Z2857 u103 103) u120 120)⟩,⟨Z605,Z1194,Z2170,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z774,Z1389,Z2382,Z3606⟩⟩,⟨⟨⟨Z290,Z4022,Z290,Z290⟩,Z924,Z1598,Z2657⟩,⟨(R Z491 u106 106),Z1080,(R u101 Z1892 101),(R u121 Z2934 121)⟩,⟨Z656,(R u57 Z1242 57),(R u60 Z2231 60),Z3300⟩,⟨Z797,(R Z1444 u124 124),Z2435,Z3666⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4060,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z967 u67 67),Z1650,(R u37 Z2712 37)⟩,⟨Z531,Z1124,(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z702,(R u121 Z1280 121),Z2267,Z3372⟩,⟨(R u65 Z843 65),Z1499,Z2487,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
