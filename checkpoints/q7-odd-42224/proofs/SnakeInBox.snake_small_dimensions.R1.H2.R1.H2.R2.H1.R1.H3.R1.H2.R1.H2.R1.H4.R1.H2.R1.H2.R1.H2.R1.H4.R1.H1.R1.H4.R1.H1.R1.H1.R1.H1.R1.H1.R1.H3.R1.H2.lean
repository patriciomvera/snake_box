import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 17248559289) (lf 9003074085041039229092)) (node (node (lf 9731940489) (lf 126456320278586) (lf 9731940489) (lf 9731940489)) (lf 1400875) (lf 6241787981) (lf 13429720636300764741676)) (node (lf 100615985488019) (lf 3959857203) (lf 531476438915366934) (lf 7986798647)) (node (lf 10671579287) (lf 549473243359494170) (lf 53332690034719) (lf 3187075))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 125907840344261) (lf 127008828350631)) (node (node (lf 14161191059) (lf 126457259802696) (lf 14161191059) (lf 14161191059)) (lf 59926672416805) (lf 15906480269) (lf 1648386740300103726)) (node (lf 84122774184073) (lf 12550824083) (lf 123709622493385) (lf 8255135803)) (node (lf 6509830161) (lf 138551351525548) (lf 1008928926708973726) (lf 3260687))) (node (node (node (lf 9740061028098951421956) (lf 117659287601196) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005338443943) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 46732801155093) (lf 139652339056726) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 5704933395) (lf 549504032302579762)) (node (lf 3959644179) (lf 279253416822489110) (lf 14698569883) (lf 139105067180253)) (node (lf 2617548835) (lf 69823216705583) (lf 8302034753247350751392) (lf 3227943))) (node (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919941079177) (lf 128107668906181) (lf 15906726115)) (node (lf 30238247673875) (lf 26941055115281) (lf 121510599237843) (lf 9224480056518695862450)) (node (lf 50579682574356) (lf 9076653868811560468630) (lf 68725718556749) (lf 140204578693311)) (node (lf 1351717) (lf 140200551866527) (lf 15772442787) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 1613893) (lf 9003074085041038983332)) (node (node (lf 11879587985) (lf 109964048269376) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 7315497029) (lf 139104127590605)) (node (lf 963857191877664914) (lf 3691405347) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 14966579351) (lf 12550758555) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 125907571875973) (lf 9076843046387410583718)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 486415151055273996) (lf 53331750363153) (lf 131407344877742)) (node (lf 119307817394327) (lf 3557179412) (lf 1008925627905638600) (lf 16980598971)) (node (lf 53330676293657) (lf 35738356244535) (lf 53332690051105) (lf 3326229))) (node (node (node (lf 110511187370117) (lf 1409068) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 1646665) (lf 128108608430249)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 14698586323) (lf 2007251)) (node (lf 120407194820755) (lf 531458844581478422) (lf 53332555817045) (lf 9445872513900345131228)) (node (lf 2886000675) (lf 96114251522628260181950494) (lf 9445746396616225063072) (lf 3309867))) (node (node (node (lf 148437157003280) (lf 109963377180726) (lf 148437157003280) (lf 148437157003280)) (lf 101716168335497) (lf 8560226109437932765320) (lf 16846282987)) (node (lf 30238650327059) (lf 11215908654132681342992) (lf 121510599237781) (lf 16443547861)) (node (lf 2214846491) (lf 106115288719529) (lf 123709890978005) (lf 9445881521099197104318)) (node (lf 29140078338083) (lf 9371810785588751483038) (lf 486445941139456068) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (lf 125906229436579) (lf 46734143692805) (lf 61029808365607)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 14027432133) (lf 1135037413930598572)) (node (lf 13745439023113) (lf 12282405043) (lf 9076798002144061472918) (lf 8523849851)) (node (lf 2214846489) (lf 16980123835) (lf 12913288357382577635358) (lf 3350935))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 954875284611965060) (lf 7047274597)) (node (node (lf 29138736029715) (lf 1736788) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 123709085556937) (lf 974931)) (node (lf 6789122479188201341064) (lf 12148170901) (lf 8255152219) (lf 16846250171)) (node (lf 123705863954585) (lf 35738356211759) (lf 53332488618016) (lf 3326231))) (node (node (node (lf 110512261243017) (lf 102266661453876) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 360328107062231048) (lf 128108407095464)) (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 14698569875) (lf 2023635)) (node (lf 119859250946194) (lf 100617327796375) (lf 6241869909) (lf 69826438225983)) (node (lf 11476967587) (lf 106115691372703) (lf 6778806307) (lf 3350935))) (node (node (node (lf 11678236816) (lf 138550679928886) (lf 11678236816) (lf 11678236816)) (lf 128104447385737) (lf 876635) (lf 1941613)) (node (lf 10256777031044749778962) (lf 106114751766697) (lf 8117540287063797563540) (lf 1040503)) (node (lf 6375596059) (lf 106115288703129) (lf 139103322218709) (lf 141304359002305)) (node (lf 24741763391493) (lf 4362584112) (lf 486445941139210276) (lf 3277151)))) (node (node (node (node (lf 2483134469) (lf 1245208) (lf 2483134469) (lf 2483134469)) (lf 99517145063557) (lf 11953868503918762827780) (lf 4353900032388126785574)) (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (lf 1053944579064422562) (lf 15906480325) (lf 1957999)) (node (lf 13745371906056) (lf 12550856883) (lf 119311441764505) (lf 8523833451)) (node (lf 2214797329) (lf 12953493677) (lf 123710025162911) (lf 3178765))) (node (node (node (lf 22541666230281) (lf 98967589650476) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 56630687899719) (lf 7047274537)) (node (node (lf 1677893637) (lf 125358687682646) (lf 1677893637) (lf 1677893637)) (lf 4228243499) (lf 123159329734800) (lf 1007667)) (node (lf 7969822190145161576584) (lf 9002839869819446395028) (lf 16846135515) (lf 8389607532)) (node (lf 123708011454617) (lf 69823350956063) (lf 141302345474257) (lf 3178789))) (node (node (node (lf 900812294652559497) (lf 117659824472116) (lf 900812294652559497) (lf 900812294652559497)) (lf 468396903785332744) (lf 128106595147973) (lf 7449960547)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 26941189365801) (lf 50583239802948) (lf 2056371)) (node (lf 6241345549) (lf 9076653869361651925158) (lf 6510321749) (lf 572024230268092478)) (node (lf 12013854883) (lf 105015911309487) (lf 15772459235) (lf 3211591))) (node (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (lf 8560081976655523119240) (lf 1925339) (lf 68726792429645)) (node (lf 118207768879251) (lf 797232803100295312) (lf 9003002018649834291348) (lf 8523800679)) (node (lf 10805829787) (lf 864792845495894168) (lf 1135030266232520908) (lf 141304291885248)) (node (lf 55528088969221) (lf 4362469408) (lf 134706081112293) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 88255274378863047984037892) (lf 12953460897) (lf 8707908163813707907236)) (node (node (lf 10805715081) (lf 1523770) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 7315529805) (lf 139104127639781)) (node (lf 118209782145171) (lf 3557187619) (lf 531472590289027094) (lf 7986667575)) (node (lf 12819095707) (lf 549471593488007194) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 112713432342661) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 1638472) (lf 10403111059) (lf 10403111059)) (lf 216197523944275980) (lf 1712209) (lf 140203773485287)) (node (lf 101715094462613) (lf 6863008549520194945170) (lf 123709622493337) (lf 17114833147)) (node (lf 6510092321) (lf 138550948823212) (lf 1144037465621479582) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 123156845821996) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 14362935495) (lf 7047028777)) (node (node (lf 3556941829) (lf 125359358771296) (lf 3556941829) (lf 3556941829)) (lf 11879702695) (lf 6107619411) (lf 2023669)) (node (lf 6107389979) (lf 531458844581576742) (lf 16846119067) (lf 17249050861)) (node (lf 2885984291) (lf 69823216705567) (lf 9445746397716005191840) (lf 3309863))) (node (node (node (lf 95117487743109) (lf 139650057355316) (lf 95117487743109) (lf 95117487743109)) (lf 128104447402149) (lf 128107668971721) (lf 16846266603)) (node (lf 47830433718291) (lf 35737416605713) (lf 119311307530437) (lf 16980549861)) (node (lf 50579682574348) (lf 106115288719541) (lf 6241820749) (lf 9445881521099734106334)) (node (lf 24741763391523) (lf 140200551833775) (lf 1053968771944571042) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 46734412161093) (lf 1892455)) (node (node (lf 14027071633) (lf 116561118134336) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 5167947789) (lf 139104127590573)) (node (lf 963870386419851410) (lf 3691405331) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 14966841503) (lf 9224227823600260169882) (lf 69825364418591) (lf 3285391))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 125908377247941) (lf 9076870068535266164902)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 1513254010118275088) (lf 139654017663150)) (node (lf 119307280507017) (lf 29140413874196) (lf 1008925627771322520) (lf 17114816747)) (node (lf 53330676293649) (lf 35738356244527) (lf 53332622934096) (lf 3211543))) (node (node (node (lf 110512261111941) (lf 138550008840236) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704162) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 83418980840614172431630340) (lf 139653010145376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12819226795) (lf 14295916691) (lf 2007219)) (node (lf 102265185853586) (lf 101717107859607) (lf 68725987057755) (lf 2089087)) (node (lf 3422871587) (lf 106115691405495) (lf 1859683) (lf 3178801))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 128104447402121) (lf 8560262138234951729288) (lf 16040943787)) (node (lf 47832446984211) (lf 97318524526761) (lf 119311307415701) (lf 16443547829)) (node (lf 2214846487) (lf 106115288719513) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 55528357404707) (lf 1581121) (lf 486445941139456036) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 55530236715013) (lf 61029808136231)) (node (node (lf 1543675923) (lf 1572928) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 14832771277) (lf 1067481769849749676)) (node (lf 144128933447761928) (lf 12550840499) (lf 9076798001593970114710) (lf 8389615723)) (node (lf 4362346527) (lf 12550840493) (lf 123710025195735) (lf 3178761))) (node (node (node (lf 22541666164741) (lf 1376296) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 1026932878649892996) (lf 57731273498697)) (node (node (lf 3556941843) (lf 138552693194836) (lf 3556941843) (lf 3556941843)) (lf 3288719399) (lf 123709085524113) (lf 974899)) (node (lf 7969714099905612644488) (lf 12416622741) (lf 4501428942933745877018) (lf 16846119099)) (node (lf 123708011454623) (lf 35738356211743) (lf 123710025212065) (lf 3195163))) (node (node (node (lf 756688309946753156) (lf 105565196386356) (lf 756688309946753156) (lf 756688309946753156)) (lf 26940786663461) (lf 468414498119122952) (lf 1925227)) (node (node (lf 99516071190661) (lf 139653278580836) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 981902380739747986) (lf 2023603)) (node (lf 2214813717) (lf 105015642742935) (lf 8389369947) (lf 572024230805094494)) (node (lf 12013838499) (lf 140200686117047) (lf 7181492323) (lf 3178821))) (node (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 128104984289417) (lf 181426532859980) (lf 68726792478821)) (node (lf 10256777044239291965458) (lf 97318390276241) (lf 9003002018649834406036) (lf 974951)) (node (lf 4228112407) (lf 101716973658265) (lf 139103322218701) (lf 141304358772929)) (node (lf 55528357437477) (lf 4362584096) (lf 130307766132963) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 11953940561512800755716) (lf 4353927054535982366758)) (node (node (lf 3422740499) (lf 117661166649416) (lf 3422740499) (lf 3422740499)) (lf 1417261) (lf 13758931085) (lf 69826438324327)) (node (lf 17593863946248) (lf 12282388643) (lf 123709622509769) (lf 8523833435)) (node (lf 4362346521) (lf 16980123829) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 102266124582956) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 179226167279687) (lf 57731273269289)) (node (node (lf 3556974613) (lf 126458199326806) (lf 3556974613) (lf 3556974613)) (lf 7449468971) (lf 1728595) (lf 811091)) (node (lf 7969822190145161560200) (lf 1499191) (lf 14967070931) (lf 8389607516)) (node (lf 123708011454609) (lf 34638576148527) (lf 123709890896033) (lf 3195173))) (node (node (node (lf 3020038157) (lf 125356405981236) (lf 3020038157) (lf 3020038157)) (lf 468400752277372936) (lf 110514274869385) (lf 8255299691)) (node (node (lf 810731505810817156) (lf 2064508) (lf 810731505810817156) (lf 810731505810817156)) (lf 35737416622125) (lf 50583239802900) (lf 1859795)) (node (lf 2214764557) (lf 9076653869361651925142) (lf 68725987057741) (lf 572022031244836926)) (node (lf 15235080355) (lf 105015911309471) (lf 15369789603) (lf 3227975))) (node (node (node (lf 3288604689) (lf 117660227125306) (lf 3288604689) (lf 3288604689)) (lf 8560118005452542083208) (lf 15705260236) (lf 68726792429613)) (node (lf 100615985504407) (lf 864788446912544912) (lf 1761367) (lf 8523800663)) (node (lf 10805829783) (lf 1531963) (lf 1826911) (lf 141304291655872)) (node (lf 29140078338053) (lf 12953575601) (lf 130307766132933) (lf 3211631))))) (node (node (node (node (node (lf 141839281831940) (lf 3252619) (lf 141839281831940) (lf 141839281831940)) (lf 88255274414894044026257412) (lf 17248559281) (lf 9003056068993060733092)) (node (node (lf 11879456905) (lf 138550948364346) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 5436448781) (lf 130307900350637)) (node (lf 118209782210711) (lf 3557187603) (lf 531476438915268630) (lf 17114783975)) (node (lf 14966579355) (lf 12819325099) (lf 53332690001951) (lf 3227907))) (node (node (node (lf 11074117765) (lf 102265856147496) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 125908377215173) (lf 9076870068535266394278)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (lf 486415151055323172) (lf 53331750395977) (lf 140203773452463)) (node (lf 119307280507029) (lf 1482805) (lf 119311307448473) (lf 16980599019)) (node (lf 35736342700049) (lf 138551351476396) (lf 1144036915530088606) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 125355869110316) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 15436677319) (lf 128108608659657)) (node (node (lf 5704425477) (lf 126458870415456) (lf 5704425477) (lf 5704425477)) (lf 12819243183) (lf 5839151123) (lf 2056437)) (node (lf 10404369013426501148690) (lf 531458844581576726) (lf 9224371956933029675162) (lf 17249050845)) (node (lf 3422855203) (lf 96111964126363120197550110) (lf 9445746397716005126304) (lf 3326247))) (node (node (node (lf 112159850864772) (lf 102266795671606) (lf 112159850864772) (lf 112159850864772)) (lf 97318121824393) (lf 8560262142083443769540) (lf 15906726059)) (node (lf 30238650343447) (lf 35737416572945) (lf 121510330785989) (lf 16980549845)) (node (lf 50579279872012) (lf 101717107974313) (lf 8389369941) (lf 9445881521099734106302)) (node (lf 29139809902627) (lf 140200551833759) (lf 1876069) (lf 3244363)))) (node (node (node (node (lf 10872832132) (lf 98966247473176) (lf 10872832132) (lf 10872832132)) (lf 99517413499043) (lf 55530505183301) (lf 57731273482279)) (node (node (lf 14027202705) (lf 117660629778496) (lf 14027202705) (lf 14027202705)) (lf 129205167038635) (lf 7315628109) (lf 130307497500845)) (node (lf 1253401) (lf 3959840803) (lf 9076798002144061571222) (lf 16577781943)) (node (lf 8191210140627843104918) (lf 12953542837) (lf 12913153249393756520478) (lf 3293443))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 117111747289221) (lf 9076870067985174806694)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 8707655931444491223180) (lf 1513262256791060496) (lf 1007735)) (node (lf 88520954912905) (lf 3557064724) (lf 6376104027) (lf 17114816731)) (node (lf 87046201075363972919787536) (lf 35738356244511) (lf 53332622934048) (lf 3227927))) (node (node (node (lf 92919001391241) (lf 139649520484396) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487970) (lf 44535120453641) (lf 128108541542600)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 14698602707) (lf 2056439)) (node (lf 119857371898002) (lf 105015642841255) (lf 6510321755) (lf 69827243663455)) (node (lf 3615787041520735256611) (lf 140200686117051) (lf 6913040483) (lf 3309873))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 97318121808009) (lf 8560262142083443769480) (lf 16846250155)) (node (lf 47832447049751) (lf 106114751783085) (lf 121510330671253) (lf 16443416757)) (node (lf 4228128799) (lf 101717107875993) (lf 139103053766869) (lf 9408965512754617893054)) (node (lf 55528894275619) (lf 35738356162593) (lf 468429893160960036) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 55531042086981) (lf 4353927054535982596166)) (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 15906513101) (lf 1135037413930401964)) (node (lf 144128933447761928) (lf 12148170915) (lf 123709622509781) (lf 8389615707)) (node (lf 35736342749209) (lf 16980074677) (lf 140202833862875) (lf 3211529))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 10846928735012546469922) (lf 1026937276964839556) (lf 57731273498665)) (node (node (lf 5704425491) (lf 139652204838996) (lf 5704425491) (lf 5704425491)) (lf 4228259887) (lf 123159329734856) (lf 1007715)) (node (lf 7969822190145161576596) (lf 16443187381) (lf 14967087323) (lf 2072701)) (node (lf 106113677861009) (lf 69823350956087) (lf 123710025179297) (lf 3277083))) (node (node (node (lf 900803498022609028) (lf 109963242962996) (lf 900803498022609028) (lf 900803498022609028)) (lf 57727649128487) (lf 468418346611163144) (lf 7449976939)) (node (node (lf 117108257235077) (lf 1884262) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 1744981) (lf 2056419)) (node (lf 6241394715) (lf 135801968320663) (lf 53332555767885) (lf 572024230805094462)) (node (lf 15235063971) (lf 140200686117039) (lf 6913024035) (lf 3227973))) (node (node (node (lf 2214731785) (lf 105565599039546) (lf 2214731785) (lf 2214731785)) (lf 6789194545579406164104) (lf 1794253) (lf 59930565189677)) (node (lf 87421443301523) (lf 106114751766673) (lf 9002984002601856041108) (lf 974935)) (node (lf 6375596055) (lf 106115288604825) (lf 139103053717709) (lf 141304224555201)) (node (lf 29139809902597) (lf 35738289045536) (lf 130307497681093) (lf 3342687)))) (node (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 11953940565911115702276) (lf 128108608413863)) (node (node (lf 5570256915) (lf 123158724870216) (lf 5570256915) (lf 5570256915)) (lf 59926672416811) (lf 15906611405) (lf 69826438291503)) (node (lf 17593863929864) (lf 12282388627) (lf 123709622509721) (lf 8523833403)) (node (lf 6509830169) (lf 16980123821) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 109962706092076) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 179227241021511) (lf 7047258185)) (node (node (lf 5704458261) (lf 1753174) (lf 5704458261) (lf 5704458261)) (lf 4228243495) (lf 5839167571) (lf 811059)) (node (lf 1269787) (lf 30239992635415) (lf 16846151899) (lf 68727664902236)) (node (lf 1008911880453079184) (lf 34638576148511) (lf 141302345441489) (lf 3309861))) (node (node (node (lf 3020005381) (lf 126455917625396) (lf 3020005381) (lf 3020005381)) (lf 468400752277356552) (lf 119310502125705) (lf 7449960491)) (node (node (lf 954862087049461892) (lf 2080894) (lf 954862087049461892) (lf 954862087049461892)) (lf 35737416622121) (lf 46734747664404) (lf 1859763)) (node (lf 6241394709) (lf 9076626847213796245654) (lf 6510321741) (lf 141304358985951)) (node (lf 12013887651) (lf 140200551866551) (lf 15772475619) (lf 3260743))) (node (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123400) (lf 1679437) (lf 59930162339885)) (node (lf 118208171548823) (lf 1466419) (lf 52232641372183) (lf 8523800631)) (node (lf 12819112095) (lf 67624193450011) (lf 53332690034775) (lf 141304157438144)) (node (lf 55528894341157) (lf 17248559295) (lf 128108474179749) (lf 3244399))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 9445602264933327044768) (lf 9003074083391570215076)) (node (node (lf 14026940553) (lf 139650460008506) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 6241755205) (lf 139104127639725)) (node (lf 819742003801809042) (lf 3959873587) (lf 122609976631495) (lf 17114783959)) (node (lf 12819095703) (lf 16845889723) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 117111478853765) (lf 8781695141208057757862)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (lf 486413501586505740) (lf 53331750395921) (lf 139654017663206)) (node (lf 88520954929289) (lf 3557179428) (lf 123709622395033) (lf 16980599003)) (node (lf 53328528744465) (lf 1564735) (lf 1843297) (lf 3178773))) (node (node (node (lf 92919001325701) (lf 126455380754476) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 15436792007) (lf 128108608659625)) (node (node (lf 5704687637) (lf 1835104) (lf 5704687637) (lf 5704687637)) (lf 16040468655) (lf 14430150867) (lf 2007267)) (node (lf 102815008776339) (lf 531454995955236886) (lf 1810525) (lf 16980484317)) (node (lf 6644080675) (lf 96114251527134608856825886) (lf 9445746397715736690848) (lf 3195179))) (node (node (node (lf 112161729912964) (lf 105565330604086) (lf 112161729912964) (lf 112161729912964)) (lf 128104984289447) (lf 7969930299079227113608) (lf 16040943843)) (node (lf 47832447000599) (lf 11215841098488869093392) (lf 121510599237829) (lf 16980549813)) (node (lf 50579682525196) (lf 101717107974297) (lf 8389369933) (lf 9445881521099733975230)) (node (lf 55528088969251) (lf 7084410014100092207262) (lf 59930162520101) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 55531042054213) (lf 61029808365639)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082649251) (lf 3984911095072614285324) (lf 139104127393965)) (node (lf 18143619768341) (lf 3959840787) (lf 9076770979996205891734) (lf 16577650871)) (node (lf 1318945) (lf 12953542829) (lf 12913288357932669026334) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 125908377182341) (lf 1908841)) (node (node (lf 1677893651) (lf 126458065109076) (lf 1677893651) (lf 1677893651)) (lf 1433647) (lf 1513262256791027728) (lf 974947)) (node (lf 119307817394313) (lf 12148170917) (lf 6241869907) (lf 17114816699)) (node (lf 106113677910169) (lf 69823350956091) (lf 53332622835744) (lf 3277079))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531660455) (lf 468418346611163204) (lf 128108541313192)) (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 14430134419) (lf 2023651)) (node (lf 119859250970779) (lf 105015642841239) (lf 68725718605909) (lf 69827243663423)) (node (lf 11208532131) (lf 106115691372719) (lf 7181475939) (lf 3277119))) (node (node (node (lf 1433759) (lf 1490998) (lf 1433759) (lf 1433759)) (lf 128104984289445) (lf 8560262142083443753096) (lf 9224444023324234498218)) (node (lf 10256632915856673923090) (lf 106114751783081) (lf 9003002018649834406084) (lf 2023543)) (node (lf 4228112411) (lf 106115288703145) (lf 123709890928845) (lf 141304359002337)) (node (lf 29140078370853) (lf 35738289045536) (lf 486444291670442020) (lf 3244383)))) (node (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (lf 125905692598437) (lf 55531042021381) (lf 4353927054535982596134)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 1053944579064430763) (lf 14832738501) (lf 1135037413527748780)) (node (lf 17593863946260) (lf 12148170899) (lf 119311441764553) (lf 8389615675)) (node (lf 53330676293663) (lf 16980074669) (lf 140202833862871) (lf 3227913))) (node (node (node (lf 40134925950981) (lf 139649252048936) (lf 40134925950981) (lf 40134925950981)) (lf 10847144907794660253730) (lf 1630279) (lf 7047274569)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 114912656949392) (lf 1007699)) (node (lf 7969822186296669536392) (lf 12148056213) (lf 14832853203) (lf 68727664902236)) (node (lf 123705863905425) (lf 69823350956079) (lf 141302345474265) (lf 3178785))) (node (node (node (lf 900812294115631236) (lf 116560312827956) (lf 900812294115631236) (lf 900812294115631236)) (lf 468400752277372964) (lf 468418346611146760) (lf 7315742819)) (node (node (lf 117110136316053) (lf 138553901154406) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 46734814781461) (lf 2056403)) (node (lf 6241345557) (lf 7010591510958326464662) (lf 68725987057749) (lf 572024230804963390)) (node (lf 11476983971) (lf 140200686117023) (lf 15504023779) (lf 3342661))) (node (node (node (lf 3288473609) (lf 109963645616186) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123428) (lf 1925325) (lf 68726792478765)) (node (lf 100615582834835) (lf 106114751733905) (lf 9003002017000365523092) (lf 974903)) (node (lf 6375858207) (lf 864792845495992488) (lf 1008927827197329612) (lf 141304291885280)) (node (lf 55528894308389) (lf 35738289045536) (lf 125909316706469) (lf 3178861)))) (node (node (node (node (lf 10000343173) (lf 94569274638376) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 117111747322053) (lf 131407143526567)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 26941055082509) (lf 14832738445) (lf 1648378493627318318)) (node (lf 88520954929301) (lf 12550824099) (lf 119311441666201) (lf 8255266875)) (node (lf 4362346513) (lf 16980025517) (lf 140202699612319) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 179227241136199) (lf 7047258153)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 6107603027) (lf 679987)) (node (lf 3959676955) (lf 34638307581975) (lf 14967070875) (lf 8389492828)) (node (lf 1335331) (lf 69823216705591) (lf 9445746397716005191888) (lf 3211559))) (node (node (node (lf 5167751181) (lf 1474612) (lf 5167751181) (lf 5167751181)) (lf 97318121824421) (lf 128107132035269) (lf 16040960235)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 50583239688212) (lf 1728691)) (node (lf 17593931038732) (lf 9076653869361651826838) (lf 8389402717) (lf 141304358756543)) (node (lf 8338730055520019054755) (lf 140200551866543) (lf 15504007331) (lf 3342663))) (node (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034107016) (lf 5436448837) (lf 68726792233005)) (node (lf 118209782161559) (lf 3691421747) (lf 531476438915366982) (lf 7986798679)) (node (lf 14966595743) (lf 549473243359494186) (lf 69825498701915) (lf 3162371)) (node (lf 55528357404677) (lf 141300197744817) (lf 9003074085041039229124) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x372560c5370a6a1422232c4970926119255fc3d1079e01c255ec2ff12152aee55d86430c6e20c255dc8290c7222824b2c2f712c92ae638487690ece1b64334835904861aa21f2c3e307ca01c255bc0ff02711dae026808e8ed31dac3668768956b1024304c73b0d6e1362301c6090d8e180a559c4bd0a052ac633d88ce955f03fc45e4aad809a01c2555c2410d4a1892554c9d1064d2a9e4e8890a941f012c5074aa58d660ca2551c7110e752a864e88328953f037c2bd850c953b1c3c3704a9b8cd60a5254cc6e3043a1802144c28903bd15f6261857d09fd2a5e3888756952b201c3bf80048fab20143ea4a9381ce0462548c24300a209f2547c0df0a051e5e4028796951b1c142ef86e092ef0da44bb4a8b8a1e144426685a2825b020c00f812d00a9127e24f80649513031c534ca6906512a1e38b8a858abe1cea3f4c7e908e52a0e477833895030a541c54a7f85fe0d1a53ec6d109dd29ee2b6854494f312a422a496d86ba0d6c167896c94ef0d5c1ad82610d860ce253ac6ed067229ce36f84f489f3030408e44f189e21b2427c4a718ba6175447a43ef87520fba537c6b709b529b617f832694d703940708786949f103c5274a698d7e136a49fc23b127d299e07387030689299621c861894c70bd4176807094c306742d8479d8f3a01a252fc0ad0651297616f83f894b712ac03487eb100e1e6a52cc24306b1295e0d183f894ab12f426d4a5382060d723f2c7e508e529460cd83f2949f17342f44a4d81fe143a525c0c7149315645224a47881e255a522c40f09bd290e07f835a94830e9c1ac4a3f833a28ea51ec40909bd28ee01f811c947303fc1b6835a946f191c3004a35824e09d2519c72311b928c607b800c945f08ec1ac47e78856181a3c5c4730f161f9a516c23107760d0a515c2c903ae0a62514c03f0231289e2148604944b1cf4511c6b50bd52886180890a93eb175c32389f4943f280410e827b0c02181424c80230861287609a8139003e26fa50dc0ff06b9286638082330685285e3238276942b17ac35a8738940f15b45034a1381820cb2508c1b505ee0dd420343c980d20f243e7c7a10ffe1f3a507c21d04f528360bf808900e1282e111820f0019282621584ee940f132427b4a058bae10943228604940710ac23d4a018dd20874217860493ff1b8c39185d70d461a0c31287650cde180411e8241079a085c14949fd8b26133428449fb81f601c24fcc1e1064d27de26484ee93eb082c30049f38bb217fa4f8c0d509e927be024842708d51e063c087e108e527b607f84410a1d27ae180832693d317342f549e790121e0a4f2c4470c92110a4f1c7110e712786180832a93bf195432c85e893bb12f428049db88a601e4227475b86521afc26e47598eb61ab43ac49d98e3a0dfa4ebc6b30d721d5a4dec2f11379275637e83bf0689274e34d875293a31ae439d49cf884a17fa4e6c70f06b5272e2ed860093931f8c23949c784360ce21f0c70906b50f7e1ef83e100e127163b789c38b2e1c1c3b349c1877e225a4dfc31b124d26f610382748f231ec423987910fd126ee2c1875685d70bac03849b987ba0d6a4dbc23f07b20d5a4dac6db09e526ce392872708f526c6190800c935f0f541eb8070935b09f40e7827e93570f2c1ad49a984760d724d3c23f00e12696190831f0019268e105827a9343175c2ff499f8d1618024cec70907ca0d6a4cdc499092e1d224ccc24304f5265e3918748932b1c8c37187488fbb1ffc3ee49938eca23724c8c72f0715263e220870b0a1d2636388867b0e71262e00680cf1313132c27a49878e2e1cea4c2c6e9084a18124c1c23b06360d724c0c23904e925fe4a8827e92fb08ec13a497b8dee25e617f834292ef08fc4b5c96b079e25d6369835e92e7033c4b8c00d12df08ec18d8356858b0b144b6c17d00e125ae1e7835692d31494458496785de08fc13e496585de01c24b1c20b0019258613f827d039e08a24afc13912bb149c463495b899213ca4acc6e90db6176c4a584f492af12f426e49558e0e14323d9c8090f65254e068894892a321241788892929f149406781368f8f20243e3494d8b9a18c42f6494b819e00320dcc1b9118d252626580aa928f1dbc44749458dce1bb445949438d06248a0c2c1850299250603484730f3a20243f1493f86b20d740c3810889c71b6c2718604927b131c287493b81a2003249cc559126f068c2d6493589960032499c5d70c8e1892498c315001924be0c080a3020d24b62c185ac92570844112800c9253034406c800c924f0c740064925898e1432491c68908f524861198616923f131c284491d8ce21ce248dc0cf099613ca48bc605122e180248cc5650e75245e24c8430922b12ec36049138e02185c35e834692231f7c3d2c0690f221e92487c1af036a01c2486c55f0b59242e0f78326921307f4193490788121372482c1f7064d240e1808328920306a41f948ff8b9a178e0f985ea844f001c005822682cf07542f1405d82ce058402e8141027e1e1e00280690f0620243ce4785800a1e1c3c248fd85fe0ca247dc56d11f315d423d48f780d601b41f348f5800a11cc3c288050fc923ce38b873891e31cac396847a91df082410c800c91db03b42c283b311d7140435f834491d315342be85ac91cf109427748e5919e18c446a48e3819a034c470c2090019) (q (ReplayFast.packedGroup 6 0x3056069800c9517142c2878a8b0dbe062c5784bf797ee17fa609c0d709e5302638c8c08982312f427f4c0f84b600c409c4c0d813603ba605c4c709dd302638d8940980f00c422a4bd78bda00c45eb4c0581be142a601c6bb0c2930062ee86e097ff035427a8023026d2ff62b684f297f7109c4f84bf981ce299c35f8500947f02ec51f4bf7805a10c25fac48312812fce06a894a97e30c541b2893e976b2ed43b14bef867229d418b831517d12fb62eb862897d7037c2bd899097d310bc0064be7829a0e2a5f2c3b317c7065c1f94789868e0d0c3c481730f5e03c25f0c0dd026d2f7e16782d10ec92f763c187d908752f6e16481d705292f6617f83b506892f5e204846693570c644d54bd5845629025e9c117153e16b25e8c4f3005610ca5e7c7ff092e2c4a5e6c033017204725e5c0bb06512f261b58abf178f0d641ad824913f52f16188836706b92f0e38780ff12792f0614881de977f2afc2034bbd86120c2c3c14bbb8dd210943028bb98d8e1b6c27a4bb78466096a5dac6990c292ece37d85830ea5178e33d85e297630b441254baf833628ea2a7c54f0e752eb632c86c087770ef41dd878c9757134418b86e0975315945514ba78bae23525d2c16b02ea16b20b4c3ad02d20fca5d1c5db00192e8618784c10d812e7e38b8918973b081412c416982d20e025cdc2b70fc52e662e785e8945b0c1c5164b978d7618625cac55715450cfe19f825a97270b741db83f097230b044a04b8f820a01c25c6c1e50f052e2e1838a1897130efc3aa42e980d21f341744b8780f604725c2c2e5034a0fe21f0c3d307c1079e2e881e6920f02b448345338a6620ca5c1c1e3045a095a5c0c1a50f192dfe2ed860696fb06541f945338a66236a5bcc19d022d14ce45888190a66220a491c923119d14ce5bc853296f71bd44ee4b798736224c1cf819b07f20b7c4244b778a02037c1ad41e783ce17aa5bac1a307e52dce12b801504b52dc61d78b2296df00fc12c47758ee21dd44654947928e225a5b6c8dd16d71dbc4634b69890211fc26f468b90921a2c467441b8836255a5b3c4db090e13725b2c775118d2d8e481885e96c306541d683f296bf0b741d583f096bb224c5adc77111b92d663a585a70ef52c162c180f28a672c1442f44bf897e15242bf853293cf279c0794b518e3a161c5a84b578d1621225aac6710e912d4e1d7875696a30f0c3ab4b4f884219142ff4b4d875e29425a5c7810f312d2611580df06c12d1e1db83b90f192d1625587810fd52d0e38e83af165d2d06188825d04b60784115833906ba02b406f8118967f197c3544b3d813e042259dc0bd1673156426d4b37859e093259ac71d165d2cce16386a8966315242aa87e895ef06ac0f281f515ed2ca625484a516512cbe37d89ba965b1e343d1843c9657173430c4b298afe161c4a04b278072069c08e468f850617540e6405b85c2016c15446878d1e1a1c23d4b2581820ca23e4c0050f920a12591c2df07e12c86118822d14d52c7e11681e304b12446488843e963b01ac17c4b1b83e6097258cc6fd06852c5e2af81a302c12c560c080a302152c4e36286d709e529ee0f6878684d308ac1a380df026609a409a49ff8d46177433749b58d8e26d2175c2f305d5272606780f701ea04c44db8aac9323142c286870b0889239e37485d90dc1202618c83dd1321201e37488e686430c0c1828784811f127424c84f6808b011404741478dd2181a07ac321099603d40a380aa900b1cfc39c85530ace1c4c3f247ff8d8a1b5c27a47f38d961b7c27b462b85fe0d12313c6270d9e18aa101ca950f0a1ee43f2867904051f6e32389fe8fa31c9c53d478f8fa21e3a3e2c7d10f891ec63e887b08f531f443d440698fe601a2002c7f300091e263ff87888f8320143e047ad900a1eb23d1c8050fb51e7e40489c88f0720243c1479b900e1e6a034c7a300d11e6e3cd80688f1b1e7c03440058f1a00123c4c78900091e3e3c7800495930db456449ff8e0a27fa476c70311d923fe31a88fe95571c145554a7b899229ea4f7c52513dd27a631889e8936f0c644db49d5860e27524b3c36912cd2c261ee8b08940b1ba45024a078dca281a54dc2cd15352c462e68616961f220431b887694df29bc39d4aef8aca2bba586c70b0882188a3d0c7a100d1279e00289e70f552c2e3b988c696131c24397876c8f9f1bc446e43c58f9e0f12583c6cf0d86181a582c0c112051e0e3c180049607011413a4b01881e114a57fc23304b12bf64198afb8c7e233a3bbc5a70eed0b1604482c48fef176c0ef47e18d7a17aa3bfc00504061dfc40387b888e711cc3f088070fee1a0257cc57b0ead2bde05b878685170a2c0ef4af58d1a1a1423d47e388e61a7c3f188090ff52bce103800c95e31c3c082835a8a7314e429a876695df031c5504aed801e1e12575c0ff0a152ba6028813a95cf07dc4674ae583b21b82571c58b0b12250226bc4d709b12b86056813295bf08540064add8a8e2a2256dc6a30ec9144606383288a17142c36885108f7720243dd4ad98f021f4a1e3c3c70f9f1f3c03447a18ffe1e8256bc33f0a052b5627e861895a7261c4414ad18dea1bdc4364acf90fa221c2c1887a920b0bfc4824acd8e2e220a565c4bd09b1135e35d84d70bd903e607c850c95930d6c1ac80fb134d2b1e07b8130958b08fc1ac4ac38052) (ReplayFast.packedGroup 6 0xac2794d5385ae09fa29ec53d0dc1354628b880680a7020c0294d4f805626fa345c68b11b5353621284f0890316b424085ae9a970ebc1f94d4986320d726a3c3a907e111a6204846894731c3c18c8a389a8b10e427f4d4383821e1a6a0c5670e7d34fe07587829a7b160c4ee4d0d9a1a0cb269dc547154534e62c189388497075c1254d3781be141269ac31106ce0ce2699c0f706b934c60f7832c94871c3c5214d2f87522dd2696c07f128130d61718c349a570b7c6264609881e18221a0c233068134a628c891e9a4f103c2f84c6f98de1f92692c093068d348e1718c4e9a430b8c4a04d1f81ae287a68ec19b07f1346e3cf82db05c61e721f7c19b07dd038618580e1068d2c661838b1899c3334467080709a3305cc08b434985ae08ac12b434186921acc1a041238e1a091c60b812306b1345e35e86af06852a7e54f87569a2b121c3f14289847a0a22689ccd50fa52b9e4198ae710bd1f9e107868d0fcd34463888b2e9a1f0bfc5334a79807a29e258cc3bf1631343606183209a1712ec26d4d09885e1fca683c1fb0641323e2078c8e9a0b1d5c1608752834f069c01cc0390235340e034880081f3133c07c4d018cf2156c39f4cff807e046a67eccd106b2077c16583e899f707d40f2878499ef0dac1ad4c1b841a306a58dc9d714310a2618f85df040e0a22320c64116352f6637e8bd899bf1cc4332838a99bb28cc372856d0e91334e1ba804d0261326e05e8cf697831b1c64d44318dc610c24f6c70f13d91a5e2f08bc08d231a4423b869699671bec66948eb8e0623aa5fcc70317f1314e3808c5293930db44e44c038dfe300a64dc6db19bd2fc63768cb2886300242184bef80162fc250fc6e917dd283e5078a1e93db147c4f6454f8e2a153a581c30117951a3e186868e8fb71dc43ed42f385e62c0a527c6d3193518ce3198a4e9973192c65c4cc98e1233225e0c31f178112fe38d84be969f175c5a746878d0e21224bac70f12e9251e3878cdc8eeb1dd44a349ff8e5627fa07ac0cf01e933e61f883f9075606ac3c64cf78aca136a67ac6c30d9e245a679c0d319e3086419c4cef8106015a676c42509e933ae0738b78971b0ca419380c3171933a606180b303ca0b943c34ce7892212da5f3c5cd0c6617aa0c0c38b03022f9a601cc030a05339636786c30c012fb6121870d17d9338e1e5831906b12c0e10a8b02941f192c50749f38c9627ca5f6c64717d9326e36f83510a252bc655f8af100e1015664d805504f5338618c823f07b20d6266fc4ef09e600ac04f800c965718cc595493f801624fa66ec4cf0206144a66dc4a9035616c266cc4a90b5d299631985cd14c9335e254845699ab103420988f499a7160c59786b709fd33461ae818706b1333e3888752999b132c47786df0671332e27a84f3092e10ca17dc27719360bea664c23f07c60d62663c277004209f2662c6670dc124fe18d893e945f0c6c5174cc38db613da660c4cb013e13da5cbcb970a0532fe121835c997b07a43c24ca9814632a265dc6f9076e1a743aa41018202267265cc04b043a09fa65bc7eb095532d6220846a996724ec27945878b0e1d5a657c31d157e32bc0384cb180e226bc203817f0ecd32be080835a995b06ac1f6837f03860ac43c34cab835228ea654c1810211329e2ca872d0ecd2ffe5ff800c994b0c6c123835c9947015c09c4ca1851e077a64fc135003e04e230ec61d088932762b28a54993709dc042827a9933031c05d881494a71c445424975863a294a4b1c21d12c5117622e844286af25d41ab4c9788721bec2c186150d6a1d4a64ac0c714a90de619c839906f1324e38986730e71324633d81fd1859323e26e86bb0bd1323617f89088a9b15342bf85ac99171b5c27b435f86ea0bdc1778abf00e203ec1af4c8981ee253a643c0ff0e1e146449e4c8583da080405982029907157c640c0bb154130f62a98c3c98570cb419380b301861ae418189d10f0a1ce42a98567185531fe0fe867b064e1ae439c4bc98e1a2f223e9ca950fa6106263ec559151126661b6899898f703540064c7980ee0f2263bc36d01f604e263ac489083131ce15a85b10b5a01fc0bb878c98e31f043c64c6f81661e12636c3b10f190ade15b82b30c2d31ae18d8c69808e0032633c35d0dbe2552632c0b30651318e19386bd0bd9317e0fb8c5e98c307b43c24c5f83fa0b9a62ec0c7148d316e2eb8c598dc617fa5e1c4411785273e37489ce98af01e403a85ae98ab2e5c27f4c53943208cc35e8616989f0ec41d987a50f361f2c627854b0ab61fa41738c518e2619dc39c4c4f8f361f2c39d873f0e261c544a0867f05cd31360d483f898970bfc5924c498d362502623c4390a093116118822d0f0d30ce1948c330e75310e35f8502867f0cfc08d4c41876a1bf44bc4c3f8a9630f638a873a98771cec39c848d0a961f9261cc3f107f22f941d881ab128130de1728c3583560fe25dac57b176930ce056854709e530c61968327017e0c82617c79d0f1a1e0c19080b1065130b63f08326985719cc3f24c29876e309e1dc8940984b007c014827a984706744864a0b941620ea610c09301dd293607f8a4d0a161b7c3af835a983f1eb40774c1d8a1a0d74167818b07d1306e10f800c9833160c2c283c8982f0c6c386824706c110c62ed86050c021a2421841078a1e14240c4809f020d))) (q (ReplayFast.packedGroup 6 0x20e232ccb75075e214463e887883071c3432c818304862f1407b88ef0e1a090c5e2812b024a03fc1b38311182d20be3868243178a03dc18883670dce2a0a0c1c89317ea20bc465865918020d9c188887d11921c4439c873b172612342b288ab0dda149419c889d0c86060c07b8dcf1836210a6e7cc3d18a229743f48193033e1e920c1c31106ce1bb419c81e10e1a2f141ad8a450456092412b818305be210a43ec39f072a21f44214bf59b9e19646ea88371182068c4748ddb11be157c48683f90e761cfc2d8858505ca0b743898bf49bb7068c1cf8a5d1099375e1d383f29bab373c32c8dd51b62375c5298da49bb3160c5bd4dd78726294c6d5884a9a7b294c45f8d3d116537561cf83951076068c52e8dd09ba70d9c188870d1b9137464168b431049373e32c836706221c3407f835b074e373c5ba88ca9b9f1c3432c80ff178a092428f85191b9a30044558dcf175223226e7c36706220d6c373839500ae0fa26e6c3670622372e07f8dc986b60e9c5ba405780ae0ce26e3c0cd1829371606f8b7a9b872d0c43f487d96e221f26e0c5591929196644988c70cb22374386824306da068c6a583f3074e0d6418c88829b7f160c121870d165e1d4c1d3869906b21b744f24dbd86da090c38680510c92266413e81e105ae0c9c1f882fd14812e366068c65171a34143c64cd9834233625c6cc0d0d721adc1948b8d0a021eac6104659912619644634dbb99d20fe41f98db985ca2d1a674c193033e1e32632ccfb1a1930361828c648cb3182c19d810d19d2112428f85251b72218c410885910ae160c25e8daf16f610f43ec87df0f621964606819703562e4c5964c0d8b5a12042a4879e8cb31c645d98b2f0cb20ee460686c09b7333a4292851f089236e463e88b49b7336dc5ff8b9318fa22a42c181a307f212042d782e514b536de1dc8be281373084077809b065136be2c18c1099d30cec6748dae9b6b218c6d9ca5310c136be6d78837114e237c0d1890d0abe295c1f9817719b60b7454383c89b63294c41a4daf94a6236a674cce910c620840d18a5705be20e41f98397075e2142674cdaf195a33a441b4daf872e36b66d688329a1b34341934dad9b562122674c88716ea27ac5af890314ae0eb46744cad834632b26d5c2df14ad14e616f825689c31b942b6857509c214e26d4caa318a2160c2a5855b13d9369e1d78d4b0b522a5a6d2c8bf168622126b2cd651055368e4f1854b0ab619544f6483b90822d0c41d4d8b968621626b2c87906021c741d78d4b13d6240c1c083f103ea2b9a656cd4b110532960068a458e1a329226bc40f09ae29123d3ca950f4d319e4a188ce982f266419c86490dda14a202bc06b02fa04c4010805698031c3406680d3024a00341238bc497ff20b469c882a954b2e5441549ed9a0a1f8c3a945398a7211ea4d4c321064d1f3e1d78b7487b31c3412483d906c11bbe37683390432332a357c36504860c442ef820919f914e63928c0083070e4c10f83e9001a060c4a442f3929e04dc06a89bf1352003205bc6f311aa1bdc43780b70f9e1bbc29c82431aca165c6c580ff06da147463340b78dee21bc6b287cf154a14e412180b707a60da41ab80ff1031032622989db008102de6c586ef1aca03fc064853906da090c4ba835d0d961b7c18d89ed0d5a283c6bf889306da1f3c1ee83a705e622c405b888285e7090c3e788ab113a0034461840f07ca1abc17981fd1085283e07f851917fd1ab636586dd0486283c4df45398a7220ca064cd8b1aca03fc29c8d9f106502de35686b30652032405b83f107e632b41934ae7812a32b250ec0ff0a322872531ca631091252e01586048ec3297c09845399aca14e43598d8b0a320ca43aec0c711611086210847a8a7314e41288ae68a7314e435985108a7335944588d8b0dee1bbc3e7886f098e27c437485d701fe14344df86e10e561d743b08539182e252a4f8c6e913e13686342814692d70dac487824912d5331e1b68243198e26fc1ae4d9f86da090c1ab49f1885e27c24cec0fb13393676121835e8a731ba427a84f30a72280a56dc72b15b5366e121835f04f936662178223028d365e0118cca933f1b8c10b899e955b04d409d80fd155936563968a029b270f9456449a38476268a6c8c06d0379363e1d386990af61da2357c6af0bd9010e021813a978f0f945e34cad832e32b26c6c04f00e1362e5528818998f011c1b6824306ae0d746638c25058a04c2507c647141d2e6e0238c9f026e0b14014827491b319545cd46fb91b21be437d88ba93cb18b44f286249b131a8c2ee862c9b0f1a0c3034d858de61bd445d4cc78486331c4df4d77830635da6c1c72b11cd360632385d7140226fc3704d7f919e18f44514aa581762a926bec3dd06320d826bdc41f08f535e626786e09aef029c0a54d738dc615cc6b94d75947e228a6b9c689132d354646a85d70c8a273c45e8943098e15b46a84d718bb61b826b7c42b0d1a180a6b6c427001926e618c89b89ad7109c2784d698e5e0c643704d678c86228a6b2c6f51179357e0b9811a91b3357c46c4d63856a30ba6b0c22b074e0d5a6afc6ff1181357633889969ab70e9c4e14d598a8e13c26abc5b10a5a1642573c3250d662b9c1934cb598e60fca336c66d03bd108e2638d508097012c2118cb48bdf17bc20484f0942f258c50b4d5589de) (q (ReplayFast.packedGroup 6 0x22645c8855f0eae22cc38e839510f11e463c887570e221c74448c8d7072a22023c8c7570e3a22441ca879110ed224654b88a50f2315645c845a989fe1adc35d87571ac21862007c00f1125068634d8bb2801f225c02b82510306003c4b481a101be03fc58785831bb915763888aa31b46333a0d0c00f112e015c0c18b510a52157404dc251067604340d08b0f0136294c46b409b86da26dc19d810d011229ec6db842d01361eb42d480ad06521ae435f8bb309fe1a6c21c8c3b114916a61b685a9074e25bc00680470262063c2d783f900fe2d1a0d0cae7034222446d28db713c62a8c667809b091a152c34d8790801f225c02b836d0306003c06f80ff01ee04ac4b48251159e2c3c2c188bb10b2226c31b81a3181a295c16b83f30ea22bb45a382e316530e5c4204aed9a1a078413a822b0476185c00685d515d92c3e587885d114222ec0d18c0d07f214046db83f319b21afc1db8b4700d20ca419387cd018632f41734b0f885a140435b84c30eae1d4c65d81a307721a6c1fc85af090234b2216c89b034633642164acf95ce2b3c2c1854d10b12b9e0d08ae70eae0ebc43b8c4710f52b9e35b871d0a0221ea007c89712d2003a4e9c3b700fe30244e98940801f225c02b8183001e15762c1857f06da2d4445d8859113618dc0d18c0d07e60e9c1db875106ae08ac30b86bd0ba60ca459480c30b621574538454d86020ca4193801b06020ebc38e83811a962b9c1f8400f8306235444b805703062d44294800f16ea36dc0d1854d075e0edc2d7848110ee21ec58784a91892325a007c08906da26dc53d800f015a03545a98971874e25c25a9c9d7065129ee4e480f5031e01c4039842d87e60ee41db8179890230243d2854d0ea61a6c3f4408990aa216421c86370346325c34d869d196615f466c8481184d003e18c86e506da0cec08685a9074e0ee41db896f06b61b44006800f008e04c40c785ad0b5e12042a384f7081210bc216802d14f602240de817f02f21f441fc847b00fe194c3d087a50fd21ebc26184ab81361402044c25100e602243cd827f0f261fac317804108a612aa53dc89b117212a46068a7b129916a61b685a906da26dc023804d00e20f6c4b84b518a32068c6a583f310f20e9c51c4b378eae1c7443b887b15f310e465944538872114a4d3cb95117d232e4478b7b1179225e63e885e9123362c428488f8b0622f2445c9a706ad20e625d86b715f2144a2d4c131097f063c1f942cf98fa21720d0c8810e3a2d4a02bc057106e225c4658839067606844608ddb11be068c543890d07e60fe415a82e51831068602b8897119620e41b383111b95015e0c185a91122223c413883900ae222c28c8525111a22240d08875072a32d20d0c639192e1a742c18439067604345a884ff0a0a29e42628dba80af060c2d4888f1072015c5ca889480af0cec086855900ae22342c184bd16f616b42d584db09b22e9461081a102a611fc3d587af097e1e7c3d087191a09015e373836706221c3c07f851f072a2f141ad8445059e0fa402b818b015a342c289481f966e2f122d4c8c70b5220e440f882b0a322a964168b43104a0e546d8481f8b52135440f8aa51069207e2d481a30ab2207c496882c903f16a441c81a30dce060c418836706221c3c07f851f072a2f141ad8829073e2094167881f0e3a09341f481bf00ae02b46f54db5887236ba688c69b165116a641c8d111b6a16a42c184fb03462974486884b072636922d4c8391a2236d42d48ddd94a622fa2d4c83906ce0c4438780ff0a320d6c45983a715462a5c2d483f29b6b37a46da4dcd81ae37326dac3951b6a14646e6c39f1bb934460c18dcd1bda160c19d810d1b5e2dec688855910f934466888c1711ad37b66e6883906ce0c445ca88bf1b971c3c6e54dcd9b9a20e26f5ccbb19b601726e6cdcd1bd313ec1cf8395107736ac41d4dcd9b9a1c3c6f3c1a314ba0e7c4204dcd872a37346dac7cf10f52e3618c8d49166e0d6a41cc839171a225c4478cb594a622525c6c8c710720cec6da8b8d106e237c0d1855f14ae30346328cb4971b36c463e8de50a4a14640868de11b6e294c2c18b8d1149379652988b2983f307c5a34de38f5a026a6efcc5704b92e4666d85ad0b561d5c3ac8197094a1a74604483983060cec086883910a6225c413888f112218e45c8888d0b0637044458525111210e464b8cd90a0a13fc34e86b7098a2cbc0b98dbb8f421ebc0774b91911e146463e888a907320e446348c9981a31945c98dba907320e446e48439686214241cc843030620e4418882d17fe068c2c18525157620a466c8c971b6e0fcc47484810d362e4241cc84303060cec41c8525157637842c188c907720edc6ef885d10aa325c21c8cd903461a6c2be87a509021fa26efc58311920ee40868ddf14ad23262c18b2f19661d6438c871b034623226f0c8591b73068c6068a5707e631946dc4b8d99b22e326efc2e51719305e25e8583165e1d6438c871b0d3a305c4644ddd9b5620fa6eac85918fa22a2464c3f70902232416e84390fc5305e0cb81ab18012bde42c88a9117621ec38e89eb16a2352c4818cbb15ed300660487a116ce1ebc6104bf585c60fe2464c3f7090216bc1728b4490fb0ee42c18a5516f616b461081ab0f5a2d1a421c5191086208463e882a9087146441cc659072e068c52e883f18fa) (ReplayFast.packedGroup 6 0x131c4a78a0e81430db402880ff0272037409e82c5014232e44a784be81bb0db402880ff02720d6c1ab86df137e08fc2868a0d19710286325836d00a203fc09c83190e5228e44b682c5011632e413f846f01ba17dc05086e08307048c1b6800f088a144c21686210306370a044c583011221720c1c25106da060c2d486df107518861b68251063216a2216c36d10b2226c45d863714ae068c60682d70a9a21ec1f9842d06320e9c3a88ac906b601cc02680f715da2d1a0c1cdd5059e060c2d4831916ea31f432c45a98b062c3c06f8dc88abb18dc21c8d370b51144e07f8a8a8247048c46344ab86ce0c4407f884b16a5048e091889283430a040ef4123834212ac289883102460d9c06680d301ae18845ff45498abe2a82091c513034220c4255854910560354067800d03460c6c09145498a92144e25581a10a260d9c06680d301ae157442186211a7a037c425ca451b8d210e4578b9511ad15761ca83670aba18846f38dd30b062d0c06f89dd10f1188607f8ca48abb1f3c44041239bae048a167c2cf115d144e25580ad136e217a255c00f0a2612ac188836716a62a92255c5130342188441685830956157441a44ab8a262084310882d0b06003c19d810d10861b940d185af0b5a36dc1f983f900fe151c1db87a109e61ebc25d84aa9087144c5ff86218a2620840d088310a9a20946d88821001e068c63e83f310560e9c31043e9844a08441f4483b93e226fa32cc3af10f1144e656800f0cb20c641b38b53072a144a32cc8c910bd1886386831901fe0d8449e84c70c422b3a0d0c1a1118d152e6068c6483430684449445b8dda0894108842507d3262400643db85c2377a024c70f01fe2a2c5a98137009211120d0c3db0342274c00783e9015a035c06a845b0a9637444db88428a9721ec481885888b71c3c07f84c7137e30741ad43e987b606844e9860b001e0fa4598845b0d962d4a1f4c3db0342182c00786e508b62b9a1edc1a107b6035c4e98659107637741f4854a90770c646e5465983420f6c06780d513a612fc474882d0346297459444bf86321c3c07f84c71a9200340ed8ace87b7003c4e9831916a60f6c25f882d0a97152c41a44bf801e0c645a984bf0a270e4c6ee85830346243452e884a897f003c18c8b5307d337846dc854b10c10f6e00789d306322d4c1ed88e910590f6e4e98319072a003c5a988e91bc106864e9865907b6068460080ff0e1e21f41888dc883430f6c32c89d307d2144c19d810d1076182c6e88af70342210a1f4c3e9105637345a8885687d3003c07f870f015a21f418880cd01a62f141ad800d048a0fa40c5850d09762ce21edc94913a6003c1ed89a717cd0f6e18c860b0e1e03fc5458d4906b62e342228245074e0f6c6c684bf02712526007860b13a6252432c89bb10562e446e6885693770e54007860b13a6252419d8ba517fe04340d08de092930c6438780ff15162e346a4835b088a002c004824507b636341ca8be08cb3274c00789491376003c32c831116a6300660085138a2622a2600cb951b4926ee18c8b5313762f9e454854b116526ee18c8b53134f34e44d3494993a6003c4a48be7001e19641888b5310770e7c41d8825105a1c741d789ba97cf0e5442b831916a62e9669c885892932e946b283251291012602489be974b274c007831916a62e4619288e91ba92d4e38780ff010704dc09a808312d9274e4e9889288b703fc22d4b51815a36e459bc90310492cc66d28aa31b4e152c43d4af983ee27aa573c1a31a9623a443d445b8e1e24f426384450a1a13cc27a853508b6168c0bf813293a70d9c4e9885e959f1ca437286e093a736e441948e98346160c1fc8db707e616bc24088e913a5152e38885831546156c2a58cbb199e36dc34d894103560fe4541c07f0b5d29ee3748cec936f068c1f9832d06520c1452b82e519f62d1a43ec85f015a155648188828a9331f4410441b85ca1e320d0cdaf0b062dec25e8c1707720edc43e89b70aaa152420d8c57180206844a0441b8a92155431c84390b06097412d81f703ea184c3a9871916621f943d887d51842106a4e4c18f07f126de1dc82e51bc62d1a4a4c4d50cb125162e686310c3122463718604911f27ac44148479286236a3d4c79f0ff61a823c8c1c10c31003e00788dc8307216442a8db510ad04f60be8d9107d1003e00788c680af1e0c3df8234801f224c0078057027a037c07f80f7024a0c441b681830a4a15fc6ec88ef0672294c4a2457f915223bc19c85590dce2a8c45f4513968621e20c1c31106da14a43768a82827b003c09e8513111e14942bf8183168624e443c457f872a24e46f24183927222a209ec00f0a260c44192805706da060c086852909aa1bb406b833903c2082410982190436211c3c8857f0b06226c420800d117202442658949034604f44a68be708121034209867509ee1fa42a387a901960582423c8bb108e23345a1898d11211e4600780570a2614a4376831106da035c19c821b0f222cdc1d383af06ae21ec43b887f128f08ac5324791801e144c02b836d0a521bb418880d70672086c10c820903c20e543c883a706b6003436889c9031e16b42a384f7081225344674791952e229457c88be8a270c4402b836d03061c3c28c851f13060d6c22287910af6144c4a386c911de003444bc0d306711e461d38791115e)))) (q (q (ReplayFast.packedGroup 6 0x33cc0778845067103be31b8209001a02443d580ee908b12f40568a4716ce23444a0839f033e21141fac2e307e9210645f839511720e7c43d85cd081e253431988410e3a2e840ff81eb054232ec3c28ce907e91eae3d587af0f3e1e8420589da936f12f46a249a7805200324d1c55d0c6e10e43a8861a92f328bc00647378e1a296205fc0bf118d14e610889ca817f1d2c1f584d5017e14e2228c6730e6d02fe46380bf072a32b221fc45108ae18dc21f40bf90be02fc449497398a2348220cc7d5083125c65928d07142525262ec8600817f231c0078db718fa20540d4890107f20edc05f80bb06520474181851380ee005461740bf876a06a4193832d18620c0c18280bf168e1e0c03b85130f562c1408d494597ca346c61c48e997d21fca470cc3d1909235e5f28c511a4230e2455c01b0c56024c45548cd884a0fa450248c581aa2562461c03d1889003e00788dc917707a43c18c350f3922ae1f883f3115625e220dc3f90a96106a457c6dd067122ae159807b1a85228618b80cd067122762ec8d8691231b942648bfc9103191c44847b58dda333209ec0d7027a132c377c33904361bba3ccc08f08f512165e88c0a82c316c4639807f1a1a1e843cd87b50f3205140b081630186121414f8060891f105433e848e89af18f426b487d8c8e235242ec21515e5212e19081e9064d0c263d680f0801f003c46341bd876a18e418481bc908718ec21c8c5490772a7c31547cb8bc21f2a418cbeb0ead1f362ef87cb863e2b3a253c69f0fc6200c25387a48ef700b400646af8a8e1cea260c4bd098203c232cc2330c72186c48984371809003e00788928aff08cc588441784662c62173c0690f9a0b9a007c57f001d07e60fc84168c430afc1a1400f801e21ba1fbc2e5033e0fda2fbc3b507e516a606388fc8aff0ed45ba4027804e10ca29ccb9511b50c26119863916360d0468b8ad4837b0ed41198a1916360d046298309061605d434e80f10f561ebc0de87828a2701ec54144ab86860d140758c44882f105c2f64429876a0ebc43242cf881e25320dec7a105ca2dca091c2330a710376665802d09e902260fe832c801f003c46e404986220db40de809b0279003e44980890622048c1b6800f0092011c02681bd01ba1c341218bc519c203dc357800c837b014402380d70dda0ce4104821b126a332a06ec123009203743878051118e0b3c45e40dd82460124026808906220db400780dd019a03dc4b6813481bb003c091836d0092014422285130062022406e81bd118a22ac44e88b7118618c421c8b00837b01440de82cf8b060db469c88af0aba22620dec04706220db40068983024215fa06ec04706220db410d80dc80930224188812306da003c04d813d009206f432488ef133106f6463836d06221c3412184ab178a037c1ac809b030604f416788a9113623bc45c8275058a04ec0568a48827b035c376833919e62382024c0490e1e231c45e8d3911610126007812306da022404d8049118e22f44588b43172a220c1ca88da80930db407f80491306305206ec00d014308ec51785db19fa0e140ef409b819a03dc09b4089918e224c0448123001e026c050813d01ba36ca04dc0890246003c21485a904a237742c181bd00a2026c06f8b0e837b37742c18db316ea0edc1dc85a906da09442fb80df01f62c3c28084490d7e0ca4056813b031e06f42d7848100e6296a2fbc36d026e0354067897116e910a6091836d001e1c3c07f80490a26260c2228051085216a66d98c7d1bc9022604488928853253c63d42cf8b06140435b8dbe8307191c4b18998827b090c386836d10b2068c2a6887b07e60c6452040dd8b06003c091836d0e1a02841218dbf0d721adc1948501015a037c09e81348113003c09180890142090c386836d117a160c6df86b70a02037c6cf898306ba2e6c49340a184861c341b680ff12ea367c4c18b9b0019022604486e30dca1b0c365812306da003c25f82cf01fe144c1ae8437045610a2044c18301421c3c22386cd0246003c06e85830b52217404485cd0c62068c02885af0b5a128c2a3846708121dec5aa85e88b53160c0d185af1b6e0fe41f9807f076e2d1c3cd8d0d0f96317a06ec0dd014110b602885f68307028438784470246003c0c1842d00a216a42fbc4250c9611aa216c70f085a022442c442d8e1e094419d810d085a22ec450858319b2068c5878c0d1b6e307c1f9442d91d21c3c36886d30d9e22e44f8854d0346295c43d83f305ae0e9c216804d0bee03dc07d8355001a01c41058ca08bef0db44b7888b01ea0032216c6d113e20db421680f706aa00341058274885b0db44b981368307028438782ce82f302b452a40dd8e1e22f2050c85f001e048c050818301ba0b3c223805106da05e445d854d0b06068c441831907e616bc1d384a3145e0d6c23380f71ad905e631885cd11d20db46db854d0346295c43d83f3056e0c641d38359159208ac03986170ea205e2167cdd511d20b3a06ec12306da03fc007818300a204e409e822b0142260c06e8513086e10a64a282ce827b352409e83568307048c1b6800f088a144c216862119590286091800f0306028422384290b53233447488b8885301441b6864b134611b42358429001a26fc07b8139011625b2050c05106da003c07f80491306028406e84bf90b631f445640dd81fe) (q (ReplayFast.packedGroup 6 0x37c2e7c0ad022d11f623e847a8ac31584257453395361d92293c709145d13063358bda895f19fc39f44ab8e5e2372247c9190d6e326a218c6790e7d105620a81a51281105638083f88463284c1188411969a220a118c395072e08c41f883f300f6065442f884912e20fd616d878c84630e5c1ca83b710be21244b88b4713a62fd20cfc10d0a6503a611c81de800b284c00288c910be03a45918c0081d30ebc2c440bf97ee1802002c0c514261b8c40c86f1017e067c41988a3000a217c10d839f06e60e544248883075e1c741f887570eaa0fd416b82db114208c432388d501d21a6c437874d062222f419c84bd15c602b45b3423188620076634827e800b1bc441980c7151230342d4848f003a1d6c19485630aa207843f2840908221ae435e83031102001446a87c30c6e32ec34d82350c2d067e5098819018a20cc1188883033e21241cf885f07ef031c481419f875e0144325819f10be086c1b98d5307e108c640c80bf018a284c419864b0a4e08c41ca885f180a067e1f983f1033e064c16d801d0f1908c602883a7076a296443788bd06da0c641ca873710be111c063846b0812255a0fcc849037b0e5c441401d818e00743ad40ef90961e12062c8b1018a233a074c3070e3a1bc41f883f305b6064c67487ad13aa2c643aa86110981031650981bd018a21241cf83f6818b2fec07780e91066284c0de8819017e169c0fc88d5018a228c11883f78b52217a118c0510c92149c1b983f107e60b5c0c7827f11c604ea062c3f107e6105406241f98de2251c42f83f107e60dcc319818f1146149c028813901be27542c441bd81de21ba074c0bf0de218fc2d383f710de06f407487550eb21ae435a871b068a0d0c0fc817504621e843f884ab0b1903a625786f10c7e0fdc35c86b50e320d141a181f9046208b434f880310021e940748004895f1bc42d387570c7e0fdc5c983f303261e84034879d0fe2200434f84710b9e16340fc84ae837b1bc40de44af977a12aa077c0ef119d123e063832c818b064c0cf840f0c7a18cc16d8ce912221e5c22780c917b203145b44415881e291c0ae8aca81df2fec05f8a13103203bc42f88c91066217c06383f107e62ff41968329033e064c6de81fd0d722f9c46a40ef8e6a169c188836718022c8c1fa883307e20fcc3a682d705b603bc46a8243105e2ca4066812111de09d2077c1930f361fac1b386f101de10542578a5b1812056c0ae848e98030e7c42446338c660a841674bfb91620ebc44188cf17f63004063832d03fa30161cb884898030ebc5ffc58910bd2ff6451885f018e103c3ad40bf8de21d2c1f5800f017e20525fdca1311612fe6188836714852fb62b0847297d7160c5fc49b19af613ba106c20d109112062408cb70b5d190601f86408f9b1f344d84be9860e299a320c2df0c812b3e05d832c936326c456748d993c62a8c246852d11b12f9e65d82e697c319fc33b87e897b31e6c3f584ac8e671ccc3704bd18caa174c30a4bc781ce2f1a418c71d106227525e3cc4314cd2f0e6aa8bf0977719e46144027804e10cc24c82ac974b109432588c5930a23145dd4ba181aa35aa5c8c42f17212a2e1728a8a972303542784b8d8992280c27880d5001a1f9c23d4b818dae1cc43998a0309dd230e01b88c280870354021429185221a5c33782d1049d2d56028804719952d46069822506712d2631b8631113d105637880bf0e9a03bc20a44c189821b025a1c8bf01fe206a59cc70d04860d82598c3650e6d2ca61b2870d197d27361b289cc92e70e5442748bb83f622ea380c2db12e5196638086588143082c0504b1b8e1a2c6a592c63d1a4d04f6376813c96231ba45884a4d8e1a29322bfc7010afd210e3848d928fcf1ba43f34161856a058241dc0b7107512ae38184aa81430c6c05048398dfe210a377c6ed0ddd1ac6358883896370da46cd474d86ce1d32466c6e9119904f61b9813c96231c346c04a0f898e283a526c647198d18d63878a4c8aff18d42bf4b0f8e1a3672582c70d178d012e324804a94ff02dc53f48818bae22024dbc6ff136d2c062928bfa94cb1bfc532409b86ce026a57bc37319e52bce28b8bc289c71ba42714aed8e1235a2573c1b519a51f9e2ed87e68c5702dc31545398dd614e244ec6e311390f6618c83d895b71dbc6b94ad58e1235f24dcc70913711a2e3828ada89371c146c442c98bca1a2a013c49b004d092e164824a95230db431788e5152235fa552c04d04e92a7e182832882cb158c02f81649517067c1fc401d9a1a00741944a5b8d6e296a541cbbd0689296e5b38c08928f2f641f988fd128e29b252cc3a7075e0ed44418a3910dd292606f8ab294831c341ac4a1b9692046a509cba911b528363878a1a93a706545c049cb839208da4ddc03f04b5007600e8320928f05ac45548459836212202acc2500a92106026813a8b172fb446a4589872a220a20ac311017e236c373839f082a149c028809b117a12f43aa8cbb0eae1a6c2c4858b11de212419c80ad16ce0fd44a04415913e226c41e84bd0eaa32ec3ab869b07ea2b8c2b1841509b10fd60cf83f48f5701fc03b84548e9b0c4428e870f01fe2d4c4c18dc681df18dc188833b108212f42ae84390a06037c3d580ef0d6a1d3430a40ef8b16162421c84bd0a061d5465d869b01dd1eae36186e7178a251c46840ef8872) (ReplayFast.packedGroup 6 0x2d3c46a49ff93fe235255dc60b15752aae55588d4951b2a3446a49f593ea2352502ca0511a91f6e3ed88d4931f263c46a424984922352120c24111a908f611e88d4848f091c46a444188822352351c6a311a9177e2ef88d48487090c46a47058e0a2352385c70b11a9192632488d48e1b1c3446a46458c8a2352127c60b049d0936305824c8d53182c354462d8c5a2352313c62711a9189631288d48c5318a446a46238c462352353c60b0d4d239630588e48c3f187c46a41678c16059a2eec5dd11a9111e30584468c9b182c32644458c161112327c60b0c9d05ae0b583f282bb057408d4aff807e2bfa5f3c2210bb236825eccb9112360032534c56514d12da605d86730cf202c4194832d0606080447a8553154102561d7809492a7014407f895312ee243a276c7090e460f4c3b88766812b1c7404a44e789ce13b409d497d841625f2094c90f025225da216c52508592ade48887e492a7147c55b48c58a4a2e9244ec4c70a3213ca0d4c4250a4a231203bc32906060cb40d48117023a0fcc1fc817300ee00546b141618abe303461e816088fb2274503847c925f0c5c4a9450b925e142a01cc1990071270e0728191022d1dce1e6872f0ee6270a563c7070ec92a960668ac6952f24fc49449cb96d22dd240fc3670622002c07b881f06b523661b6831b04762a94421437f8e222a5c46c875485671c5c1d4830707020fcc0aa873a82d30ea418386f71a8e0fcc1a1837f02d20acc03d825518e2272a002c19f000920e6503847a8a272bd45bf43b7833602ec528832907f20ee41db8303065a144c08e43e78de618dc21c83e6806f190c37a8233087220e42c7857d0c36161435e85d50ba6345c1a382c101d600da53cc3a70c5528de57a8146816302c454f49fd80a2192413d48af8a5e1b022ebc5d7146d0bce028851906da1c3c07f82f2801f02dc266850913fa167400744a583c607c447a403794f225043ce84a50f0600dc22a47c98dda10bc11288af028d070e64f8ca281e30d1c1a1817301e1025615d801b13b20e043aa865d038602543e44bd18e5633143b24a7d8d8629f24d8c4250c0e0784196467d8db617844d8448b912211ea154c67d0552122c2f84a8f803630ba25dc6df09762a3c1ae4bc7877e20c25c4c71d17112eee05d8cea92ff07840fe897e937718ec4dd43e781ce0f9c6018d8f0a091146389845097170ebc5be47318e621b822f7c32d064e02b435e85ee96fb1c443788a970eaa23641f84a4189e613c42658d6c8eaf0c6452046a58e121a921e1c7390e7612345e8847283430c1c1a1837f045606820b8c3c3070205c43ab49c7860224221e0ccc3028d0e161888365138d0b2e4ff868b03a20a4e1c282cb05250aee1e0837f05761d525bdc47508f21a4a596c50109fe03b45964b698352157c62682b5187a1cfc39d8c230b62120c38981771a592d9e3888a8b187a2eec39c4b5f87522e2a5a6c3a916452cee27b8d831b2a1b82586c63f15c707cc56dc67b1429291e558873892ab0b7c419490196be250245bc31106ca33c2425c92b140905ee0bd81088efb19ec47942b1929a21fa14ec7170e720dfc0b483f105620a74173458f8dea10e431b861889870c441b18358839305b46af419590de21240e486f70e96163c2d38194839321244e684c307d607243be44159a061a820e4c515098e165c4aa80df03361bdc4258a89034a046c08b8013015e1e743d28c3d177a1e0c20a8be1068e07240e0805f054d130e46d84c310dd163e37b884b15120694480858e90970ecc5be458f8b1e22da0d2c1a517e9130e26188491096066c1fc8d23118d130e52388da832b2b6c0ca81a5117a039c54484c2948f291c42485a70e96066c568886f15b72a241fc83f305c60ecc2c788bc95370c1c1d48a668b1f039c261c7a10f4a1fc42c7873b0e722f84261852d0a01163e35b87150b1e1402544c3b114b70b6c1f84a478336291c52cc95710dd291e4418a4707e514ce384872f0a662022523c72f1ab5274e14a8808939b067c458490183520fe41718c4f1201271607388be92e3132423d49498d0a25224abc3a907e5251e05d88fc9233074c1914911840231820cfc19b033d238e17f830110c9067e0cf83f29103125425b484b9202231a1f3c703178d05f60be83e6905f153c35a85cd0ba61cec5f687388d4b0f741ac46478d4a23520cfc19f0c8d20064cd868918b5067e0cd819e8edf0ca427cc2ff10dd08c63b785a0833f20040cf80c104620ca427c83f89003312c0cf44f986020ad43a68c7909f1173e188886e86c30ea4438419f833e200442f85cf0e1208c451983a706c220bc3b3857b1272231a417c4bd16762daa1b0c3a704621c24519876f0ece15ec5bd870906221dbc1d38765073e1d9c1ca859b01be05cc071835b06c20d94168807100e62124419819b05be0e9c441884910660eac3ce882f179a1e0a417c76f0eca0b441158ca7037e078c12682570d162bec56d847a8eb719ac16686a88b9f21bc1d48588833f22f4400875b10be0e9c1188a33033e06a4417419f874e0ea443785cf06f6123c26a819e905f271446345cf86221b9c38389cd06ca28bc06f8103001a08642e783389007197c23d4801891e236a3adc48f17fe236a3a6c16d1a311a6e58688d48c8f08c446e441598a2105229fc6f51821061629f81848c23))) (q (ReplayFast.packedGroup 6 0x11ca5bcc56b0ae611ea0e1c06b038528f606b8371026926ce06b86ed06e2037409d8d9714e924ce2648569100d225e112889706260e823eec3110e1a1b823b5c7dd0fe11d7638584c716f11d0651e8c5889bb32841cd84dc849b073c12644dd90be13740f087410e5222c44418301018e0caa35fc243126513764d9885f0e4e1c9423d86d50dc61a2430384090e821ca43ae83290d7e0c0426e88788ebb1d043ae46cd8d9a1b643b54b1d80de2c72650c8930e8228cc00288b093671d04458839b0e8228cc00288928e831c9c39286d50dc6179450187411246181a3a0c9b30aea1b8c39287271406328436b84f70e82084449d4ca18e4e1c9436b802908f615d427b474190be1ca444183010e4a1c9c50186d70daa1b8c4818327015a078427b87410c0d0cf635e833d0c3114f625984668a7714ec29e45418a82150c3704ad3950e220a2abc557071a2b4a64dc55714dd325e25981bb0b8d3216188887d04362cc412183fb04ed31e610d88a098e706e409a4485898e1212425c5211095273e3228ba7139d2de62208b7898e3170c04585be940f281c27a85a10a452f6e2cb8aea965b224427985a30ae12bfe2cb8762934725740dc85c88df31be44d148318dfa20c22aec6f90ab91c0e3818b2c85771c7415d41718e3a05c20cac251032918ee31d8afe946b0dd451a4ba58a4a2e925d0c6ff1a8921061ba8840971306d45ed49538dfa2e22463c36b12a5169e2928ba08a53169c294452b8b4e14aa2bcc5a70af115de2d385768973169c25c44b58b4e12d22d1c5a70b4516862d385a08b8f171c46345c18b82231a2e1c5c3118d16fe2df88c68b93172446341b7836e231a0ddc1bb118d06c60d888c6836706cc46345938b26231a2b5c56b118d15a62b488c68b6b16d446345158a2a231a28ec51d118d146e28d88c68b7316e446345bb8b76231a2dec5bd118d12ce25988c68b6716cc46345998b32231a2cdc59b118d165e2cb88c68adf15bc46345738ae6231a258c4b1118d16de2db88c68a47148c46345718ae2231a290c521118d2d3e34189ce96671b8c3448b4e93cf1c2c22086288b0f1ba410b85d6878b190c01f8454823b02c405b8b33160602ec0ce8329023a0cb447e86b9060600542c389e70b062cbc62b8d050789161e3a68586956f2adc23947f9877e0682340c6390de61ae435e89d106421ce430b87f9091a19543404959884a14944ac4c698016002406d4c6583ee30aa51ac90f047e28d44bb49b986da26e20b5c2ff016e29b4194816b068926e607b89b8945728ac1564c61863a34ca62fc0bb06521ae45b4873898b70c441b2833898ab1c346714c4f86220d8c19c4c4d862a08241b78338989724a419c4c49847a27f2621c64b144d21060da8840919b14944664c398ace12ba61ac313027930c6026827e94ef0c441b3897715ce243c55f8a7702612c6e324805116351a9630c822b06321a92617c2c10d41125e24b849308dd2e9621286e9174a10b4105821d088e003426380cf09e930a63d28c3d0fd22f846a04c25974e1b820e1c0fb0385212e42580d11199207e384881e98431c8c383889d11ce23ea5a8c36706222d425e2c257045637145e24b538a322d4a60fc517131d3076341887d1341076e36781db06b1306e1218b110996285a60cc04d0271305e3a284068ed72afc564408186ea08ec517835f079e2afc4d6890f0102021c3b54c15921e04e20ccc11d023206645354bed8bbe1c3418d86e0953302b450349f585e6111464347cd8bba1c14372868310fa175c5f689f515321dec26587cc98230eb4602c19307e52ffe15c82a297fb1b8c341899687ff0dd41ff896517f703ec1ab48ab86da1cda0b5c16b11550c7e1cd88da81d30c7c14780e897b70bdc3b545c58b8a231a5b0c67113c52356263870b0dc11dce4a3885e8d23127423d461f93c62372299c85f19062062200c5570e7d0e262b2873e8147224c441839111b60e3442f838f10920f34051886f0ce202a653688fd100a07ec05980ee8147224c18c80a908f2028c66f40a98722236c1c6885f071e1c24397869508ea028c4048bdb19c62b54200836b0ece14cc40c8c830312002c46387730211028e38483190e5e0e24051818503021d9c20089b881470e3c1c8869111b60e3442f88490e120c6439786710152028c56a89b906d21004419876517be07bc59f861f0dc21ba446a88b0951f07cc59245cf937e03fc1b58c9e875702dc37b85cf10bd06960d283aa94b723742cac595118d11f646788b1081211f420e43ab86020c9c0f4832916c22a3c1d58a5a96f3145c2844b3381762de2091c639024523562b280c706561ae439e460b8c162cca40fc60b103d1d6e305875a8eaf1d5c46a45d78bae23524fec9fd11a9212e42588d485970b2c46a4b3f8c162cfa400c80111a91f363e688d496732ce446a42918c160a42594cb2911a92cc659888d48e6f1cdc46a48cd919a2352270c4e111a9060e0c188d495e72bcc46a43d987b22352522ca4511a92c3e58788d4960b2c1446a4bf78c163612499c93311a91ab635688d48df7182c37d4bf59b3e23524b5c96b11a91a2e34588d49343268446a449b89362352588cb1111a92c6e58d88d4949b293446a49e593ca2352025c04b11a9285e50b88d485130a2446a4bed98b623524ccc99911a92f265e488d4969f) (q (ReplayFast.packedGroup 6 0xbac45880ed0dd20e9429182691722246c11c800d015a1dbc0df85e5114602dc1b6831b0476283445e84430b162a8460683290c6e10e42b385530d720f0c25dc32d18a207ec47a426981da0e9445182eb11620fac05b85470ade15a423d826910de0db425d863713ea22f421c8aa30e76261c46e86b50d4a220a25dc2fb0cd21afa134c653001e0bfc5368329015207ec0f480b30cfe30f447a423985d622c407686e9074a228c29183eb016e2e4448d84f1162613cc4ad889d001a280c45e842d10de0bfc25d823904d206c60db81b100e112ee105869708cb0acc441442d8da20db417d823b087212ea076c3a5119e35fc63f80ec874b0e94437846508820bac45882f318fe233a179c05105e610b4223818288cb0e9443782eb11622124266846501da233c10b88c481db03b461544cd85d622c4291883308de1ba449984250a96201433884970a26181c5f98bb8892f0bac45881e1041e2aa45f98d5888df20cc63288ce88d72cbc10782231269119631789d700a20db44cc8c8910b911064198955164629740f78d310a96056c5ff8ce8874b003c1f58735064a0a6c1d24421843a0032175c2eb15de236a1cbc82f0d810bae1fa82eb072e31f45b643f5833e135451984dd01890bae1cb8c7d05d50f7e4f58ac103d21e140e08cf8872f135400242eb91ba2b741758595072e031c0fc4397919e319c4ca42eb91ba0bac3b3870906ef16a443742eb8b5221bc1ee83f7110505f6383851d19421d8c638817d0b8507e6481808903f10a363b1876702fb0f941ef82d302f90a262cb828907ca3282144c1b70966171a0e0c2e307e9012e31786e3128616ac30086030c6e176421088a2801f012c17f8a6d0652003c031c4611105003e00d800f0bca02cc13c88330efe018c0e08c4111b909e62a5816b07620ecc674841a80c7212403181c7872e236a031c00f0bca09443bf894710321bdc03181e1118a228c2f288490ce2161c2228c3d0c6e071c0e0858f0c2e22f42468707126e34a2031c6e90e7e20142a3855f0f0a148c0df8bd8801f0bfc467800f00c6236c19380ed83da080455b8ac480c711840fc400f95fa35fc00788bd0882018c44183a901da343c40c40ed93d6078448180ad075218bc17f86f700a203b413c822b068503b616b89c90266037c31540638882003c45e8d7f15fa239431788cf10920bfc19283eb06760a244a3881900a216a447e8327116202b405981e112221194031800d01ea0bac13c822b048201c40398a7f12f603b463640638c5e001c2d38427092e00bc23787ff00c612e42b485bb08f60ddc1468b150216061c1c544658d961b7c4d284270f2613d2220c00f117a35fc02585250a422eec40c404b8b5222c2007cd7f001e147c28b89cd1031003e31788e515fa35fc5be84410e160fac025898f01be13342ee84651162067c40c8051001e11ac23d44cd93ce08ac53f404b96fa1b6c26684c7099e003434d88b10096067c23d80c517831a8c46e44658bba11945e04b7d8bbe08f44f34b2f8dd206a4212820f17e613d2574cbf309e511960dd844108ca11ea1bbc13902660ddc5f9828913af2e9447248eb8a4615c448d48c392ba2ba23d1c3b516f91e4e05688fc8eb3294c27f88da8e370bbc48747198a4a201a34fc3911105189e06f81368c27087462145ab974e18022c1c87d106513fe00183bf076a220c253c391112510f6028852502750106653800c80072fac2c186f711d62cbc3ac89d701da03ac35b871b0e321a641a184ff04560afc21b86130c4e129c31785ab087a1e6c034870318121e4c3e1848708ae230c0208003046d10f62c186f7165e1c6c3ac871911d603b44eb8343057e1adc27f8613094e16ac1158699086e189c317843d18ae306a21ec583165e1d6435b871909fe10f43d1869e9837345422b4bb7876a05aa5ccc2e5176d2c861b4824318a908b618b8d78833308b40cc8b21015e046c0c88c4495e3243c09d4a69817629a2562c7390d721ad43898715065217a439f83890166121c6894ab78cf219cc61e8c0d156d2ace02888a693bf192c4c242fb8e1a090c58886bf10fa306c3568cd109960b1c175896305f5195e32b86550a6d276e3878abf158a2bc22a8cb5d11bd103e21c85cd081e26dc5598a650c2a276c0ba82bf13be105226cc63d081e17a464785f117321aec2e8801b016a13643c785510ac61fa2653c315067131e622480dd150a148a066c0cd01ee29da631c6eb06e631e25edc1fd18c5137e06384de93371b942b8874888db2f9461b878d05ba0ec41f8446b88da12442354183949a03dc0c145378c6e10e430a4461875205aa22cc4dd0dd60c4438485db0dc2084440f87490a722dfc29b864f08c211644cd857717b6134a5c1c2df0c7208cc1fc8b231512096c5b98b8318a20ecc03a84150f3a34fc489499d862226725ebcbd704b924de2bd89370b2d32962b987488abb160c2ae4ca383fe104c2f64be3887218c42e686f30cf617a439c8c930d6e1c5466a80eb0a0506b60d6805c95830eb45f143e38ece1d8c1f186a883771c2c2208ac0836706cc0dd8070963f19ec4f442d9846600fc31d89bb163e07c416c82e114d50a766a383f300f60a72603c43914ca08ac603827499431c1c2cb876698b302dc48885e7060a1b0404c83288d7f1c3435f469f8ffa1a7a246c48d0caa) (ReplayFast.packedGroup 6 0x1dec014821510922b6c46d8c5d116203743f98129182e0d3c098409584860db450680ff012a0c44356896b1162217c46785cf14961472050c36d0de61bd41d58243141a22f204aca0d01fe25ac50e408786da35fc31b858b03061afc52686ad0e6e110c02682d3171d018e278849119ce10cc03580870dd204ec099891b113a0dac0854015816e0fac17588b1002a236c372800f0ae200740318301012a21bc05088190a4623ac08988bd028a228c194890b015a20cc2798b131212233c5c8842d0019051600a88db001e0bac45880a11032018c00e814502c3271c46741458ae2169c29186e50bca3534499895918ce02b44d84113801e0bac45880a11032018c180801511b615c43728a5f1139028603181a500390256230806385d622c400a88db001e220c394809500c6266c5b68bb7001e005446d88830e520bac458809500c6266c5b6886f014222f408983b71031044e3728571098e13cc3878c0b0e52321c07f8bf30a1a2fb43e585931af61112050c88310de0c6400a88db001e1ca417588b1012a018c4cd8b6b0ae21b9400e83eb022602b405d84f309e2206436884cb081211041b6814517220284006414586da007400788cf03fa2f6c4a68d7f152222ac16288c2822721bc007801511b6220c39482eb11620254031899b16da1b9400e8c0d076e0ca440c86b90d7a0c0c22088c903f20cb446781e103f6175c1798cbb1146015c2c74095803a003c17588b10a46206405d83b71a3a294447e82db05c61d341e44063802a236c39482eb1162003c2b886e500c6233c63389330992224445184ef1aaa02b42fa89a50dc21dbc00e82eb1162005446d86e506761c34576870f11ba22f419486b90d7a0c0c18288c91976163c19681fb00ad018e17588b1002a236c0078571003a19c40fe85ee803b00740318882803b007403bcb031031018e4248015038d007600782eb1162148c424801511b606f417588b1002a236c0078571016e0c044f58903015a22445898687133602545b6400f802a236c17588b1016e044c0318077103200740b08849001e21bc0d18a5716ea0ad40d48833028a106a0d4c2510c9621f445189f5117a071421c87ab05cd058652b816103522dd20b0c0b705d622c403b881900c60584089801d10fa192c45181c505b621bc3b78a6d016622ea0d4c0b705d622c403b881900c60584089801d10fa192c45181c503820b8c16d8445002a236c19d836d13ea22f42ae83c913d6240c05681a8838b2f940cb886f07e627d40b98177188e22f20d4c7c10f2e1f5412885e503c207a40fd8785064211f419480c9012610e42c5823714fe21ba0b0c83312aa30dc52e890b164607bc698825d04ae065c181830500260af43c3401d802a236c0d18a5716ea0ad400e88330882106c4248145958206f200ecb75074e295c16b8113002a236c0b0801d1092003c164899f10de339436e836d18622b2200ec145114606a40b08c0d14ae0b5c5ba82e303d207ec3c283df03822d1c4418be511ba21bc4dc88d906da00720d4c251181a2dd41d38a57056a29b44f58327065a21bc44182fd0d7a0c0c0618a391156015c2c788bc82c3295c08981e1042e08741058a6d13d63434424800d10de220c0e089b91b6e23720a2c11305d622c429281a903c211ac536884910de0bcc22040638226005446d82eb116218bc03188a300ee206429281a908d6295c424895513ae051203bc0bb00ed051621285e50dca281460e89a103c2248c54c832c80c7018c27d862f02260bac458801511b61b9422486430c6e110c4198ba70b162804437876f09fe29b4056846111ba078444187050f9a012c4d288fb09922cea031c62f002a236c08984dd05d622c437288bd098e05144518d670c6e20cc5d3870b16221b84500886f134a018a0a2c8bd0dca10946a884230c7223ec419868313e5044e4678113191a21bc484830506061af417e89c7110602240fe82eb0346295c5ba8441018602ec52e82d7056a0e9c3c7881900ae1f5c5488a3911562f6c2f588bd14ca31d2089c01511b621240de88cf16ea295c15a82d7001e21bc17588b1002a236c3728b030a9a304457c89eb10322374173883303c20db454888d900e601fc42186df063a00345078b01008e22f44518275180e090a00ac0150abe068c39d83f916ea1c5c0b08177121903b628988488163114c45e40198dd2087421783c0802b03b440c80bb033608e4419801914a20fe44a380b1065a0ca41d3886f038a0bf435c8b390e72037c5b482a1022600543bf401981da206462f88cf047220cc05d82eb11620cb40f080190c6e228c290893313be1b6c2ec847b0ade201a00cc0bb06521af435c832d038a2c0c058894718be066c05b83f90e720a84550877f056e294461e848d002a006430b811302be08d40b987bf0f66051211cc0ed1032066c05d825114ba11bc2f2823906520fe419681f504a61a0211cc0ed103202ec0cd8a5d001e094423782eb11622c0c19681e1140a228c51483f907e605cc1db82e505ba0f22076c2eb1162148c1d280ed0dd208e44198d6704f221bc22088491192152c61e88dd100a1c241348ba7089e10ac21789bf11e21b8426584e5001a2e3410782470515113e2a588050ce20bac45886e9092e181a134c0b711460bac4588445190e22f432b84390fca1224241844e8473))))) (q (q (q (ReplayFast.packedGroup 6 0x253415889e110b50696043836d037231dc27385c90b82019c58585a5171211e455f80710d4e0b52016c447005a00a445885250b4e050c4208467092612e209fc8b1034a04cc09f800c834b021c013821d0c99050e0dc8523027504fe013820b022504ce07b80cf0155044e326808681eb25dc60a40ab86da25dc4878130812b009c1b68261009a2afc1ab4027812a009c46388a2804f009c45e4095804e22f40438237034a094c1b68299026202b409c811313ea1c3c28e8a43074e22c422484450ab21ac426d4027815623741b680870226009c0d2809504a60a64098813901ea09e429181c50796220c451871d010e0254115836d04a6069414c8139004e044c09880f504f2148c0e28133015a2afc03983a70dfe0fac086858f0d7a17542e989d90702050c09f82bb0f3a1e6c4a087c70f6e158c0d6828482670a641b681a504a604e407a8132838b08ac203835b04ce07144518a65119d071636186cf03890a6604a81a5004e0db40268265177d09e6028895e81eb094c0d280ab06da09e402881390a4a23744588b9511b60e6c07a427989f6094c0d2836d04f20a6455f804d0a5204e214cc253012a0694013836d1422101c44582650a5231da13cc27904a7025411f802704a509e604a823b034a009c1b68279080e2afc5f98ae684f309945f98130812b009c1b6809504d725941fd8bfa84a703ec1a98a1100e108de05588dc834b1c6c51a402b86da00ac20340ab804e044c42183d3142100ae63b8964804f021c0898027046e08fc4878253088e02ac01581a51181094e1b680ff1832276a0d2c36d0c6a22f2015c0ab004e08dc11f8239015a243c11d811304a609ac07b802b001a229c06a8b0b0ee2226464d88a48057009c11b823f0472044c48780ab04a609ac09080fb00e203dc04384fb047600ac585877117e6003406981a5116100ae27d8447001a0354015426b86da0f84559813884a702ac04386f3004e08dc11f8239121e08ec115811306da112431b81d501be0f8409c8c9f009a09ac0068abf1592033c45a8cf5081e234a0eac4390c6e071e3798b968157021c3798027046e08fc11c822b06da094c05580df01f604844b2827f0c5e071c21c8b96838f08dc11f80ab004e08e407b823b001a03540138237047e08e4055812101f6243c03880f7010e094c27d84470e9608ec11581c711320034015c02b08ce051425941c781be1bcc056810d13ba376452a857b16ca151c2e084b3193a071a055c027046e08fc487836d027201444518237047e0db401382530e96021c11c823b03aa02ac5f988b084d30334006425d86da014402689db1135094e0138237047e243c089836d155e04e402689db117908e6487836d108227ec09a42378676021c089836d141a0ffc13b862f04ea0144023804d10862afc56486cf06ae037c07b8a3502421b0c07d8071021a009c11b82390da21c4439a873b0a8e02ac27988b084730abc37d82511182229c0068439037e03a40ef8887050e1c5c4268b970e76141411a88f30a5a1f145f0423787d6154436183390da207ec5a1885916ca305c3a1864d09e62c1c45484090ab2137a0fdc8a311b607562ae8b64838b252c67a4149966a220a013c11306da0ff452180270a4a25740a28771117a22c407a855711b505163bb839b117a22c407acdc110bd009e089836d07fa290c01384d50a522c2c058cb650157236c5d488dc804f0db42028087038a009c095864d04fd009e0e2811306da0ff45218149004e14a45b28144804f0db41fe896f17e6148c1fe836d06ae044c1ad86d10d8625bc4bb8a43080a021c0948a7702622b9c0188047001a009c60b84f711ca102405888a2804f01c407a83a3015613dc219802708ee0a62055c0710156127c23b8a2a8293044c1b681d4815702ac0a48578838b0ff4202811306da071413f804d02562b2467281d58e8605120e2c11306da0ff45218129038a07541ad8357028a2c1c1358b65026213ac29441d5838a044c1b683fd14861014094808701ee03ec095812504ea25f411f83551162148c37481d509ce181c0fc8c170daa17643bb86a90ed907e629a85a083ab006400641c781be1bcc5a188a50872163c35d8502838b044c1b683fd1486101404387430bf217cc0a280fb0256049413a823f06aa2cfc45885230eee071436b872b0e5a1e620e2c6e10eda13242d0414587c21ddc099c5231161044e1b686dd0d960c7418c831b0226051413a827f146a0d441a68407027204c46a781330c0e19c43a181c7038a1ce438b8c7b10f1071e3a180ad11b606a62b28a6e8267021c0de8311063206a405682fd038e021c3268777073a217c195813303fa21220e3c08712d219320e2cc7b116506f64ae864c8353021c58587710c9a231c29281a510f22a1c45941a5815a326c45f8dc110c105164b281af02260db407d8131015a1b4c1af82670d961b744df802b0c0a0c4442f82fd07d6254446781fd065504ce463895d1b8222e2089c31d18d5021e58d8086812b0db413a8a35009a2efa043c8a301420db4386824316422c3c4418095117a021c4558bc906ba0e9c1e9804d01ee237413a871d166a23bc3aa885f0d320c044f285cb03aa1b0400684bd005222c42918840810f228c04380950886162c46788bd161e090c1b686cb0dbe0c4418e831b10be0034023827503c2) (q (ReplayFast.packedGroup 6 0x13d2138c6710e7d09be38889e30ce619e41938aa318b2179c45787e484d71c2c41d42698b921d7c2e04267898e145427942618a4224ca12fc65b175909761d8862082d70fb40b5425381ae13c2062c19f01890666335862c823304641838a2d068e02e40cc406380c61722121c57b174108fe2b4847a80371c4c38a87e48027004c00d825884730c2c69242378dee18e449042318c862dba10ec4dd0359025625e895d00da013c04a89070275086618d8d7082672594099421594be13da103c515181507ee30a8619057e08d20ebc1e10b5504260848ca900de2a02074c6e90016176c105823b0d2e2bb44ef80e915aa131c22181090b1606243548b0883a3131c26586d10dda0c441b288ef0672035c54b41cf8bb6277a0e2c56f08f506f6121849a835b1b8c61241a58bba1cc20c5c16716f106162b689f682cf1d1c39284790e0a1a2c35189ff0ec6062c14981dd00162a340eb849b0a0e07e42b884d28293148c6394145890e1cf2099cb0b0366101a094c5e10cda1b82081c4cb06221bb43848723072a1b840b384790cce053c497835302062f44118876c823f0f840c484ec822715042a240f59a5e220a06ec2df1801033639187090dce0e7c18883670672086c5a88211001a207c07b8ba706b6020c3ee822d0526132c2688943019a27fc5b5847b166614a2066c943132e0b2c23d8b330a5215ca058c5950ad61712055c4430c5902560388d8d036e14f409c84371491020e1b383110105020611d831b0eb6077a022c08701020e9c5ba8044810f020445e870f01fe0db428e8087137e283411f8243012a25b40388279031611145754095809a06dc09c4087917a1474040870f01fe0db464f8b9b036e0d344b64081917a1c3c07f836d14861b7c040851d137e143464f8599036e222a040c8bd01fe2fd41b683570456290c02280870b9a1bcc3188619086e293c2bd8939117a03fc5fa804517f227d40404087810e22f407f8bf513ea0db452186cb0dba2fe44df8613097d021e02288bd01fe2fd45fc89f506da0d5c5218445149e15ec49c8081802a215a022c021112500b63738af680571bb462d40278dda22da012c23b041209ea010c087004e0094028802104162d241b68087004a014404a80df01fe0484013826d024e013455f84070042074c103820b04c206940388cc904e20204368812b0d86037401581d105aa1a640f0802d04ba0b3c45c402d980610e40e7402b915222b445a81c5107d00860138025012a03dc010800c804b009c1b6802d004a03fc38789750156260c4d34025804e009407a80f7008a269c022802501ea03dc0138421004a0db409d818f004e03d407b80450ef600ac0588087088e00b40d2896504fa193423384a30ab216c2022c0b1004a021c223802d06da06944b2802b09aa009c00481d103a6082c0668045047221041e78cc905aa1a9c23b84350972119a022c02d06da06944b2827d004e082c103802b0162009407a80df0c5e078408f804507a6232c46e40cd804e082c016836d034a2594089827c81630db40138025037204ec07a80f7005613540588209158502c6013802506da06e409d8029146203d2012c02d06da02c401280f706ae0f2c05580ad019a094a058c0270416081c094802d06da06944b2827d0c5e00ac04381e10c9a257402283a707a60f2c45e814911b901161ab840701be0112012c129005a0db40d2896504fa18bc0158087004e0784006821d0052085405580df004a2afc0de8407008b212445e88cf15b637645ad88da804b087401284630c9900b6013823b005a03dc0588045001a086442f40b1804e08fc016823b01ee269c11c4045804e097c1b6823f121e00b41a9840701fe03ec038823b01ee0d5401580b116162d9402240b186da1354013825f047e243c2038145064a009c12f836d047e243c203823b010e1dc405885a1029a04cc56f83a282670e3c40484c1161102c623c872d001a1aa43b68215030a274c1d1404586da101c01387770b7a0034012c025008900b605580ad005a02c41e58132827f0f4c46e4133864a094a058c027005208ec134885e805b02ac1b680b107c200b2058c027005208ec493402d99ee1b3c1b68027015608fc487825f066e101c01480ad04c600ac05885590eee0e743a1874112c100ae01588b1035a259c4878027010e0db44fa8133005a1dec09f821d0052009410a80ab0286037c07d896500e209f4022822b06a60d5450881fb096a11d423b84930b421aa43b686c5191507ee45e81d5039f20f444f88a7038b26340fd41ad804e0db40e7826b135906961e88bfa827f04cc006402d810e27d4223813312ce243c1b6852513de31dc0068965135900ae043802706da04fc4638447005a22c42928c89034a119c01581ad038a003442080ad009208dc1e58253804e078442f89e1110508de1b68a11145e1ddc3a28a7c838b2afc25c800d092629f4517402b810e231c223852508ce0db464481b909662afc01585b914fa25e207ac36d01e906b61b683d30e1225e20d2c36d1912149432588c7004e098c13784090ef626fc22f841f03a2081c0d281ad07a6149a0d6c36d1912231c043802703c206b40da890f0d9a2afc4bb82d50d321a9c23c8181129a234c45c887f0e3a2eca0d6c5250092021c01381e106da10f4056806717122afc01587770722) (ReplayFast.packedGroup 6 0x2b464e411181ae116c50f40e581c2039445e410f85fe0c9c47e81f50791039637b82ff01ca22c425e8237157a1ad41cb40e58c721bdc11980930afe233c00088a3084a098407240f195ea03c2083c6e90db62c044ac40f18dd2051c6cc820f1315039611b8abd14da172c42481e1146d038646d80e110be0d4c4498b5f0b11038600a88930722220c00a80e114422122049c4390c3501fe38388dc80f30dc406b892b14e901a631c8c52800308cc31c86f7122608dc30d8c5302e6175403f83b1000200dc07584fd007a0b941f6879b090100f65b9825b0f0a315c3c640018c72314c03f82370baa1af4119891302e61bdc30d857f0026043401e8dab000100f61d883b502e608cc31c86f700d200f43d087af01e2024c47e40698dee05ac5b9846d065208e43c2400187620ed4119800107da065c12b8b730f760812000c233007a1e8403487a50fe21ebc3de87df01ca03c421d8001089a2e7201ecb9900f200f4072876b087503966ab85ae80ff08dc2e986b50d7a08cc37b807f11fa0c9c11c8cfb1876242c42480e191b603061ce889280ff08dc35a8a8511b60d4c449407b873a242c42440338a32131c383893d14f61112009c81900f600cc19f82330c721bdc0708913046e186c62980df01ca172c2ea843702220ad41e5843b089200fc31d82d903c2004c164807f19ae102458381470c0e14ac36486e30a1e22fa03fc2b501ca043c65582e8802708cc31c891310321bdc03d861b01c208dc2ea8c530d6a0cfc2f2801280f708cc31c80e7122500ce40c8107067e179411986390dee038448982370c36314c35a85d5002718e41198111056a039403d843b0fb21f7c3c187a50066004c5c3407b856a039411986390c760b6403d810f05d20fb451d407b807e01ec03f8a3b08ae004c3c78a950fae1ee410280c1083a12240a24107867e179440c825106760a6437483cf089218ec22281e111b615c445e864f098e1454133810719ca319c2c9850b0fa10a6646d833f0dc60a6419f8819046618e412888a30c9e18ec11b81e10b96244c30082d905910a6619f84dd103222c445e819f11262d9414c88dd082e1a7a1e7c8db0ae222f421188a287971f643ef87830f4a004c593433f8afe233a088c9bb16e62f72087c111021e004c19f82b514d50f2611c87888197004c11c87a701950f0639187670eca1aa459f847708f22f443a48577098e168210cc385043224a20c2c6e503090a7618383a9053908861108848876f08943228a26874b1484403436d97ce21221afc4c7099624d42218963039d05f62cb817c835b1c1439181ac86bb0efc38882ff07010d5e28e81b9098e26ca1aac39310910d4e1cd885e86a32d6c3ac8b64869f1324403434d841e2122195ca7b1a9a13243484217842e2122190c1b91616101a185c3f105c63144614430588721bdc35a86b715ae163a179c4010cfe19dc61f894485d730fc54488d70ab612ba173c6ff08722ed44db41338b3604ca16ac94313350b2e1c7884880c32d2c03042bf87ca0d6214fc7e9037e1e3a0e5c39d109106ae26382ca82eb2c0c441409d95b2107204cc03b08aa01f408d4087810e297431e85cd013229941fc82e311b619ec50a81eb17c605d2043c0870c660fe2043c0570b9a112452e809907f20fcc1718087117a015c2248445013a1c1c2cb88b102bf145448f409d813a237402b8449131a0ebc45884450a2a057c43288850e1e15c4372893d0c22099a0afc01511b6025e1ca885e810f11140438819012e20b4411815f076a20da04bc445010e206404b815f115221b42918c8d0752216461a887a82bf14743838597123e22c204bc09d10e62d1c4c683af0396025a04ec3b511b9021e1d3815f010e205440b809d0e1e131c48f8597035620744068b47039707f44d441ab86ca0c4451789290ddd057e416880b190e20aa04ec8150a2a205a04cc63d1945015e02b8b74812f0c14438405794ae0b6c0d186f30c7a297416a8413081a17340d5809d1b6e2f940bb816f0b5e112c595861500ae27a433a879f0ff630ba02bc1eb053e08d402b815f0f7e025c04c825f0f3d06ae379863d0b9a0b9c0d582f2813b173431e86f305aa104c52b82db05c61e343e0879d0346297417581cb0f4a1fd420689410cea27a40f5829f046a1e1415f83b50b2216bc225861504be026404e815e85d7173431e86f314ae0b8c16d87a50fea068c52e82d51656299430b844b05d616bc3a88590860b25cc43242f388961852173c2e70b61072e0e58bbd04690bae16a83f303571bcc31e82eb08e2173417987c1035610543a8874f076a16b42d7852f08961b0459581cb03f506ae379863d0b9a16040d585ad0b5e14c4297844b0d82072c59542f38ffa2d1c35042eb99b612a4173c52d0b5d06ae0bb83b30b5e112c0fd4197832e06ac3ce42bf8de610e430a82bf0afa05d447689450f3a1e0c5de84c504bd05d637984390c2a0afc0fd80570f861314034850302ea351216ac1a30b9a18f42f485ed05420fe2165c515178d0b1609a8cef026d066618886db0da2131c26584c9125618043038a03084a10bc00684430c9e091c0cc87f682c3058442f420b8416073a15ec57b0b890ade427875910b10ac638e87f8855f12c423d42998a36165c6508c97135d0a162af8a60809f0dc406b804f15e109ee376842701b2))) (q (ReplayFast.packedGroup 6 0x2f4441805f11b60e6c5b1405f973e220a025c36907a633240998ab8804b220c449801510be009402586e700af2a1c46d404b91260094441805f0116012c07a886e8097233c0d180571032272c46d804b002a217c18883650e121c8c0e886e1011a0594494408d8e12005442f831106ca00ac477810114a20e9c598810306b1015e00a885f0622035c024802b0a4a084c47788a3109203dc02b8b288117017c4678893004a005442f88b1033e1564002881911ba03d41b9886f06221c24022884309f601340468c5b03c223bc26b80f718c2228c594813104c6111c47285cd011611a42f6408d833e023440c405f91260094441805f1162005442f819f103215640d1895710de0e14046c1790089017e44980251106017c0468d2f10dd023600a885f043600ac38480d701d6206439180819396236a02fc893004a220c025c7cf11b900b637586ed018a22c2012c893002a217c441802506e60d941998335103221bc0cf88b1005a15c41338138805b224c441825102210096449801510be0394458819f000a206446e817307ea2db404084fb004a0c4402f884303620134552805f03620c44421802d0e121b9c477800d18b6236411d8983145e0494046826901622de42698128804b03944588893033e2064441800511ba05cc1fa8b6d010221bc18386f51126012c390871f0049020645e80450a3a1c1c2cb8ca102fa1d8c47b857305a60a3403885c7030e09e425b4025833e206400a885f073e21241fa802510de0ea41f882db05c60d1460883f301be25040c782790ac6228c2058aca804b13ec5b686e711ba0cec188899d00be0094040404b9126067c40c801510be0e7c4248b6d07ea1b9c46e804b013621bc02280a10622267402f84fb010300b442181b1012a228c22180810b1606f44678b791aba1362040c86f11ba011438480a1136e103c173857b119e172c3b18c6304360204006409b833e1bdc18383a907e6064c1a283811a8e05540a0815303822954184404b91260fd400a885f0dce067c40c839f004a21bc04d88bd0a3a1c1c2cb817d01f215ac5bc816711de012c472409b87520c1c37b84bd0d8205a43068342804b18bc188802d10860134012800d0136318c4ae8d7e82e7220c0a2cb9f11b50396449801510be220c12886ed028a2064072839f0426236c14e886f18b624a452883a7075e28bc0b5c70911b9059600a885f0622375c0ed41598bc20a2a0a2c893002a217c376888304a2148c06b80490f6a21bc279857102230a7446d40e59126220c072811110dd04e654d88bc82230ea452840e587420434449801510be039418885710dda23745b687230e12265c0e886e10cc203ac349808f093224a4103893e81d70744376821881cb104444940e18726220a065cab113c5030642f8093802a224a03dc2eb10dd01a66468848801f003c42f405f8622332202ec21b06260ce201ec37500de06bc55640338a32131c574403198fe157c61584511542238439f401196be224c02f803107ee2a1c01e886100660044424403d80be00de543831e80670e641ce886080630384034805f00f600c4019839d01c900ce02f806901c201ec0188b5f1092224c008c0e10e461bdc31c823300be0c1c50c83bd074e0d1c58c8a2d00021a641cd87710ed22b1c2bd885901d600cc12b82590d1e0f6c08883bb0cba19543c28011054d00ce1de81f103c61e1401e82e1077500c637b8639150e08cc183834701be2d7c0008861112a22cc1b880d70732212401881e103e623440198a1f117e149401b88a4806304341198307068e037c50c83bd163228b412b82590d1e0444170803101961c7c32e865502620e0c153818f02b2017203dc6f700be2a1c034810d04660c1c5af89eb03de07dc4248013006e030445988d1114a1494049406980be0c1c50c83a70dee08cc1a38b1916be000434c8a8700f62044034889501ce1c8c4468b5d158d01ee02f8a8711b603841838a19074e1bdc119834700021a643918771158e05aa02fc30714320e9c37b8233068e2c645af80010d3204e402f816511ba1bdc1838347163205143b4859700f6165c18386f7068e05ae40c80e716060e6c42c4165874e2044034889501ce05143918ca1111901ee4e2881a80bf04e45af805f11260c1c03d88da80bf04e41838a1904662c6402f806911be0e6c431405f82721bdc1198307068e037c50c83bd074e2c645168b5f00021a6431c81450ed215ec0b5859702e6214c44a888d01d612f44db839f04be14fc44488490c1e2574360872106fa044412b8165094a063c02f856302c5059612b825b094a00c4570816482e70c1c50c83a700021a645af8233163204e40a287690b2e1bdc1a380df02d615ec31c81b906a622fc43089b706e22294190895d05ae303a0b5c8b10a46224c0dc8a3d10bd05163ba8b0b112904e637b800104662c64516810e82230b8420a410f8e2e30f439c873b0caa159c3d440e596be224a070c23316322372034c3a91381004e17f810f03ca0c9a000c013000201a428e86f7046e196435a857b0b2e1d4c46e409f8272027c09d4093820e109419388fd03c202b40a38685065501a604988bd01ca038442f8893056601a444183b517060d52049c8bd01ca038419f8013000206e437b86390466024c451885f12ba0dc408888b1046e1af41a380df026a) (q (ReplayFast.packedGroup 6 0xdc42f8015112600cc46780bb01120b2a01bc033119e1734472800911b6000c01a8893033e066c1c98849163e021c55881ff0bd2201439f8487083100d61c680028067000c01b8033033600d201bc03700772124001885f002a0e3c449403790be02ec01b82fd065100de00488db10be02ec641803711ba2a8c1948c0d0aa6159c18184ba806f005444980bb00961dba019c003006600d61c6889280671bac00488db0006067c458803312520e4c1c2886f032a17dc46e4033833e22c400488db021a000c1fc83f3006a00cc46e4035987a2a8c1dc85670e020d52019c0e9004b0e4c0ca400b894e000a004c003094e000c00a8096800700941f5808b006a0024005885f000621bc01083691032320c08e88db11ba2d7437283d30e12332408f83c10e6d000e005885f004a220c034800b10be220c58180351106015c04580331032002c42f8883060202dc01a86e5006e23741df8003065222f405684c70a322f1c53d8b550c4e275201bc02510320e74424808b0dca002c42f800909aa220c12888fd13d6271c05680b3018607840f488cf0f1e1e0c46287d70f2a228c23e8637019210e445e84c7184100ce005885f11060c040198bcb103100ce005885f11060c0401a808b150e0ca446d80ad0066237438e83bf000622f4263851904d500ce005885f110627ac0f0808b0dca002401282510e461dc41ce8849138e233c0d685830fb62004271848a8017220c04d8034801300d40128883150e236c1a9888300ee00240528033004a00d4046886f0db21b4c441800b12ca03f40c48187117a1d6446e876716b6015a019c08d11de2462005c00b001202940128375006a0234441827503b200da005c009014a037c0128375006a00ec046886f0dbe1b2c36e808b1106048409380470256003466584f3062a074c42f8a8711b622444a1860104e629e460b4009804a0dd401a803b011a21bc36f86d30d960bf404588830066002c004831503b2074c42f8a8711b600f4026805500e601bc28c850f1996111450b406f917a1d641a8806f11b901ce02a8025006a0bf4046886f006607640e9831510be220c01e804d150e236c1ba86d90da61b2c36e808b07d62594177895104e606bc09a851908ba22f4314875906a2237464689af0eca233c59f860080ab0bf4019831514be217a01ec37504ea25940d787608067009401a808d110600dc012808b17e62b9c01a803b0dbe1b4c3658883000e2a1c46d805500e622f40198519007a143c28688fb19962cb422287da80e7220c1d580350076228c046886f150e236c01283750db21b4c36e808b09f61d641a8844311ba26bc3b387650d3201bc139826500e618a446785cd0a6d01be36c86d3135e1d9c36f86cb1962101c037812f03f213ca039c6cb0dba259413682730b3e250c3004055910600d418b808d10de2a1c46d8007004a022c5f98ae706ea1b7c36c86d30d9604c409b890f035e146417788bd0eb20d4446e89af17be0e743b3827504fa281c2fe82288077022c012805500760294039881906ea01444a7407380aa00ec18b817510bd01560128883062a217c02a806986ea01da02ac6dd0116074c4ef88cf011a21bc18a885f110607640128b03103201444de80688077023401a8025110600de01b8322806b0254437808d004a0254437804b11ba00d4045803b10be0e6c3768399070a02c201dc025004205d440c4035804a0254437802110320da4045888304a202b405e88a3011a012c46e86f10e3a155442f839b073224a419b88db109206fc11d873b0aa6159c4f18c5115622f8464287f70f621f14140803502e20aec4ec8383128208d437c814102aa00ec0798114806b022c04a886f015a02f401288a3011a012c2aa885f12520da437683370736236c46e888300422064378823b00aa18bc4f1867104a20e644248ab116fe102438e873b0ace154c628879f0fda1f645f087c5190a06fc35e830f03f61e3c21c8035117a10fc4ed8073095902f6056809510de022c29080bd0d961b7c1888d4f10be13bc2a385711542236a05ec0ad004a0254437808b0096237405e89290aaa217a05ec0250042022c634839b04120e640e780b191b6032c4244095804a025442f839b11b60e6442480b111061c5c52388da816302f4012809510be0dbc045839b11b61bb410d80e5189a02c419c85230a42145436e83171032228c45e800d14021f2443e867107ce187a072c09510be086c05e8883004a0dbc045839b11b61c5c37b89290662073c2ed80e511ba03d407583a7034103d620181b3025a2602075c40712ca0bdc2cd80eb0b86171c2b784b681d713a427585c51102051a072c6f7056102f6012809510be022c1cc884911060e6c46d87170dee2c2c46e83bf0efa233c10d80bd12520cc42ed81a0817b086c04586ed004a0dbc62680b1067216dc18b88e88163086c50f40959106022c0128095015a02ec40c83750292037c0588b0b13aa2372058c0250116025405680bb103206e41ba843d0286011c05888db0a462104192888307460bc420389af11ba261c0ab835c816306e4291857116ca018a04ac883060e0ca2045c0950116217a050ca671179025601288b1012a220a04dc0370049022e45885a90115012e585804a812b0e6c0a2408d804a008440c888306222c0c42f408b916221bc01280211032) (ReplayFast.packedGroup 6 0xd204dc1dd013503be5b2899a81db0c546b84079884a1ba429280d7131201e2075c6e907d2313a027c06d009d03a62638c1e81cb07cc33d8a2481c70d34076407d80fa12b2070c0e3015e045a06ec1ef159d034e0018832819b0d540128874808f011c1068934819721a454d889a819308343bd40c5893212742774097812e228205ec0f1109102d614d810881630a6c5bd40a99b322122051c29b1639027e1bc884881370a6c14940978536089a04ac159109102464a48848811b0a6c260408b9ade2122044caf51091021e3f3884880f70a1c424407785da2122033c29b00cd01ce14d869480df1a14424406985e22122031c29b05f1017e14d829480bb0ab4424405b8d1a212202bc29b0741015614d83a280970aac4244047843e212201dc223109100c617a8848801322c40048030806b000450c825d07661052018c8db000620cc0188893006a21244aa854f18a229742b08b231b9e06a405a815b057212941514035973e0382018c8db071a017a016c38d15a50066232886e8013000c002839b073e36b444940058032002440c88b10736224c016800511b900b63738b6b073e00b40c58996805b0e6c4498003073e21244aa839511061c145b5883307ea1d1c0be88bd005a00c41888367160a01b40db8297006a233c57d869303e6125415e8bc4806b0c4438286e7174e250c5a880cd1756003419b82470fed00c644988491106000c4198b4d10dd00b625e86f50ce2000c4aa870510660fd423c8bfd0cbe319c57d876303e615ec5928bc510de28b402d8702803300d4019802d003217342f28003106618e4004881911620fd406288dd073e21244aa81f3059e228c4ae8031088e048c12b8bd710de08ac259831106ce1c2415f403192ba000c4198289006221bc34c800080670e6c0198892805b00b401ac39b112500b600c85e5005a00ce001883301ba295a016c8b116ca2db40628892803300b4437800310660e5400c40318e0e2bfa016c0031066002440c88cf0736224c26e86e711620c445a880dd000a295c46e8b6d0e12207c00685db08b2319c341853b07c50026458819f1126002418f40258732212200cc0111105002e01f823104b60a8439c4009891e22c2001c00b1032000c00c800911262c844378773001200d444940098012236c00588190032000c1f58015033e217c4588313004a21bc1b2873700ae0e4c1c388dd10920bec06540258016206400a885f0012236c00c8003067600943d188dc8037272c449400b8016217c01888db00060c4c1b980190066224c02a88b1000a237402b886f005a0bcc00d8848805b011c363803311260154458800511ba012c451895d005a00ea023c0030032002c42f8373062600c446d803311260154458800511ba015c437804b11460e4c42482f312ba011a02bc3dd0e6d015602588a3009300cc449800b10be00c446d80030dda14941c98049008e01ec424404b8016217c01888db00060c4c1b98449009622c437680d707260ce402e87b5109207844678d7f18f22ac4511404b8892002c42f803111b600cc1b980190006094426a85650c12233c5d385830dd6086c1c98897122d00ee005885f11de0dcc00c864913fa2aac11e81b1001a034c461402d8016217c02386eb119e1b1c01888db000600640198893005a2374382803b11621594003804b0c12228a023c0030016217c0198893005a237401888db06260dcc1c98af71092011c36d804b00aa318c45088cf156235fc0f08a1480ab002c42f8003062600640198893005a2374382803b116200c446d837311de0ce405681a88097002c42f8373003219240288aab0362230c04f833718920032023c00b10be000c1c98849062600c446d80190066224c01688dd0e0a00ec45885650e5e1b845d38ab10e7d00ee18983730dda035c29187b509ea04f427981a50ad235ea016c00b10be00c446d83730006284c01688b10726035c424805d019500ce005803510bd002e001837b002a002c46d80330146224c010886f05fe006447e80c711620c9c0f0803b0dd2175a01dc00b11b60054449802110de30f417f832711fa030c6068251119e00ec64681ed1926080c562403d86ee22c2019c8dd002a224c010886f05fe00ca01dc62f002a224c1ba88cf1afe01444bf40338e22144445880b70032094439c826f0ce2233c2c186e903ae0c9a018c39500050066001801911b6025c00c88db00170054005401980662064018885f002a224c010886f003202a4018803a806f2c2c46e403180060d5401e8031006e0032018c003062600cc40c801900622bda01ec0331032024463188cf00322c7c0ff81eb0f0a201201bc003062600cc40c83730032082401b833900631bb40184037803200cc40c80d700630e2445840198066206400186710032217c1b98313003621245588c630dd6086c02e8af701ae00344588b7f0aca2ad200dc393000500660198819002a224c1ba800304a200dc46e83cd003219ec01889510641006600a889300662064010886f05fe0ca401988190ce20054449803711ba233c05680c711622e9400c80c30166000c39d82cb0cfe03bc00d40198a8e157c00c852303722c2c03140378066206400a8893004221bc17f86f30e2209bc47e85a9119e02b405980c311621ba461e8aa314a6151c2b3852309e629c448a40338006)))) (q (q (ReplayFast.packedGroup 6 0x1b6c26380aa802f224c02788cf161a157c0d18b75187a11441fc8c371a020b744a0816f162e058c00b806081430424429404f8162013c1cd8391110605840e5409780fe080a027c00311b6034c467813d009e02c404b80e5006e02840da867b02d607cc31f803711fe30b40d2885f03660d8c2618349080d0396027813d012e05ac46780b1014215ec09981f30c7e19ec45e86f50fc20c9c2f1885f0d760c441b18b76812f02c44678037014203940da8097036619ec43788ff02150396467857b02662b4431f886f117a039c28086bb0bc5028601b83a7027e076c05081f30c7e19ec3f0886f1922299c42f88bd001214540728c70814304fc09983a703e618fc33d87e1014221ba09ec0d30162009442f88cf009e07dc567410b833e06dc36a84ab11060c1c482885f0012057429085150ca2110c45e86290456082204bc699034a000443740858012217a027c819016206e4085804f006e025c437816b06d601542038311098633dc16180fb00e2021400480d7028504de0f9863f0cf630b204bc04f012e02c2085c04f103202c404b81b9006e042c0da886f06d6075c0fa86d9032e00c403b86a91791042e0dc80370362298c203836b10dd025e09f886e809f236c069813d009e20644678137191a148c05881b9067600dc42f815d012e28f40d88133021504de0048136809f04f440c88cf0c7e02c40ed8c91067607b442f8097009d07b60ed867b006e22c454788a30966040c4d141e3833e065c5e08992827b02c4012813c82bb06d42e186990ade15a40008bc108f504f60698137919e241442f4055806e06e41b5813f080e05ac02a80a309560c644d58207041a03dc0a6404f8372148c51e806b009e0d5c0854063833e076c031413181ae148c0cb813c822b06c40c6402b81ce05745494027804e00ac0b58bef127502c605880d28213086461581ed040230f464988f5026e2a7a062cc3d026d02c644981250446042411481ff046e08e446784d510321bb446d8a330ae20e544cd88830ce202c409884c70a2a031408a81e282630b7c0f9863f033622f43208bcd01c20aa42f881310fa508de11488930212300446d41ff9126088c1148109046e07fa11ccb6d11b508de40c82df11b60e5443783ef110507fe40c819b06aa30040ff83f28453224c11188cf021220640cd8a5d07f20b741728229046b0d5444142298e2e08641f98739075a19cc61e89408447233c09280c10dda035c097863f044628cc5b68571133604e43388687081207cc2f8422391b604942918893119e18fc06086ed01ae088c437816b010634d407b8ae31089088e31f833b0445089e10c8a8b187a324c1aa886518222402111cae3043f0d5400c419383260ecc1f942198ace10c2109c00510c1081e0b584ab039a0684103838a808f1bb402341bd8dae06f20e7c19f032e073a0e6c4ab0399083e0d08756841b296c0eb404f8a4a013a104c6f701ce0d1a103c08d06b108160cb81b682cf04fc0b58992822b131c28b827b02ce0552079c0f30f0a10e4117811504b1080e09981b683ff0d8444241fb82120c44189819b14b2220a0fcc19f1782065c095862c80c7264c20381a500c507d609f8037080d079e1c5806b029906ee08481e711b503a60dd80e883e3034c0f5c19b14b907a66d580d283cf30041ca80d316e2220a0f2c0ad175d06f6099807f0379057e099807f02bd07360b581cc83c70c4454e41dd8a46347a0edc1ad035601c20ecc6eb174e1f720ebc16b027e06da0e9c80b101a288440741898bbe2b92074c0e903121d720cac4c70a2a01fc0998195132107462b4895a839b06844c940e58a8e03920dfc4ab034206fa062c4c7018a12120c4c1890399073e2ee8bc1037a18b40998442839b1d2c2d141c18e961aaa0dfc76d11b906f63b188dc836f1d9c46e41b58ed223720d8c59b11b906be2cf88dc835b0f5c46e41ab87aa23720d4c59d11b9069632388dc83430f7446e419f8e0a23720ccc72d11b9065e39588dc832b145c492418f8dfa06aa0c5c6c90331047600a811c816f17841484007800e02da0c3c6f50cad05f637f853682f3137416a41738e221d520b8c6b3067905a6371880082cf1b1c33e408f8dda023a07cc6e901f103b637580ec80f70d3403d4165974e0eda0adc5d9169d05663768bc282af1ba45c04155926a2fc2013c0d9004d054e37288ea828b1bac5a841418dd60e1209ecb13179e08fa047c929011d04ee5d3884b015504e62918252800b001442f41018da21b0c6094045808a162c27d8442816f033c0804013816e004a082c70f020a16642864137818631ba030cc3d1926340403041358e961de2099c59711b904c60f985d105060c340f381cd04aa0a92097c4c90a4615a4279412d8bb608444c240978dda0dc404b412b849619ba064c0d70a460dc450f40478192011c27a41298dda132439387dc824f0fac092c0090181048e18c873280871c340108023121e06d41248bc90dba1b7c31489f10ca1008e06a836b008604ec5e480230d9629ca090c6e90ade282208fc3bf106104562ea879082230efc5f441038012040a084c01510bd040e42f8add116103d607a83b307f230f461c8700820303dc16240fd898e145c53d40f9884a098407140f595120fcc0c9830a81e3162c43e8ba7162228041af407b848a01ec3fb40358dee) (q (ReplayFast.packedGroup 6 0x8ec00d805d123a02a202ec221062204c449d83390e2204c439c8aa3187a19c42a38567001a099c221805d0ca6083202ec221047604c40ca81cf06221c3423d8541125e0d2c31681c1059a01b4163806500b901ce098809d046e08e40968165044224d40ec808f0cc601ca0a7c819002f005c069400b91b600ac42f831106c61c34005813f09860d6c123814f028a28c20a7c70d027e130c123836306220d6c0698131022e00dc08981e3043204c4494847b189e15bc660821e822f2064058c55f06c60c441ad80df004a067408b873b015a1c543898c4f0e7e16c40f081a7016219fc5a2400b8056217c18881310016035c0a28bc9189e0e3403581eb126a0764139814f049509ce0a285430497003407b892e84931c3411d86290c46092433481c08017294c125881901a6359c378871106c6009438681311146002c01f822b1682130c1d3837e801f2e8c00741d983b2003a064c0c9001d0486090800e82f305e40074271908e003a137cd09001d04ee09d800e808b0114007412d825a003a078c0f1001d03ae075800e81fb03f4007407980f2003a07cc0f9001d03b6076800e80f701ec007403b8076003a10bc217001d09b61a7800e820f041c007426b96ae003a110c221001d02a6054800e817b02f40074269869a003a132c36d001d098e1d2800e84c329ec007416582ca003a105c20b001d087610e800e813b273c0074047808e02720c5c18b001d097e26e800e84bb0984007425993be003a12bc0470919095638c800e8307060c007415b82b6003a129cba5001d092e425800e828b051400742459666003a11fc87d001d08ee5d3800e82d305a400742398c8a003a11bca05001d08c66a6800e81c7038c00741418282003a044c089001d08a602383c2844f2dfc00740918122003a05fc0bf001d08965c8800e844714e4007421f9256003a10dc9f1001d0866501800e8427108c0074087810e003a108ca0b001d08360238472840f250c007420391ce003a0a3c147001d0806500800e80df01bc00741ff8d06003a0fec605001d07de2fd800e83db089400741eb8422003a02dc05b001d0776344800e839f10ac00741c38bfa003a0ddc42f001d06ce2ff800e834b180400741958c0e003a0c9c5d9001d064610d800e831f1bac007416f8dc6003a0aac425001d04c6374800e8247070c5314119812a07043164113806e06641064111801e1ba42648122805700ac46d4041801e2e9c374860703f2280a015c02b008221bc0698893151230e46e740f5801e035c466404190be00ac088402d801e035c5d386e910fa28041b9821b18c60102015c00f10be00ac5d386e901ea067c40c8371005a07740988225042224d419786e081eb003c42f802b10320dc452981dd0a4608941088d3b02a902660078ba70dd2181c2d58a0303f218740e7402b8056236a01cc00f0dd2066452d85690992044a015c03910be00ac088809903d6224a04cc00f0dd2046404c88271046066c07a4099801e212c04c84430172015a08cc00f1396157c413821b04e2175a088c21f1125022e0078221033e2e9c374887d1402022c048847b033213245d580ed00190266007819f174e1ba443e821b0bae1814311842b178201ca015c00f0072217c38880990232294c39d884b0a8e044418980ff005607ac433402b8f462224015888c82af10a45914119801e1c443748119043624742eb4119904e1e8c4114099801e0884502835514a6044201cc0d310be003c016884b07d6055c1c6886f1ace228c44186f7007e28b401c88bd02be065421b80df013204620abc86f001e00b442586f10e221ba40128aa318a230f42a3856713da1e2c3f8815709f6099c2c680ad1385055e45188bd005700fc0154143871a220a05cc00f174e1ba418984ab11a900e601f80e7152600e408c811b01720644084402b80562a8a07fc00f174e1ba428a815711a9011e2f2800f834a011c0078a5303750396010836b0a322bcc07f8007148a283a050c4d50109011e02388b1008e002405080cd95de217a050c0d3008e084c467816f024a011e07280d3031e011c29188191126003c0d988ce808f003c07280d3031e07b469d800f119e011c05089e3043219cc5c98a8b187a233c007894116ce3012023c00f119e050c37680d71236011c69a89e3043219cc61e80cd044e2e4c5458193128107ce376815501b229020f6c0d301ca003c40c88cf034a06ce5288c93043230f45c28b93184d01f603e8bcc834b063c44940cd801e1bc44678c930286219c0668417145a1f8c4a940e581ca063e0a1802510be034c467816f98ca050c0aec1cb11b5052606780f702910446088842914a1044643388750222063c44641438286003c0dd889311b60e6c0ae4163802222120aec85f119e31fc00781bb1126233c0fe88db0722223a072c00f0376224a027c07f033206a40db400f81ca013c012800e809f034c467804f02ba157c42f81f7155105860cf85dd178218920aec8db001e072c072c0e50287233c58680d281cb039418f800e81cb217c0a180e5119d050e00780d3027b0e4409bca211105042e415802110d502362d0808d037d04261e38a830f390396069813711b5003e00780d2802f34ac449400f809e224c6d580171802224c007804e816300fc50d8230802f034c00b88da8157095c5ea83f080c3) (ReplayFast.packedGroup 6 0x30200ac00b0072081c0434007805a001c060800b007200ac00e825f002a04c41b580e516b6075c2d0817f00d6018a003c0c1005a007400383190095001e0308131002a00b4072844306d600ac005870d008200742708007008600341238ce300950106005802d007204c400e8041009b0e44025c06d10bd010612f820700f500e6386825f002a04c4264856d17da087418e8059001900b601c800b002a013402580f5005a110c02f88fb002a00b402f819f00ce086406b813109ee20e4265821f03ba0102033c01501ae097c098823b099215b45d5821d01da09bc006405f847607fc0fc405981aa09ba01cc039003a002c0258893072a055c069404d8016097c00a81310476146438584c711aa086c025822d1261012e0608039801600540258b5b0072148c0dc804980b205e201cc00b0096067c01c804907222d6c12f81310476017c47180610886019c0ee81ff08f613242b6821503ee18a40c4804c80cf002c12f813104761d2466e81f911f10186005801502aa149411c824502b6061423d404980162d6c0cf801d04be005411d8049047e080422181690c52019c31184b505a22e245e081db00e211ec0d781b68073002c0258b5b04be0054098823b0a32235401c806103ba07fc23d856d0352013c48d87d1035a052a030c01d0016097c098823b0e9233742ba847b1782078c04d866e80bf0d4c005404b8016005409880390096148c5b2839b02f20744056885f11c60ca2025c03900160074025839b00da0ada025c0150a32017c001800b0072007412f8015026208ec28c84c711aa0bf41cd804b1216208c08f88248097213c08f885080730e44005401d803a002c60080c0803b072c005c00b012600e4015801d002a0dac09f80610a46044c01b81b903c6101c10c804b00aa035c075404b802a0dac015804b0245018600e803900c201a4005806d826e034a034c13f02620054072836b033e08ec18c81110956083c4d580f701f602340c0406180ae236a025c09d009608da02ec90b01a500ee566873c807300e4039800a8073236c0058325003a030400a803900ae148c01b81b905960164044803a80b3296c2b485c28077220c01d88e3002a04c44f5832903c202b4097809880af0b2c569404d847618a45d88622807700542928239046e01bc134803b0992003406782608073067c00a813104760dd411f8201042e01a402b827f04ee13240cc804d048208f437081db00e2243c00680a7014a06bc0c6401d803a0182015c01500920112011c13101ae088469a401d91b60164005801d0056005429181b900460dac0a4870d01a60034510824719c6220a015c7110de204c400a80e51b5222f200ecb6100b2005409880e5013a110c11d80a90596002c1b589bf14a605240158038802b007400a889300ba206400e832500cb02440e5401d803a022c02ec81900ba002c06e80d280bb002c00a88930016017400e813f00da044c01b81e30112002c386823b043204c40ca81e101c602a449a89eb00c901b664188da80bb007402e881900da025400a825f01e2224c05c81ff03ba1c3411d80dd08f602ec0888b368173097c08e80ee812b007402e808b8e1a206411d808b03ba07fc1a9847b099204a410e81fb10a5022e42f808784be03c40c581d880f72d643a4406d84be04c403680870636091c134809512e22fb2036c23b04d602a43868935001a0c7410e405d9032236c005801d16c204c4386823b01a6320405d854b160630f419685670fca220c0f08653022208640ca40398e1a08ec006807b048e0462015c21103c227aa00ec06d033e022c11d802b04be007440c8b6d133607740ff805d002a224c1c8847b14b600e40db8d770fa1017612f8b6d1336067c11d835304e2224c0fd8038803b0074437805d01a600741a98dab112501b602c801d103202e41cd806c81730074059c0b310dd02d60ff847a8167034c55e885e8123034c047c0dd10bd0076600885f003a072c449408b8e6a00aa039c05d10dd01be10b823b026202240d98219032e2f04095816080cb220c4d284ab0dc10186049800a80b3016446d405f81d2084a02cc86f0056002c17f8a5313f2016202ecabd01a5016629182ff0e2208ec0988017037623f405680c3016604bc5518c3d186608642b389350ca60a7a02bc13103fa024410c402f89f2242a015c00b003721bc4a38818802f2d840a3400b8056217c00588db0262017400b80d7028a34d411081eb126a07642558056802f017400b8819048e0c4411d81eb003601b404a805a803708ec098819909921f7200bc05d103224a4188870d0476006c00b8039005e07b449a81d900c2065c0e2402f84760c44386803900e604c40a08057095602e40d087dd0996062c49a81bb005e2f0466f81bf03620532017c47b016a12841ec802f00be079c02c40618262076427b81970431006e188870d04760884045801b0072016c03781970316080a02dc21908f6016c0a3405d862204c4039805d01ae05141b38b531a6a110c0f5893503b209240e18d3b09ed0176188870d047601740f5824703be01840a78aa300ca151c34b828f01fe070409d4061848e07ac40c8073026a0c44386823b0262021c03d80950036070423d813b00c215a429d8515020a31c4038405d90320174036c1f1112501964498b8b1105017640c80730e22))) (q (ReplayFast.packedGroup 6 0x2f3401f82e51476079408d81c90f1a02bc04f87ad067603ca00bc007187a2094416898711e6159c00b401b800e2aec001819b0de60fe452882b5187a0024414887711362f341728c11130e0384087878d0ace1e14538822f0c2d00561aa80048027001c0018011001200140078a51187a11140af8221004e0d540098015130e0acc479856710da005e0c3820c802b001c31b8c3d0de621ec4328439060a08a2009c0cb10ed004640c800303d2001460080810005003e110815504ba148407c826512522ee402d4009903200240f8800280132064001819b000a0fcc1d782348007000c44940058182000e00a800f0006002400b800f00220d8c06b80c90a46052407581eb0ef5000e00780090026000c0038017000a11140af801102d6003c1888363027e0d6c012801b01a22cf40bd80a303e9006e003800f00220d8c188816b027e0d6400b8037031e313c0f581ed049a24d416182d103ea06d42d985b509e5004e003800f003e2ea44588017000a206406980030026193c55189e3117a151c33884c70a2a088c0ac4013800e10e431b8017001e009401f83c50026114a00bc00f00220c441b1801b002e04fc5fc816b06b6037c261822b003e001c0ea88bc8037005c00d801102d6003c1888363027e0d6c06f80050736206c452819d19fe034a00dc00f0022005c0b5813f031e045c069401794a6005618f800e802711fc6288c3d0f02011c3f5807c802321bc00380d30022050c007c007001e001400b8013003600843278015000e06e41b581f5022600dc002816f04be00f4014816700560074305401b801e004c00b801a8053148c024401b800e00dc00284451146034c43780070466000434c801b117a04cc03f851d037a142200dc0070c6e1bcc21c81c702e20d0c2c783a70d76090c0da40138036004c069401b800a003c00b803701a6006c42f8aef0052206416581748053001c128844501ba242c40981d3102a1af40e6815f0d3205f440b401b8036217a00bc0d3002e217c0ae813d11b5005e069800f002e217c0f789e30cee19fc193832d0606031200bc0070e2218e4379800510be278c61e8aa31146152c12b82290fde05cc3a9843902ee1632009c819011e0572007c007002e003c5ad81cb04be0014009802906d604fc0b3885f01a6228c34c890b05fa1af4521817d117900a6014801790be236c069855f154e015a007c00f18fa0282007c8b1001e004c00280171145004e42f80050025007e00288a2802f001c0028445190e0dac2ae88bc801f00a4007401381a635d440c400f8006003c003810d10be294c43888350eb208cc009400f800600140078a53114a206c51f8834801f001c4308821109e21544068001050a308c34e8d10800b005c00f800f03960e440368004802f005c02580170072003c0aa8525020e061405e804d001d00a605981ca803f003c5b2803d04be097405a80ee802f005c1cd800e802f003c0328818801f236c007804b001e007c00b4015837200841b5813f00aa05ac08981f5059601dc0188a63195e005200bc029002e22c442f88bd0aca3252014c007005a25740aa825304ba041c42f80d3017a0154017401f801e007c4588aef0109007e42f80d31a760102007c00f1162010c0424017805a00dc28d8133192e076c0278097032e11ec25881030b7d003e003802d04ba14840078447002e034c014801f0a8e15bc0aa8819117a11ec0c9804501a2087c0a38671071a00ea022c00702aa03ac437838d0466220c1838208803f00dc00f852104ba0554098826314fa08c40f986db0dbe1b5c265821f01b2089c02282af08ce014c2e44045800e199432f81df02ce264c0d5824e80531c44357802d0a42005c13182310db6017200fc36f0089005e003800f088e00b412e815501a6005c00f856f10be206423d80bb03260374196808903c2051a00fc02d006e148412e815504c629f411886db0dae132c06d801f005214f4233814703b612c44018992802f00b400b854710be2a8405d8818802f14840aa826304621b6c26580db0052005a007c02d0a42131c07e805100b209ec068800f00bb03440aa821f002d016607e80ad0426151c550885e80a31484263812104ba00dc099807f192e11ec0ed8204805b00b446d40418a4a055409882550b4e08c41368935015a34c4071402d8082012c0208051005a0212028c10702aa157c39f8671028e0784554885e809701e4004404191b6001c025804117ee20640c7805101a6294c0b5813f016101460ce855f07d62a1c61188bd125a1614003819d10de034c00080e7179a0d040d382c1021101160c8818f0416011436e8c4a809714cc46d404191b6012c00480408097206407e80ad0a2e131c2af819d17a6294c03f404583220962020c04110be32642a4404181fa02b42a4885e8057064c23d401d8cbe02fa00ac15101f60452005cd35010603dc10f4007803a001c092800b0056011400380150722072c02088b100960c0402e404b818e34c44124041800e0e440e580410676217c63e810b144221e2015c02b103202440e58015803a0052022c04500a2060a021ca691031005600a80cd11b501060038004807b097c0b781dd1949002e0058007007900e642f802d98fa22c2015c007024900760038008802b001c458400b810a001e005802d00720054003817916ca) (q (ReplayFast.packedGroup 3 0x8cc544825b00ea1052006c8db001200141aa80230032000a005c0d30006005446d8009000e2dc416f8251002204c400280d7025e148c69d83f10272040448d8225162600341da89e30432002c10f88650ce202da00ac009000e000c069800500460d542148015000e1bcc0b989e3154630f412b4011800a00cc008401582c621c2008c01111b5004e0048525046100460048007000a034c001855f03462a1c55189d10e76297461b871300460d5401a8864801f049c00140098006049c40c800303e2001460088db000e00240088005001e11140af82210006066c0fd86f3031e0fe452882b500262aec00a801b002e) (ReplayFast.packedGroup 2 0xf0012001c0088131000a035c097852301a6094400081530ae2081c10f8013136a193c0d240018006002c00688db000e002406982df0c72001406b813114ba3144000886f06ce0c4469a816b03c202aa000c00705be18e41f8816d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h60 h64 h94 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z884,(R u94 Z1645 94),Z2589⟩,⟨⟨(R u71 Z361 71),Z4060,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1023,(R u37 Z1907 37),(R Z2776 u56 56)⟩,⟨Z531,(R u57 Z1242 57),(R (R Z2193 u44 44) u171 171),(R u57 Z3014 57)⟩,⟨(R u71 Z742 71),(R (R Z1470 u30 30) u157 157),Z2386,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,Z908,Z1750,Z2636⟩,⟨⟨(R u65 Z422 65),Z4109,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1089,(R u101 Z1941 101),(R (R Z2830 u39 39) u56 56)⟩,⟨Z574,(R u121 Z1280 121),Z2260,(R u57 Z3124 57)⟩,⟨(R u14 Z773 14),(R u94 (R Z1550 u78 78) 94),(R Z2430 u103 103),Z3386⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4009,(R Z162 u3 3),(R Z162 u3 3)⟩,Z950,Z1799,Z2663⟩,⟨⟨Z456,Z4146,Z456,Z456⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u14 Z605 14),(R (R Z1362 u28 28) u155 155),(R u101 Z2320 101),Z3192⟩,⟨(R u1 Z814 1),Z1568,Z2483,Z3501⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4032,(R Z270 u5 5),(R Z270 u5 5)⟩,Z999,Z1858,(R u101 Z2732 101)⟩,⟨Z496,Z1194,Z2144,(R u121 Z2945 121)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1393,Z2346,Z3253⟩,⟨Z864,Z1595,(R u121 Z2532 121),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,Z1712,Z2593⟩,⟨⟨(R u71 Z368 71),Z4067,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,(R u37 Z1911 37),Z2796⟩,⟨(R Z541 u67 67),(R u57 Z1250 57),Z2217,(R u121 Z3038 121)⟩,⟨(R u71 Z749 71),(R u94 Z1481 94),Z2394,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3987,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,Z1754,Z2644⟩,⟨⟨(R u65 Z431 65),Z4132,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1102 u30 30) u150 150),Z2029,(R (R Z2855 u103 103) u120 120)⟩,⟨Z579,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),(R u121 Z3138 121)⟩,⟨Z777,Z1554,Z2439,Z3420⟩⟩,⟨⟨⟨Z182,(R (R Z4013 u56 56) u120 120),Z182,Z182⟩,Z961,Z1818,Z2683⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨Z638,(R (R Z1366 u28 28) u155 155),Z2330,Z3205⟩,⟨(R u1 Z823 1),Z1579,Z2487,Z3524⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4038,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1004,Z1867,(R u101 Z2740 101)⟩,⟨Z505,(R Z1206 u56 56),Z2156,(R u121 Z2980 121)⟩,⟨(R u7 Z707 7),Z1425,Z2356,Z3261⟩,⟨Z869,Z1603,(R (R Z2562 u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3945,(R u1 Z36 1),(R u1 Z36 1)⟩,Z899,Z1727,Z2607⟩,⟨⟨Z387,Z4074,Z387,Z387⟩,Z1067,(R u101 Z1932 101),(R Z2801 u120 120)⟩,⟨Z548,(R u121 Z1265 121),Z2221,(R u57 Z3106 57)⟩,⟨(R u14 Z759 14),(R u94 Z1530 94),(R Z2408 u39 39),Z3328⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z922,(R Z1760 u97 97),(R u60 Z2649 60)⟩,⟨⟨Z443,(R (R Z4136 u56 56) u120 120),Z443,Z443⟩,(R u7 Z1132 7),Z2048,(R u57 Z2921 57)⟩,⟨Z593,(R u94 Z1320 94),(R u37 Z2284 37),(R u121 Z3149 121)⟩,⟨Z791,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,Z970,(R (R Z1840 u44 44) u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z476,Z4156,Z476,Z476⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨(R (R Z650 u69 69) u78 78),Z1381,(R u14 Z2336 14),Z3231⟩,⟨(R u65 Z843 65),Z1585,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4048,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1012,(R u37 Z1885 37),Z2753⟩,⟨(R Z515 u3 3),Z1219,Z2165,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z720 7),Z1432,Z2367,Z3294⟩,⟨Z876,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3956 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z904,(R Z1734 u33 33),(R Z2618 u179 179)⟩,⟨⟨(R u1 Z396 1),Z4105,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1075 u69 69),(R u101 Z1937 101),Z2806⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 Z1274 121),Z2253,(R u57 Z3116 57)⟩,⟨(R u14 Z769 14),(R u94 Z1537 94),Z2415,Z3372⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z944,Z1773,(R u60 Z2656 60)⟩,⟨⟨(R u14 Z451 14),Z4141,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u7 Z1143 7),(R (R Z2061 u103 103) u120 120),(R u57 Z2925 57)⟩,⟨Z597,Z1338,(R u101 Z2310 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z803,Z1563,Z2475,Z3488⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4026,(R Z192 u67 67),(R Z192 u67 67)⟩,(R (R Z994 u28 28) u148 148),Z1847,(R u37 Z2712 37)⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,Z1183,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R u14 Z661 14),Z1389,(R u14 Z2342 14),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z851 65),Z1590,(R u121 Z2519 121),Z3644⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1019,(R u101 Z1901 101),Z2770⟩,⟨Z523,(R Z1231 u120 120),Z2169,(R u57 Z3010 57)⟩,⟨(R u71 Z733 71),(R Z1445 u124 124),(R Z2379 u78 78),(R (R Z3312 u120 120) u124 124)⟩,⟨Z880,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2578,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z887,(R u94 Z1646 94),Z2590⟩,⟨⟨(R u71 Z365 71),(R (R Z4061 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,(R u37 Z1908 37),Z2784⟩,⟨Z535,(R u57 Z1244 57),(R (R Z2194 u44 44) u171 171),(R u57 Z3015 57)⟩,⟨(R u71 Z745 71),(R (R Z1472 u30 30) u157 157),Z2388,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,Z1751,Z2641⟩,⟨⟨(R u65 Z424 65),(R (R Z4110 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1097 u30 30) u150 150),Z2011,Z2843⟩,⟨Z575,Z1282,Z2262,(R u121 Z3132 121)⟩,⟨(R u14 Z774 14),(R u94 (R Z1551 u78 78) 94),(R Z2432 u103 103),Z3388⟩⟩,⟨⟨⟨Z178,Z4010,Z178,Z178⟩,Z952,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2667 60)⟩,⟨⟨(R u14 Z457 14),Z4147,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u71 Z1161 71),(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨(R u14 Z609 14),(R (R Z1363 u28 28) u155 155),(R u101 Z2322 101),(R u94 Z3199 94)⟩,⟨(R u1 Z817 1),Z1569,Z2484,Z3505⟩⟩,⟨⟨⟨Z285,Z4033,Z285,Z285⟩,Z1000,Z1861,(R u101 Z2734 101)⟩,⟨Z497,Z1196,Z2145,(R u121 Z2977 121)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1421,(R u14 Z2347 14),Z3258⟩,⟨Z865,Z1597,(R Z2537 u97 97),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1723,Z2594⟩,⟨⟨(R u71 Z369 71),Z4070,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,(R u37 Z1912 37),Z2797⟩,⟨(R Z545 u67 67),(R u57 Z1251 57),Z2218,(R u121 Z3039 121)⟩,⟨(R u71 Z751 71),Z1499,Z2401,Z3324⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z1755,Z2645⟩,⟨⟨Z436,Z4133,Z436,Z436⟩,(R u94 Z1120 94),(R (R Z2034 u39 39) u56 56),(R (R Z2856 u103 103) u120 120)⟩,⟨Z581,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2275 u124 124),(R u121 Z3142 121)⟩,⟨Z778,Z1555,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨Z183,Z4015,Z183,Z183⟩,(R Z964 u67 67),Z1819,Z2689⟩,⟨⟨Z464,Z4152,Z464,Z464⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨(R (R Z646 u69 69) u78 78),Z1375,Z2332,Z3211⟩,⟨(R u1 Z825 1),Z1580,Z2488,Z3545⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1006,Z1868,(R u101 Z2742 101)⟩,⟨Z509,Z1209,Z2158,(R u121 Z2981 121)⟩,⟨(R u7 Z710 7),Z1426,Z2358,Z3262⟩,⟨Z871,Z1606,(R (R Z2563 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1728,Z2613⟩,⟨⟨(R u1 Z389 1),(R (R Z4075 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1070 u69 69),(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1268 121),Z2222,(R u57 Z3110 57)⟩,⟨(R u14 Z761 14),(R u94 Z1531 94),Z2409,Z3351⟩⟩,⟨⟨⟨Z155,(R (R Z3995 u56 56) u120 120),Z155,Z155⟩,Z926,(R Z1761 u97 97),Z2650⟩,⟨⟨(R u14 Z446 14),Z4138,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u7 Z1135 7),Z2055,(R u57 Z2922 57)⟩,⟨Z594,(R u94 Z1326 94),(R Z2299 u173 173),(R u121 Z3150 121)⟩,⟨Z794,Z1559,Z2465,Z3443⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4019,(R Z188 u67 67),(R Z188 u67 67)⟩,Z971,(R (R Z1842 u44 44) u164 164),Z2700⟩,⟨⟨Z480,Z4157,Z480,Z480⟩,(R u71 Z1175 71),(R Z2112 u97 97),(R u121 Z2938 121)⟩,⟨(R u14 Z653 14),Z1384,(R u14 Z2339 14),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z845 65),Z1586,(R u57 Z2499 57),Z3632⟩⟩,⟨⟨⟨Z334,Z4049,Z334,Z334⟩,Z1015,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2758⟩,⟨(R Z519 u3 3),Z1220,Z2166,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z722 7),Z1434,Z2369,Z3300⟩,⟨Z877,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2568,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,Z905,(R Z1735 u33 33),(R Z2619 u179 179)⟩,⟨⟨(R u1 Z401 1),Z4106,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1076,(R u101 Z1938 101),Z2817⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z1276 121),Z2254,(R u57 Z3117 57)⟩,⟨(R u14 Z770 14),(R u94 Z1539 94),Z2418,Z3382⟩⟩,⟨⟨⟨Z159,Z4001,Z159,Z159⟩,Z945,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2657⟩,⟨⟨(R u14 Z452 14),Z4142,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u7 Z1145 7),Z2064,(R u57 Z2926 57)⟩,⟨Z598,Z1341,(R u101 Z2313 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z804,Z1564,Z2476,Z3489⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4028,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z995 u28 28) u148 148),Z1848,(R u37 Z2714 37)⟩,⟨⟨(R Z487 u78 78),(R (R Z4163 u56 56) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R u14 Z663 14),Z1390,Z2343,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z853 65),Z1591,(R u121 Z2523 121),Z3645⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4057,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1020,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2771⟩,⟨Z525,(R Z1232 u120 120),Z2170,(R u57 Z3011 57)⟩,⟨(R u71 Z736 71),Z1447,Z2382,(R (R Z3315 u120 120) u124 124)⟩,⟨Z881,(R u94 Z1634 94),Z2579,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3854,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z889,(R u94 Z1647 94),Z2591⟩,⟨⟨(R u71 Z366 71),Z4063,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),(R u37 Z1909 37),Z2786⟩,⟨Z538,(R u57 Z1245 57),(R (R Z2195 u44 44) u171 171),(R u121 Z3036 121)⟩,⟨(R u71 Z746 71),(R u94 Z1475 94),Z2389,Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,Z1752,Z2642⟩,⟨⟨(R u65 Z427 65),Z4112,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1098 u30 30) u150 150),Z2022,Z2850⟩,⟨Z576,Z1288,Z2264,(R u121 Z3136 121)⟩,⟨Z775,(R u94 (R Z1552 u78 78) 94),(R Z2434 u103 103),Z3390⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,Z954,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676⟩,⟨⟨(R u14 Z458 14),Z4148,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u71 Z1163 71),(R u57 Z2080 57),(R u121 Z2931 121)⟩,⟨(R Z625 u5 5),(R (R Z1364 u28 28) u155 155),Z2325,(R u94 Z3200 94)⟩,⟨(R u1 Z819 1),Z1574,Z2485,Z3506⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4034,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1002,Z1865,(R u101 Z2736 101)⟩,⟨Z499,Z1199,Z2148,(R u121 Z2978 121)⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z1422,(R u14 Z2348 14),Z3259⟩,⟨Z866,Z1598,Z2541,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3942,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z895,Z1724,Z2598⟩,⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1058,(R u37 Z1913 37),Z2798⟩,⟨Z546,(R u57 Z1253 57),Z2219,(R u121 Z3040 121)⟩,⟨Z754,(R u94 Z1527 94),(R Z2404 u39 39),Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1756,Z2646⟩,⟨⟨Z440,Z4134,Z440,Z440⟩,Z1125,(R (R Z2035 u39 39) u56 56),(R u57 Z2919 57)⟩,⟨Z583,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨Z783,Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R Z966 u67 67),Z1825,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨(R (R Z647 u69 69) u78 78),Z1378,(R u14 Z2333 14),Z3225⟩,⟨(R Z833 u145 145),Z1583,(R u57 Z2490 57),Z3550⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1008,Z1869,(R u101 Z2746 101)⟩,⟨Z512,Z1210,Z2161,(R u121 Z2982 121)⟩,⟨(R u7 Z713 7),Z1428,Z2361,Z3263⟩,⟨Z873,Z1614,(R (R Z2565 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z1729,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z392 1),Z4077,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨(R (R Z568 u44 44) u140 140),(R u121 Z1270 121),Z2250,(R u57 Z3111 57)⟩,⟨Z764,(R u94 Z1533 94),Z2411,Z3352⟩⟩,⟨⟨⟨Z156,Z3997,Z156,Z156⟩,(R Z938 u3 3),(R Z1763 u97 97),Z2651⟩,⟨⟨(R u14 Z447 14),Z4139,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u7 Z1137 7),(R (R Z2058 u103 103) u120 120),(R u57 Z2923 57)⟩,⟨Z595,(R u94 Z1327 94),(R u101 Z2304 101),Z3158⟩,⟨Z801,Z1560,Z2468,Z3446⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4022,(R Z189 u67 67),(R Z189 u67 67)⟩,Z977,(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨Z481,(R (R Z4158 u56 56) u120 120),Z481,Z481⟩,Z1177,Z2117,(R u121 Z2939 121)⟩,⟨(R u14 Z656 14),Z1387,Z2340,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z847 65),Z1588,(R u57 Z2503 57),Z3635⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4050,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1017,(R u101 Z1891 101),Z2760⟩,⟨Z520,Z1222,Z2167,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z723 7),Z1437,Z2372,Z3306⟩,⟨Z878,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2573,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,(R Z1737 u33 33),Z2630⟩,⟨⟨(R u1 Z405 1),Z4107,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1080,(R u101 Z1939 101),Z2824⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u121 Z1277 121),Z2256,(R u57 Z3118 57)⟩,⟨(R u14 Z771 14),(R u94 Z1541 94),Z2420,Z3384⟩⟩,⟨⟨⟨Z160,Z4005,Z160,Z160⟩,Z947,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2661 60)⟩,⟨⟨(R u14 Z453 14),(R (R Z4143 u56 56) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨Z599,Z1355,(R u101 Z2316 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z808 u78 78),Z1565,Z2478,Z3495⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4029,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z996 u28 28) u148 148),Z1853,(R u37 Z2716 37)⟩,⟨⟨(R Z491 u78 78),(R (R Z4164 u56 56) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1187,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R u14 Z665 14),Z1391,(R u14 Z2344 14),Z3240⟩,⟨(R u65 Z854 65),Z1592,(R u121 Z2525 121),Z3647⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1021,Z1905,Z2772⟩,⟨Z526,Z1235,Z2188,(R u57 Z3012 57)⟩,⟨(R u71 Z739 71),Z1463,Z2383,(R (R Z3316 u120 120) u124 124)⟩,⟨Z882,(R u94 Z1636 94),Z2583,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,Z1657,Z2592⟩,⟨⟨(R u71 Z367 71),Z4064,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,(R u37 Z1910 37),Z2788⟩,⟨(R Z540 u67 67),(R u57 Z1248 57),Z2207,(R u121 Z3037 121)⟩,⟨(R u71 Z748 71),(R u94 Z1477 94),Z2392,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,Z913,Z1753,Z2643⟩,⟨⟨(R u65 Z430 65),Z4113,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1101 u30 30) u150 150),Z2026,(R (R Z2853 u103 103) u120 120)⟩,⟨Z577,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,(R u121 Z3137 121)⟩,⟨Z776,Z1553,Z2435,Z3412⟩⟩,⟨⟨⟨Z181,Z4012,Z181,Z181⟩,Z958,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2677⟩,⟨⟨(R u14 Z459 14),(R (R Z4149 u56 56) u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨Z637,(R (R Z1365 u28 28) u155 155),Z2329,(R u94 Z3204 94)⟩,⟨(R u1 Z821 1),Z1577,Z2486,Z3519⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4035,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1003,Z1866,(R u101 Z2738 101)⟩,⟨Z503,(R Z1205 u56 56),Z2154,(R u121 Z2979 121)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1423,(R u14 Z2349 14),Z3260⟩,⟨Z868,Z1600,Z2548,Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z897,Z1726,Z2606⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,Z1060,(R Z1931 u166 166),Z2799⟩,⟨Z547,(R u57 Z1254 57),Z2220,(R u121 Z3041 121)⟩,⟨Z758,(R u94 Z1528 94),(R Z2406 u39 39),Z3327⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,Z921,Z1758,Z2647⟩,⟨⟨(R u14 Z441 14),Z4135,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1129,(R (R Z2036 u39 39) u56 56),(R u57 Z2920 57)⟩,⟨Z590,(R u94 Z1319 94),(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨Z790,Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R Z968 u67 67),(R (R Z1839 u44 44) u164 164),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z470,(R (R Z4154 u56 56) u120 120),Z470,Z470⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1379,Z2335,Z3226⟩,⟨(R u65 Z840 65),Z1584,(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4046 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1009,Z1870,Z2748⟩,⟨(R Z514 u3 3),Z1213,Z2164,Z2999⟩,⟨(R u7 Z719 7),Z1431,Z2366,Z3293⟩,⟨Z875,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2566 u58 58) u178 178),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3952,(R u1 Z40 1),(R u1 Z40 1)⟩,Z903,Z1732,(R Z2616 u179 179)⟩,⟨⟨(R u1 Z395 1),Z4078,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1073 u69 69),(R u101 Z1936 101),(R Z2805 u120 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1271 121),Z2251,(R u57 Z3112 57)⟩,⟨Z768,(R u94 Z1535 94),Z2414,Z3353⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,(R Z940 u3 3),Z1765,(R u60 Z2655 60)⟩,⟨⟨Z450,Z4140,Z450,Z450⟩,(R u7 Z1139 7),(R (R Z2060 u103 103) u120 120),(R u57 Z2924 57)⟩,⟨Z596,(R u94 Z1331 94),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z802,Z1562,Z2473,Z3469⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4025,(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z992 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37)⟩,⟨⟨Z482,Z4160,Z482,Z482⟩,Z1182,Z2126,(R u121 Z2940 121)⟩,⟨(R u14 Z659 14),Z1388,Z2341,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z849 65),Z1589,(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4053,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1018,(R u101 Z1892 101),Z2762⟩,⟨Z522,Z1225,Z2168,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z725 7),(R Z1442 u124 124),(R Z2377 u78 78),(R (R Z3311 u120 120) u124 124)⟩,⟨Z879,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2577,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z1749,Z2633⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1088,(R u101 Z1940 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z573,(R u121 Z1279 121),Z2258,(R u57 Z3123 57)⟩,⟨(R u14 Z772 14),(R u94 Z1544 94),Z2424,Z3385⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,Z948,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2662 60)⟩,⟨⟨Z454,Z4145,Z454,Z454⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R u14 Z602 14),Z1358,(R u101 Z2317 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z811,Z1566,Z2482,Z3500⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z4030 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,Z997,Z1856,(R u101 Z2729 101)⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,Z1193,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1392,(R u14 Z2345 14),Z3247⟩,⟨Z859,Z1594,(R u121 Z2529 121),Z3651⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4059,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1022,(R u37 Z1906 37),Z2773⟩,⟨Z529,(R u57 Z1239 57),(R (R Z2191 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨(R u71 Z740 71),(R (R Z1469 u30 30) u157 157),Z2385,Z3317⟩,⟨Z883,Z1641,Z2588,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
