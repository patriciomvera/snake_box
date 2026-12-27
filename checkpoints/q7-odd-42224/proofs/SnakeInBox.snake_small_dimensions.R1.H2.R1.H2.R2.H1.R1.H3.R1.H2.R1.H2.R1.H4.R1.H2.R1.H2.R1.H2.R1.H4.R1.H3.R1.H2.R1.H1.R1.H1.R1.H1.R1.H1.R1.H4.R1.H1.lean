import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16107602032) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 14698602707) (lf 208915598884956)) (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 1585318752055590944) (lf 3522857)) (node (lf 6789122479188201341064) (lf 864793395117523100) (lf 15772442795) (lf 3408249)) (node (lf 55528357404707) (lf 15369674949) (lf 132507192107217) (lf 1753240))) (node (node (node (lf 4630585349) (lf 12482797626) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 1108007568553853078) (lf 141304358985951)) (node (node (lf 14027202705) (lf 131956697071716) (lf 14027202705) (lf 14027202705)) (lf 11437512780695877238806) (lf 1603340847750594596) (lf 3350935)) (node (lf 51129505521691) (lf 69823216672815) (lf 68726792429613) (lf 3383707)) (node (lf 125906229502117) (lf 127556637982856) (lf 13651140118577370775602) (lf 14228357148))) (node (node (node (lf 581639) (lf 125357211287616) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 9224371956933029675162) (lf 3162371)) (node (lf 99516071190675) (lf 101717107875993) (lf 131407277777123) (lf 3293515)) (node (lf 10671579287) (lf 140200551833759) (lf 139104127590573) (lf 12482723847)) (node (lf 127004935774371) (lf 1925339) (lf 8523800679) (lf 14228455464))) (node (node (node (lf 6198790635083801870468) (lf 16107044931) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607917) (lf 1135028616763637916) (lf 3293455)) (node (lf 1252017190627065862) (lf 12550840493) (lf 16175145191) (lf 3424615)) (node (lf 106113677893785) (lf 17248559281) (lf 140203907735783) (lf 16107044871)) (node (lf 1333091880732491784) (lf 909391) (lf 8523833435) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 26941055082509) (lf 121510330671253) (lf 16980599005)) (node (node (lf 1187857) (lf 1753300) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 6778806307) (lf 3178801)) (node (lf 828750302635278472) (lf 35738356244535) (lf 68727060930667) (lf 3506553)) (node (lf 99517145063587) (lf 125908377182341) (lf 9445818464107210014928) (lf 16912679036))) (node (node (node (lf 4630814725) (lf 14362820666) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 6241869907) (lf 9445881521099734106302)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 125909316706469) (lf 3473729)) (node (lf 10478164982626875817996) (lf 140200686117051) (lf 139104396091627) (lf 3539327)) (node (lf 8412490009117514285188) (lf 876621) (lf 2023603) (lf 131951865233436))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 62125695672337) (lf 68725718605853) (lf 3350935)) (node (lf 86321931657349) (lf 106115288604825) (lf 131407143526567) (lf 3244383)) (node (lf 14966579351) (lf 1441187619047604256) (lf 9298226494919463764140) (lf 548871)) (node (lf 100617059360931) (lf 5167947789) (lf 17114783959) (lf 131952670539816))) (node (node (node (lf 9887797121270329483268) (lf 17046683715) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607889) (lf 12913288357382577569822) (lf 3277079)) (node (lf 118208171548823) (lf 16980074669) (lf 132506789388457) (lf 3309935)) (node (lf 87650737709102135901454371) (lf 581699) (lf 140203773485231) (lf 10470227996)) (node (lf 97318121824393) (lf 1958095) (lf 16980599019) (lf 139649520484396)))) (node (node (node (node (lf 1335431) (lf 14228570166) (lf 1335431) (lf 1335431)) (lf 11068532859376786243596) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 5436088337) (lf 16913170556) (lf 5436088337) (lf 5436088337)) (lf 12416622757) (lf 15772459235) (lf 3408183)) (node (lf 50031738724379) (lf 35738356211759) (lf 68726792478765) (lf 3375485)) (node (lf 125906229436579) (lf 15503909063) (lf 9445818464106941382832) (lf 12080873500))) (node (node (node (lf 13221568645) (lf 138550948364346) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 14967087323) (lf 9408965512754617893054)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (lf 9076626847213796245654) (lf 1044961022799544484) (lf 3178821)) (node (lf 2214846491) (lf 140200686117039) (lf 139104127639725) (lf 10470088732)) (node (lf 30239724216359) (lf 1695949) (lf 1859795) (lf 12080971816))) (node (node (node (lf 9731907717) (lf 1736771) (lf 9731907717) (lf 9731907717)) (lf 91880723694654925561987088) (lf 68725718491165) (lf 3211529)) (node (lf 117108257235077) (lf 11585104749883086422042) (lf 9076870068535266394278) (lf 3490145)) (node (lf 2214846493) (lf 1441187619047604256) (lf 62129856897071) (lf 1695879)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 16577650871) (lf 100067101294636))) (node (node (node (lf 647199) (lf 1753167) (lf 647199) (lf 647199)) (lf 1466419) (lf 1004422578034032798) (lf 3522845)) (node (lf 118209782210711) (lf 16980123829) (lf 7315742763) (lf 3441009)) (node (lf 11476983971) (lf 1630403) (lf 1974385) (lf 12215058486)) (node (lf 8560118009301034123428) (lf 16174948557) (lf 17114816731) (lf 1474627)))) (node (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719403) (lf 1108007568553951430) (lf 14093884496544902529086)) (node (node (lf 11879456905) (lf 16107880560) (lf 11879456905) (lf 11879456905)) (lf 1499191) (lf 15772442787) (lf 3359035)) (node (lf 837756402579759250) (lf 69823350956063) (lf 68727060930637) (lf 3473789)) (node (lf 99517145063557) (lf 13356277897) (lf 974899) (lf 10469531676))) (node (node (node (lf 7231862348606289805445) (lf 12885549120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622125) (lf 16846151899) (lf 141304224686273)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 13208400242012121219142) (lf 3227975)) (node (lf 4228112407) (lf 140200551866551) (lf 139104396091597) (lf 1474567)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 2023543) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 139103053717709) (lf 3162383)) (node (lf 117110136283269) (lf 12953542837) (lf 9076870067985174806694) (lf 3424613)) (node (lf 4362346525) (lf 141300197744817) (lf 110621361578709332567638062) (lf 1753223)) (node (lf 10920688686960707141640) (lf 1695823) (lf 8389615723) (lf 13087637548))) (node (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 761937) (lf 3326247)) (node (lf 88520954929301) (lf 12148121757) (lf 16846266603) (lf 3359091)) (node (lf 15235113123) (lf 1459208065340948484) (lf 1657386792662171728) (lf 1597592)) (node (lf 8560118009301034107016) (lf 1728595) (lf 9372081034554964132026) (lf 1736884))))) (node (node (node (node (node (lf 548899) (lf 16912908412) (lf 548899) (lf 548899)) (lf 1417261) (lf 14430134419) (lf 1711436586065690716)) (node (node (lf 1695903) (lf 16913129596) (lf 1695903) (lf 1695903)) (lf 12148170899) (lf 1859683) (lf 3391789)) (node (lf 720660063086346376) (lf 1135012671697289372) (lf 9224444023324234498218) (lf 3424633)) (node (lf 55528357437477) (lf 14295801989) (lf 132507192107185) (lf 15302066276))) (node (node (node (lf 1409392645) (lf 13087752250) (lf 1409392645) (lf 1409392645)) (lf 7449468967) (lf 9076798001593970114710) (lf 141304358756543)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437512784544503480342) (lf 1603336999258325028) (lf 3375425)) (node (lf 51129237069837) (lf 69823216672799) (lf 59930162339885) (lf 3408255)) (node (lf 125905692565637) (lf 127557309087880) (lf 2056439) (lf 14362574876))) (node (node (node (lf 1122439) (lf 126456722931776) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 1810525) (lf 3195139)) (node (lf 117108257235091) (lf 106115288703145) (lf 128108608643239) (lf 3342667)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 130307497500845) (lf 12483354682)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 8523800631) (lf 14362673192))) (node (node (node (lf 24740957921293) (lf 16107724912) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 1826911) (lf 3326223)) (node (lf 100615582834835) (lf 12550840477) (lf 132506789404841) (lf 3457383)) (node (lf 106113677861009) (lf 141300197630113) (lf 132507192058031) (lf 16107233392)) (node (lf 97318121824421) (lf 1712335) (lf 8523833403) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 59926672416805) (lf 120960574963908) (lf 17249050861)) (node (node (lf 3288473613) (lf 15302557796) (lf 3288473613) (lf 3288473613)) (lf 12550824099) (lf 7181492323) (lf 3326257)) (node (lf 828750302635262088) (lf 35738356244527) (lf 62129722712109) (lf 3539321)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 9445818464107210014896) (lf 17046896766))) (node (node (node (lf 9463472261) (lf 125356808634426) (lf 9463472261) (lf 9463472261)) (lf 11745452199) (lf 8255152219) (lf 9445881521099733975230)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 7010591510958326464662) (lf 130307497435301) (lf 3506497)) (node (lf 10478164982626875768844) (lf 106115691372719) (lf 132507057873069) (lf 1245191)) (node (lf 8412526040113556504708) (lf 745551) (lf 2056419) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 1695811) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 8389369933) (lf 3482023)) (node (lf 99516339658901) (lf 833265998702641304) (lf 135805726941383) (lf 3318163)) (node (lf 14966841503) (lf 175926223028272) (lf 1957999) (lf 1597575)) (node (lf 127005338427555) (lf 7315628109) (lf 17114783927) (lf 138549740404776))) (node (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 7084346957107568115856) (lf 140202699612375) (lf 3326231)) (node (lf 118209782161559) (lf 16980074653) (lf 15638241449) (lf 3342703)) (node (lf 11208532131) (lf 680003) (lf 140203773452463) (lf 11275534376)) (node (lf 128105521160359) (lf 1712209) (lf 16980599003) (lf 12215287862)))) (node (node (node (node (lf 1335443) (lf 14362787894) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 120960574849172) (lf 2089087)) (node (node (lf 5436219409) (lf 17047388286) (lf 5436219409) (lf 5436219409)) (lf 12416622741) (lf 15369789603) (lf 3424567)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 68727060930661) (lf 3391869)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 9445818463007429755056) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 139650460008506) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 14832853203) (lf 141304359002353)) (node (lf 14161191059) (lf 9076653869361651826838) (lf 1062975421309026468) (lf 3195205)) (node (lf 2214846487) (lf 140200686117023) (lf 139104396091621) (lf 11275395112)) (node (lf 56628003282983) (lf 1679555) (lf 1859763) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 1736899) (lf 92919001325701) (lf 92919001325701)) (lf 91882494582086001678942224) (lf 12839492372788972978204) (lf 3227913)) (node (lf 117110136316053) (lf 12819325099) (lf 8781695141208057757862) (lf 3514795)) (node (lf 4362346527) (lf 175926222913568) (lf 69826572574767) (lf 1736711)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 3080310) (lf 102266124582956))) (node (node (node (lf 647215) (lf 1753295) (lf 647215) (lf 647215)) (lf 3959873587) (lf 1144036915530023070) (lf 3359011)) (node (lf 6715326495144419672198) (lf 12953428125) (lf 7449960491) (lf 3457393)) (node (lf 12013854883) (lf 1728707) (lf 62129856946257) (lf 12483493946)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 17114816699) (lf 1597620)))) (node (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 999917328870719638) (lf 14093884496544902398014)) (node (node (lf 14026940553) (lf 16913186940) (lf 14026940553) (lf 14026940553)) (lf 11437260579116744491030) (lf 8634112179769926238370) (lf 3391803)) (node (lf 981871590655615122) (lf 34638576148527) (lf 68727060930605) (lf 3506557)) (node (lf 125906229469349) (lf 127557309087940) (lf 1007715) (lf 13087506460))) (node (node (node (lf 73735) (lf 13893107776) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 14967070875) (lf 141304291885296)) (node (lf 1220629) (lf 101717107974297) (lf 13208400242012121219110) (lf 3342663)) (node (lf 10805829783) (lf 140200551866543) (lf 139104396091565) (lf 1474695)) (node (lf 88859811120685952352403462) (lf 1925327) (lf 1040503) (lf 13087604776))) (node (node (node (lf 10268844169) (lf 15302418532) (lf 10268844169) (lf 10268844169)) (lf 132504104607919) (lf 121510330736797) (lf 3211535)) (node (lf 6641530511650192507012) (lf 12953542829) (lf 132506789404901) (lf 3457381)) (node (lf 4362346513) (lf 141300197744801) (lf 110621361574202983892762670) (lf 15301640199)) (node (lf 1333091880732508196) (lf 663631) (lf 8389615707) (lf 13892943916))) (node (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 11289668611578869858322) (lf 761889) (lf 3408169)) (node (lf 84122774184073) (lf 16980025517) (lf 16040943843) (lf 3424627)) (node (lf 8338730055520019054755) (lf 14295867589) (lf 1657386792662171696) (lf 1245263)) (node (lf 1400875) (lf 14430150867) (lf 2072701) (lf 1753268))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047126142) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055131685) (lf 14698569875) (lf 208915598770268)) (node (node (lf 1695919) (lf 17046683727) (lf 1695919) (lf 1695919)) (lf 12550856883) (lf 6913040483) (lf 3457325)) (node (lf 828750302635278484) (lf 1135009372759752860) (lf 1941613) (lf 3449251)) (node (lf 55528357404677) (lf 15369543813) (lf 141303419347177) (lf 15436284006))) (node (node (node (lf 2483200005) (lf 13893058618) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 1794139) (lf 140203773386943)) (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (lf 93696104730988573316399126) (lf 1603340847750348836) (lf 3408193)) (node (lf 10477894764999764770828) (lf 96114251522628260181950494) (lf 68726792233005) (lf 3441023)) (node (lf 125906229436549) (lf 127557309071496) (lf 2023651) (lf 125354795368476))) (node (node (node (lf 1237127) (lf 131954281152576) (lf 1237127) (lf 1237127)) (lf 35737416605713) (lf 8389369947) (lf 3227907)) (node (lf 117108525670547) (lf 106115288703129) (lf 131407277777095) (lf 3244381)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 139104127393965) (lf 12885426183)) (node (lf 127005338443943) (lf 6241787981) (lf 7986798647) (lf 125355600674856))) (node (node (node (lf 24740957888517) (lf 16912449603) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607913) (lf 8523604059) (lf 3178773)) (node (lf 118207768879251) (lf 16980074677) (lf 15638257833) (lf 3211631)) (node (lf 864779649745649808) (lf 9445602264933327044768) (lf 140203907735727) (lf 16912449543)) (node (lf 128104447402149) (lf 1695943) (lf 8255266875) (lf 131952938975276)))) (node (node (node (node (lf 1597573) (lf 12214460470) (lf 1597573) (lf 1597573)) (lf 59926672416781) (lf 120960574963860) (lf 17249050845)) (node (node (lf 5435957257) (lf 15436775526) (lf 5435957257) (lf 5435957257)) (lf 12550824083) (lf 6913024035) (lf 3277107)) (node (lf 32437673631771) (lf 35738356244511) (lf 68726792478821) (lf 3187075)) (node (lf 99517413499043) (lf 1630279) (lf 8892402629997261095088) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 126456320278586) (lf 10000343173) (lf 10000343173)) (lf 12819226795) (lf 6241869851) (lf 9445881521099197104318)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651925158) (lf 1062977070778040516) (lf 3522881)) (node (lf 14832345243) (lf 106115691372703) (lf 139104127639781) (lf 1245319)) (node (lf 1368103) (lf 876623) (lf 2056403) (lf 139648446742556))) (node (node (node (lf 1188959098322862084) (lf 1597519) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446953) (lf 6241755165) (lf 3547567)) (node (lf 117108525703317) (lf 11585104751532957909034) (lf 131407143297191) (lf 3342687)) (node (lf 1318945) (lf 175926223028256) (lf 62129856929895) (lf 1695751)) (node (lf 127005875298467) (lf 14832771277) (lf 16577781975) (lf 139649252048936))) (node (node (node (lf 918828892453707908) (lf 1736783) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855234388183685070992) (lf 122610245099679) (lf 3326235)) (node (lf 100615985488019) (lf 12953493677) (lf 16175145129) (lf 3375473)) (node (lf 12013838499) (lf 811075) (lf 8855513644349823500462) (lf 11543969836)) (node (lf 97318121808009) (lf 7583965261) (lf 16980598971) (lf 12483723322)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 122609976631495) (lf 69827243663455)) (node (node (lf 14026940557) (lf 15302574180) (lf 14026940557) (lf 14026940557)) (lf 12148056213) (lf 15772475619) (lf 3473719)) (node (lf 10404369013426501148690) (lf 69823350956087) (lf 62129722662989) (lf 3416479)) (node (lf 95119098552453) (lf 14027382981) (lf 1007735) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 16846135515) (lf 141304359002305)) (node (lf 10403111059) (lf 9076653868811560468630) (lf 1062977070777794724) (lf 3227973)) (node (lf 6375612447) (lf 105015911309487) (lf 132507057823949) (lf 11543085063)) (node (lf 56628540153895) (lf 1794253) (lf 1728691) (lf 102265856147496))) (node (node (node (lf 10268778629) (lf 1753155) (lf 10268778629) (lf 10268778629)) (lf 97318524526761) (lf 139103053766869) (lf 3326217)) (node (lf 117108525670533) (lf 16845889723) (lf 9076843046387410583718) (lf 3375461)) (node (lf 35736342732817) (lf 12953575601) (lf 69826438291503) (lf 1736839)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 2056315) (lf 105564659515436))) (node (node (node (lf 9961593105864873607174) (lf 15301640271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 1144036915261587614) (lf 3391779)) (node (lf 7895918115861830975622) (lf 16980123821) (lf 16040960235) (lf 3482023)) (node (lf 15235080355) (lf 1859779) (lf 62129856946225) (lf 12886147136)) (node (lf 8560118005452542083208) (lf 16174948497) (lf 16846250171) (lf 1474639)))) (node (node (node (node (lf 1409359877) (lf 139650191573046) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 1108007568553951382) (lf 14093884496544365527102)) (node (node (lf 11879587985) (lf 17047404670) (lf 11879587985) (lf 11879587985)) (lf 11437512784544503578662) (lf 1876069) (lf 3522875)) (node (lf 981886983952629915) (lf 34638576148511) (lf 62129722466349) (lf 3539325)) (node (lf 125905424130181) (lf 114362498449544) (lf 1007667) (lf 10469629980))) (node (node (node (lf 188423) (lf 14228652096) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 14698569883) (lf 141304291885248)) (node (lf 151734014066692) (lf 106115288719529) (lf 13208400238163494748198) (lf 3195211)) (node (lf 12819112095) (lf 140200551866527) (lf 132507057627309) (lf 12214255623)) (node (lf 96218610196643) (lf 1794243) (lf 974951) (lf 11274936360))) (node (node (node (lf 11342585993) (lf 15435874371) (lf 11342585993) (lf 11342585993)) (lf 97318390276241) (lf 139103053717661) (lf 3244303)) (node (lf 7822230220957683957892) (lf 12953542813) (lf 15638257893) (lf 3539301)) (node (lf 106113677910169) (lf 12953526449) (lf 132507192090855) (lf 15301927012)) (node (lf 1333088032240467976) (lf 647239) (lf 8389615675) (lf 14228488236))) (node (node (node (lf 1302663) (lf 16107044943) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 6241787937) (lf 3424553)) (node (lf 101715094462613) (lf 16980025501) (lf 16846282987) (lf 3252619)) (node (lf 1351717) (lf 15369609413) (lf 1657386792661942320) (lf 1695896)) (node (lf 32438613270563) (lf 14698586323) (lf 1711436586065690716) (lf 15302295652))))) (node (node (node (node (node (lf 1106053) (lf 102266795671606) (lf 1106053) (lf 1106053)) (lf 59926672416811) (lf 117112149942421) (lf 16980599021)) (node (node (lf 927837191354318982) (lf 17047347326) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388643) (lf 7181475939) (lf 3522861)) (node (lf 828746454143238280) (lf 1564735) (lf 62129722712165) (lf 3473785)) (node (lf 95119098552483) (lf 125908377247941) (lf 141303419347121) (lf 16107372656))) (node (node (node (lf 4630683653) (lf 14228602938) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 6376104027) (lf 9445881521099734106334)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 105015642841255) (lf 130307497681061) (lf 3440961)) (node (lf 10478164982626875818004) (lf 106115691405495) (lf 132507057873125) (lf 3473791)) (node (lf 6641602578041397330052) (lf 647245) (lf 2023635) (lf 126454307012636))) (node (node (node (lf 1368199) (lf 138551351017536) (lf 1368199) (lf 1368199)) (lf 62126769446957) (lf 6241869853) (lf 3252619)) (node (lf 117110136283283) (lf 101716973658265) (lf 131407143526599) (lf 3211615)) (node (lf 12819095703) (lf 1581121) (lf 9298240007368015970476) (lf 12886007872)) (node (lf 127005875314855) (lf 6241755205) (lf 17114783975) (lf 126455112319016))) (node (node (node (lf 42334217805837) (lf 16913031292) (lf 42334217805837) (lf 42334217805837)) (lf 132503030800529) (lf 8523603999) (lf 3211543)) (node (lf 100615985504407) (lf 12550774941) (lf 16175145189) (lf 3285391)) (node (lf 2617548835) (lf 565315) (lf 140203773485287) (lf 16912539772)) (node (lf 101716705222823) (lf 1827023) (lf 17114833147) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 13893025846) (lf 1204359) (lf 1204359)) (lf 11068532857727317475340) (lf 117112082825364) (lf 16980484317)) (node (node (lf 3288604689) (lf 16107864176) (lf 3288604689) (lf 3288604689)) (lf 6863008549520194945170) (lf 15504023779) (lf 3359031)) (node (lf 32437539397651) (lf 69823350956091) (lf 59930565189677) (lf 3219847)) (node (lf 125905692565667) (lf 1468216364241534982) (lf 9445818464107209818288) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 131953878499386) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 6376087579) (lf 9445881518900173848766)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (lf 9076653869361651925142) (lf 1062977070778040484) (lf 3547567)) (node (lf 14832378013) (lf 140200686117047) (lf 130307900350637) (lf 10469212167)) (node (lf 30239321546787) (lf 12175328519692063703106) (lf 2056371) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 1695939) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446929) (lf 8389369885) (lf 3383707)) (node (lf 99516071190661) (lf 11585104751532957909018) (lf 9076870068535266394310) (lf 3440993)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 69826572574823) (lf 1105999)) (node (lf 127005875364007) (lf 15906513101) (lf 16577781943) (lf 12081004588))) (node (node (node (lf 647185) (lf 1736911) (lf 647185) (lf 647185)) (lf 8855301943827497320592) (lf 140202699579551) (lf 3391773)) (node (lf 118209782145171) (lf 12953493661) (lf 7449976939) (lf 3408241)) (node (lf 15235063971) (lf 1614019) (lf 9372026984762365821102) (lf 1474712)) (node (lf 6789194545579406164104) (lf 7583965201) (lf 17114816747) (lf 12886376512)))) (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 122609976631447) (lf 14093884496544902529118)) (node (node (lf 10805715081) (lf 15436791910) (lf 10805715081) (lf 10805715081)) (lf 828761849185206420) (lf 15504007331) (lf 3522871)) (node (lf 87421711769747) (lf 69823350956079) (lf 62129722662957) (lf 3441021)) (node (lf 125905692598437) (lf 15637995717) (lf 974947) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 14967070931) (lf 141304358904001)) (node (lf 12013723795) (lf 106115288719541) (lf 1892455) (lf 3293509)) (node (lf 4228112411) (lf 105015911309471) (lf 132507057823917) (lf 11543830572)) (node (lf 56628540203047) (lf 1925325) (lf 1126035161941164210) (lf 105564391079976))) (node (node (node (lf 11342520453) (lf 1753283) (lf 11342520453) (lf 11342520453)) (lf 106114751783081) (lf 121510733455517) (lf 3326221)) (node (lf 117110136348821) (lf 9224227823600260169882) (lf 9076870068535266164902) (lf 3391845)) (node (lf 2214830097) (lf 17248559295) (lf 110620845065368920025317422) (lf 1753095)) (node (lf 1384489) (lf 8707854109071898083468) (lf 8523849851) (lf 11543273516))) (node (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 778273) (lf 3227943)) (node (lf 7896026205551422750854) (lf 16980123805) (lf 15906726115) (lf 3539313)) (node (lf 12013887651) (lf 1613893) (lf 62129722499121) (lf 1245251)) (node (lf 8560118009301034123400) (lf 1080978823360118928) (lf 16846119099) (lf 1695924)))) (node (node (node (node (lf 2483101701) (lf 105565599039546) (lf 2483101701) (lf 2483101701)) (lf 7449468971) (lf 1108003719927611542) (lf 14093884494345342271550)) (node (node (lf 14027071633) (lf 126459138850916) (lf 14027071633) (lf 14027071633)) (lf 11437512784544503578646) (lf 1603340847750594628) (lf 3277119)) (node (lf 1286173) (lf 69823216705591) (lf 68726792429645) (lf 3359103)) (node (lf 99517413499013) (lf 1044949476048404616) (lf 811059) (lf 13892812828))) (node (node (node (lf 319495) (lf 14362869824) (lf 319495) (lf 319495)) (lf 35737416605737) (lf 16846119067) (lf 141304157569216)) (node (lf 86321931657363) (lf 106115288719513) (lf 13208400242012120989734) (lf 3244363)) (node (lf 14966595743) (lf 140200551833775) (lf 139104127590605) (lf 12214919222)) (node (lf 100616656707747) (lf 1925315) (lf 974903) (lf 13892911144))) (node (node (node (lf 11342651529) (lf 15436636262) (lf 11342651529) (lf 11342651529)) (lf 132503030833321) (lf 995415378645057692) (lf 3260687)) (node (lf 1237015) (lf 16980123835) (lf 128108608659625) (lf 3359079)) (node (lf 88521223381137) (lf 12953460897) (lf 140203907735787) (lf 15436144742)) (node (lf 1333091880732508168) (lf 778319) (lf 8523833451) (lf 14362705964))) (node (node (node (lf 1433735) (lf 16107823216) (lf 1433735) (lf 1433735)) (lf 12550840499) (lf 663585) (lf 3457321)) (node (lf 101715631349911) (lf 16979959965) (lf 16040943787) (lf 3375481)) (node (lf 55528088969251) (lf 13758931077) (lf 1657386792527724592) (lf 1736856)) (node (lf 837765199746654370) (lf 14295916691) (lf 208915598884972) (lf 15436513382))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e627085610b2128de072841c92c70abc15680e712c528d62c8859307aa13d41e14a33860e152c30c4a31886610c420c49e38b76278a517c3d1079a0e6a47bc54b11ed0cae196832b010d28b61f483e7101e1efc43d85a3060e273a515c36f06e20e6a12bc26304ad13f62e585a30c560fa42d784fd055a071c2b6462f867e0d04043462d81d604222d1c62f0b4618b2514c3e907c61642513c5210a362282512c48f099d288e27384ac9387015c4e14a2181be107250fc48f142928762e885b6840313fc1004a1b84ce01740fb4a198bae186a320c70d0c82001235ac6fd0d69285e02f81f68e071c0c38286f08ca71bf43294a158b8e15842674a138b8e125c2db4a118b46283e29c8610916f0af445b4a0d883e1084200847294171774504c44f0c011b0e36183ae940f0fec207467b890a271c33d84a0940b1154220493185620abc118893094070e642074a018b6213624ffc2970b6a103a4fec6db094127ee02f83a0927f06fc48846898d1201d236dc93f0db527e628985fe8cb7196c03a486b890a12e233fc5e710d6224a325c64b0cfd27de075810693eb071c15646478c8e078233ec7050cf927ce26d84ae8c8f191c33e49f181de0ac24f7c5bf10391afe35f83ae8cf724b433d49ed890a127a4f5c0eb083d27a60d681da93cf012c0f049e581d60aba4f1c5bd1155278627584ae93bf03ac16082ae92d709942c948c589da164a435c5e710d6221c4b585e90b5a23124eec5bd0b7e22ac40e89db81d625324ecc1bf0559275e0d684bc863706c418d829c934f16b44d349d5870a12c24e9c0eb0561274624785cd0722137426a49cf8b8a06d414e49cd89be07c24e5c03d007e0a824e4c4a10b3617fa4e3c1b503b526fe22a89be8d3f058c13182c906c90c9603a83250cbe1b9c34f49c5917217fa4e1c19d03e9270609f809d010d26fe1fe8410937b123c1c084dd096126ee0ce8389096126e62008418936f039c04349b5862a0d2a476c8ed0d3126ce1fe840a9363096404349af8a4e26b624884ac9357034420749a980aa0e0c1d048c5918a269e1bd840a934b09a412d808693470fd404349a18b76174a4cfc7690ba616e42de85bf0f4e1e8c3c987a107f603ac1c8841e933b1214250499b87de15fa4ccc4e50725265e2eb85fe8233050c08c461f8b860c542a78550828b051421d84728c3b187c2ca861c932b16642ce861a9327159412c8590932308cc11481f6931f04ec0b2498d8b860c7c14f498b8b3a18024c4c23103ed261e1c084ac930b153c2bc49838722108a4c0c493095d25fe35e83ae92fb066c14b497b8b960aba4bcc33b067a021a4bbc31f109125d6066897388ba25c61fd840c8e3f0ce4157464f8c9e1c7c30d496f819a040a4b6c5b1081925ae2f485eb078510be217842d090125a64a8893892cf0cc41998086922f07dc0b581f88dbf245c36f4327864e0aba4b2c1bf0561258e0e1808692c3062c0fa495f87f6172420f495d891e12b2337c7150cdd256e0c9825f03f125662e58341055d255e1e983d10c2125560e381f492a7179c30849518db6174c325c64b0e0d253e184834885af17cc16b494d8722173420f494b91960d4a4a4c5d70a4217fa4a3c0c3128b0ffc20749438d5a0d4a4a0c5dd0c011a1610886850bfd24fe37a8718927b0e04258493b837e0a1c15841bd837a07ba49cc485094524de19785cb0c5124d600c836f06e20e8245bc1c3116e0cac159c5a9056524ce1138931827a021a45bc32b055519c61f183e50745193632686708d0b1c6437a86848daf22dc36b425784ae021a497c6ef125b1c5436b41ab83f207dc0b581aa924b0ff420648e78b62124c492840e86a3174c46583508d5b1ab447385d28d071c54341492b818e208a494c0c3020d249e16382c90fdd214e4298018924b030c00c482387fe02e236cc7050db11d0e41187430031248e069810692430b1416387b6923f13ac163819b03e92476132859091b30c2446c491b893216da48cc1450235245e39086ec922b01d41d7865b0e1e1af2489c3c108c1244615682b1028e03d2487c3fb121b0ddc20748d791c20d4a369c8d706951b4636986d092170fec20f49098e261bba483c9030dd923c6478871e8dc31c1437049058c1a103234bc64d0d2d240e390871e92031b84382872491ff17b42db48fd8e0a1c0a47dc48f09be134247cc8db0dfd23de231861691eb0fec20e46938e0a1a4a479c1b5097523c639086a291df0fec20c48ed8e421c42475c0c307fe1032460c32f11811be637c85a091d309940ae83648cc7171425d859f0541192603a86490cc5239e326870a91830b244604207859a17fc103834a91830ccc132808700b22302472c537034212ba471c34d11c31a94389c7150e25237e34786fe91bb12ec36a88db8e421b7a46cc5c5047e06d41a488d7853a2356351868f8e421a3a469c4e904ce07e404d859291a3002400981a8919f05bc24d48cd869a232e38186478e0a1a9a086c12b024e0194087810d000a01d4321870f0cb5191600286470c89232637a86da918f193435648c588aa11641e148c3800a0ebc32286fd0d7d23060fb81f902d6075245fc5dd0bfd22f62ff88bb8ba622e638988b78e2a1c02344c6590e1a1a2245ac4e3038e07da1dfc3bf003115460da84bb0b3e0a720dbc1b70aa212ea459c3810815) (ReplayFast.packedGroup 6 0x57c06e49b184ce26c2193c285064d2b6e1c786b30d7d2b6609d80f295af02dc07b4ad58eaa0f443f94ad38b3a18624dbc2bf06560ab415781cf136d2ad62878ab495a309f415d82b0959f1744075890a959b0a1c144836e8cf7060c12185170cf5001613a827700091946010804d06f21a6c3284acb87021d8c2584ac991ae1812563c2ef0f29241e30b89070af12b164cb8ac3921215ea560c6750afd2afe33685211193232438c85fe957b17fc48485788cdb148453344f184660742089c2cd059e13c4089866d0d850bce3c882f30f9d2aee077840312992ae620282830b6d2ade1ca858891cb123c4724ab5890e299a098c30d02620d3210ec223043a076a098c131059d2ace10e8556863709cc18d4ab18d7e12243224aaf8e5e1e6448a4aad84760c5c1a54aab89c22aa62e78497039a1342553c273139d2a961878a1892f70cbc4bd4aa385de0bb43c749cb812215fa386c2830e191cf64e5873c94ff122453f4aa1891e13742574a9f91960d2a54ec4010b6d260e2e68982953709cc14f4a99892612ca54bc5cb152b09f415b832f05592a4e4418017001a005438a4a9188c6186a547c24d06951d3e437874e951b165c2e94a8b8a66184246cca8711b12a2643385391089151629d854515092a1e299853f150b21fc00b800d002a006246cc8a110ee14e400b800d11b12a0e2df87ea95030c8c190865a94ff05fc2504a7d82b20d3200fc1db003e077a53dc30f10a529e617882fd0f2d29de17d82fd0f1d29d61b983750b6d29ce11d830b069522be45788490c662112457c6350c7222ba1b5c36b06da1af2538c7bf14e1145628a86be94e3003400b80150d95288e1be8a2294df0df426e84ac94db12840ed8483035a1342535c9070af51d3e006874e90cf20ec433484f801a213a534c31706321972460c7f71181299e0c184a094cb13d42b64a63815a03d2530c92f0af5297e11881d294bb178c52c4a5b899e1354119856e91e3178c187834b11e229662e0854f0c3128162e281b5090a12f2500c16f0b6d1d0e00687429333050c0a58440891b1194233891483fb2804211416983fa12340b4497f8fb61f9429c885f801a217a46cc0150dc5230600b8015001a1bf2433c017002a003438246cd8cda1b32431c2810e29217e00a80170d81216e1c884cf10af16c420c4853847e0d2a3a1c017002a1d0a427c017002a1bca3a7c0170e9d2136121857e84db01dc13648378b860a72405c5c70ace133a093c44f02b2049a3f9c5ad08191f6611e850912291eee2b384950a051e6e24885b685af0a1419c82d6851b0a3414583bc8147016c1fa80a28ef30f541e984108ec716c4207475d8c0a17fc22484510bb21afa3aac5ad081d135e2da841089a7134c2d284d68e9f0054398473f86de104239bc33111811cce13988d880331d8c00c47158ece1c52387c72d0e1d1c3639f870c8e0b1d1c38246fd8e761bf2398c75510a51bee3ac86fa8deb1d7c37a46f38e621bca371c75d0dc51b2e39986ca8d831cdc360474b8bd62812390c3e513310f0e3a883c28d431d3c350437180920dc21c9c3e507251ae63a886b8871f0f741b4838e87871d2c1e14017802e0f0a006c00d0785005600a83c28033218c00c471590ce0062387c77900311c3640580188e0b20dc00c46fd8fe6006237dc85700311bd642f80188de71e6c00c46e390b60062365c7bb00311b063ec80188d73213c00c46a1909a00621dec3bd00310dc61b8801886e70dcc00c43b3876600621b7c36f00310dd61ba80188d171a8434546798d4219e2336c6a10cd919ae350866a8caf1a8432b46558d4219521d7c6cb075d01d636580748d6f1b2c35b46778dfa19da359c6fd0d711abe387897e800b1c3c002469b8e1e1aca32cc70d0cb11a0635786808d0f1abc34345a18e0a1682330c7150cc11a3638a869a8ceb1bd437946738dea1b8a0b4c72102d1168637d85a0875f1b041d7427b8d1a09ea0b4c67302d1198633a816880eb198403a46598cb201d232ec65d00e9258e1608962945728a4515455787c2155a4eec5bb13b9239e1ba88e694af16f42e941b78b8a06da474c2c911d1286e2768a1a940b0ff4502499986e226624c6c2731319247e02f891e837700fc0dd41b9807e06e22acc3e10ab1156e1f0855a88d30f7c234437986ce0de2026c03b00990e3e020838e81c300f407046438672190a4e0c3e713810186021806087ef0f8c1fb40f5808a03d207bc04501ed03ce02280f283a7011c0e9456d87d215b20e8c04703a1075602381d488e70f9c239456f87d215ba467c375119d126e1ba849a88e30f9c238447587ce11d21c9c371072508061178200828b0f9c0a24a55865e18dc1b24a538a9e294624284ba949f108c43949fb8b9a0e442674933872227ea32fc65f00e9190e2e585f30c6100163218004809f013c0f7469d8d5e1a7234cc7210d311be604e89328dcb03bc157464f88c6193a35ec7210df1155e1d785570d7a1c3c3724a4d92061bfa525c5d101e20aba524c435086218aa27ec4fd0c56070c2d782ac93cf279c0854a478abe18a2522c5d7134222e42fe4a438a6e12d2520c17502e616da51fc3290b4510862b386288837106c2d38420947b175c30046e78b9a0e44210465f8dce197a51dc5050bf927be2dd89ee946b16fc4094a2b945628d21c5c36f0715)) (q (ReplayFast.packedGroup 6 0x203c18484a784e61b4a0f6c7db10fe0eec1d881ed0a92236425384aa97730c1c1848b630c6123661dd83b10a92236427483e507ce21cc20c85b117712f0e3578239048a196a46cc5a5095713a41f283e3073612ac5dc41ed90fe0ee41dd88d9178607b248ec5e70c662d3a102c5d110e507b648e8bc510f6141404280830c16181c3fb8205101e0ae413e8bc7068a0ab415585d109da28a45e481ed0ce12f260fa829700be298a5e3c5cb169d0816412883b010a020c1f383e9053209cc18483430b46221c2f18b2f0dfe1c2c3808699118e24b4166834b040a267248ec3e307d213b448e4bc589c62d4a5e1c2e50fed2f065d787be977f18c45dec5c910e52eee4da88e1132d2ee649e886e976f1ad41bc4bb58e2e2ece47e8a56976313b443f4a3f87ce0fa451f4baf8ce2017c3be4bad883221ca0fec5cd03f92eae139883711bf237c2e94ba991fa174a4e2c9c514ad29865bd8335010d1c0e381857a8b3329844ce42a39116144c447429b8546166414d45df8b9e07342ef80fd05592e9e2cf859705392e962898a44917322e44d04ba38d5a0d2a36bc5d30dae26725d0c5950bfd20de18f883692270edc4894b9f8db223f454684a094c3153c53043cf8b220f3c2c54b8b89ce2e2a5cec30714311a1629081830d091c36140870c80eb01d43744a478bde291a5cdc527095d28de2018a369733147c5cbc44b0c092e562eb8b3f132e180428f844512292e4e5bd82ad02f608b41a24b9194ea0efc1de85f8926f171c26984cf0b56125c49b8b1703a1195602686550d752e3e15f82ae971b06340cf87148a7b26544e7452b8a7a14ac5494b8b8b6212b23b1c76309592e264c383810ec52e0622a861095b70da456d4b638be617bc2f8874296a70f941f484d2960f093c58348f78b9a23da2a8c5c50aa1015e0ce805695b70f7c56d4aaf8b622e023cec79d155d24c65b689309687137c5a1493f802224fa597c5bf0ba509e626e8b2e82d309e40b4404f84ba013a59ac4eb16c52a8e2e58b5293d717444f549f3891e27ca537c48f14dd288e29a8a2292ff14c44bf49f18ba227c2211c5d1084515162708b3485e72a8c17945318a621512543c52d150d1eee2f787ba90171254405485f8fb6217a3a1c8250e851c860248720872701241c9430b86960d4c185815b0cb92e1e0b881d2970b1a040ed4b83819e2ba60cc82968db72ce407b46038db6180a1fbc07700b203dc08441958702103a02bc4eb070a015c1fb84b4809f06540274adb88ca2b6a4e1c4eb138526b61c084eb1359297626f8ae88dc31b843928a5c92232db44884335850a070c19a82ac9703102c2068035015a0dd25bfc5b508312df624b81c109a124fe009893e8847100c077842296f70ac40a382ac96f314142c54b778be60ce431446df8dbe15e25bac3ff16e616d414b4b73831206641b94b71881e10341bb8443093e2dbe36d860496db011402382b084df07c404c826e96a7070c19f82ac9193144c4648b5296d707c401781f696d313ec2db493f850e24fa4ecc28713b1015e02b8385073d2d9e0e382b096cb146c4cb48f7872227ec47b841896c7015c5b0c19d03f10fde1e783f696bf144c5624b5d873e0f4c1c54b5b907a091c3ee4b238a262c8c5a94b598d161b0a5abc40d0816031c1b74b558aca18a25a9c51313392a062e18a810cb6119c30d4b518b82294a5a7c3e907ce189a5a6c05f03f12d2e14381cd05612d26082802d021100c6018838a968f0a1c1b8409983e202640fa4b458bae28224f8c28913e12d0e247819d03160dc426a484f86720c0a159c79f109d0aae15982aa923b18e448e4a9d8be2172454e4b41802e2d02057c405015e11025a0c015001a0f0c1478a74967f176428685fe9563121c5584b3b81c624a24fec9fd12912c5e2e38b3a8893112458b49b78b9e26da45cc8b9132d2cf636b84a0967715ac198862892ab0b044aa4b39821604ec0834b3780be0e8a472c4db11c92cd62ae849513f52cce13282c303e12cc62ae849509a12cbe24789d109e227ea4d1ca391652268a50fc4db143d2cb658785fe96570e445674b1f8e021c4c593870b118e2cac380871311fa180430285d90a4a2c7a595c44508962c4a594c5610b8e189c0a58628964f176428885fe964b1f4c290882a96471b6c4cb47d9849e14643ec4b218d1e236c15084bd01be0e3420f4a6b94d6186258fc6a70e2e2c5c5894b1d819a104a58dc5a7081d2c662228b178bb6180258ac6010bfe0f2c22286be96270d2c1a98ae10622056c48a4a0d925a2832588c24b02b60d4a587c59b093d2c362cd85fc96170c5c18c891496130ddc2084b058a122c12583c23d0fb22454582c5d90bfd2c0e016803303e9188e07589eb083616d431182ae96031074158823102960d12435c5c10a9e21aa57fc0d313fd2bf61ce8a0d86ee127a2efc2870b9e073415a40f3883e10640a480ad01e5145620d841f141a16d40a58a4a8a0f141c28a448d8a9e296430e85df091924be497849e95f7037c20d4af9892a16da57bc0d1081e00c40834af588aa1032579c5e10c2d26ae1c189aa95e305642404aef8a2e15ea36fc6df09712bb61e884b495d7063c0d183be95c70a5c4ff828305022b8a574c48f09a9191e323835295cf16d42064ae585761e02571c38906dd2b861898adf82a60d3256ec109020e) (q (ReplayFast.packedGroup 6 0xec443b87f70ea204cc41d80910586066c0f3877c876318f403d4133894e203c1d8887700f6144c425874d07b216fc59788bd0e161c04383859d0b3617642ed88c7125a1c4c33a849f026618141e3831106262c1c48a89cb06a50ec629585a500f617ec2b8809107760ec43fb819b078a151c4f043c58fee0b841e288248a570f14412852b00f62cbc38588c70fee1efc12386d68f7f26d41a589e9110d024604887be878b129c407807b165e1c04389870b118e1bfc34c85bf10961d341ec85dd04e60c2409888bd078a1802099c07b0a26129c407884b0e9a0f6459786ff0e161c0434788c7125a1c4c14f834b069a2cb43028133049e08f41e389148fb3091c28d8ac4878b0b3c1a5842d0fb10ee6463834c84d71a9c47e8b2e81231fdc04887db00f621fc41d824d094e203c2df85d30e16231c1dc83bb07620d2c18488d8812301ec43f883b049a09ac253880f0b7e174c38386750e021c4c38588c710961d341ec851b069618142bf8353160a17fc1888313078a02442ed891490ff1fdc135807b094e203c2df85d30e021c4c16c82ed104a1f6c1f4c5dd07d11d0e1bb84a48ce3146422886048c7b144c45c43e98a3617fa135c26b1076220c17887f684d709ac29543e387ce0fa42f385cb0c6109ae44187f7010a09ac44343518dfe174a135c3150b7e01ec12683b907760ec417e82b302b20d420fec38103db0fec069840e810b21cc2e4808483d7110c51e41d1832206941ff837281f705c40e8407b80f61df2041c27d05760a5a03dc74311060fa41f1808310fe07f42c683e507ce07b431e87db00f620ec13287bf010a1694439867113f6106c43780fb171221dc2908a2c810b0f941f38a1480f7021403d834703d609aa31ec87f03fa020c1f183e90b1a16243a183e507ce098431e8bbd142b21cc477886e93d30f9c1d883e91771279607182b08e8707f4041887f07c60fa42c685890c7218cc3a1497f8366077a3a1c887107608dc1dc808500f60eec1d8897f0e860ba45d7826a92ff0f941f3830f06961a8c34788730efa106c0f680df131a203a48ec5d113c921ee2d2817a90af0c2453e41fd83fa1fda2c2c85709b107f60fe887f07720eec1f383b107d216144438bb10f7e21ec2e5897f0c620c1c4f485d30e16231c48e49e98b7a2c7a4bfc3e507ce16b45d6487b83fa203c597870b118e16145d887bf07720eec1d8887b123b0d341a58159047e0acc17c87da90f7221c1f383b107d20c1c1848b63177d20de0ad86488daf0b843ed46d3918e0d2a2c2c1fd10fe0f941f385bb0ba61bfc34788730efa106c27084ed03da037c43d87bf101e0c54298c1b5053514ae253880e83fb21fc0fe84ed0f7d0816139883683fb21fc41d84a707760ee41d881fd0e860b643fb41fd901e16fc2e986ff0d1e075c1f283e707d209cc0fe88870c6e168c50a85c7169e0c1c51f41fd84e616fc2e986ff0d1e0f941f383e9063e2eac4c689cf035a037c43981fd10f507b61f286d2810721fc0f684e703da020c43f8877040a20ec29587db03061612295c87f03da14141dc85310a5613844f4887a8b0b21dc28283e507760ec41f48203047e15242c285d30dae1c2c380887b0d0224b40ed8a67035a120c26c85cf149d16162dc85bb123a221a102c87710fe07b42c280830a0a0ee41dd8a2912fe2d4c58f8205110e16ec0c186d696a7293c43b4b1f89c221ea527c4e1145b203c2df81830dae21ea514c4a7101e16fc2e9887f0a0a020c0f6858511060eec1d88549094e28b45144a3f853a16ac0d684d8945b07b4270887e94531c0438986ff0d1e075c3fb8a15110e175c1dc83bb076217f422782f9056528564078a3f145a09cc41244a787ca2852102c3e707d2129a0f6c08310fe0eec1d881ed040a28a431c854905da1fda514c8770a0a0f8c1f48591046e09843ed8183149e28a443d4a4f90ee1f6c0c181d707ca0fa449b8b53110e06b42dd81db0c96174a514c877144b16f436b4a158efa1b4e4378acf10e5081604181ed03ae141443f83e5077202141f383e9040a14c429586d3110e27a443d8a1516a6171c2d585b1092e18c40e882a9149d27a63fb83b907760ec44e285dd11b30b843a146d38a0a21fc1dc808303da081429888b90a551ae62dd88bc8957184c31e4205907621dc0eb8505010a01ec1dd83b10fb615241358183047e28a431988870b761b5c2e9887b0e162d4c34089e883db020c282887f07ca0ee41f48537150e1f6c44181ed107608fc10288870bae2eec4e2880f10f6173c5124205847e212c3a683e507b2287c43d89c514ae081458f880e83db07b425588870c6e28fc41285dd117912ae0f685d7117908161dc83bb07ce0ec41f485dd0bae1d0c3218886810721fc04187bf04be0f8c1f4820503c5129e19785a2840b21fc2c28bc0814f029c150408381061efa0f6c3e50b7616f44438a1f10f5020e43f80830b0a2eba0f5c05f0ce107a6122891483cf034c571408390fe0f8c1f48083107609940f1c4ed0b21020e43f81ed010621dc2748a2903d219c2041c1e307760ec424e854901061fda0f1c1eb03ce28a2041c4ed145208dc0f18205123a020c1f2808507d216cc13e8281099e0752041c8870b760d1c0d6808501060a5c1728825068a0c3c253880f037e0abc05686b901b221ba102c237035a16e41728825040a) (ReplayFast.packedGroup 6 0x1ffc3fd85cf01d61fe41c8890a828b07ac206413387f62f84099840c8207051408187ef01a620f20a2c103028a20fc0e4c5d101d614546058c13020d05d6605883e820705d40e481450206034c06887fb0ba203ac1fd8bff16020aba081c17503922fd408187fb0f8620a42e983370e160be44638a7b0fbd2fd60ba81c902061fec17e87a310520c3c5f9ca7d176b2ecc353417583922fcc0668145096e30740ba8337976a305a0bac2850ba203ac1fd8091055e2fd420e8175066e11cc2fb85b6983b07245f980d3018603440a287fb183717b414285d101d60fec0488b6d14ea05d447f4c11890a19b25f9c145050a302c5f987c3050a302c60882e305c21e8c60cc7df182e056438e88c717d9305e44d8c15968a1e8a608c28518161fea5f9c145050a302c3e18145050a302c52b870b118e0bac5f941c99822072441387f9061e032c2e988cb17d507260e4814511120a142e880eb055e0c1c44885d715bb300c2e941c9896e051444482850ba203ac5b68bf501220abc009800b03920cdc043804305ca2b72608c1450ff209f46084c1380aa2782608c889181717440758097820e041404b877c828b0aec0a287ee8c9f139c5c441458576051460580fd0ff21fb406685e3061e1e443fd8a7d0ba20fec351864f0839302e15d87f90ff6040e07585d112160fec20e840d081e10c41cc8473027e040a0a2c2bb0ff2051407e80cd01a2030c3c886fd1816200c52b87010e262d12605c1590ff617b414285d107f6302c2db4c0f919a295a0a2c2bb028a303607587fa828b0aec3fc8285028a200c52b86ff11b6240c3fd85d112160fec1c6841d08c6286418382b5035a12f424281950ff9051615d87f9050a17b43fd85d1028a242c1fd85b700921074206840f086211641c1836f09322302605c175056a302652b83071199301e45d8b4497e70ba45f94c0589ce2b2a099c1330f41300e37f870b1206231c30d8c0188ee0d325ffc5b513c227aa5d7c18703de095412e808680d704f45d7834480af0e1403580570fee2cd25fec18903321cc25fdc18903321bea5fcc0c1019e1cc239fc3730e7d2fde02c815f020118562cd86150975297e52f8ad097eb0a140488a5f055d2e1e1158b8697e71e8c5b5c7df02b22fb2021c04316d52fc62a08a9895d3125c574837497df11245938bed0d86053c0aa864897db08fc1a94beb869a05643d04be98e021c4c44d87df129222525f3c70b0e02231c3898a3d0f9620c453d87e697c70c6456f4b4b819a2f8a332c5cf16951906320866497cb02fc06486fa97c702fc0648730828b0a2420180ef028a02e25f0c5e915f12ee624b8bb897bf00bc01b839e92e7035c4b94bdd818e036453a4965858203ac567805f1252041c06889e112ca1bd25e8cbd10c5528a60758acf15ee0dc24e1c1c7138628a25edcb2b0f812f6622c8bc7801a005c5e34bd78bde17c400b4b038a5e12ca52ec2c1038e2c0c52e89e105612f5616081c7055528e61fa8a3897a7039c4ac4b418be22d02210c5ef08412f462378086979f09a42c943898712068e0d184b2979b058c0ae8086864f03ac1934bcb8be211ac3134bc981ca041a5e3c0150e1d2f16188823d0695235e0ac88d710dd2f060068015002e1b8a5dfc457070d22d63fb88b4963b117458e4bbd8b1202842c5401b803601325ddc5f1070d2ee60e684d49497021c3178a4a97632db4317879e92c306fc4b0406b833a01ac01c4baf80f205925d6cb6d0c5e0ab415781cf01ce021a5b1c05b16c52dae02d808696c7057c0854ac3958617fa5a9c8490b862022581c0530582071c15582b1149e2c0c37c8100969f014c5a481070df200cc0f74b4789de2aca5a0c46b0c552c7e26c872109a12a262b3849509b129a629684b294c316f444b4a4f8b66071c26a8b6b13c128fe2f7879a945b137c24789bb0b6e28a60e389e114b9285609983d894130e1c25849e9880616da4f0c289168d277e0068015002e1bea4e5c00d034d0e1e1c48387136f0f0c4dac015002e0dba4d8c4930b6d24de31b83910ac2138449b49a587ea28aa38fc2850e3d25e64bc888c93471584270858892f322244478391143d259e1c1841292c717cc14285b6929f21142948a88926318cc54548d98a720fc42c44887808a012420f48838b2a27e243fc045008e0aaa43bc56109a121ce22c886690df1654504484b87f622ca03dc07b14c1095e03d8256907701ec5a0482580f6268a28ac07b0a29203e03d89b68fef01ec4d8400d80f6003200ac07b0029005e03d8016865701ec19546f980f61be2317c07b0c5d1f6e03d89788f7f01ec4b3479f80f6258a3bec07b12611d4603d89a48e6f01ec39b408780f6021a3a6c48f0a6e261a0a2c14508391b5e028837f07e60e9233bcb43139918f62058035081914ae04d80a103ed129e21c85b687cf165c28b8a6687cb012449a43e38702104a1ecc8910f56116c22b8a928267117422a84590565024614282b080f721bc03d83e507ce21cc47785c91342221a03dc7f7012201ea042c247078901ee042888300f60b94412407b80f620ec042888305f61f6c123870b118e04cc0ac82fd0f3d0f16184834a82670214441894f069e04cc40743bb82b20d4a1d8c67714d1079e2e8828513bd04ce183830f07c6221a048c7f7010a0bc4441408581220214443409190de)))) (q (q (ReplayFast.packedGroup 6 0x14c083446788ce20f418a88890ff20bf417287a1104e178c53e8c030d46240c30d84630a2a295c446453d84d629f2298c2c70182039402f8106866b0c542ce861c800b001419a85310f2e301c4234531800a20fc00287b7008e20243f78531063e0b9440f4531808e20242e986ff0d1e240c172881f0bc609cc4c6861b139e037c23186e710850dae49c8842866b001429e8335107e211c06683fb0a6105163898144866b25d441f413390ca175c1b54005808e001409988130cce226a099c133062a00143fd85d30e16231c17e8a7d0f4504ce33980058a7a011c1fd8133000a1ecc3e587b1062a034c2068443147a18543888a570d1e240c14d87c6800b04cc29e804707f61a4c18a80050b0a047c19a88031152034c2e6840d081e244c1e88a9308620e4420c433582b2113c19a45858b0a1ca43d58615133d1ca62e980d307f6103422182e305f22f9a14dc94d07220a6a2c2c005062a200c2c287fe8e4f033434ac3fb03291a4e1fd881b0fd6034c298c40d088622ec51e41338a7a011c09987b30f620c541fd80d3081a115422c8a71081e25d43c68bf30f8e17345f0828305020e0c3654133808e14f43498315000a20dc4ba8791133e1e9c06986ff0b9a04cc347890304fe14c443987948d2725d43f5879302b2174c38588c717da0bec3e84673808e204a30ac5d7062a300a2cec6150ce616744e746738a9e296430a89010aa1187e294874e8c2b1a4c39286950ce606d430a8a588c3b0c542a7861d0e521c9c34b86730c3d14f629e883c91f306d425f8663071a2bea466c1b514a121fe569829c8a7b14f42338315106f05643f9c8cd0ba514f63d088890a7a1f0237cc037074114f63fc8467062a14f417e88910b0b174c37f89030b0a2862334c8910ccf175c18a8adc8b0b118c28ac9030d1e145229ec005111914c613885b514420a7a026c01f009914561c886e70537037c14d44f18322069437a422384460a72002c00514ad0a6e2e6829b053e06b42ce89950c32118c2a5858488cf011c40843e58b522dfa19bc153106d0cd64718a3c807b00f401f829a83d7166c59e410389aa133c0b584f081671a3c481853c800b0c5438586810dfe240c46d868f036a273c2988551174e12f413b8995007a0f842aa836908ce03843338669000a197c125801e808f02cc0238103057609f40e4c0d318162272081c047100902ce023889280d709f4160805f00ae0242023c10300be011c13e81030582015c035809181a6041c14b8b83008a06245b9836f081d01ae04881030582011c02b8889058203ac0e48515127607aa02bc0c101c6041a023c1030582011c02b833500d60cdc44b406b80ae0cd41c981030582222444d80cd00be02cc2eb8aa5020e2ce444a804500d6226428988bc866b040c16085d101d6072428a893b00be1fe40f3c92901a20dc202bc057020620fc16085d101d6017c49d81e71079015e19a80568773071c2e784df1686255219ac1030582011e2e780470ff6071c2e782c101d614544f88bd512762d3c1b8406b80be13b43fb89a900d5015e02b85d10ff5070e02f80b3870213ac1d040918ba2222202bc0570ff501fe2768a9080d7245c49a405782060b0403f80eb00be042403581ad00ae24ec0f38515071a223424285d311f212f2035c09100d60aaa03fc10300be015c1608047154a01fc44480cd08ba2c745b18b39021610343f9896d07060dec043814d0b6a0ff453a81c3066a1e7c00b8b93060e08b411a817d0a06141458e8377094a0ee436e405782060b04023805701660e4c44a805f058213ac4b083a307420e1449a8acd01c6042404f877c8167017c16080eb039224ec059888b03cf03ac1fd8929145102ce160805f01d6042402381e700d61be40598b351252306a0f3c2c100be03ac08482af055616d45ff81c3083a270459a40b389d60b0402f80eb02120a142f681e70efa1be404f8b3503f20e9406e84a9016616da02bc1030582011c02f8aa500ae225403fc2c101d6072428a893b01920dc202bc2c100be2a942758961126a0f9406483931672015a023c045008e01f403f887f01220d12552c0e3017e041a1f2c1c90a2a032405f83e485d30ba43e74a9187ea0e8a439c5e31521199612688f08a2b03ac28a41fb88aa21ca0f5c0cf06e1040e0f5810310862a94332417b83f605ea552cb2b107d19960f5883c8bbf0fec3e141eb83d6040c2ef82bb0182033c069888d1112173c07585150cca0dc22efc1eb0bbe174c5808791019a1fe247fcbf50ffd177e3fd81eb0206174407587f9019a0344061890b07f62ffc1b8841d08c623fc2ef8aa5133e29f435189030c36178c3f64aa58e161e444638a7c8bbf0c1c18785df105923fe47f84970ffd07ae0f587c303d6040c5ed87c683d7174c3858701118e1c4c0f5827d0576302c552889b182a226c13e87010e2628f4221888908260a5c20682f9006e169c1ff8be916da064439f4aa585fa1e8c17d8b6a83d71c2c46381eb154a29f418787ec954b1e443fd81eb0206304c3fc86ff1206174407583fb083a118c59588a9154a20b2609c9750ff107ae14281eb05760b946058c1305c60b8460c899e98270a1415d8c0b05ca1c043898c171825307617087e6982f047c60b4c13850a0aec60582e30f4507ae08181ea97eb2cac3fd4b018e021c4c5a2880283d7) (ReplayFast.packedGroup 6 0x12a45b383ff122100de06b827d025a0a5c01b82f90b962db405c80f50a6206a207ac37b0b9609f40968b6d01ae0a5c0098be702d628041a0862f05620fec5b180f49223104451f8bbb0b6d1d9e0c8837283d707ac45e412d8172035c4b88ae4817302e41fd8ae504fa02e42d683ff07f604bc06b82970b962db40968a75005e042c3c0412d8b962db45f3816b0c5e2d8c48840b98b9609f406b80b9147e294a05cc0d704fa172c22b845b01722be400a8b59001a0f0c00b836f0ea902e622e80d704fa110c22b845b05c60be4097840f0ece02e414b82bb025a1c5c47e85d30b7a1e12096c6010c0a177459240b981ae103c09682f908b6115c22e85cb05de09f41488a01006e2db405c836f035200544118aa30bde03bc04385b7072613fc03f8bf28ecf172c13e8767152617bc2db849917ea0a5c3c48b671803038c0824bf585761e225f9c63f17e313ec3134a0197ae28025f4c9bd032206941b840b980fa02e41b7436b86d6210257cc5ef15f113fe2388439078213fa5f3c16b02da0ab25dfcbcd00092ece13e82b7055901d61f080750ab12e7e18882390695294e2078bbf08191b9614486e49263026452981f091c30c2450588e114f90e1e1c38b9e8d231afc2ed8b148d1b179c49842078bba1a44347868d0e261a8c10346cf97661b3a5edc40108d610725aac0870fb62d525e5c513159123161fa88c4978714e41594b858de2265227fc49b0b6d08be27f822f0ad92d661e1801510fd24660c181da8e931cf43fa87488eaf21c43ab48559822060c5c286dc887710ec48c475790aa1d5c48a47498fe22452129c67304a61d245ac4ba38b76091c5d14bb981c61cc24adc2c709da256a5d8c7ff07221fea2f0c5bb0c260d1c2f0495b80be256a4dbc27d0576247204dc63d08160dec4db402d87020e841cd809b00c200bc0168aca975f16c424b8b56975b1e3417c87ae85cf2eb43c882e70f9d2eb617182e10f1d2d7e2d685e90bd62d7a5a3c997147a0f2c2138b4697571114288c5250a221b0a5d3c5f50f352e4e0c18b92973f14d425645f78bee0e1a5cdc48b09712e4e11f864696af18f45ab4b0b8a3e2c2a4fec52113f92e0e2488b9a96ff0e042758667927a199c565496781a2259a5b5c24b14d12d9e01b836e96bf0e1c2054b4f81a20062076c5c101d92cd606c80c70e1d044e1e581129647033c0d282968e2b066438a4b1d808200fc25e46798cf21baa580c2b910e5140615c85cf16cd05e62808179093521fe006801714e9154e481868f0aa606c443f49d3838e173c16085ab0b5e274c58f48f98b8a23e24c6c2c713191666121859895f7144c5cf4a5d8b9e297203dc28500f50cd62e08334919b17144664acd8b962b32499c4e512652bd60c78bf0864f1744193498d8b4a2632391cb6d0e452bbe2e18baa95630db45584ae98b662ba256ec007169d28b62e78a2c94530fec5144a5d89be297203dcb6d00f5188e2e8862295a700445d74acd85822ec2562c5cf1759293e2d48a4e92cb17444b240b9851202e203fc05d00fd015e15d8056957b0b1c5c149c38b52270a193c2bf064d258e2e589628e9b136c3a64aaf808a2aba394c5d10e512a962e48bca8e3f172c38f44218b8e1082544c5c715112a462e78bb881f708ac07d4a7180b207ba174c2e505d103c602280f1010d29a60aa835294a709540434a5190661dba127c5d113a508f62a1852f1181059e27b849a81db153c28985d7132e2c8c4aa8abd0e22093c11e83db11b6240c5298619007e059c18a80ec87630d9c1b6849e837300ec01f81de822f121455f40ed876206e205cc0ed022e02e2510c1bf03e1216e2e6885a93eb03a40844995848e2bba4c6c5ab092e2e0c53a49818a0a267238ac1890e2925b61c689d692c30da41b684b892ab153c5af49138a9e2b122ccc1830a2e1662480c7b505c61e32443c48514cd21ce2e789f490cb219441882fb0fa521961728c1c90671dcc170876c905306444c04729880603bc20e472396f61fdc0f746c185061b02344c18903321c3a110c221097519ce34482528bc300143bf45858bc2119430d404795c22f0c5894005800a161440280d3008e110c3394047800a011c4588585100a034c34988a50ba61c0438986010c0a1774290870d90660b843f446938d2a22720f4cae1164e07a4589467392e22272023c005100a011c334c8930cd22272023c00510922014023881d0f9a0bf43d6815905f61fa41358bec83a30e044de81d1081d199e06888e68b0b00144494145828a1c8a233c28301820a5a14dc49114d1001600284670b0a0a6c334883e8b0b0a6c3f743e587fa2bd214dc467000a011c14d866707ca204c44d8315058e034c2c2805f124628f402284430a632dd420643e581a60fec207840d0c3a0f440978461086214c4048828107ca26ac1b84667808e0a6c40186670fd5167629088bc85370a6c23380d3000a0b1c1728669008e167418a805f1246042c06f814d069a1a8c347898d105119a606983fb081e14c404885a90502221c4d5836e81230b1c02f80908c3b0b1c069861580be042a2cec813058e0fec02f89231356039438680908537011c23387eb062a16743c88159069a1fec35186a707f61a3c48188fd0536295c3ff459d88ce25d43fd4467808e119c408866910791616388871d1206231c6008a188a2b)) (q (ReplayFast.packedGroup 6 0x202c090473b9426048239bc9bd0241173e4e681208b9b274409045c7929a04820e5c1cb0241073e0e78120838b071409044cd899a04820e0c1c1024107360e6812087230e4409045638ac604822b5c56b0241159e2b381208abb157409044c7898e048224bc4970241071e0e38120898b1314090456d8b8e04822b0c5cd0241139625b873689c7138c09044df89be0482270c4e5024113762e7812089b7137409044d989c204820e9c4b703a5135625b856c83ab12dc0ea44d389b20482268c4d30241133e26881208997135409044c9899e0482261c56102411306265812089371304090449589920482247c4c30241106e25b88ce872712dc24d407d892a0482024c48f0241011625b83928023136c090400f83421244581400780fa01240088007008a003c42e870f0eb2242c20d85c908e610c44b880d30e7521760088007001e1cc2002c5bb000919e633c855a909f017c075862d116e2f32421c52d135920b6204810a902f144c3f147ff88f211fc56447e3917618123e3c05f059207e23d3c5c90f7e2f42090c1210ffd199e0298b6082f30e043334121824205e417288a88f0b1c04389870b118e28fa0bcc179105a1f8a0bcc179114e213c4218121048e29c43d341798f0a205c41687e3109e210c09082c70f8e08fc0bc4817909e210c090827f102e20b43f1823f0f8e1e1444680d3052e2d4c44b805f01ca248a416c2e10241205e090881705c21f8a40bc12102f305e43d3c2e30f4d05e64278843089e05643c28ac90a0a148444f888d09ce05e229ec63312a505e60698b888243213c4218179102e20b409088a906121e1444b888d12ea14f43d3484d850624aa2a9c51b10990c861908552909f0bc4454878505da1f8c16c882d02f2205c446889701a60fec2078381113e1d7e2df85dd0b391d1e2e4862882f305e444b4743856e038c060805f116e2f3408041798f0a05e415b827d111a1bd60698c0a89ff148459644f18a0a1d0a0bcc1790c26278a0bcc843115621740bc867f0f0a223413e82bb05fa1e9c0ac85cb01a60a5c17d87e309fe1f1c52f84f1113e2e4c02589f7112d13fe15d827d01a60a5c2e5875f159a25945ba897d031201dc2db84ff17e2126a0bcc78502f21e9c01b888c82f322a42e588430e8e1f1c37a817911191bd642188a90b961d1c3e3811f04fa2b3402c80770576172c55e84670dea2764298884e8e8f0aec13e81d70e8e297c278887890bb172c421888d006e1e9c48287c712c621744548747034a06443c28a5f0de92176482863310ba1e124b1c96305761e124b1c27d12c52416446827d057224140bc896396d20a5a0bcc2b9006e066c0c9818903321bd41ff83030e3e258c05a817905ad241615c888d0ebe2da45ba890496d3034c3c24a5f857609f400980e314be0aba5a9cabd03121bd2538c44f02b20d4c56486a50a361c4c3f18a0b05c220b242ec7c71086229c31f87ff04fa0aec42e817d10f30a5c069888c90bb0bf43d3815905760934323888d0096225c0758922885b0b0414381bf14e22b32167c2c101c60a245fb8acc824321e442e8113965e02ae2ee830904e616fc37f870b0e021a3c34c88c70e260a7c1678131069a22f430080ab085a0484089447b86121774300847b069923b616788ed0bfd278e4f180050f0929862e9847d8e0e19d438087130a36181423e857e93b718045d585fe92a31c4c496818306811d1e44f89db0e8e1f8c2908183174225444e449db8e3a1c5c46388fd0ba62cbc53088170ffe05641a68307136e1e123a3ca0b105a0b843ff472783062fb4352892d0e260d021bdc83d0fde035c0eb87470e4e1dd441f884107f61034207845706f60ddc4da89db108616f417c812d12d1276e1c889db10162d4a393c7750e4e20fa48dc05f09ca07d21bdc3fb01a6103c1cb8acf16a60fec069840f06f60e5c4d587470b9223bc583846b0e0a26d45eb83fb1356034c2078397160e0dbc140891a83cf017c16085d101d62b3c49d81e7020d293e2718a4f10e52c1e20180e5083d2c1619789b68c07113c5a341399822148430140e185420a7409c80e08d2f1a5c3c24ad98bde2da43144a6980522eda51fcbc50ce229a41898a3e94d32c142248671122a2c1c53440f981f202b456c4b9b8b6a2d624dac38306f626d24ddcb7f09d6070c4dd818b06e112662d8849901350f0e1e18017001a00541b7837308150f262d38b588423148c10883c9094917de17187968beb17d42fb4b6d87f62dc25a9cb5300092d1e28d8604964b176428685fc96170fd42c84ae5861e1cb2569c5f50b6d1cb62eb85bb0dfe1c2c3808903118e1c4c50c86190696265c2ba8b468d3b17341fd85b705022d5a34bc76f0efe184c39687810b9a0fec1c8894d11de0524239843908622d5c5d782810b6d05ee139869d0d2e0a7416681ad02f529d622a8bd894a70b8c3b4454d8a9a2e6a51fc44906960d340a78b0692fb09f415c897c85a70b4c11681fe9403145c512491192221fba48cc4e310ef171c43b491181a61dd21f3c6d911fa0f9c2e94767876a0f042a446db84862462298c1bf15a512a62dd85d30e021c4c38588c70bae2dac2248b0b11790d0629089c885631b6c083412d90821f540c187b681730c24553403781ae02e401b841281eb06943b340378b9609f40968b6d01ae0a5c05c80370322) (q (ReplayFast.packedGroup 6 0x1976037865c8ebb01bc3ae432580de0c92086c06f0219129e1ef85eb0bd21d3c25388968eaf0bc4364c3df0ff11b1e0b581d28d43288c44746098012004c0d3454d838e23ea25cc32b171d129e1ef85eb0bd214fc3a7426d810209b221bc3df10790df621b85ab0a7e0df4259443787be17ac2f4874e87c3064406383b2800b219c00a8017001a001206dc11f01b50f7e3048b5e87b7005c4e543ad886e129a1d5c43d087e16da1d3c46900de1b2436386b30d5e0e3c2a6406f80de21b20f6c1ad152d03fe15c827d031206fc4ec8b7b0656095c02e81ee81f303fc07c829680e709f426f819b1472071c1aa81f080e3066c233406f875a0eac1d3807300e201bc0f685bd0b7e1d5c5df880c83db21c40f687f507b61dea1eec7bd14b50f6e1bb83dd0b62120c350887501a610341ed84b910f90f6e1ef88810a2624bc1ed43dd8d4221d41ef8881075a0eac1d3807300e201bc0f6883910fa144c48383dd0fea22143ab838307c215b454e83fb14ca26d241cc3ad00de01cc03883a707561d5c1fd81ed0ef61a8443a87f501a6103425cc7bd06a212e23dec5610722151451889b483db07b43fa46a18fea0e040f6c3ad07560e9c039807100de1d5c0f6877a87c30a0c14086a087b70f7c44083e107b6144c2bc44b9890a12e236fc431086e102a367c4db0092261a1eec3df11020f841ee83db0a261b7a2bec39108310f7e438857d0fea0eb41d583a700e601c403783df07b61ef4436877b12ea034c3ce897102b2110c36784808f7b1fd417888388afb1fd45d78839075a0eac1d3807300e201bc1f083db17762edc26c84e110fa1ef42be86f111fa2cbc406875710da2efe50f877a977715844384bb790e22edc436861307220fec20f88ef02921dec06983e508e52ede43688850ef6034c1f2887107220fec3ac89b5081d2ebe17887f48ce3144c33848ed8bba23b22cec5d70b390c862e18320870f0ed41c34b8989da2e22003c2bf000d2bae03c8aea95db0f54576457d849a15f25d5c52d130d2e4e29f8896972315841c884ca920f0f7c1f083db0bae241a36fc4850dbd0d4646d83509713099450b4b5b89ce27dc4c344b987ba0f8425c4aef96b6223a4d1c3f1134527de1c088e690171b64405425d836a2bba12ac25d04aa021a4c0c8c5130227da5c3c561072203ca5bfc0e30e3d2d362768b4c93cb0a244f24b7d84fa0ae414b4b778be216da5bac27d056e0a5a5b9c4e71279246624b81c112312a562b681cd152929a6140818905860a5a338c5d3117a1c042cd892d0e26127c250867114d21d7251bc4eb13a904662e485f108d6100454e862b146e110413f8118904b1d4441248b58582017c45a4a4f838e0af41328a1b0656293a5b4c2250ab12d9e2f78746879b0f441e683a4958b0e0402f8ac50386062c0ce8045126a0fec5b0c0c3081d2d5e2498374942f0b2450b4b558ada130c3144b53860e26da5a5ca6d018e07425a4c391160d12de2e584b6968714cc4554b23857609f45914b318986189a596c08516570f9c3534b298bd201f42ae85028cef13740e389d107fe19da507c639141d2c7e24b84dd050e16da3edc5cb16ed089e31486270b162ef40a587db044e18bc1a14b1781ce0aaa526ca4d0ba528ce0e6885d14660ab2581c0d312e12c0626e82b495f30fec2b085b6909f116422a8a84800f001c42747a7800e1e9a0bcc00702f11d0e003874295d7001c5df40f5800e03d2090c007024126d600389b495d3001c5b349bb800e26ea571c00716a924c6003893090ff001c43f4a5b800e296a562c00716fd2aee0038b56931b001c4c641d1800e0742555c00716e91cfe003873e945b001c5164a4b800e292a554c007179922d600388b4937b001c4de4aa1800e2f7212bc00704ad2a460038b909513001c5b94825800e2092538c00715d5203e003880e8fef001c3fb4a6f800e2b8a146c00705190dbe003836e86eb001c1ba43bd800e0ef249ac00712690efe00383be86e7001c1b943b3800e0eca195c007065518be003862e8fb7001c3ed47bf800e1efa3cfc0070f3d1d4600387509383001c4e048e7800e239a272c00709c9021e003808694bf2ffc07582bf16911bce00383bf0de628545a5873e800b1c3c1a3861300091a76121857a896f12dc52f422f896e08ba090c69d0241246e48d8120949f293c0904a6d97d2048248cc91902410dae25b836a94cb2be4090487790ee048252ec4b714c9296e5d7812090b7216c0904a3f96fa04824e9c9d30241059e25b8166931b263409045018a02048251ccb01024121ce439812083a307440904a2d95d204821dcc3b90241040e0818120943f2cac0904a1397c204824fdcac5024123ee47d81209387270c09049f79472048245ac8b5024127ce5ea81208843108409049a3934604824f1ca89024127465168120926f24dc09049cd95220482499c933024126f652e812093072c7c0904965896e2e1a373c6e7024119de33b81208e9b1d3409049639306048247bc8f7024125765a18120929b2c5c09048e591ca0482412c825024124ae4fd8120920b296c09048cf92ba048213cc279024115162a28120916f2cc409048ab93e60482454cb290241229e50f8120901f203c090489f9576048244bca6f02412236550812090f32aac090485d95520482405ca6d02411eee3dd81208eb3) (ReplayFast.packedGroup 6 0x233a032c77f00ca078436487dd064a0f7c41e85e11126130c2b6888b0a42136424387c1030608fc4a8849d0e021c5c5d085d2890f07841ef86c900ca0c9441e85e1112615b446b85fb111224cc2a283d30a910f7e3bf86c90fba0c94445852107be204416c8a8d104d0f7e162832503c2019444586c90fba09f4407826902c6295444985bb0b390c96448832507be19fa192c891064a224c1efc5e1045d0c9644881e100ca15b434882f1111211ac30f88d683c31dfc03281e107ea0f7c13e84870f820c94566889287bf0f7c24387c087bf2044032888b09da0b1c02f832511260f7c41e8b2f0e16231c2ad82370fee096425283bb03ea1e840ea80cb05020a5a2adc05f09da2d3448b81f702fa0754512856516f10f7e192889300be0b1c03284ed03c2222c36487dd04ca2e2447d89170bf607542b283de864b0194276888b090a1b243ee85e1107a099447d87c702fa27f20f0c06503c2224c2f0883d058a0c943e084ed00be09945c487c7122e16445fe89910e860752192c5e1107a222c24286c90fba060c17889fd112107860f0808100ee156c3e08325102209f415d8bd2864b222c36487dd036a162441e87bf15520c9442a8237058a0d922c4c183047e295c32589c68ab70784040888b090a16f403284ed058e017c25281f5035a13f440881d5165e002c37f88db097612f42a5838d16ba162227ec27d17a5129602f82c717fa030459c41e1911612142de8065090e1f0427682c700be1fdc0f0859103ee07e4043854b035a05f446e898089131ab45f64325912208bc36487dd0b7a0c92243c6c90fba222c2de832111220bc441e8325847e174c442870a8643060c48a422f85e220f20f0c4ed1325019e2768265145501964478065104e019c408875310a20b9417182d911221e843c2883c82ab02d4087c67b0486060c28b8b2f07ce1c2c38086f10d0224b42bf857b03c2087455a84a507da00842ad83790d6e1ba205ac2430306145c4d083e70dfe1c2c38086f10e4a0c84340892d0afe078453384a507da0fbc010859b06f21a6c41c406785320194413888f11161b243ee875305ca0b8c16c88910f4220f457780670f82241c15c827f111e28e44aa88930fb6172c38f84fd045e0b5c05a843a80cf145c4a887270bc21a94377814f02aa214c2bd822506490196447888b0d921f7428b88750306090c4ed881100ca20f45128a0907ce137444986a70e2e1bc442983e90af60c1c448854b0cfe18a2032c9db1022090c28b875310a20bbc17887a1112217743428abf00ce01942cf84870912043c47683070221276e28b8b2d151a276a43ac88f0d921f7443a88110b7e2bec2e941bd80be06f408380e517fa0a5a0dec2950182033c3988b1302120d7c0de8aa8962703a407c825706c92bee3858701118e1c4c04283e913b723ec41e48758f8222242e882b904fa1dfc0758c0b12762fe2088c9db0efd043e087811110e92a362ee8a8a94130c3c5d149db936e22224d1cb2b17d91b2650482ed107a0be436448d7898613644d182270be217bc3a746c9951a276c28282e1104e1e8457282a309b21b24261858b0f3e08dc46b4ae583422232364c85111262b943644adf8ac6130c1a24ad183260ae40e384e304be07c2558c565010d2a5e1868ade951b16f4170882705f223c2216c42d0efd2a2e2df88bc950326dc3bf4a658bf628224edc9db14112936250899d09061a82504c2fb112127be2d98283050228dc39849db93b60b8441385dd0bfe1c5c47e871d118e2cbc40888890efe26dc183827d0efe0aec60580cb17d5276e176883c939715841c88a30930f178441e45fd8a262bec38b85fd0b2a166c59e85d28f0b1e14597492f800a2a2a30fc5390c3d22ee2dd88ba920f0ce42f0889286fb13741be41eb8b7e07ac597480b90a209fc13e88270226204224ec67d10150f7e1fa83f10406127444884ed0f8e162c0be854907be12144fe8893120e222248ac5211449241e55287bf16ce1d3a47dc2f1112123c63cf87a091d702ac2e9479f9176282a216c5cb085a0b040fc805300b21cc431782890f3d230e29385350e9d153626e854c912f293452c4885918e0eec17e87a089532cfc25443199112152c49543178bae1c2c380872d118e1c4c18b83191622192443e432b80b60cac48e41398bba04e2373c6e70ba5220603680a28dcf1e2c4f78805113a09f415d891d13de03ac2de89dd0dce10040a584728eaf2e0c50446c99342224a350c27d09ba16da348c56d166117b62b083fb0af9109e1bc86b50d7d04d650c834b069a109c09a824b0ef5048652d812088fb11f41a944a792e223ac15844378d4e23f4352892d151a128a1efc54511110df60718ad0800b1d5c21b85e90bd619fc3ab800506fa0f7c2f685ab0d22129c36481a1104e1f7411f88f10d411a463fc819b0f8101be0378690822701bc089467180de19c243ec06f13b51e160378784815701bc055450780de141a254c06f09511446037851090eb01bc461425380de094a339c06f0ce5011e037804683d301bc0f4487180de2fba436c06f15610cde0378336861701bc185486780de2e5241cc06f15011236037848c901b01bc58a47f580de2c4a3bdc06f12290ebe03783ae8d5f01bc35746c380de1b0a324c06f0c91197e037865e8cb701bc32d465980de196235fc06f0d7d))))) (q (q (q (ReplayFast.packedGroup 6 0xb0404a824f038e013c01c814d060e303c00940958072002407582c1054e2b745ff404f801203ac160805f021100e600480eb13e60b0415581ad123a16d401c84850b7a174c37f88db097a0e344f540398012079c160891d0b662ffc2c6888a8027002416085d101d624ec003801300721c14068883c807300240098007018620f2009c2c10ba203ac49d800700261c141448c0a802703ac160851480131a342e582c10012004c14381bf0d0a00e43918bfb0ff500e60de8895012a0b04003883f0d1a00e400481bf0b960a1c242804f0fbe276418383771132091c28b849f0dba1b6446386f1069e11fc2bf409580120a1c0df804f0fbe1a3416085cb16f627640de8895000e20fc45a84971132091c3484009807200241b783831111002601c81bd0d1a0b0414480e316fe0b3c566895900b200241da811d1112030c411400980122cec1c5403987421c84346805f0a622b3405081bf03ca1fec02b839d0df6025433b803881430b0434685cb13ca0e8402f8721159a1fec5fd81ef01420e72348c3071306152c4ca86d30ded14c613e87fa809f1a3416085cb13ca1a145668b7b009e14c437d42cf859e1a321d0c68d07422b342da8289050e1bec4d588888743017c16083a1038e14ac1d243a180be01141d042cf97ca0b3a0dec1bd11111a36003883f113a1a343fd468580a6016434286fa8d1b01ac2f04685850e2b3233dc32d162d001e33d806b000e1fea33dc007111119de06888888863017c0f741c3886211c20dec05f03ce070c02281bc86e70ffc1b944f189e2184232ec245047219720e0c49703822e42334c40f0cc3030c5a7464b89d62b2a30fc3150e5917de529877286f70dec3cb4325864a20f22e0c5c105b217da2e0cac7103d1676490877505861daa2c6c19d146d12be02484ae8ae70b7c3f7455b85ca0bc440f454d9296267a13ac0c701b20eca0d7c28313d105fe322886d02fe09d40d786608a7f2aa4085452d85fa2012293c4cd0b1909be227860484ab13ac49e422989ba071c4e8854d09be19dc4e18b7b07fe08a43fb825512ba09ba288c6690f15127629086048867066c5c143eb87d615cc57e442d8c5a03ac575877c8773138c0e388b684b32bac0b241f583360b1c00580530cce2c8c0fa825903a901c61638070863311143bd430183b606b426741bd937a038c1dc417b84060c0208cc7f900cb1b243ee817b111e04642de81bd107a2bbc18c877f085a05ec0de883d0d922bbc08c85bd00ca0b944138433093a20441e2827306121a8c252c68f053a06b448f449d8336119c5918731037e247a219c06505ca209c17e800502f6223c0de883d02321b243ee87c103c21994408889304fa172c25b8b230e62124c219852d0a7e1d3c1d6862b0c4e0cfc52e4433800a09f42e584930b6e06443088a990866255c22f442d82f6223c0de86c915de1f7424e8891085a1dfa24ec1bd107a046436487dd05ca209c3bf82c705761f040f0881086330d0c448431782b2250a0dec8fb00ca0c5c3e0819b05861dfc44484eb000e27bc3e3835503790c5e36487dd02f6223c08c83250486146c54689131022224c197811082330194024817b111e1b243ee83170f82090c08c88910a36136c24e87a10c061c6433a83190af5127636487dd02f6223c18b87c10232224428d824305de20f440588b90efe224c21680cb05c62d8c41389fb151a204208cc49d02f6019402482fd0efe22242b0839109b62e4c482874f1462046224ec065076e0f0424e8891000a14b430882fd08bd12760bd888f062e1f0436487dd0486019428d877f093a20f416c8827151a17744088ac304fa203c591854b09b6016c42e80570e6112760bd888f0d921f7428d83170f82090c45c889308420c1c42986a90ffe2b02216c2c5057620f440884058b7e0d0e5308942862f019414ac3170efd078618480b911aa214a0bdc88906862044202827d03c220f414a889302f6019436487dd093a1f040cd82b91546292c133842c893b295c38588c710a60c1c540440589ce01921a1c49d0686224414a8893111217240bd85c503c220f436487dd10a2044c2e988270e161c042f988c70e2618ac19e8404893b0d0c44881e1107a0a5444988890b9205ec2e286c90fba11bc52b870b0e021c4c46384058ea621445cf8ae1080a121e225844503d110163a988510226174c41387010be62b8c38980890c0a180432485db0a210f7e2888b9686870a5444988890b920a640f0883d02f6019436487dd0a66001434682fd05ca1e8441381590e661f040cd84e915da089c22f856514920d0c0a38bda83c305ec17888910b7a0782192c2d9104d0a564c3817b05e222442e081e185b20bbc478882682f70a5403281e1034a0644398828302f601242b688d7118610145bb41e180ca1dfc18b87c102f615c436487dd168622440f0897911250c5e024819b058e28dc48d846703821cc20f0c83d0ea621440f04295912605ec4c341e1862e26820bdc065064a22ac282877f058a119c008804909620a5440885bf05e2224416c88270bba07841c288930e620c7c4cb828102f61c72192c0650322066c14a827911110a56364877f058a019413e880f05de2c8c1348163064a064414a8c010e610c96455853511010786032804914460784293874f0be222a44a6882483c3130c4538011156e) (ReplayFast.packedGroup 6 0x3b6076877f0b761e044b9876902b20b940f38772822f0bec01240ed8f1216ec2e987010e26175c2ff86970f12056c076876b0bae1e0c08b80250b76174c38087130e16231c37f89030e561ddc3b7813505f21da209ac50d0a3e16ec09a40ed8f121a5c2dd85d30e021c4c2eb80ed0f0e1dfc4e28a3d0a0a110c1c08b8b0815056e3c480ed0f0e056c3c1877f0ede13a40cd843302d614d45e383fd032a0a2459a416b870212d20adc777117214840ad8771022629420adc0ed0f0e22e4290802504be1dfc276876f03260ae45be81f1037e2cd2076c6970a9e065c3c4815b0f06144c0b581d701d905ae309876b049a1c0c0b54197832e1a5c18c8773061e16ec44b431985ca1dba0adc57102b5065e2b8819702b61e0a0cbc69713421c1c33a85d70f12178c3b9854f132a0ba20adc1970f0e1dfc3b5815b000a1a5c3c083350cca0fec3b8877311660a142e8879b14e9056e3b5824d0b761cac3bb87890ba622e44a1870b0e021464284815b02a6231c3898aad063228f20cbc7870d0a1e243bf86970a9e1f641c084eb004a065c25a868d8a0a22e2342c77f0f020fec4598a750c1e26b229bc537004919f600487ea85ff0bfc012467795ca009232bc18f004917de0ca83e30b6a0ffc1fe83d510fd0dc600b800d002a0dc21efcb2707bd0dd624b837487bf21f42ed83df0fe917162e28b2083ab245c0ea45a787660ef4230454d968e2424243c51b0af507a63f787f10e722cbc3858701118e1c4c5cf8487173e17ec3f887390c0a153429285db03d1163646d85738dfe2cba2a6c601100514c652180248347068c012426184c2009228ec459141d0b6e16d80248a2b113c578406980d2195c361450b889e142a287c62f0559142e0ac8ac8845708040ff822b099d13f617a802489cb13943d585dd0f4a27e438b88fd133d13961a384c594f21e42254c8030ae61fb2246c50f0a461aba232c46515e508962fb876e844308941104227915215b4261858b0ea2089a1d0c3a107022444207444185f61fba1f6c5b107fe03d41c084b2859f183448882ce87430fec41f438b8bd60f0a124c2491335062e0c58288859f25c441f41e58a9e0e3c35d86b303ca26142bd809307da1924191848c83cb142c28e8adb15e61afa0e2c5d10581009601287dc81ef071450b408987fe0fec07b402581121f943ef83fb0f9e0e2c01287d505e60bc416c87e70fa6282c38b86d90eda0b140698971052e103c0be837707021ef449c87e081131db40f287d1059e1fa401287d50f9e0b643e9831f05e21f9c2eb83a10f1e034c5a287df0e2225c44818a5913960222167c7cf004a1f540f287d10b7e0b3c31a87e70eda0e843c782d90f3e1f4a1c5c5b507150b3e01287d5059e1efc19887cf004a1f543b683b5858a034c02d853e859f0ed42f885ef10be1f3c1678ad4876b1f3c3ef85c907f61d1c1da862b09f611ac4da82cf081d0ed62e483fb0b6e0e2e1c583ab8706036420741c989da162a044c5610391013e2e985130e0222f44968b0e804b00941da83ab0fa500963ee873503ca1f4401287e108821f9c3eb878f0f0a0d1c2df844f02b21db43f9894306260c4402784a90f5e02243e7805f0c3a0b1c4c789228953013c339447f8d02077a012c7dd0eda1f7c1c083fb004a103a111c311044511061da82e90fa50ed60f287d104d60ed220ac19b0e6d04f6163805f02790ed60f287d1076a1f9c3eb8112876b07943e888570f1e1f743b689750fbd013e2e9870b0e02231c3898b6b0c0a2cfc224804e87570b8c3e743a18756110c1d043ab8fbe03344b843a18fbe25d43f383a103ca2cbc3e843a18e021c4c4a082dd0fa50a2e249828b0b6d0e2e14086c0804b034c3e7401d803a00940ee40a784ee029a1a7c63709ca099434f88e91562162a1a4c5bf11e50c2e55480430c590b4e09d8086859f034c3b642c1850e26c2153c3fb07fe169c13e82b915120a5c069893f1541070627081c08513124c12a41e7861e1fca0f2c7dd0eda1f3c13e82bb01a6302c3ef4135947a12a4556813483b301f456941c987f60e442e388ef029211ca0dec455136505de30785e90ada10842b387bb0c4e052c16981770e7605c44f18415038505be0758acf0ba20fec57b841d13c22474127842d0462052c021416b93421b9a09ec4eb03f102860a0844080730eac220401b827a004c00d82bb04fa034c14b8c0b0b9600e415780e3014100e606985cb055200e209ec2bb04fa004c00d80d3052e302c2e589e501431f7c17d8b8c80af29dc3d5401b84fa0aec069829702fa302c2e5823f003606440b5816f17ce0c1c09e814d01420d245da8056827b0d2c353867d13cd02860a688991346225202bc4d910ed006e11f827d0576034c14b817d006e172c04f82e500ae1cbc3ca854d133e056c0a9870b118e1a04429830b060e194c15682af035a038c0ec801b0de5027e13e82bb01a6025e605889a80af08fc069827d05760a5c0ac85e702fa302c01b85cb068e191c02583e50216015c238816515d2027c20983a5073a183402284c50c4d025615d827d0392224a027c51f0ef500e615d827d012d004e0738081057609f401c804f0026025414b404f8072013c04ac0d30bc1013e09e80e70576041201cc2bb09fa039c040827d1126034c14b8013027a0412009c2ab055e1b1c26e40098012)) (q (ReplayFast.packedGroup 6 0xd7c07b40b7911e083c0b6822f016e1e1c164805f125105b6107816d05921e1a0b6c16d02e6083c3c3805f03de095c0ae810901d22262117c22f0b6a223c00c83ab051d08be10780070f0d083e42281a10f520564417888f041e2064113c5bf06121fca112c10d1131083e3c3806b100107f62d9898c83431e1c0d082c7100106860d080cd111d068644788011556103c206805f025e20b20b7c19b04fe0a5a0b4c6e116a1048e2758ac4821b15845a4839100be13840e089a91269040600487c10f860fec0758af702de2ffc4bd404b86de103a00ec5bf003a174a007c1a101a60e040c78755001e2c6c2fb84b2803b08bc0fe801d009616fc0da86ff04e61a3c15080df02021e843d185c907f6242c3c882c501a6280c491410185de1fec3fc85c9036a1bfc13980cd07f61a542e284850ff9012e00e86ff0d1e02e41bd401d845e1bfc38586810d0e193400e804b05ea1bfc34780b90881012e37f870b0c9a1a1c340822f003a16fc0da82730d1e273c18e82990e7a081418d80b90e0224b402587ef107a00940da81d701a604040ed812d0d2a20fa080c0410486089c4578ab5044a2102025c1fd0bce1bfc139868f139e0c1c020854b05e218d43a387fa803b16fc3cf868f01720104401884711220b1406982ed004a00740be818314de228a00ec1b511b60a24139868f0542037c4e7831d05321cf4102831b0d32076c0ee8169044e0904025801d0bca13cc277810105a2083c0a68123021907f60da86ff0d1e081415488b1036a1a3c1028273139e07f41788804855309cc37f868f139e07f42df81b5040a1e7c3d682ef100908be0da86ff0d1e08143c5822f0ed21bfc0da82730f021dfc2e483fb0b8a12143c1876f01ae0652144c36906da12f2117c6ff0d1e02e43ba85bf0f3e1e2411782730dfe1a3c4e783070082152c2f386350e8e1e02117c6ff0d1e06d4102878a844f090c120807483fb0c244bb40e1821202b408540a7814e03820c7c5b1135627da070c4b30712063c1b98668814f14bc2a18a84808306d42df82270ae6236c4818349119a12fc331859b071a037c07088f908c6185c020888b12be2292020c0410b7e06d42b988db097e03841a4859b165e1c04389838f0d66122c4b080a7051207f4117880d11210a262b988db0692166c2df8903044e038447c84630c2e06d433184bf01be0e343fc890b0b922012070c227036a15cc46d83490b3e16fc05384bf071e1aec33580e1014a23340208895107e22241c087fb04a30b1406989ff01ea103a117c1fd045d010611380410b1a1542020c1b50b7e01041a884be844f16fc46f4041871e1aec18980410622192412583370b7e250a112c06505e20e8205ec4e70059029e3b782510eea029c3c48b2f0dfe1a3c05c8226814f09443ba872b0eee16fc08985d30ee61bfc38587010d1e236c4638713069215442cd831105c218045458025079621c4112401d803a029c32080bc84a309443c182f10f1216fc3c0877f0ba60fec37f870111660e040ca88db0e26110c59a83490322166c51d8a9884a3163446641e5890a153c2e186ff0e0e236c481867510d606dc232838f03ca1aec359868b0a0e15e42bd83ef04a108660768774826304c43ba82f10edd04c63b78051026208643b5422785ca1dca10cc2fd0ed2045c0cbc159091104c6076878b00a20ae417d802505fa1da40ac816b0f0e18cc09883070fe505ae1238942826309f443982af1546179c314862b05fa0524098855f02d6298c238829712fa106c1d6416b8bce18a413e8aa310e60bf4157862b029204c42af808713b211ac3728417178e1a242db853911a60e4a098c5e70c5618a426a8a5d076e0f0456c861108be0fec238408f84e60c242ee826b069a0f14047816b059a04c410c867282d71a64388847a80a316ec2de878b0f0201443c3816b0f12130c3198aa50bce13642a282270a722f1a0b5c77f0b7a1dbc3c085fb0b761e2c01b816b092e2cd41fd85c712e203bc1d585a682d716f42dd878b00a21e1c261878101e31364495409983420092028c7810b761e2c2de85b90722026400580f1039e065c2d585b100fa1254247828908de11ac043800d00a20dfc0b5428992c60aa43184197832e16f43b7878104fa2be43bf41f1834a136c4ea41978b7a026400580f1039e16ec3c58781072216b42f785f1001a0dfc0cb846f010e01441f9839c832f16e42de857d0f0105ae1f9839e813316e42de876f0b761e2c3c080990ed60e4444f870f06ea2a544e681cd09a61dd426d854b049a1e0c0ad802502d615ec0cb86ee82d7144c0b541978b7216f43b785bb0f161e0404c876b113e1c3c54a8775072207341ba84d30a96273426d878302b60094389888302d70bec3c4415b87ce2e12078c15b01e21c3a0adc5bd113e1e02078c76f0f0216f42dc839101e2134c2d883ab0efd03c60ad85b90b7a16ec3c587810722278c24d856b01e218bc312816b13722f1a0b5c0510b7a1e041c8816a81e31dbc13e85b9056a03c40288a9d178e05ae1f9837f0739056e2dc85bd0ede16ec3c587810722278c13e84cb09a216c42b5815b0e1e05ac15a80f1032e11ac36b8bc6832f16f41c885b9083105ae1c886250831056e07784230c4a2c0204cc39104fa0ae40e381c109c2143c29589f101322f7c38740ed81da1dba09ac2e10049) (q (ReplayFast.packedGroup 6 0x1894125424f8036099427183cf116e0aca125c4ed161506962e488f481730a044d840b78702034c4a2825080af0ffc07a403980f20ed200dc76901561e9401c879700ae1e443d0801b0f5a267c380871312921eac38588c70b7a02dc3c68a7b05ca1e5205bc0d3058e187402f8b3904b1006e02b80ab0f4a1e8405b899f0e021c4c24e87ab0496141428b81a50f522854319855f0ed21e44069801b09da0b1c30e805f177a2ce40b2401b8f2e02ac3d28057016e267c3808713093a1eac3d080390f220b943ca87690dfe1a3c3c680b900361e4a125c7a101561e9402b899f0e0224b401c8485110e128424f87910f1a05f41bb876904530b1c57f40b7888602dc0d2805701561e9401c84850f32267c380892d0e26128424f8185042b0f1c1bc84270d6a1b145938452834b015c05587a50a2e06943d440b780ae02ac3d28797016e1ea41238517042a1bb423c857e842b11143d585e70f4202ac3d280390f2210a42158425088612142de86bd04e21e8c1fd85c90b6e126455d40b7884a110c05b84450f5502de31980b6834b015c05587a50a0a148429e87aa816f254c2948bc280af02dc02b8790816f1e443d080ab0f4a00e42de80b708861da406981a502fa0d245848968834b1e443d080d30f2e1e6409a80830f2a044c3c9416f81a6064c5be40b78f22267c38087130c02177405b4147884e127a055c0ab0f421a543d140ab82de1e4203dc5bd048e0d0a023c1a507c100e63c8803900f6045a01cc7ab0072011c03d8797133e1e6405580b7826a1e5203dc039028e1e3401c8797016e011c184879505ca01ec3d5416f84521e820a3c2c70ed1011e3c982bb0ed100e63d087970f32011c3c6899f0e161c0446387130072015c09a87950bba22fc05586010a0a1e4c22184dd04fa051c3d48a8f13f20c1c3d282ad07da073455d4147933e1c04389870b118e29cc18287a5167e051c1a5824b133e1c0438985dd0c0222fc1e5870b118e2a5c58c879c828f1e644cf87010e26177430088bf07961c2c4638a730e5e0c34047cb1916221dea01cc0470f1a1e5c01c8795016e0c1c18783090f5a1e4c2b6827d011e0ab205bc23f153e267a047c27d0f2e011c3c6823f133e1c2c34087a1035a0734012829702fa076a01cc27f047e267c38588c705ca1eac429830700f61e4c26e82ad035a023c3d4827f133e1c2c34087010f4225440ed87a502fa012400884b10eae0a5c2fa8409080e0eb401c408f8e16231c11f847c80f7267c38588c717da08fc38087130f321cbc5cf8336808f1e843cb87990e5e02dc3d4808f028e09fc17287ab00f61e4c1ce899f0e161c0430f88c70e261eb459385f312322a840b78b190f4a2e64023407b828e02dc3d484dd038e286c03d41478f2e1e8405b808f0f52138c3ca825f0bf608543c984dd04fa21cc0e385010772051c56f8a1514b6133a11ac3fb0b8d08563d085fb09c60e7418482730b7e267c37f868f053a06b445b8a150ed2034c555840c811f1ea40eb872f00ae0c7409a8793011e1e5205bc7a10f2e1e6410a80b7032604d43ca81130f262df4114c0d30ed102de10a85fb0f2e097c12380b7080a1e4a10ac2150f4a1e5c3d087ab00ae0b9428b82470f2a08a43c984dd04fa21cc0e382350de215ec098854b01a60df41278a2d130508d613e8501028e13743d086d9054e179c1a28131046a274a114c26b078908563cb87a1042a1eac02b82e5000a091c3ca82290f260f14465899e842b066c26f84af0f2e1e642fd82d5026a08543ca85cf0226071c3c942d58336137c02487a1096212bc1e9857104be0b3413f816f080e0e745d340b78f420b943d581350a3609fc05b88730f5a0b545b282290e2e1e9436c82a687e7138402f81c1169224d2029c0cf00a6042a1f7cb55084217c415943df8e2624b4336852116190f6e1ba84c8873b15843d14393847625fa1c4c5370a6212b43b1803311cd0cde19b83de86d3002440941d583aa07da1a8c0a50f910a9e26e827d054e2c7c5268aa102fa2df21a6c13502e6207a06cc0d9018e2a421a4c19f031a0dca115c24d179500960698b34801f003c01240a7814e0092101c203045508f611e802482ef080c0bb433594ca009218ecad1004909b6101826c8637080c1ed431984061822182c8e500490c0e3a6802485f7080c3b342f984062342096c20302590bd6498802485db256c01242e195ea0092168ca710049080610182008357080c0d5421384260092036c20300d90b361018546842b085401242a98a5e0092150c2030a9106a610181a8834f080c0d341ff840607fa12fc203060508be1018304844b14ec01242178a820092107c2170049061e0c38024831b0634012419f833e00920f7c25f0049064e0c9802483430be4012417385da00920b6c041139e088c1898074814b02943c340b7867221ca052c16d016e029445682e51001029640080b7026a02940b981ef003105ce05b827f157a1e1a052c787014a01c445081a10f5205cc2de88610ec2174c48a8701030a060438986450eb907be05b827f0f0e0b1c0c4829703de1e1a0b9c787016e20041638173004a289c0b781ef81a6223a0b9c2e1016f02dc400416d844a223a05bc0b7111e083c41781a10f520b0c17882ed115a009450587170db21e1c069829702fa066c4508a27133a187427080f79552) (ReplayFast.packedGroup 6 0x148427f89c9093a2c640a380290429019e1a38571023218fc3fc82a3027a019c3bf413d83f216fc0ac816a80cf019c09e87c080cf07e44458517048e17843a983e702aa056c0c186a7144a019c2e985950b2e2afc3fc889107760a8e17e801a83f30d1c16b81f900360bfc31f811883f307e419a87f883f30b5c44781f90f821dfc428875311220a8c3c287f910220b5445f871d118e22245a98a8e85af178404a82ef00361fe408c863311220be4463813514fa0b5c183811085f31c2c38e886f0ba50446088881080d3112459f8b9900d1023e45f851f0a1a29cc54b808e85df06843fc42d790ae209a0fcc77f03f216f409e85d30e16231c3fc81a10036215c16a41f983f21dfa16ac135104d07e609e84e100be21443a982d5111e2cbc38588c70ff20b1c0c981a103f2006c11b8785078a219216ac2ed0ff107d60a48108827b002440840718ff20464163819b00e207d43338587115501c63fc819b00e2046439888290b0e04f2169c05f059209942768b4d122e1ff4060c05f03321b8c0608bc88583025444a85c90bf60bbc160881511160fec0698971081e0f443de8461003a0bec51887c5072e0d3a160cb0511290a162dd85bf0ffa025444a8b051029069611f82850ffa20ac17281a4850b16fc139801d078a0c24351868f053e037c4458235112906962df875b10b2228c5d486a70e2e069208dc5cb067217cc1428b7f055e0ab4073896505ae10ec08d8643087a159416081d2856f08fc4a886a506950ace3fa823b0ef508c62b1823109a10a9e1fa8bce8527124c0c8893c83d30bbc00d40fb81f6140a0d3c737070201241818a23135e0a4c1fe81a70ede1dc40c886a1166a07a20d3c3fd0e6e02dc45989ab0fd610d40d384dd05810a4e46080b7178d0a460718357171d09ae17888a284b30b6441541e9886a10420f3c4570035073e1c08a2307fa26bc4ef41a3823e11820bbc385034504062b1858a81b30ab415781cf05a5035e3f581e9100502f61bd87b680af16fc0b5403781ae006a017c0570f6e0bc43e5802f06a205cc16c87b507d21c5c36c871112061f0401b85df0756079c26e87c30bda227c23186cb152a073404a8bb30b762e7201cc27d0072203a01bc0570f6e1ecc05e803705e21f2c01783510f7216fc33887c4817b015c3db87c1016e1daa017c0570f6e0b643da82f10f9605cc3e0802f056e0a4414987b30ebe30143e2402f84b202542dd80570f6e0b643da82f10f9605cc3e08101017a1f1401789490f661c4418f89031432118c2f687c2817b02dc5a580bc805f040426e827d09b2096404a85bb00ae1edc16c87b505e21f2c2ee8173006e047c3e087c512921c444818a3301b22dd417c81a915d20eac017841307fa0f34230410184b202542dd80570f6e05dc3d981010ed505de02b87b70f8205dc3b580b70f8905de02b87b705b21ed41398259012a16ec17887cb0bba05cc3e08949090a1c5c2d0876b0db20fe40bb425980ae1edc16c87b505e21f2c0b980370f82282c38b86d90f860fec49b81e78ed605de06980b7081e1f141bb852113d9015e0bb87b505ca1f2c09a80370f821ee43b581e70e26051c30187c506a2139c02b41e78d4a1c0453e8b2f03cd09461fd8b030f7a103a02bc0d3032a015c0bc41478e261124593892d0a4212741a085ff08a206142cd814683cf1ecc5a987c282ef00dc3e081590ed61f0c1fd8177012a27740f341778f821f0c1fd876b01a6103c12c87cb07ca26d4581860d022e00dc1288a5702ed096601b87c111c205163d9876b0f8609f415d86f4806f1f0c00d82ef0f6e240417e87cb0bba1f0406b83fb006e02542dd830f028a186c20684430c0211dc47140378f820fec00d82ef0f6e0bf43e580d712022eb401b85c90f6616fc1398309040e0a7c06f840d081e242c097876b073225ba128c70b118e094442b87b284a31f0c4db830714f9038613e8b050ba20cac216405980b203841fb424f8886113c20980cd819a006a04ac095100908761c2893283db0e044a389ba837715841f9416d8b7e05b20d2cbed173e08fc19b4095812a1e2c44980d30d25025628887cd114a02540dd81a5012a0bc442441bb82e6212204ac8a50f1606ec04a81171161025604a881d10d2044c38641bb8a221f3404a881d047e2cbc3858701118e2544458852d0776006a0d2c8b10dce02ae4a8870080cf145c0c1870b0e021a0449686db043a2ad453f8679037501761a382c912421ec200dc79100ba1ea4055801b068e13942e0405d80360d1c02e84c50f5501764cf87010e2602ac3d2805d0f5a006c4a482f280bb1e8c00d899f0dfe1a3c3d083fb00ba1e34033830706520cbc3ca87930b7e09cc12889cf01be171a033c06701561e9402e878d0b92006c31b899f0dfe236c5aa8629090a152c2de88f309761e440f6879280cf16ac03384c301e1019e2f387ab003601743c680ab0f4a267c380892d18220bca02ec5c9003618dc3d081a5049e16f41288a4704b20acc02e83f1010201dc03389a70f4d09662e48b40849f069400d82650b9218dc26184e3154a093c1e781c707de1e4c2df8251933e1bfc347801b060e0ca4197879515361e4a0d2c5c90f420fec06f841d003618dc2e480df034a291c3d0846b08de0acc02ec4ed136a0fc44c983a500ba021a0d2c01b04ca18dc3d087bf034a)))) (q (q (ReplayFast.packedGroup 6 0xd1c10c82c701a6187402f8aab081a05340978b39022e1834307816502d60b5c052417182e2027a090c121032f272c1fb41718b76045c1518197005d04fe15d80e99816225204fc5bb005203a43e585d30e16231c3c4813f003605c404f881a82e304fc42b8141826a20c209fc23f14f60eec0ad88308203034c13e809681d300a42dd80e90fe60c5440d806b0f1103f60c48a2081d3053430e878881bb20540d2884081630c7419f83b4815f0c7420340ad84fa2872051c337076902861998331010d026e02486a080c30c7419783b880630cdc2d5833506560dc4264402b80160cdc31c867f06960ed419987510662003620b8086801718e426c82df09fa0bc4080800b11b200c401584d909ba21e4030800d06e200541ed406180fa080c156402b80c200ac2f48610805700ac3a740618c0e14a441d800d002a005c2b086fa8063002c08082f109b218e40188751082e1644043811900da13440e587fb046a2abc07840318bd604040308149028200c43a5809a80c301841fe809b88022222036c395037901860fc846d12c500c60a480a0801718e4080855d00160fc42c0802b0e9e17ac308402b87161842005c55d02020bc417b84d90c7200ac29c86070b0600c4005806d07860f940de83fd0706036c05780ad016208d41e88077133204fc030836507460b2c26084cd056901b6018802b0b06181c29c85630aba040417882f709fa18e44b38aa900da0f0c1f280a307fa021c4cc836501fa08d43fd400b806200ac303853902020bc417b82df09b2002c59b8a4f080a1e02005ca4f0aba0dc426084cd098e0ff45c4840d0b6e02c406d800b051d00c626c8101082600ac29c803080571574080841309b218e404d802b00631084018402b8c72136417b81010aba0a9c20d809b0b260d7c1ae8563010e0bc45088421111200ac1d18061160e03a406e810480570dfc1eb802b073d026e30885ad0bd6026a080c4d90c72183c0b8825b020105c61cd845507ee116427e82df02e207fc15689de82e30e6c22a845909b2005c2ae82ad02e213441788bb087370bdc26c88890ac20e445188a2f045d00c61cd8031074510861c8888887ef08d41fb85ec883f115427889be8837138c4b5441789b22c2a209c639125d10260f38924880f0ce41da440587f608d42f68b8702920f941e94403940e20fa1fcc41f07ef05241e940c980aa032408541e38fee078a0bdc37d0769047e08f817a84bf047c12f4165823e0592117c11f08bd068608f822e81bb047c06e406d823e01b208ec11f0239006e0d0801a825f04bc00d40c98192006a06ac0d50035057e0af801a82c3058400d43f388ba006a175c2eb00350b7616e801a85ef0bdc00d40bf817e006a062c0c50035032e065801a87df116c00d43ed8c2618ea1f0c6130bf10f4e309847287a3184c23a43cb8c2615ba04ac63101290f1e3138094877318ac04a43b58c5202521d2c5a301290e762b38094873315a404a433b8676025219ec33d01290cce199809486630cc404a433f867e02521cbc46b01290e1e2378094870b15ac04a432986520252197c32f01290df62b28094869f157c04a434b8986025219cc33901290d2631b8094868b188404a43438c6602521a0c63501290cde2b68094866b17c404a432b8bde0252192c5c901290c762e58094861b17cc04a41cf8b62073a185c2430a99019e1398066860b16f425d40d989ba036217fc367084d038615d80e085fb0afc18542ef8bae1862133c5bd12d1092e133824a80a70b1c02941f1809207c2171c8fb05290af62488baa80e70af403942d784ce231216ac2bf0cf50ade0148324856715845a442ad8a522ca214ec5d10dc90a56014883c842b09d43bc41fd907e07e617887fa83db063c0f6411b86e62d82042cb3f15c2021205cc6450cb902165cc8b19056501c61db838680cf0c2414e40298ff202e4408806700e2209c00e87c1061209cc08c85bd0052178404a811b112218cc08b888f010a1a8c252877e823702e44088071104e2144089407180ce00a41a387f900ca046c31f813505c6006c0ac877f027a1f042748070827b16f4244411b85ca1fe205cc0b9023604d43fc411b8172019c2de8827023622443cf82ef0035046e08c85e1012a18cc09e87c1111e093405c80670b7a250c0ac811185fe006a05cc067027a00a42f08095068e1dfc3fc806505762c8c25b87310172064404180cb04be182c444882915320e5c31140b985760b94171811b0c7d019e01485e1012a15b43fc80b904fe04d408888110672019c3bf415b85c6006a088c5bf0bc2025401487f901720b9444881110f8225e40a3c23f0685044601482950ff102e63fc81110052178404a814711222e4c444804903e2136c2b68391035e1d64398874f080202e20a3c147111e209c01480490ff207c4088815b0e2e23f459788110d42222420185cd039a1cc20adc5dd0bfe0fa42828676828f00a42f080950ae225e2088c0290092178404a8347000a17bc2f881190e9e288c31f406785762c8c15682af039a2ee2014c1f91116019c44780290f82060c0a388910a420adc0f5830702221fe20a3c5e1012a18cc08c402980ce223c44581f90bc20254428814714ae1c0408c80290c6622420a3c067111e178404a856d09861dfc3fc8889169207f4078413d80121dfa014c713125a) (q (ReplayFast.packedGroup 6 0x4e0098023805e1ec2009c053004601a411f8183002605645f686470d4a1aac21b866f0d0624b4368802104222ad432882ff00c60234223842f0251004e00982a3004601a411f8085005202f6021876e812f0cdc15940858046004c01483f3005205c43b740698026045c034407d863a04c2034c013052a008c33f876f022201a4400822506860374308845903fa2302034c24d008705644a185bd0ff6287c54140238eea008c3f7829501a6010c13e82bb02e9010e14a80d3002604b402987450cfe20240aa8845115e0364021841f129e18440fd806906d60ddc20140698cfe0cdc156829f00fa0f1c0ff814b15f2070a021c809108a036445780d30cfe1b5434783e5107e253c1928b03076a07ec2ad8307154e03ea011c7ef022e004e009802f0f62004e05e829500261e2440180d3004609f415d80968047206c597870b118e008c0ac885717da0502011c05310362cbc380892d0e161a0446380d30eca006c11f81830b1205541e281db066e22b441881ad01b209fc01185b104b9008e186833703b20a1c1ec8b090945004e05e805300d2021400987770e5601442e9870b0e02231c326871312a2008c00d401380d2021413e831d052a02f4029801301a60aec041817d015608fc29089150a16032402140ab81a6020c15d827d0036067c0c682f9118e29f418382af01c60ecc1de81a30e7d021603480bd00a602143b88285165e02ac09a408580d202f414a80d300a6053c09a81df089e0564042822b0e2e080447e8a570ba6094451a41df80a6034c0a7801a810b2504403874110422cbc38588c70109053e290808f92a21c0411785d280d302f414a8053029e1dbc02987f10e72077c12c870b0e02231c326871300460b9c04787ec8047113c0ac8a7d08922c941a98b11173208ec3bd8137024e04a4011806884b3295c47f41df8306245447f414f829e1fac15a87ec829f077c54185d30e021c4c38588c70dfe1a3c22787eb14fa2c9412c8b110892262c0a783110e91077e54185d30e02254417340bd852a02f4423877503be0b063f7827d0576034c0ba41df8f6e014c0ef8808850f120c24283370b6d077e2278b2f0e020f7c3f785bf0f3e04d440f41d3811a077a042cb110109028e1c280a280b30b2402c40e781ce0b540e98287171d0a7e19b832b073a0ed2027c04f06ce19c2142c77705071dc4089877284d7152c057425d89b2133a0a7c5bf029e0c4c3f9425988a2147c3f1422f8b2e2db451a40b1873202c207dc07d072203ea109c92d0e2613fa057c30d015d05ee186833b02f506fe45d8b4483530d2426c8417079e08b20afc7010e2628f20a1c0cd0c29014e02987fc827f0fcc1fd897107ee03542f58b1f077903a627b84f5125503762f58b8080a7014c420826b11161e0c44a8b03088603a4380871301ba22840298841168e05ca074c05310821e0c14285d281bb014c420825902be04fc3e280e9060e037402988410f060a140a18a0a82bf014c0f4884082871c444818a1905de118c44a854b01c2205412e84d910b504fe0298841027e1e0a074c0dd00a6210407481e8827f0b4c44a40e98f062d1438b88fd112a26dc597881481bb1e0c029884105b220ac160817281b3152c020834a80a700a43c1805316062252029c78301b21f1406e805300d62052060c31d06720aba029c2c701a6014c4708895105609fc14b81890181037606c87c5058e014c451809f05ca20ac06e881504e60c242df88570d461a3c02f829f01be248a06ec45508b22f0416380d305ca19fc555827d16fa0c742db80e90c1a13ec0718823076a050c08e40d985d60d1c06e827d027e1e0a029c78300a608bc06c82c7052e0624060889481d306640c486e281b30d1c11787c505d6037415d805301d103260af8087067e0362021c0c9021606a4021833f17cd014e175834704fa014c06e87c480a700a4117878305020a0c3718053025e2b9a07ec19304fa0ae45be8025037e03f417a821310f62dea175c2eb069e0c3c09a882a869f1e0c13e8029027f034c09f42eb822e228a117c0371115046e08d86fc83fb0f041db81a305d600ac11782df0fda0d3c00e87eb068e1dbc0fe83fb0ba22b3c07589ab13c223d45c7832d07a50d3e1e083b703460bac29485e90c720d3c1aec355076a0c943fd435581420d541fa858e86630cbc18e83b485d71fbc0ac83c1076e068c2f485fb013e0d0c1a787fb064a151460483b4845b0cdc1a580a10062080a0f0c009103503e607c82bb058e206c3e581e11062056c09dc159027903e61a3829511360a5c1fd83ab04590226163805f00d618740f6892301a604ec4518089081e0eac1bb822d04ce05f407c422d8506218a100c2eb105d07fe140827f0b5e16a40ff8201045a0ed2187c85902262052175c81910c2044a165c34f178d0ad63f8811285670d2c1da40fb866e0e7419580fb09a50a3e19789b711350a36134834906c9087650f889a84070d2c1a483b4839708740dd414d9036001c3c4409f813e200c076809f03961fec01482eb02b207e452b814d0e16002446387b117da0ba20fcc3fb13560fdc2f682b30ac20a341ba83ac829b1fac18a814d05d5072e04f85bb0ba600a43f6830f0e16231c3fd8a7d07f60fcc066840c82e303344b887fa829b16ec41b409f813e05c40a68028834b0434202414d8b76) (ReplayFast.packedGroup 6 0x20419a847080d3206c034880680ff0d2406c80630a0a14841aa83a511360c941cb8387076a1d44195858f07e22a4a03cc00d005e0052034c44f0271012e0f48008802b0034029806900120034025807f002a20041a4807881170df403540158b7a014c00488010fd6022c00a8802811706d406c8183068219fc045850506b9022e24284a10daa1fe43fd832507f60b7c2e282730fd901fe00687b080f30c74035837d02f60cc433f81a080d70afc197831d15520a34073808680d3145c3d8806383062892025c00d00a6004c3d883211005004e17b8008801b014c004806303ae00341a8801300da012c0be82c900d2034c555822908ce29a41d5836e80d3014c004806303ae00341a8801300da012c0be80070b7a145c02f82c9090a01941718753102222242278603064a1c4438b87190e361a3c46d86d90cea1b440db824900d201ac2d6834508320d841c689d7086101a6004800710220b24183832906b60d644138109086209cc06f80688097145c02f82c9133a1b6438b86031122226c49180d31556039453483ab009501b617880088027014c0eb800d06a216f400480630026013c401406b864a075c1a8800900be0b24029806b00da06b4218825706c627d2036c5bd090a0c1425e854b071a0e3c04a83eb0d76118c3248151090101ae19280090592014c24283b50772152c1c3830504ae06b421840138ff2004c0be806b0ff50166003816300b101ae33f800900be0b2419283fb135601ac2188a410dfa0394494406b864a19fc1a0826304ae0284014401380a6075c0068a0106a10036029800900be0b24003848504ca0d242768b8900262d3400681d5122e06b40ae817d06fa162c1e783a50a0a059c2de899d0daa236c25e838d00da0bc40cc82fb054211c4195806b077d01b602f86f9035501ae19281ae80c7017c164816102861fe4065810a802709941a484ed001a0d92004c0090026015e3ba87ef00be249c14a80d312462aac20789ab107e0394048828106dd009e0eb892100be0294069861d07ca2ce44a78026802b148422787e28013014c045806302b201b42b8851700121ddc39580150c7e1e2413787850e321dc433a899504d6097a00ac07d00ae1dc2004c06d0ae20024045806300260b1c02f80150c7e01e419b84e1052a034c30e806b021a2ce425383cd0562070c0b281a3013a0cd455c81f7092a0f1a00ac01300be0024163806d0116018c03c833709c20a54069806b1246043455583e51672129c1e682b115ae284c00a407982b216f40b5406d80a60024045806300260294036807909da0a5403f8337069628fc01280fa80ff044c3c4407980a6004c031808b001201b4052829500be0b1c27680d30c3a01ac59c84a7079a1fdc0b281a303ee01e41fa807f05f60754293406d814a13b40ac867f0686023414a806d0b7a02a44a18505046e0374308858b08b20b2a036c3430cfe13b419b834b012e28fc1e3824b004a052c04380f103c608c403684708153056424285bd14ae28944a187f30dfe1c2c3808185041208e412280a911b619344968443089a2c7424f861106f20ddc29c85290d62021432c80bb026e0492054c5bd090a056452b87f3144a1bfc38587010302061410488db0c9a24b4094812b163a0ec409b80a9017102361a184ed058e017c14a80d30c3a2aac1f2840d16721fdc4d2816480530e1c1dc402785ae0592006c98903a9002604580630026009c00680090edd009e0148247017900363b78013014a0d0c33f808b00c6047c01383370696025c0bd833d0fee0032013c0130cfa16fc3f88739014a014c045806302b2121452b87f312861bfc380805f09da0c441898237048a236c496865d0cb6192435a86eb004e05f40c2820b03e6127c0d6837909760ea42ac402794ae1c2c3268159144a099c291820d091a0de422380270255022e04682a30ede022c04682a3011a00a4064c3f302e10236031801300a60324052808d0f121dbc14a80fd022716f4290891514ae27143f181850e02176c2ec844b05fe084a07ec037069603ee3c080f187f603c41ee840e8117004c0eb87ef1242032c04582948193014c0318013011a03ec3c4876f0a2e0a5407e811302b603243b9877102fa1a242ee88c9038e27c43c0411385721dc207ec1eb02fa032207dc775011b018c0098009052a032c163808a8013002406b408b9556103402f812f021501a60d682a480c701a40098063022e1dbc08b867c810b26fc26b83c90821018e0318069010a056408b82e9044e1fb2042c11100d3018c00980690f120a540f08789010a023452b870b118e022a046c10d1135022e42b81411005021600d880280d3018c0098053011a0a5405281d7010a143428f806909da03ec045877101fa1dba034c0a5010a147c28681d700d2022c176867c8117056417c88c706a629f410d864d089e2cbc4708ae10e021c2438986d11632094c049808b090204ac09480a9022a1b342344085810a1dbc0c984ed019203f422787710b7e1f8a042c069089e02143f140fb8ede064c064408d80c6004c029808d0e561ddc14a876f032603243c2804f00a301443b840c98eee00dc5298b7d0505023614a8069089e205c042c5bd0b7e04341b4406980361fc433e811305ce1fb2031c01303ae1dd414a87ef03262484069829708ce2aac14089ab0e09))) (q (ReplayFast.packedGroup 6 0x2201ec00b004705cc401401f8012086400581730edd005600a87f10016006a00ac00b0222016403180090b76014c00f8015090a008c2e986ff0e161c0446d88c70e262c7401e4015803e01640318009002a0a5400584dd043202ac47f403d8012014c5568b1117c6219a011c059002a0a6414a800b007a008c0b7867c807b007c0768008802b002c088803d00a60054242805900c600242dd82950ba6291410c824f141a1c0201ec053002a016403180090b76002c286851f00d20dec2e986ff007a236c0048053062a281456d80b280d3002402c806300a6144c1a88505002a12ac2dd800b0046007c00d81ef14ae1fac37f831512060bbc2a581c8803f0164005801b0fdd0056004805900c622e402c801506f6018c005801f007b006c3f5401f80a6147c2868513001216ec2e9870b0d021bfc481868f0e020c5401e82ef0b0a2acc2ab86bf044606c410f8277003e05fa00ac059001208640118059052a002c00d801480c7002404f884680b3002c179405780122e94029405181aa0314387404f87de079c5e3403f82c61df201ac7b1006a1fea01dc7fb064e1fb200bca3107f2106200ac10d0ff5002e00a8017001600240298571009e1664028803b05e20fb440d889b0722019426e88ef07ee10e4090403b8016090c59780590e1600ec01f847e80a3013c029800b0012166400b809f108e20fc14a83f70bd60482027c009013e013c0318847029a1f2a027c05700c61f2c3c480170586002444d809f006a0b64027883102fa0142031c01705e2015e004809f00ae1eda013c26d06c9005e005800900a6009c2cc8739100601643f587f90ff6005c50f83fb046a0fdc077845507ca18f406d405980a6002c05a8008804f018c01387b100b21faa031c0090532027c00580530ff21ce43f887b110061fec0d281e513410146004800b0a9e16ec02985170bc60c7c0b48a6b035a08dc218404f801628040294035924e24cc0dd803500c5009e004809f0fdd008649580e9172208cc1e54017913e04fa009c1cd1765002e00a800b0012027c42288ad05e2004a005c017009e004c004802700a201fc010807900d2002c448821d1035008603f80090042002c448889b01a6094203fc2f10f1101a600982c500a6005c16c82f1112204040344079828a1f02010c05300f2060c0da8b2f04ce1bfc38588db0d02281401089c680f30bc43e5406b803a20c2028c0270026002404f8295043204b402880d304a220fa028c01301a6014c41f890f04cd009e00982e3004e0bc41328009013e075c2ce878901a6226c02f810701ca1c545a640278012027c00982e3002e211c10c82cf004d005e00a801303d2002404f8013108e086441f829507e62c0a009c0150ede014c004809f0fde2004401802b0b76174c380892d0c72004c02887eb000e1ec40c1888704ce14141bb87f90ff60fec06e840f081601b40fe8459002d01460298009013e1fbc4008803005616ec2e9870b0d021bfc46d80510f62060c0da8a05138e099c010c1dd071e0904010865480a3002404f87ef100216ec2e986ff0d1e12a410281ad1711013e0df80088073303408240138026005600485d700a6148435c40138012027c40182f70fdd00362df80508013003401c8015001a002402980130ede013c40082f300d6144c2ee879f138a1fec5418a1f0ff1013e179834904c20b6c3f68a0b0e2e23f459787eb0ff60cbc48e83650b5e2aa41be833080271dbc00a800d00120afc541804f002501b606180d10df901ae16d87ec809f0b6c3cf87ec80970df42c54015801a005401cc173001100564018009001a13f2009c00905e60036029804b001a01ac006804b00a6004c004810f002a206c1478788801b01b43c3801300da223c02780530a42012c006800901a600e4047406d802600340048349069606a43a8825b06660e940a489c1070e1e04162810501a60192027c0130012013c17888ac809f0034004802b0f120034004802b00262244069804e8097004c017801500960034009806d09c21dfc3c085ed03820e441fd8397157628bc0d1406d8012003400982c300c6034c06781bb1111018e27080f70c29012e00481e90025005603680138026014c0068009002a018c4018521089e01ac3f1880100962a0a031c3410cfe00ac400851707ce1bc434e854b0662043c3f540158026002402987b1002a200c290844f0c0a1c5c47e85d315060166003876e802b0034004876f0f62017400a87f88027003419b800900a6004c401805900c61fb4186832904062004035c18307ce17f437884790aa5018e40185210bba2afc2cb88bc80b3004c40180090f620164400876f0f62001c54185d30e021c4c1f482dd0fd901660068009069609940d4404f86960d2426c81a90ea209a4199822d15aa025a025c349069602bc0d040158cfe0d0419b805f021a016405080a307722aa40fa8086801b014c006804b002a060c48a8788802b16f4029804b002a0034004806306a201ac027878880d700240f4801480c707a42de84850ed61e24290844f0efe1e04302832507f61c442768b7111b6009407f818901e625b4599404b80120bc400ac76f001b014c006851700c601e2006c015001a0024029804b00f20bc403588ad0a42113c5b78c1080d716f41a482d900fe01a418e832f01c201ac04583b5074a) (q (ReplayFast.packedGroup 6 0xac1a0832f063a18445f3884f0cc2006405880550a7d00ae014800900262262011c7f9002e002c00480b705be008a00bc76f05e20022009c035000a0fec04580ed0ba2115422c801700260dc42db808f00662782014c0350012019c002863900a6147403180dd0055004658d80570021007e01a8038801300a4004803b003e222201dc7fb005300240148803003e224201cc06701dd00a600480390076002c01c844f0b7a1fe402585d30e021c4c014888f0c0605ca025c065001500a6005834900ce0c942de87e30c0214142ea82a7014200a4025403f8a361f8a01dc01f07f626ac03682bf007617440758bff007d01b600580ed07f602dc0df832500da008c18680d680cb057c52b4047807a035402d85a50b5616cc550829680131e043c480390ede01943bf803507f6022c07683ab018e00240568435034609d41ea8047012501963bf876f0072007600583fb075603b4063800900b6113c3b880250ed601a452b801d01561c043b987870e262d1c09a405b807a0312024c29d0e520cb419786df07a500e60f48039009100ee15f85d101d618b402d8a5f097100e6401816105e600ec15f87f9019a00e202fc06700c900ee01d81d705ba008a01dc00b0b7a0b7402f83510a3601cc45e803b0bba209a02fc06700be1f0401a80cd01ce01c404e80b508120c6a02fc06702c200ec164805f04ca02e448b8731017e042a039c00b0a3616f43e08035049e1f8a032c035019a024405a87551636037a008c0e50021012e3a8804b010d01260f4876e80571694009402380161fac3d8801d0fd9004e2d585b300ae2d62006c0d5006a030c208807906e5002e006800b0092008c009829480430aec13e80e30182097a009c27d09ba002c08c82910166137400581190e620d5c009400d80160a54006800b009200841a080648043012400580211022002c2df88910f3e0ada010c1e900910036005829500e600ac00588890042002c006888880e7002c444800d00161a34448400d804603ec006404980161fe2011c00b0efd008602480a3004100362b0804901460e4408180a480170034011807300ee002c01a80a3013e02a405e81bd063501de067820f013d01ce01d800c8063034c04c80828017002c3f88023001b00c4006807d0eee002a006c00d0f0100c63c083fb170e03b2008c05d081e1d5403f8b9a801b065c045400b80160034008827d00e600c4067809f014603c406c809906e6026c10a84f9059901ce0118218805f0ae43b54011801a004400f87888023002c006817309ba00441978bb3039a09f401880cf01b20dcc04d821506560b32008c00b001a07a413e801101a602cc4078b7505b201dc0348373013601cc1f0811d005e0efa039c0b3087e0ef4017c0e310990046008817303d201cc0178049089e1e1c185854b0f02028c495400996ae002207dc1cb0011026e04d800880e301c400440f7839e002207ac1c5001103ce0bb800881e30a4c00440ef87120022076c695001103a6421800881cf063c004400f801e0022072c2d10011038610b80088133026400440a7814e002206fc5f70011036e0ca800881b307c400440d78516002206ac18b0011033e367800881970e840044005800a0022062c2550011030e3258008817b0af400440b98cce002205bc123001102d64d7800881672c8c00440af96b60022055cb73001102a65c9800880e701cc0044047808e0022024c0490011029644680088147136c004409f8e6e002204ec1790011025e1f18008812b03d4004409395320022016c02d001102463278008811f0a6c004408d85c20022045c84b00110206543800880ff0aa40044079833a0022034c1910011019e273800880c712b4004405d8966002202cc4b50011015e248800880a714cc004403d8336002201ac381001100562758008802300240398299001200440d3400d801623fc3b7400b8016200c01187888017002c00a800d0047002406981d0801b002402482190eea1dc40068337006a008c3b581470f0e00441a58031099e09c413f81ad0ee60c241038066806b00343ba813511d61dca00ac00b002a007e05b8008802b1e04011801e80171dbc00580d70069002e01a800b00120cdc541804900761ec400a88010486174c38587070d0219d439b84db090e05f42a5830080172a0c00485d700921fec1fd800b168a1c4448184db11ed002e00587fa807707b40044035806a002419b86cf0e6e0aa411e8657066a01b42fb40358ff6002402486cf09b60c0c010403180120cdc0248011069601c401884c90b6e0ffc5364023882a002200fc00909b60a4c13c401580120124008807106960d241168269082d002e00483f703ce212a004c00b001216ec00a8c07013d002e00f8295001605cc3fc401f803e008c160801f0046002c01a84fd007900d600581730ff6002c0b982bf001216ec00a83fb0ba203ac01d841d1416118c4d5871117fe240c5ce891c8047002c01187ef022e00242dd80150016018c3cf834c8047002c27e801f001216ec00a800b00a6008c22781730ff61ce43f580350ba61e7c52286ff0e161c243f6850d0a3e236c34086d100b2281446681b515b60e3c2aa80b30d760c8c32481570902024c0e9403580160054227805702e6200413087fb07f6014c02e80350f622d340be818704ce01b4486405983f2) (ReplayFast.packedGroup 5 0x80070529000600580030002045c004800d02b204f400180130009003600380ca8003002c00280030002003404487ca801b001c00580010b7a00244238159091200140058001000600c409a806b10350026003800b000a00040048847001e000c0698035081e0ffc04a80f880130a8c001c00b0b7a000c004800d0022090c18b801680230004401800501c200d407380f3011a046a007c001000a04440668035012e103c20483d907de0ffc008400d800a000406488028013002c0018017001204ec002805f10010026002801f1001000e002800b016e1ec2000c00b002a000400c8003089e16f401f80088007001c001837a8013001400780148007006c03d800a8003001400585bd002a006400485d30dfe1c2c380868f11b6231c3898001089e05643cf8a3d131618045f68b110b3617640188135163a05b44034001801616f42e987010e261c2c34088c70dfe236c2fd801b047e214c5f68b11164e054c0dc800d0002000c1b68961051208840da80750cbe29ec13d8132801b002c2de85d30e161a043808713003608fc0dc88c717da054c58c8b2716220034037865300161dec1c981b3009900260028019002a034c0058005000e17ec1bd844f106a16f452b879f0dfe1c0440f868f0e2604d43f18b2716322d144c58525075e1ba400488090166020c01080690e090026004800a8033001400a801381a6004a00ac005001600542de801901760334227801702b20be452b87f312861f8c32686ff0e021c242bb85190aea049c46d87130da214544b0842f026e2d141d34019800a00540098017049a010c0058015002e01ec01a809701b610241f783ff0022230200bc0070fdd00560058005002a0344066844f0b7a200405785050fc5005640080db01da019c07b4013802603b43e14013801602dc002400d801616f4292844b0fc5001600382950016004c0068159002e001409e876a800b00643c4876f007a001401a805b01aa005407485b1004a085453a80848033002c3b78013001a005c0ac813d0ed6011c017801d0f01005e005800d0b7a1dbc08b87890f3e20ca006c76f001a0a8c3c4400d8016005c009807b0f0e002c3b7803701da019c022800d0059005e00d876e801b00d406a80b500a2013c0064015806a005402c4013800e1dd2004c04116d2273a003c00905e2005c00480050046001c15f80190ae2004c1a084fd065e0cc403080270052222415f80eb05fa08cc1554029801200d436f802908e1009e0ae802680530afc00283fb009203d4514401380461fe400480130ff5006600b80230ff20afc0038009000a00d40738029037a029c040805d0632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h44 h48 h52 h58 h60 h64 h94 h100 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1270 121),(R (R u48 Z2459 48) u64 64),Z3515⟩,⟨Z593,(R u94 Z1547 94),(R u101 Z2745 101),Z3859⟩,⟨Z871,(R u100 Z1752 100),Z2888,(R (R Z3952 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1146 7),(R Z2221 u108 108),Z3240⟩,⟨⟨(R u71 Z370 71),Z4154,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1365 u28 28),(R (R Z2563 u52 52) u58 58),Z3613⟩,⟨Z656,Z1571,Z2771,Z3881⟩,⟨Z908,(R (R u100 Z1868 100) u108 108),(R (R u57 Z2929 57) u58 58),(R Z3971 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4073,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,Z2325,Z3317⟩,⟨Z469,Z1428,Z2621,Z3668⟩,⟨(R u71 Z742 71),Z1598,Z2797,Z3907⟩,⟨Z947,(R u101 Z1901 101),(R u57 Z3010 57),(R Z3990 u42 42)⟩⟩,⟨⟨⟨Z188,Z4095,Z188,Z188⟩,Z1223,(R Z2379 u112 112),Z3388⟩,⟨(R (R Z515 u12 12) u43 43),(R u94 Z1531 94),(R u100 Z2679 100),Z3787⟩,⟨Z796,(R u94 Z1647 94),Z2837,Z3931⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1088,Z2161,(R u94 Z3194 94)⟩,⟨⟨Z334,(R (R Z4132 u42 42) u43 43),Z334,Z334⟩,(R u121 Z1277 121),(R u57 Z2497 57),Z3545⟩,⟨(R Z597 u108 108),Z1554,Z2755,Z3863⟩,⟨Z892,Z1758,Z2906,(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4057 u43 43),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),(R u37 Z2281 37),Z3259⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1384,Z2577,Z3617⟩,⟨(R Z676 u30 30),Z1583,Z2781,Z3886⟩,⟨Z913,(R u37 Z1876 37),(R u121 Z2938 121),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1198,Z2339,Z3328⟩,⟨Z477,Z1437,Z2633,Z3753⟩,⟨(R u71 Z749 71),(R (R Z1627 u28 28) u30 30),Z2804,Z3911⟩,⟨Z954,(R u37 Z1912 37),(R u121 Z3037 121),Z3995⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4101,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1228,(R Z2408 u43 43),Z3427⟩,⟨Z526,(R u94 Z1535 94),Z2686,Z3824⟩,⟨Z833,(R u37 (R u1 Z1672 1) 37),Z2847,(R Z3939 u12 12)⟩,⟨Z1002,(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4041 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1102 u30 30),(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z343 7),(R Z4138 u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1325 94),(R u121 Z2519 121),Z3574⟩,⟨Z609,Z1558,Z2762,Z3873⟩,⟨Z899,(R u100 Z1799 100),Z2910,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),(R u101 Z2304 101),Z3263⟩,⟨⟨(R u65 Z421 65),Z4167,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1391,(R Z2591 u122 122),Z3632⟩,⟨(R u7 Z707 7),Z1588,Z2788,Z3898⟩,⟨Z922,(R u101 Z1889 101),(R u121 Z2942 121),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4085 u42 42),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1203,Z2349,Z3352⟩,⟨Z481,(R Z1472 u30 30),Z2642,Z3762⟩,⟨(R u48 Z762 48),(R (R Z1631 u28 28) u64 64),Z2813,Z3920⟩,⟨Z964,(R u101 Z1936 101),(R u121 Z3041 121),Z4000⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4116 u43 43),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,(R Z2430 u112 112),Z3458⟩,⟨Z538,(R u94 Z1539 94),(R u37 Z2710 37),Z3828⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2859,(R Z3943 u12 12)⟩,⟨Z1018,(R u100 Z2049 100),(R u121 Z3143 121),(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1132 7),(R Z2217 u108 108),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4143 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1341,(R u121 Z2532 121),Z3589⟩,⟨(R Z646 u69 69),Z1563,Z2767,Z3877⟩,⟨Z904,(R u100 Z1848 100),(R u57 Z2922 57),Z3966⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,Z1184,(R u101 Z2316 101),Z3305⟩,⟨Z436,Z1422,(R Z2615 u52 52),Z3645⟩,⟨(R u7 Z722 7),Z1592,Z2793,(R Z3903 u26 26)⟩,⟨Z938,(R u101 Z1895 101),Z2999,Z3985⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,Z1215,Z2372,Z3382⟩,⟨Z486,(R u94 Z1527 94),Z2646,Z3778⟩,⟨(R u48 Z774 48),Z1641,Z2830,(R Z3924 u43 43)⟩,⟨(R Z991 u28 28),Z1958,(R u57 Z3110 57),Z4004⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),(R u48 (R u44 Z2446 44) 48),Z3506⟩,⟨Z573,(R u94 Z1543 94),(R u101 Z2734 101),Z3833⟩,⟨(R u65 Z856 65),(R (R Z1734 u36 36) u42 42),(R (R Z2880 u52 52) u64 64),(R Z3947 u12 12)⟩,⟨Z1022,Z2064,Z3155,(R (R Z4025 u26 26) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4032 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1076,(R u121 Z2106 121),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z331 71),Z4129,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1271 121),Z2488,Z3528⟩,⟨(R Z594 u108 108),(R u94 Z1550 94),Z2748,Z3860⟩,⟨Z877,(R u100 Z1753 100),Z2889,(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4052,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1148 7),Z2222,Z3247⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,(R Z1366 u28 28),(R (R Z2565 u52 52) u58 58),Z3614⟩,⟨Z661,Z1572,Z2772,Z3882⟩,⟨Z909,(R (R u100 Z1869 100) u108 108),(R u121 Z2935 121),(R Z3972 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1195,Z2329,Z3319⟩,⟨Z470,Z1431,Z2624,Z3670⟩,⟨(R u71 Z745 71),Z1600,Z2798,Z3908⟩,⟨Z948,(R u101 (R Z1904 u69 69) 101),(R u57 Z3012 57),(R Z3991 u43 43)⟩⟩,⟨⟨⟨Z261,Z4096,Z261,Z261⟩,Z1225,Z2382,Z3390⟩,⟨Z522,(R u94 Z1532 94),Z2680,Z3789⟩,⟨Z801,Z1652,Z2839,Z3932⟩,⟨Z997,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1089,(R (R Z2164 u108 108) u122 122),(R u94 Z3199 94)⟩,⟨⟨(R u7 Z337 7),(R Z4134 u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1279 121),(R u57 Z2499 57),Z3551⟩,⟨(R Z598 u108 108),Z1555,Z2757,Z3864⟩,⟨Z894,Z1763,Z2907,(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1167 71),(R u37 Z2284 37),Z3260⟩,⟨⟨(R u1 Z398 1),Z4161,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1388,Z2586,Z3618⟩,⟨(R Z678 u30 30),Z1584,Z2783,(R Z3895 u12 12)⟩,⟨Z915,(R u37 Z1879 37),(R u121 Z2939 121),Z3978⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,Z1199,(R u48 Z2343 48),Z3335⟩,⟨Z478,(R Z1444 u124 124),Z2637,Z3756⟩,⟨(R u71 Z751 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2806,Z3914⟩,⟨Z956,(R u37 Z1913 37),(R u121 Z3038 121),Z3997⟩⟩,⟨⟨⟨Z284,Z4102,Z284,Z284⟩,Z1229,Z2420,Z3430⟩,⟨Z529,(R u94 Z1536 94),(R u100 Z2689 100),Z3825⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),Z2850,(R Z3940 u12 12)⟩,⟨Z1005,Z2011,(R u121 Z3137 121),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4042 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 Z1104 94),(R (R Z2169 u108 108) u122 122),Z3211⟩,⟨⟨(R u7 Z344 7),(R Z4139 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1326 94),(R u121 Z2523 121),Z3575⟩,⟨(R Z621 u5 5),Z1559,Z2764,Z3874⟩,⟨Z901,Z1817,Z2911,Z3963⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1174 71),(R u101 Z2307 101),Z3292⟩,⟨(R u65 Z422 65),Z1392,(R Z2592 u122 122),Z3633⟩,⟨(R u7 Z710 7),Z1589,Z2790,Z3900⟩,⟨Z924,(R u101 Z1890 101),(R u121 Z2943 121),Z3982⟩⟩,⟨⟨⟨Z181,(R Z4086 u42 42),Z181,Z181⟩,Z1205,(R Z2354 u42 42),Z3353⟩,⟨Z482,(R u94 Z1475 94),Z2643,Z3763⟩,⟨(R u48 Z768 48),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2815,(R Z3921 u42 42)⟩,⟨Z966,(R u101 Z1937 101),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64),Z4001⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4117 u43 43),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1248 57),(R Z2432 u112 112),Z3477⟩,⟨Z540,(R u94 Z1540 94),(R u37 Z2716 37),Z3829⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1703 65) 101),Z2862,(R Z3944 u12 12)⟩,⟨Z1019,(R u100 Z2050 100),(R u121 Z3144 121),(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4048,Z35,Z35⟩,(R u7 Z1137 7),(R Z2218 u108 108),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4145 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1362 u28 28),Z2537,Z3591⟩,⟨(R Z647 u69 69),Z1564,Z2768,Z3878⟩,⟨Z905,(R (R u100 Z1865 100) u108 108),(R u57 Z2923 57),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4069,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,(R u101 Z2317 101),(R (R Z3311 u112 112) u124 124)⟩,⟨Z440,Z1423,(R Z2616 u52 52),Z3651⟩,⟨(R u71 Z736 71),Z1594,Z2794,(R Z3904 u26 26)⟩,⟨Z943,(R u101 Z1896 101),(R u60 (R u57 Z3000 57) 60),Z3986⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4092,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1217,Z2373,Z3384⟩,⟨Z487,(R u94 Z1528 94),Z2674,Z3780⟩,⟨(R u48 Z778 48),Z1642,Z2832,Z3927⟩,⟨(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),Z4007⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1256 u26 26),(R u48 (R u44 Z2448 44) 48),Z3509⟩,⟨Z574,(R u94 Z1544 94),(R u101 Z2738 101),Z3837⟩,⟨Z859,(R u100 Z1749 100),(R (R Z2881 u52 52) u64 64),(R Z3949 u12 12)⟩,⟨Z1023,(R u121 Z2093 121),Z3158,(R (R Z4026 u26 26) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1077,(R u121 Z2109 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4130,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1274 121),(R u57 Z2490 57),Z3531⟩,⟨(R Z595 u108 108),(R u94 Z1551 94),Z2753,Z3861⟩,⟨Z883,(R u100 Z1754 100),Z2896,(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1149 7),Z2276,Z3257⟩,⟨⟨Z387,Z4157,Z387,Z387⟩,Z1367,(R (R Z2567 u52 52) u58 58),Z3615⟩,⟨(R Z673 u30 30),Z1579,Z2773,Z3883⟩,⟨Z910,(R (R u100 Z1870 100) u108 108),(R u121 Z2936 121),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4075,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,(R u48 Z2332 48),Z3321⟩,⟨Z473,Z1432,Z2626,Z3745⟩,⟨(R u71 Z746 71),Z1603,Z2799,Z3909⟩,⟨Z950,(R u37 Z1907 37),(R u57 Z3014 57),Z3993⟩⟩,⟨⟨⟨Z264,Z4099,Z264,Z264⟩,Z1226,(R u48 Z2385 48),Z3412⟩,⟨Z523,(R u94 Z1533 94),(R u100 Z2683 100),Z3820⟩,⟨(R Z808 u112 112),Z1657,Z2841,Z3935⟩,⟨Z1000,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1092,(R (R Z2166 u108 108) u122 122),(R u94 Z3200 94)⟩,⟨⟨(R u7 Z341 7),(R Z4135 u42 42),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1280 121),(R u57 Z2503 57),Z3559⟩,⟨Z602,Z1556,Z2758,Z3866⟩,⟨Z895,Z1765,Z2908,Z3960⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1169 71),(R u37 Z2285 37),Z3261⟩,⟨⟨(R u65 Z415 65),Z4163,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1389,(R Z2588 u122 122),Z3619⟩,⟨(R u94 Z688 94),Z1585,Z2784,(R Z3896 u12 12)⟩,⟨Z917,(R u37 Z1880 37),(R u121 Z2940 121),Z3979⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4083,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1200,(R u48 Z2344 48),Z3339⟩,⟨Z479,(R Z1469 u30 30),Z2639,Z3757⟩,⟨Z758,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2807,Z3918⟩,⟨Z958,(R u101 Z1933 101),(R u121 Z3039 121),Z3998⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4114 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1231,Z2421,Z3449⟩,⟨Z531,(R u94 Z1537 94),(R u100 Z2692 100),Z3826⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1678 1) 37),Z2855,(R Z3941 u12 12)⟩,⟨Z1008,(R u48 Z2025 48),(R u121 Z3138 121),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 Z1117 94),Z2207,Z3225⟩,⟨⟨(R u71 Z364 71),(R Z4141 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u94 Z1331 94),(R u121 Z2525 121),Z3577⟩,⟨(R Z625 u5 5),Z1560,Z2765,Z3875⟩,⟨Z902,(R u100 Z1845 100),(R u57 Z2919 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1175 71),(R u101 Z2310 101),Z3294⟩,⟨(R u65 Z424 65),Z1393,(R Z2593 u122 122),Z3635⟩,⟨(R u7 Z714 7),Z1590,Z2791,Z3901⟩,⟨Z926,(R u101 Z1891 101),(R u121 Z2944 121),Z3983⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4087 u43 43),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1209,Z2361,Z3359⟩,⟨Z484,(R u94 Z1477 94),Z2644,Z3775⟩,⟨Z772,(R u94 Z1634 94),Z2824,(R Z3922 u42 42)⟩,⟨Z969,(R u101 Z1939 101),Z3105,Z4002⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4120,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1250 57),(R Z2433 u112 112),Z3479⟩,⟨Z541,(R u94 Z1541 94),(R u101 Z2729 101),Z3830⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),Z2863,(R Z3945 u12 12)⟩,⟨Z1020,(R u100 Z2056 100),(R u121 Z3149 121),(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1139 7),(R Z2219 u108 108),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4146 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1363 u28 28),Z2541,Z3596⟩,⟨(R Z649 u69 69),Z1565,Z2769,Z3879⟩,⟨Z906,(R (R u100 Z1866 100) u108 108),(R u57 Z2925 57),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4070 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R u101 Z2320 101),(R (R Z3313 u112 112) u124 124)⟩,⟨(R (R (R Z464 u12 12) u26 26) u42 42),Z1425,(R Z2618 u52 52),Z3663⟩,⟨(R u71 Z739 71),Z1595,Z2795,Z3905⟩,⟨Z944,(R u101 Z1898 101),(R u60 (R u57 Z3001 57) 60),Z3988⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4093,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1220,Z2374,Z3385⟩,⟨Z491,(R u94 Z1529 94),(R u100 Z2676 100),Z3783⟩,⟨Z790,(R u94 Z1643 94),Z2833,Z3928⟩,⟨(R (R Z994 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),(R Z4008 u42 42)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4124,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1265 121),(R u48 Z2450 48),Z3510⟩,⟨Z575,(R u94 Z1545 94),(R u101 Z2740 101),Z3854⟩,⟨Z864,(R u100 Z1750 100),(R (R Z2884 u52 52) u64 64),(R Z3950 u12 12)⟩,⟨Z1028,(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),(R Z4028 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1080,Z2152,(R u94 Z3193 94)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4131,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1276 121),(R u57 Z2493 57),Z3534⟩,⟨(R Z596 u108 108),Z1553,Z2754,Z3862⟩,⟨Z891,Z1755,Z2900,(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4056 u42 42),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1163 71),(R u37 Z2278 37),Z3258⟩,⟨⟨(R u1 Z389 1),Z4158,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1378,Z2574,Z3616⟩,⟨(R Z675 u30 30),Z1580,Z2780,Z3884⟩,⟨Z911,(R u37 Z1873 37),(R u121 Z2937 121),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4077,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1197,(R u48 Z2333 48),Z3322⟩,⟨Z476,Z1434,Z2632,Z3752⟩,⟨(R u71 Z748 71),Z1606,Z2803,Z3910⟩,⟨Z952,(R u37 Z1910 37),(R u121 Z3036 121),Z3994⟩⟩,⟨⟨⟨Z267,Z4100,Z267,Z267⟩,Z1227,(R u48 Z2392 48),Z3424⟩,⟨Z525,(R u94 Z1534 94),(R u100 Z2685 100),Z3823⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2843,Z3936⟩,⟨Z1001,(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1101 u30 30),(R (R Z2167 u108 108) u122 122),(R u94 Z3204 94)⟩,⟨⟨(R u7 Z342 7),(R Z4136 u42 42),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1282,(R u121 Z2516 121),Z3572⟩,⟨Z605,Z1557,Z2760,Z3868⟩,⟨Z897,(R (R Z1787 u36 36) u43 43),Z2909,Z3961⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),(R u37 Z2291 37),Z3262⟩,⟨⟨(R u65 Z418 65),Z4164,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1390,(R Z2589 u122 122),Z3620⟩,⟨(R u94 Z694 94),Z1586,Z2786,Z3897⟩,⟨Z919,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3980⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,Z1202,(R u48 Z2345 48),Z3341⟩,⟨Z480,(R Z1470 u30 30),Z2641,Z3760⟩,⟨Z761,(R (R Z1630 u30 30) u64 64),Z2811,Z3919⟩,⟨Z961,(R u101 Z1934 101),(R u121 Z3040 121),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4115 u42 42),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1232,Z2427,Z3452⟩,⟨Z535,(R u94 Z1538 94),(R u37 Z2703 37),Z3827⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1692 65) 101),Z2856,(R (R Z3942 u12 12) u26 26)⟩,⟨Z1017,(R u48 Z2031 48),(R u121 Z3142 121),(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4045,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1120 94),Z2209,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4142 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1338 u122 122),(R u121 Z2529 121),Z3579⟩,⟨Z626,Z1562,Z2766,Z3876⟩,⟨Z903,(R u100 Z1847 100),(R u57 Z2920 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u101 Z2313 101),Z3299⟩,⟨(R u65 Z427 65),Z1421,Z2594,Z3639⟩,⟨(R u7 Z719 7),Z1591,Z2792,Z3902⟩,⟨Z935,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),Z3984⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4088 u43 43),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1213,Z2362,Z3380⟩,⟨Z485,Z1499,Z2645,Z3776⟩,⟨(R u48 Z773 48),(R u94 Z1636 94),Z2829,(R Z3923 u43 43)⟩,⟨Z970,Z1957,(R u57 Z3106 57),Z4003⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),(R u48 (R u44 Z2442 44) 48),Z3501⟩,⟨Z545,(R u94 Z1542 94),(R u101 Z2732 101),Z3832⟩,⟨(R u65 Z854 65),Z1712,Z2875,(R Z3946 u12 12)⟩,⟨Z1021,(R Z2061 u112 112),(R u121 Z3150 121),(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1145 7),(R Z2220 u108 108),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4153,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1364 u28 28),(R (R Z2562 u52 52) u58 58),Z3610⟩,⟨Z652,Z1566,Z2770,Z3880⟩,⟨Z907,(R u100 Z1867 100),(R u57 Z2927 57),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,(R u101 Z2322 101),(R (R Z3316 u112 112) u124 124)⟩,⟨Z467,Z1426,(R Z2619 u52 52),Z3665⟩,⟨(R u71 Z740 71),Z1597,Z2796,Z3906⟩,⟨Z945,(R u101 Z1899 101),(R u60 (R u57 Z3003 57) 60),Z3989⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4094,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1221,(R Z2377 u112 112),Z3386⟩,⟨Z493,(R u94 Z1530 94),Z2677,Z3784⟩,⟨Z795,(R u94 Z1646 94),Z2834,Z3930⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57),(R Z4009 u43 43)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4125,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1268 121),(R u48 (R u44 Z2453 44) 48),Z3512⟩,⟨Z578,(R u94 Z1546 94),(R u101 Z2742 101),Z3858⟩,⟨Z868,(R u100 Z1751 100),(R (R Z2885 u52 52) u64 64),(R (R Z3951 u12 12) u42 42)⟩,⟨(R Z1070 u69 69),(R u121 Z2100 121),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4029 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
