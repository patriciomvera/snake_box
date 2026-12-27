import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2375672 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 89464347826474012186542088) (lf 123709622493337) (lf 3522821)) (node (lf 11879456905) (lf 106114751733905) (lf 106390194929471084095537184) (lf 3195211)) (node (lf 84628054252196339615170568) (lf 140200686117047) (lf 68726792478765) (lf 3441021)) (node (lf 106113677861009) (lf 1695943) (lf 811059) (lf 16644964464))) (node (node (lf 13221568645) (lf 10994736874783114616866) (lf 53332555816989) (lf 3490073)) (node (lf 29138736029715) (lf 93091568007182266614972436) (lf 13060772240729089523746) (lf 3359063)) (node (lf 102815008776339) (lf 6778691653) (lf 139104396091621) (lf 2031623)) (node (lf 55528894275619) (lf 5839167571) (lf 1892567) (lf 55528894275619))) (node (node (lf 1677795333) (lf 15906218149) (lf 139103053766869) (lf 3408169)) (node (lf 99516071190675) (lf 31339772715033) (lf 129757741613220) (lf 3228003)) (node (lf 2214846487) (lf 7047159877) (lf 132507192058031) (lf 16644472884)) (node (lf 99517145063557) (lf 121510599237829) (lf 14020102025499227553884) (lf 99517145063557))) (node (node (lf 918828891648401540) (lf 16040452263) (lf 69825364451415) (lf 3522869)) (node (lf 30238247673875) (lf 16980123821) (lf 136904835899561) (lf 3375473)) (node (lf 14966579351) (lf 5167947789) (lf 132507057660081) (lf 1884367)) (node (lf 127004935774371) (lf 1777753) (lf 70927023743073) (lf 127004935774371)))) (node (node (node (lf 1335443) (lf 792726454291169416) (lf 1794139) (lf 3211535)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 123710025212113) (lf 3342667)) (node (lf 720660063086346376) (lf 12953575601) (lf 68727060930605) (lf 3359103)) (node (lf 1335331) (lf 6510223437) (lf 8389566549) (lf 1335331))) (node (node (lf 13221798021) (lf 129205167022243) (lf 53332555767837) (lf 3277083)) (node (lf 15944596496389) (lf 12148048020) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 1286173) (lf 55530505150469) (lf 132507057627309) (lf 16644243480)) (node (lf 55528894308389) (lf 5839151123) (lf 8523849851) (lf 55528894308389))) (node (node (lf 2751602697) (lf 3288719399) (lf 123709890928797) (lf 3309867)) (node (lf 86321931657349) (lf 11585104749883086422042) (lf 1071984270166769830) (lf 3375461)) (node (lf 6375596059) (lf 12101532535098593296392) (lf 9372022478413690945710) (lf 16644489270)) (node (lf 125905692565637) (lf 120960776315028) (lf 16980476124) (lf 125905692565637))) (node (node (lf 1433745) (lf 62125695688749) (lf 140202833862875) (lf 3506487)) (node (lf 47832447049751) (lf 34638576148527) (lf 7449976939) (lf 3482023)) (node (lf 53328528793629) (lf 14027432133) (lf 8892402629997261095088) (lf 15436775508)) (node (lf 8486322024707295297670) (lf 6510288983) (lf 3195139) (lf 8486322024707295297670)))) (node (node (node (lf 1089541) (lf 1044931881915957384) (lf 6376087579) (lf 3457297)) (node (lf 1812127763) (lf 3959873587) (lf 123709622460577) (lf 3277139)) (node (lf 972865490711117960) (lf 680003) (lf 59930162339885) (lf 3506559)) (node (lf 87650737709102135901454371) (lf 7584096337) (lf 7852433461) (lf 87650737709102135901454371))) (node (node (lf 581639) (lf 1417261) (lf 68725718556749) (lf 3522845)) (node (lf 46730922074117) (lf 11437260579666835947558) (lf 107598678076771388835266596) (lf 3277151)) (node (lf 51129237069837) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 15436316700)) (node (lf 55528894275589) (lf 51132995624981) (lf 8523833451) (lf 55528894275589))) (node (node (lf 684626317392527492) (lf 7449468971) (lf 139103053717709) (lf 3457325)) (node (lf 117108257235077) (lf 12953542813) (lf 7047258153) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 1925325) (lf 111225898279995991999184944) (lf 16644522042)) (node (lf 8412490009117514285188) (lf 1761367) (lf 14093889002893577404510) (lf 8412490009117514285188))) (node (node (lf 1140957193) (lf 11216124826914795126800) (lf 140202833862815) (lf 3440955)) (node (lf 100615985504407) (lf 69823216672815) (lf 16040960235) (lf 3424627)) (node (lf 53328528777233) (lf 13758931085) (lf 1007733) (lf 15436873824)) (node (lf 57728185999399) (lf 53332287332377) (lf 3293443) (lf 57728185999399)))) (node (node (node (lf 4630683653) (lf 58827026571307) (lf 14967070875) (lf 3326231)) (node (lf 10403111059) (lf 1482805) (lf 1013431976446263456) (lf 3424597)) (node (lf 32437539397651) (lf 1613893) (lf 139104396091627) (lf 1597575)) (node (lf 1351717) (lf 132506252353741) (lf 2039991) (lf 1351717))) (node (node (lf 1630343) (lf 11068262641749675245580) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 46732801187861) (lf 11437260579116744491030) (lf 130307497435301) (lf 3440993)) (node (lf 10478164982626875768844) (lf 1035941177349128326) (lf 13503521126143666798638) (lf 16644374568)) (node (lf 125906229436579) (lf 102762974726248130400632852) (lf 70926889492573) (lf 125906229436579))) (node (node (lf 24740957888517) (lf 11745452199) (lf 1826911) (lf 3391797)) (node (lf 6641530511650192507012) (lf 12953493677) (lf 132506789404841) (lf 3244399)) (node (lf 10671579287) (lf 1053962173398220994) (lf 132507192107217) (lf 1884355)) (node (lf 30239321546787) (lf 12617969311018801217558) (lf 14093884496544365527102) (lf 30239321546787))) (node (node (lf 5436088337) (lf 106114751766697) (lf 53332690051105) (lf 3211591)) (node (lf 7896026205551489900678) (lf 106115691405471) (lf 62129722712165) (lf 3219847)) (node (lf 123708011454623) (lf 647239) (lf 1007715) (lf 16108011632)) (node (lf 57728185999369) (lf 136903762043093) (lf 3457285) (lf 57728185999369))))) (node (node (node (node (lf 1204357) (lf 89464347826477860678565896) (lf 136903762026649) (lf 3547567)) (node (lf 14026940553) (lf 132504104607913) (lf 106390194929471083827036192) (lf 3244363)) (node (lf 84628054252200188107210760) (lf 140200686117039) (lf 68727060930661) (lf 3473789)) (node (lf 123705863905425) (lf 1827023) (lf 679987) (lf 16913465468))) (node (node (lf 10000375941) (lf 10994736881380318601250) (lf 68725718605909) (lf 3522841)) (node (lf 29139004465171) (lf 11363716796102272647188) (lf 1876069) (lf 3408215)) (node (lf 120407194820755) (lf 5704818693) (lf 132507057823949) (lf 2031751)) (node (lf 29140078370853) (lf 6107603027) (lf 1892535) (lf 29140078370853))) (node (node (lf 2751537157) (lf 15906218125) (lf 121510733455517) (lf 3457321)) (node (lf 117108257235091) (lf 31339638497305) (lf 16040927463) (lf 3260771)) (node (lf 4228128799) (lf 7046995977) (lf 140203907735727) (lf 102266795671606)) (node (lf 125906229469349) (lf 119311307415701) (lf 14020088513050675347548) (lf 125906229469349))) (node (node (lf 918828892453707908) (lf 16040583343) (lf 69825364418591) (lf 3359031)) (node (lf 30238650343447) (lf 16980123805) (lf 136905372803241) (lf 3408241)) (node (lf 14966841503) (lf 6241755149) (lf 132506789224625) (lf 2031695)) (node (lf 127005338443943) (lf 53332287348821) (lf 70926889525345) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 1044931881915957412) (lf 6241869907) (lf 3244303)) (node (lf 1204243) (lf 3959857203) (lf 123710025179345) (lf 3440973)) (node (lf 972865490711134356) (lf 106115624206496) (lf 62129722466349) (lf 3383707)) (node (lf 2617548835) (lf 7583965261) (lf 8389566517) (lf 2617548835))) (node (node (lf 73735) (lf 1053937981860438178) (lf 68725987057741) (lf 3293467)) (node (lf 29139004497941) (lf 1499191) (lf 107598678076773038304280612) (lf 3359067)) (node (lf 18143888236565) (lf 125908377247941) (lf 139104127590605) (lf 100066027552796)) (node (lf 29140078338053) (lf 102157552558725185994768402) (lf 8389615723) (lf 29140078338053))) (node (node (lf 2751668233) (lf 4228259887) (lf 139103322218701) (lf 3326251)) (node (lf 99516339658901) (lf 104466155389082) (lf 1908841) (lf 3391845)) (node (lf 4228112407) (lf 12101532535098593280008) (lf 1974385) (lf 12886425658)) (node (lf 125906229436549) (lf 118761551593620) (lf 2089087) (lf 125906229436549))) (node (node (lf 1433759) (lf 26941055115281) (lf 123710025195679) (lf 3522871)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 7315742763) (lf 3506545)) (node (lf 53328528793625) (lf 15906513101) (lf 1085498367919390896) (lf 16644735060)) (node (lf 1384489) (lf 53332287348761) (lf 3227907) (lf 1384489)))) (node (node (node (lf 872488965) (lf 1044931881915941000) (lf 104576584825608357357961242) (lf 3490065)) (node (lf 5570224147) (lf 3691405347) (lf 1013431976714764496) (lf 3342675)) (node (lf 1269787) (lf 811075) (lf 68726792233005) (lf 3539327)) (node (lf 11208532131) (lf 6510223377) (lf 2089209) (lf 11208532131))) (node (node (lf 1122439) (lf 26941055131685) (lf 51132995575837) (lf 3359007)) (node (lf 46732801155093) (lf 11437260579666835947542) (lf 107598678076773038304034852) (lf 3318163)) (node (lf 51129505521685) (lf 1630279) (lf 1957999) (lf 16644276252)) (node (lf 99517145063587) (lf 51132995510293) (lf 8523833435) (lf 99517145063587))) (node (node (lf 756683911430455428) (lf 7449600047) (lf 8265136760400524181660) (lf 3522861)) (node (lf 117110136316053) (lf 16980123835) (lf 7584161833) (lf 3539301)) (node (lf 10805829783) (lf 1794243) (lf 111225898279995991730552880) (lf 1884352)) (node (lf 8412526040113556504708) (lf 52232641470487) (lf 14093889002893577404478) (lf 8412526040113556504708))) (node (node (lf 3288473613) (lf 106114751783085) (lf 9371954918370892693662) (lf 3522875)) (node (lf 118208171548823) (lf 69823216672799) (lf 15906726059) (lf 3252619)) (node (lf 53328528744465) (lf 15906611405) (lf 958563) (lf 16644833376)) (node (lf 57727112241161) (lf 5973385241) (lf 3326211) (lf 57727112241161)))) (node (node (node (lf 78582687194285503361908741) (lf 32438613270563) (lf 122060556427418) (lf 3375385)) (node (lf 84672462880915) (lf 11363446580124630417428) (lf 1013430876934635680) (lf 3473749)) (node (lf 50031738724379) (lf 5704884293) (lf 132507057873069) (lf 1695879)) (node (lf 29139809902627) (lf 132506252353681) (lf 2089191) (lf 29139809902627))) (node (node (lf 1122313) (lf 11068532859376786292772) (lf 123709890978005) (lf 3227943)) (node (lf 46732801122309) (lf 104465886920854) (lf 129757943210180) (lf 3490145)) (node (lf 121506572181645) (lf 5436399685) (lf 132507192090855) (lf 15436447788)) (node (lf 99517413531813) (lf 102762974708232082422267924) (lf 114852675792889672658419804) (lf 99517413531813))) (node (node (lf 42333143932933) (lf 12819226795) (lf 69825498701915) (lf 3424565)) (node (lf 7822230220957683957892) (lf 12953493661) (lf 136904835915945) (lf 3285391)) (node (lf 12819095707) (lf 1679437) (lf 132507192107185) (lf 2031683)) (node (lf 30239724216359) (lf 12617996333166656798742) (lf 140203706269886) (lf 30239724216359))) (node (node (lf 82209907429036952849055752) (lf 132503030833321) (lf 53332689952801) (lf 3342663)) (node (lf 7896026205551422750854) (lf 140200686117051) (lf 68727060930667) (lf 3375485)) (node (lf 106113677893785) (lf 778319) (lf 1007699) (lf 2031846)) (node (lf 89462576903014139050622984) (lf 119311441764505) (lf 3482023) (lf 89462576903014139050622984))))) (node (node (node (node (lf 1335429) (lf 92919941079177) (lf 136904298930329) (lf 3178765)) (node (lf 14027071633) (lf 132503030800529) (lf 106390194929469984315408416) (lf 3260747)) (node (lf 84628054252200188107194376) (lf 140200686117023) (lf 62129722662957) (lf 3506557)) (node (lf 123708011454617) (lf 1958095) (lf 13651140117477859147826) (lf 17047683198))) (node (node (lf 11074183301) (lf 129204227498147) (lf 68725718605853) (lf 3195163)) (node (lf 46731190509587) (lf 11363716797751741415444) (lf 57731139264581) (lf 3424599)) (node (lf 120409073901723) (lf 6778560517) (lf 132507057823917) (lf 100065759117336)) (node (lf 55528357437477) (lf 5704933395) (lf 1761463) (lf 55528357437477))) (node (node (lf 22541666230281) (lf 8707655931444491223180) (lf 123709890928845) (lf 3506473)) (node (lf 117108525670547) (lf 11585104751532957909034) (lf 131407277777063) (lf 3309923)) (node (lf 6375612447) (lf 7047159817) (lf 131407411994799) (lf 12214362166)) (node (lf 125905424130181) (lf 121510330671253) (lf 14020102025498824900700) (lf 125905424130181))) (node (node (lf 9961593105864873607174) (lf 1450033) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 47832447000599) (lf 1135009372759752860) (lf 1080992019110461608) (lf 3441009)) (node (lf 1318945) (lf 7315496973) (lf 1085498367919587536) (lf 2031823)) (node (lf 127005338427555) (lf 5973401685) (lf 1729453183732678752) (lf 127005338427555)))) (node (node (node (lf 1597603) (lf 8560081976655523119240) (lf 6241869851) (lf 3293455)) (node (lf 1543675923) (lf 3557187619) (lf 123709890961617) (lf 3457357)) (node (lf 972861642219094152) (lf 565315) (lf 68726792429645) (lf 3408255)) (node (lf 2885984291) (lf 62128917192781) (lf 7852564565) (lf 2885984291))) (node (node (lf 188423) (lf 1053944579064430763) (lf 53332555702301) (lf 3326235)) (node (lf 46731190542357) (lf 34638441930775) (lf 107598382910851810972958756) (lf 3277149)) (node (lf 15944730714125) (lf 125908377182341) (lf 130307497500845) (lf 102265050841116)) (node (lf 55528894341157) (lf 1744981) (lf 8389615707) (lf 55528894341157))) (node (node (lf 92919001325701) (lf 7449485359) (lf 123709890863261) (lf 3375405)) (node (lf 117108525703317) (lf 12953542837) (lf 7584161893) (lf 3424613)) (node (lf 6375596055) (lf 12175328519692063703106) (lf 70926084202545) (lf 12482797626)) (node (lf 6641602578041397330052) (lf 120960574849172) (lf 70927023595583) (lf 6641602578041397330052))) (node (node (lf 927837191354318982) (lf 62125695672361) (lf 140202833862871) (lf 3359035)) (node (lf 87421443301523) (lf 69823216705583) (lf 7449960491) (lf 3539313)) (node (lf 18143888220177) (lf 14832738501) (lf 1085498367650955440) (lf 15436791894)) (node (lf 57727112241189) (lf 5973401625) (lf 3252619) (lf 57727112241189)))) (node (node (node (lf 4630618117) (lf 1400875) (lf 14967087323) (lf 3358995)) (node (lf 82814444134824463330082835) (lf 3691405331) (lf 1013431976714764448) (lf 3375445)) (node (lf 17044376608787) (lf 1614019) (lf 110016382146554406048989228) (lf 3211649)) (node (lf 11476983971) (lf 7583965201) (lf 2040039) (lf 11476983971))) (node (node (lf 1237127) (lf 26941055131661) (lf 68725718556701) (lf 3178785)) (node (lf 29139004465157) (lf 11437233557518980268054) (lf 130307766132933) (lf 3375457)) (node (lf 51129505521677) (lf 12027664488512300269574) (lf 69826572574827) (lf 94569274638376)) (node (lf 125905424130211) (lf 102762974726248130400632900) (lf 8523833403) (lf 125905424130211))) (node (node (lf 756688309476966532) (lf 11879702695) (lf 9298167940976811278492) (lf 3309873)) (node (lf 117108525670533) (lf 12550840477) (lf 132506789404901) (lf 3309933)) (node (lf 12819112095) (lf 1925315) (lf 111225898279994892218925104) (lf 2031808)) (node (lf 8412526040113757855876) (lf 12617996333166656897094) (lf 14093889002893577273406) (lf 8412526040113757855876))) (node (node (lf 5435957261) (lf 106114751783081) (lf 9371950412022486253726) (lf 3350935)) (node (lf 118209782161559) (lf 106115691405495) (lf 130857723322538) (lf 3449251)) (node (lf 10625756950164884652048) (lf 14832738445) (lf 958547) (lf 15436906596)) (node (lf 57728185999397) (lf 6510288921) (lf 3350935) (lf 57728185999397)))) (node (node (node (lf 10000343173) (lf 58826892337187) (lf 1810525) (lf 3408153)) (node (lf 1220629) (lf 11363716797751741530148) (lf 7181475939) (lf 3490133)) (node (lf 10404368998033204142098) (lf 6778626117) (lf 139104127639781) (lf 1884167)) (node (lf 55528088969251) (lf 1008921229322190992) (lf 2089175) (lf 55528088969251))) (node (node (lf 22541129293829) (lf 11068532857727317475340) (lf 139103322218715) (lf 3309863)) (node (lf 83418980732527781374738436) (lf 31339772813353) (lf 129757943210148) (lf 3514795)) (node (lf 14832345237) (lf 4765294601) (lf 140203907735787) (lf 16644407340)) (node (lf 95119098552453) (lf 102762974726246480931749908) (lf 14020102025499227619436) (lf 95119098552453))) (node (node (lf 42334217805837) (lf 16040452267) (lf 69825498701911) (lf 3473717)) (node (lf 1237015) (lf 16980123829) (lf 136905372803301) (lf 3309935)) (node (lf 14966579355) (lf 6241755205) (lf 132507191877809) (lf 2031811)) (node (lf 10846892702916925472774) (lf 122609976533143) (lf 70927023841393) (lf 10846892702916925472774))) (node (node (lf 14026940557) (lf 106114751766673) (lf 106390194929471084095537232) (lf 3457353)) (node (lf 1253401) (lf 106115691372719) (lf 68726792478821) (lf 3391869)) (node (lf 123705863938193) (lf 909391) (lf 1007667) (lf 16913318012)) (node (lf 89464347826477860678582308) (lf 123709622509721) (lf 3490053) (lf 89464347826477860678582308))))) (node (node (node (node (lf 1597573) (lf 128104984289417) (lf 1117012018962530456) (lf 3162383)) (node (lf 14027202705) (lf 132504104607889) (lf 123710025212121) (lf 3293515)) (node (lf 119307817394313) (lf 9371806279240076607646) (lf 68727060930637) (lf 3539325)) (node (lf 123708011454609) (lf 1712209) (lf 8389566565) (lf 123708011454609))) (node (node (lf 13221666949) (lf 129205167038635) (lf 68725987057749) (lf 3244315)) (node (lf 46732801122323) (lf 12148056213) (lf 59930162520101) (lf 3490135)) (node (lf 120409073868947) (lf 55531042086981) (lf 139104396091597) (lf 15436283928)) (node (lf 29139809902597) (lf 6107619411) (lf 16712007896) (lf 29139809902597))) (node (node (lf 1677860873) (lf 1433647) (lf 139103322218709) (lf 3522857)) (node (lf 117110136283283) (lf 11585104751532957909018) (lf 16040911015) (lf 3342691)) (node (lf 2080595991) (lf 12101532535097922191368) (lf 9372026984762365821102) (lf 15436529718)) (node (lf 125906229502117) (lf 120960776315076) (lf 16980484317) (lf 125906229502117))) (node (node (lf 1302673) (lf 26941189365801) (lf 123710025195735) (lf 3424567)) (node (lf 47832446984211) (lf 1564735) (lf 1925227) (lf 3457393)) (node (lf 18144022470681) (lf 100344827939109294114897932) (lf 1085498367919587504) (lf 117661971955796)) (node (lf 6715398561535624495238) (lf 48934106603545) (lf 3162371) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 1044928033423917192) (lf 6376087635) (lf 3326223)) (node (lf 1812111379) (lf 3557187603) (lf 123709890896033) (lf 3227987)) (node (lf 972865490711134344) (lf 581699) (lf 68726792429613) (lf 3441023)) (node (lf 2886000675) (lf 53331750395921) (lf 7852564533) (lf 2886000675))) (node (node (lf 319495) (lf 1053944579064422562) (lf 68725987057693) (lf 3490077)) (node (lf 29138736029701) (lf 34638307581975) (lf 107598678058756990325784612) (lf 3211615)) (node (lf 51129237069845) (lf 954875284410613892) (lf 9298240007368015970476) (lf 12886179868)) (node (lf 55528357404677) (lf 48933972369477) (lf 8389615675) (lf 55528357404677))) (node (node (lf 92919001391241) (lf 3154468903) (lf 139103322218653) (lf 3440941)) (node (lf 99516071190661) (lf 12953542829) (lf 62129454227497) (lf 3457381)) (node (lf 6375858207) (lf 1794253) (lf 111225898279995991999184976) (lf 15436562490)) (node (lf 8412526040113757855906) (lf 990910679573102740) (lf 69826438225983) (lf 8412526040113757855906))) (node (node (lf 1187857) (lf 62125695672337) (lf 123710025162911) (lf 3391803)) (node (lf 118207768879251) (lf 69823216705567) (lf 7181459499) (lf 3359091)) (node (lf 53328528777241) (lf 15906480325) (lf 1085497268139327664) (lf 16644751446)) (node (lf 57727649128487) (lf 6510288981) (lf 3285391) (lf 57727649128487)))) (node (node (node (lf 2483200005) (lf 32438747504683) (lf 14832853147) (lf 3178773)) (node (lf 10134659219) (lf 3959840803) (lf 1013431976714698912) (lf 3391829)) (node (lf 32437673631771) (lf 1630403) (lf 132507057873125) (lf 12214255623)) (node (lf 93469629776035) (lf 62128917192721) (lf 2040023) (lf 93469629776035))) (node (node (lf 1368199) (lf 59926672416811) (lf 68725718491165) (lf 3359011)) (node (lf 46731190509573) (lf 11437260579666835849238) (lf 128108474179749) (lf 3408225)) (node (lf 10478164982626875818004) (lf 963883583311200390) (lf 69826572574767) (lf 15436415016)) (node (lf 125905692565667) (lf 102762089264516544363790356) (lf 2072701) (lf 125905692565667))) (node (node (lf 24740957921293) (lf 16040468655) (lf 9298154428528259072156) (lf 3375413)) (node (lf 117110136283269) (lf 16980074653) (lf 128108608659625) (lf 3211631)) (node (lf 14966595743) (lf 1925339) (lf 132507192107241) (lf 1884227)) (node (lf 1368103) (lf 12617996333166656897046) (lf 14093889002892771967038) (lf 1368103))) (node (node (lf 2214731785) (lf 132504104607919) (lf 1843297) (lf 3547567)) (node (lf 6715326495144419672198) (lf 106115691405487) (lf 1941613) (lf 3187075)) (node (lf 106113677910169) (lf 663631) (lf 958515) (lf 16644866148)) (node (lf 57728186064937) (lf 123709622509781) (lf 3449251) (lf 57728186064937)))) (node (node (node (lf 11074084997) (lf 58827831877675) (lf 68725987057755) (lf 3424537)) (node (lf 15944596496403) (lf 11363716797751741530132) (lf 6778806307) (lf 3539285)) (node (lf 120407060603027) (lf 5167947781) (lf 130307900350637) (lf 1884295)) (node (lf 29140078338083) (lf 1080978823360118928) (lf 2089143) (lf 29140078338083))) (node (node (lf 1140924421) (lf 11068532859376786243596) (lf 123709890977949) (lf 3326247)) (node (lf 86321931657363) (lf 31339772813337) (lf 127558718357668) (lf 3539297)) (node (lf 8117288054694580748428) (lf 7047094341) (lf 140203907735783) (lf 15436513332)) (node (lf 125905692598437) (lf 102762974726248130400518164) (lf 14020102025499227619420) (lf 125905692598437))) (node (node (lf 9887797112474236461060) (lf 12819226791) (lf 69825498701855) (lf 3506485)) (node (lf 17044108140563) (lf 12953428125) (lf 132506789388457) (lf 3342703)) (node (lf 12819095703) (lf 7315497029) (lf 132507057856721) (lf 1884239)) (node (lf 10846928735012479320070) (lf 999917878962077846) (lf 70927023841377) (lf 10846928735012479320070))) (node (node (lf 10805715081) (lf 132504104607917) (lf 106389051217826615441096736) (lf 3490121)) (node (lf 84628054252200188107210772) (lf 106115691372703) (lf 59930565189677) (lf 3416479)) (node (lf 123708011454621) (lf 1712335) (lf 811091) (lf 17047535742)) (node (lf 89464347790445215167578120) (lf 136904298930389) (lf 3514795) (lf 89464347790445215167578120))))))
set_option maxRecDepth 524288 in
private def p2375672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a323c6770c8d194e33b86528b0b1bd42c2466f8dfe19ba303c6bd0c0d17c635e85f08d0f1af4353467f8d7a19fa305c6e90c1501ee374807a8bf31ba42fc467d8dd21b9a31bc6e90cf9104e385841283231c2c0c841518e16054204ac70b012916163788584873b1b141ce46338d820e7230ac6c70739184e361839c88271aac209439f8d1e0e7a308c693073d1836348839e86cf1a2c1b3460b8d1a0d9a1a6c6870699064631b819082a318cc0a840958c2a025203dc61100f5181e309807a80cb183403246018c0e01922fec60b00c9006e300801a8bf317e400d45f18bfa006a000c5f1000117ce2f9800086770fa419d47e7805a210a340c37d0d0117de2c385f689b7163c26d479f8b16202a2a3c3e7111d14e62c688308943161c3d544758b162182239c58b0fcd11962c5879e87570a443fd41df805e077a0eec02f03b90e7e18883aa873b0c4c250437f86fa14e219ac37b08c90cbe018833481d700b40754053862a0cba019c03300a50146019805083cf0dfc1cf40fb86fe0e7201ac03501f503e601a80f8806f00dc0f341e9806e07a2198c31506610e161c2854687070e0c23a4337870611ca18bc317066d15261c2854886730c5c19c40558066015207bc03501ed223e1d080e507ad202621a8808911b0a3c14681a70bd917a62f48000911719bc37f870c91131c042de46738cee19ca443c2c70cae19b6385866c910b1604255467b8e1619ea441c001094217cc33a86c6910303b404d487f817617ae08e80010bd6189a340c34d0a721a0437c86d68047013c433811106ea008c03147dd8fba0a7a43ec5430ad520f641e85be90f7118c23087c88c6b18d4032433b88fa0cec1ea46358c0e1bdc31a487980d2019c18348098b1602e440448778b5216fa43ac0dd0215207e0338187059e207a439c5a90ba921c6094845690df03b4085486d87420ee232dc5a90cb50bf617f82fd00d91cae168872a90d7212c2fb829c90d30a243d64275850209d2433c04f01111e2e1a8878a90cb0e841ec486387221552404c29f0cb7196c40485be90c30a2c151485f81ca040242ec5270b91216e14f88598f6a0ee242bc4e30b4d21562d78853885e16fa344c68906991fe62bb87f890a3041430e829e904b1644412484f85120ad2426c4410835212e2c3857d0b02170c424c6cf0955211e2bd83b8908b0a2430b484381c603843cc484183520a8614482a08fbb160c1dc46438fba190a41fc5890b8620f63fe83b8907716f441cc6e30aa909f607282b284e709f4139806c8fcb12a4367c7e50d9d20a61fa88288c47161c28185bc8c3f1bd430f46038c06188a304c60900c920de30e8104906b0b9c18545fb8bf6190a419c4d509791a0e341834c88f311e407f483186421334259482f817210a4416c3ef10591f6619087d8905b0c841db482982de20a2415c3f31053012c082482789ae12f2412c0b307751ab6141856e8d0b1ab42f7c34d0bde1a12310c6bd0c4117de32d865d0bee17ec38086cf1047170c2bc84aa90430a2c3d6481589ae205239ac5af0bba0bac3fb85bc89b7132c25981ad03521cec26d8734903f01a413e83070615207626b820a903712ac2bc85bc8fd3161c3f446a188820f320eac70b0d41073e0e7800503a9185e2c5829c8bcf13840e2820e817b000405e85e70dee185a40cc32b078d205e0e2832d097d1ede3db866c902b06d425e47098e121c2c32b481381a20f2a408c28704ee01b2407c3970aa920362d485bc90170a2c15187a10b79202637a8700900f16d416248058afa1752401c795053920063a081a90eed1ffe130825704211ff638086998dea1a623fdc2eb05651fe62be85be8c5f05fc18545ff8d020d3217cc5ff0c5d0bde17b82f8847311742ea4223847208fc27582228fef17543fac7bf0df50c16181830500d91fce108819304251fc63a085910ed51fbe29084bc8fdb0dbc1b685c88fd710142d347e98b52143c2de47e78b5e16fa3edc23f0fb616f23f2c6e90e051f8e0c28405021d1f863ca84ae85f30be403647df8d9e1ba434d47dd8bf61972318c6030c611f6e38186518dd2194213ac27500d91b2e37f86ca8fb30e841dd47d7886a170a312c6f90c491b3637a86cc8fab061424d47d38506159a3e8c4e10b4d1f3e3df86b48f9b0bac2ea47cb81fe198e331870b0c351f26032834d0c121be434047c787fe1f1622483c88f870ffc22383c88d771af435d46fd89021ade37e86ff0d6d1b8e3ce86e28cd7180c33547c189c212f23dfc70b0e1103de0ac809901ed1ef622e84808f771c3c333c6f50ccd1a9638786f50d4919860ad841a8cb3180c330461d8cb21bfc30e47b989ee16f2377c5850b7e1bbc3dbc70b0df51ed634e865e8f67030c1e447b1886a16fa33dc6ef0b09183e33d85f580ca17d430747af885e12023d6c1a305391eae0d6829c8f5313dc2e147a78a4a071c25e4285850a013c10847a583520a723d1c28b0b860a7c3d0c7890e011a762ff869c8f3f0a2c14f479d8dfe1bf23cdc70b0cc50746001800903a11e6600080650bd21be430445ed800217ae2f685ea8f2f12ac3cac65d0f271ba4367479185120a7a34bc6ff0d2d1e3e000834d0bd61bcc341478d888e17223c5c35708ad1e262fb865a8f0f16bc2de457587360a142b643bf8dfe19621aac355001d0ede1db8575077d) (ReplayFast.packedGroup 6 0x1441074927924e24de3a082bf0e91249e2ca8936924b009c25f492392461c323a5c393090515d618e83250f1d09862ca875309c6164c14185a70b2a166424882610ace15b41b580fb00d22492130c74b0ade249c03482610ae9249e2a4835101f6249604189268e9713c42ac8549124a01a42bac7ff0e96082a042c5670ada0dac04280fa89230a0c248820b0422007c02880690aea0e6c2a484f10add1246141892509220e6c185825f03d2001402887f2926f1cfc15f8746926b0e8421a80ad107d22c62e187010d321b344584933835a0a8a498c3cb07920db419845c58416007c10841bd837a084a2e0c5c50ae21702497c1c5042524b61b7856e8e370bac38d483d8b1220f2495c3c9078e031c18a49298e8a182422f85d4924f08443f981e88f6316243d849258ade15b413084f10a91248e3ce87e892430a4417582b8923f00cc087491d821600740874885910a0a8a48dc435115524661058081041d214e2d48852919b15fc2b98321119a14e248bc57b0ba1221e14585af110e185a48ac7650a3a14ac36145278eca149c28c86c290b7164442d45ab8b5613f42de4913877615fc2544911872211f2421c49d1085243e42487e891df1094477490d8842116c23e41538222054c086490b8c7617f2484c4d50975241e0d484b2920b13543d349038506082a480c0ed021123fe29281bf097923f62bc85c291f709ec2b343f987f20f2247cc5ab0a0216f23a5c01f00a11b8e371874a8f33076c0ec87988f8b11243e2817f078e126c06a88f786d20cc20e4c27f0a4a12ec25e856f03920da402948f586320f1a479c3230775235e16088d68f9f17543e7848091e3107c477c5ad0b7d23b626e85a690b310bc3fc4839910a0a723fcc8390b891f7605987f90e0e1c0432c86990fb91fe605987f90b7e1ba42bd885891d7177440644fb89f616ac2de48e98a6e14d43e4488d854a223414f46fd8dfa16fa3d7c16f0f5d239e28184cd1075239635d833b0769238e2dd86b708f9235606982a88f970e4424146058f9619da1edc6690cce1a1c38783da8c03235425d405f8c02181402f48e18b6223821eac3a107a923862d987c891bf03441e588dd804204321cbc5b30ba10e361cb838c91b703941f5827d0b060f5a46cc57f096120a6055882887b70f5c2bd823886670ccc1ed48d78b060ba246ac02900a5234e1c884d30aa51e9614487a48def09b437b48d18f26136a467c0b30d1923363ef83b49197100c2d348c982de03fa3a8c7510b2a1d3a463c0dd08b20cba3f7c4df0fdd16162c28700905b163419084d1105a1f7c259422b84b2065411548c5889203341e448c3878e0f24460c027066122fe2be85d2913f13fc44f472d874e0ea43c742298452065a149c293052a17a2371c2db0e59154640686e30aa1187e30f86b8917b1d6428788bb8f261c0c2de48b988ba174245bc5bd0dc6153a45ac5bd0f420a72459c2c1114d1d662878758916312a42bf83b4915f0b1c04882c5058e13ac08e862d0d1122b6284826d107522ae1f3886c9153045c0b38136914f0bac148871b0f7609f2452c09d0775096e3808699076d08be12d822e91471c0434c83b491430e941dd489f893a1d6236bc6d706fd1ec62d787b0913b0504080489b849a1a0244cc49d0951210e341849f0bd91b562ff874510861f2232ac2eb0ba509c632a82708a2b14541a686d48c4b189408e416b82d6038c08146858a6a174a21cc6850871225e0a382c6833b127c0ce42e985620ba4159489584d6080a082c04502da0412449c28b0dd11d1617982f10c1106760ce84aa8d5f223c148874486bb0ee41ae83ba8c6b1abc19a4145828605142ea41758c6a05d2448c37d06f61742447c311062619ea418c5b508be20c243ac5b505da210e29b85d289f313e424e84aa90630bbc2ea480b85ba1d523fdc11308b2106a3f3c5210b911e7e32e85fb0ded1d76016802b02011d660d284aa8e3716d411c47198b321c92385c0bb0f1d151e1c983890dfd11e607283a107e2195c32f81d50c421a742a3847907711b0e00386c28dff116c22f87c88def012c37b46f984d6015c11f46f789a6080a37ac5950ea51bce208811c8de3076c29b82b10f76174a374c59101660a7a373c5050a710e361c687c88db713b4363c0010c920882362c2eb05220b041d582e905611af610f868085d3076c35e415985d20562361c00d0016003a360c2170f311af60ec87e68cc7040433183aa8d670c8c1db460f84da15521bcc3790c1e0c3a355c5950d4f165c3b64693897e12f41b780528c0f015c1c986068d23069410141598522076c158409982b2026401a468f83ae21d415a468d851219dc14f868b877e1992197c3df0b420cba146c28d051e17b2306c45b08ba1a242f7860d0be6127c33d412181da048404d467785120aca33ac28905610e062d7879e801f1c8c00743598e3e19d219cc71b06b10c5e1c08316865f0e0419c430f86f20c3c19743598e320d62006c00d06b1001e00383588017002c1ac400f8eba003a33ac759001d0d4e1a9800e862b0c5400745f38cea17ca325c6750c9518fe33a863e8c5b19d431646198cea18621a6c6b306990196359806480031acc000462b8d6618aa309c6db0c2518ce3798632873f1bcc1cf463b8de618ea2ffc6f90bfd17a637c85e88c031bdc300401b8cee)) (q (ReplayFast.packedGroup 6 0x141a2d6c5ad1379275e42184ae93ab0a5c10d88068c03180425e49bb93761742448c37308ad18d644885ff0c6a1a5a4e9c58109611ef61f587bc8d4b03941f5845d0d4901ce039813891b716a431146a587b609f435288da93a302ac41bc8370535273e06b80c7001d273628985010d11272e0d6890e938b148c25d49b189a61cda4b7c0ab0d191b7e3df879b0b6a1b7c1d5492b92de24aa487c5870a1e243a4d0c0c3134122fe43687b3001d21b619680d1079d1d3601483148093010c02445a38b32168a357c74d0b6a1aba159c141028a15f4159481b852216d44e28764900b1efc3cd853703b622fa37ec7bf0f3605240a38805056500ae2ef86fc802700ac0094005838a00121bec3e310d90dee1bd89b086ef0df41bb468787d21a1a3ddc58710351bc617886f080e30bac3dd401380e2004a421c3131085256e2c3895a924b0714492486d8b2221b2429c5df10a5253e2c3894e92a716444e5488f8bbe254a12cc181111d065612c81949397029c147c28f053d219606e88648fb30f942c687910f6a1f62374c2890dd127261f287d890f721ec1eb49c7880a23b24e2c2c51387063c0ee49c18ada15bc28c85489177133445d49bf809e044245dc5890642140c45d894e83ff075c0ff49bd884616fa483c1b909791a963528804908f0c8448385ba8027004c02f45718ae2211a4ddc5330ad108360eb803b041925fe1d2867a8bcf1f9c4bf8908851b0a3414e45b38b66116c2ea404980921e62002c0050bcd030606082a88bcf13842f344a189421e843f449b989ae12fa308c5f30c2126de06989998552070c4cc49078e021b3434c88d9076922862c880a711410dee1be837b0bad196e2c5865a8967269415444ad895a15cc25948c788ba0fa447246df918e17521c7c58f120d0dde1bb837f0d021b7c1c785f4936b11044c049b38b161e0a4d8c38d11c2174a4d7c3a1074a03aa3ddc5b50eca1eec2ea48bf917e0ac24d6c1b90396003a4d5c0b90f2126a637a875489531a6c2bc84a8934f076c340499b93361daa4d2c93100520f2a4d1c1ad05351f662c687d89343034400748a58d3a22923cbc58f0afa15e43cb499f8e7e16443b4499d842a065a4cdc58d0eed1d9e3b784030ecd21b621480b910d91d2e0b8874a92ff0db4029c9090a42014c0148832803f007c01949118182033c00748e58bc2244234bc2530d021742343c3a10e1a1c4434b868711c91bf62d4842f0b161bf2457c58b12fd225e44b88ae93330aa40e08930921700bc4854813865a204a4cbc2d10ea1265628487f89327142c02e823e932301344984849909216f24c7c18102ee01b24c6c11113170f2c010893091f7136447d45298e7a14a428d86c29313148c28b86c28a5b07140da800e8a3f14b428f86c281e7042c08880f3009e01b2043c0870acd261e213876b07f6107421783c9019a1cca4c2c8a310ed1e563ca84b0930712fc4c0c32d06560ce4005800d062925fe4ad829c92fb00c41a3434b86320d2a4bdc193006d20961f9882492f3111c460497787da1db24bac4d10e6d1d8625a85c884eb1d8413a40078ec2001a005c761001509ce3b08272801b1d8400642fd8ec20bf2182c761060920463b0881085ef1d8417b406d8ec201b23cbc797053925ce1cd849a92e30084198496f878e009c1e4496d8882114436148c1878e0f243f688c089531e4c254465b8cb60a721fcc76d07f21da2314c62902392096190882492d71dec271877887b711741ed47dd884e1f724b4c0e51161141e28385c092cf141c21b85c092cb14242de490b9216077a3fec5890642140c1da87fd0b7506560ca8036929b068c14d4765852225323b0c7650b2a1d82434c2bd10d1258e14a80e10569258633786648f8306d43e0495f829603fa4aec77503521cfa4adc65d0f121e4c380881a92b30af43a4461d8c3a03fa4abc0b30e5125563bb87810a061e0a4a9c5a904712546144827c929f140c259494d85d60ac24a5c5e90c72077a4a4c7470b2a1d224a3c56d06d6159a4a2c1ad110d250e14588408fb7161c28781a50fb5094e2ea82530ba125060b98045020524ce28783210ae9244e28b84bc91d316bc2c584750f42170a41ec43507420f9441e419b834e066c2f6469189a21a42467c42901720e841f1885a911f013c084460d911e1832458c2bf119d1e9615e87a48b57163c2d5433b884e16242ef85a90b7e1bec1f181d5074211743808699076a1c1435d833a8c1b0dec30646d591221b52174c2c105d115d62c488b0861b0c342ba454786f6151a473c58d12250e361be88e886ef0ddc1c64605857e181246bc58711cd1e66017879886230c4446b47dd8b121f72467c591119d21ee1bd887a917b161c45e45518bba154237fc37b0dfd23fe26a88fe8e5b0c44396460782e2181a420c58b12651e962c787a48eb3161c3ac45ab857a21021bcc5870b5500c60188378918b1004462491992321ce2484c52112111b0e3b286c28243030c09045e7809a179c109825503d124fe0e082a891bf100c00185970b32034402688df02a7054c01a493d8b2616543bf40f982be03e249dc0e507d62322493c6cf0b8501fe085810d00fe00ca2bbc51f09790a961b481e685370a6c2bb82a4862f0c5c2d1892692730c841dd45a38b461dea48cc2c30e810c5e2cc8926807300e418b420f9232) (q (ReplayFast.packedGroup 6 0x138e3a982d104221cfc04284df0e6e163c3a9873105a60b3c3be873b09c61dfc42987070cb21e940f444e3810a143c21782110e7e137c39b81a912ea17dc3d2859f0e8d137e271877a810b1dd404284df04221cfc3e7c2bd03d307a43a346ef809a24ba042c6ef0e6202143b4875305c61df42a4c54906760982042c775010a27bc3bd416b87f60f22042c6ef0e621dd43a9877b0f9e195c32f879b0c4216643a3872704221cfc3af8757010a0fd439b804b02d60394353416b82d60a244a08101056a02bc05087988f9f084439f85990e8e0a24171877d0b16021439b87ad0f9b0b7c39d408589ba0212377c7750dde137e39b84df010a1dea377c2110e7e1f343b4877b0b321d1c37786aa8f9b1dec108873f09ba16643a3828911961c9c025816f01561d4c108873f07ea1f3442881a30b161cec170877c8f9b0fd402589d08ddf0a24467421184221d4a307c0c70226026a25bc5090c1d118e178880488c316d43e6439d8b5e259439d422981c6059c07f42118a920984114877905b21cec16e877d05b61cc4166874f03d21d1c17582110ee21f543fa888e842307a43a382cd0e9e084413082d90e760b743be82290ef20b6c398875f0eae1c7425b839d0ed21004231439d8bba0bac28485af052210d42c483a10f621bbc4c28735020e20fc37d8461023202dc336880713aa087c000878f064e0e7225bc261096e0f943b444b787c20844231c77b01a61fac15483cb005212dc498421184c20f44393897704521de416e877d0e4e08443bf85dd03d21d1c166874f05d609842d782db0e62118c3b8842f08ba05bc3e7446385b61cc416e877d059a1d3c2d782d90e7608a43bc850904c21c9c49a876904221dfc2ee81e90e8e1dec07283ff0b4e118c2c3877509c21cdc160804b0756198c332809d0f3a0f2420e899c88c717740f4874705d616bc28487270ef60394148875f0eae1c744758735020e1bec381846108c604643cd866d0f7e09f4490880713aa27c416081dd043e1cdc31c863d09c226642ff85e900ca1dd404e805d035e0ca43efc03f0bf10986355877a845308a43b882610e4e152c166874f05ba1df42d782d90e760b6c39881e90e8e1dec4e386ab0b261fac3ba877f09960bac006843507ca24ca114c2610e4e0b343a782dd0efa0b6439d81e90e8e1dec3558229080627cc3b442298b4e24f426e82eb04521dd2130c77b059a1d3c16e877d0b5e0b6439d82db0e6207a43a3826109c61cdc3ef87710d56165c0728977009622bc3ba850f126a1da41ff893d0cc6027425948af84c223b449e83ff0cc602b43b447df8e8e138c39b85970eda24f42ef88b289c7138c042c0850b4d098607e82c104c21cda373c7df0dcd21e6332827c9047178435247ff8b261dfa3f9c16d02711ede2d785a90e9e0bec3bf4549927a1dea248c5970ef508462c9877a83d316643bd418d89ee0c642564107858e1edc2de40858e3e24f42c985990d561bd414184910ee202141308403009e041c3b4830b05ee0cec0c6877d04c627042a4835101f5021614187f3042207a43ff825f010a0c2a248c7eb0921207e365879d10450a3e050828e8fcb0a2c2da867a8fab10bc2f1899c8d830cb40e584c0831716d41638807022e0464360400d831622bc00687e488a3247448f42298bbe248c447400d8806165c2cc85950b4e137408680d3001a1d1a0e7c7590a1e249a006c4030b2e16642d384dd021a030c068809d10f224f42ca85930faa0f1c20e87750e6e0d6439f82bd0b560a2432b87890f3619b438086750cee075c06e881f05c2114422081cf001a065c1148215100e1d4240fc7750e7e163c3be896f0b521f8c2e180330a1e1fb640f873a8fab034419883c50fda0da43ea896f8eda1dd43b8877d0e7e1cc42c78946821b24c41e580030219251e447870d0f3a214a457c5950ef121e6066817b13192126069810a8fcb16543b447e189ee18020c5c59503161da20c6c947010a15b4185887901f5062e2ca840312d6169a00bc9f1002e201c16385d309da063404786c6811b27c400b82eb07561d9440385d3011a062c36d470b818e266219cc93701ca25ba003c339001a001c0058315078d0d86288823f06c212b236fc587115e1e5c2c088488b8f172425a85c7078d195617586de8aeb16d432a41fd834607f229cc3a10a06162c190853907ca1b2436986d10aea19ec32c869d0862108c24e849f0546228438547ab8b5e19ea0b9c04702e6040a359c58f0f5502c605886b28e5f163c3f082a287ab11641ea42d585aa1cba2ddc7e50b750436010810c93e70cec49e499d8a121702158c2910ce619ac15882c503ae26722eac2ef058e05242ea48478b12143c42347dd85161eaa1f8c3f10fb927c617682c504a2174a4f7c40311d927b62ee893c93d70d3c1ab85308fbf1f7c4e448e1888e0f1a2ebc2891011092e2e885d7049623823acc4d10eb1054e28787ba821b054c08646cf8d9e12b24f4c1c309be084a0a6c14d0ced279e0d4820286f70e2c1ca837a93cb148c2b749e38f42188a4f0c0ab0f2127164c089c493bf11cc3d084648c3b18743c8460581ca18124edc9db0ed9246e0568589123527760d685388e870a24145874293b71cfc4b4874693b31fb429584ba937b0e8c1dc495f8286257a30ec0e50c39147e28f873c8b5b16242d645078862) (ReplayFast.packedGroup 6 0x17444f782f309d21de40f3806f0da900063bd82110e7e1df42c5875303d202143b887eb099600241c380050e9e16bc00e800104ca158c3bc883b0a0614243ba873b07fe166416f87370e8e1cc415e85d6803b16bc0f480850ee21d4c3f582110e7e162c2de87b10e620e7416f87790e761374287877480031d4c042877103d2061418582110e7e1d4c23c80050e9e1bec3cd87070cb216bc14582e70cda0b14000873b05be1cc405c883d0d55000617382110e7e0a2c0f48753010a1dc40c287570e3e1c7410b821b003a027405d80a70216044400080dd010618f417e87470cee0ae415e89c2803b084439f894308ea1dd40d183ff0e6d00160f480850ee21d4c3f583ad04221cfc2c58479030a1c7c16882cf0e621cec21a80b9003a0c2c3db82f505ee16fc3a380830e0e0a242eb87e30222196442082bd012e1dd439b800501b500761c384cb04221cfc2c582650ac626543bc40098efa07a404287710ea61fac1d68479030a126c24c841d08b212d4004801d06160f44103808102c2114200ec2110e7e162c3a982e70f6e0bec2df87f70efd002625a80850ee207a43a9818508f2126c24c841508b210743be82110e7e1c7c3a784730df61c1c3cd87bf0cb2002408580dd02c2007418582e710e61dfc18083050e8e013c33b82bd0e6d00763a7875304221cfc3be858b0e3e09cc13a873b0e6e208415e84e280131d3c0f487530efa02143b8818504221cfc04e801d027a11d406d878b08ae0b940cc800906e60dd41178279010200ca117c30b045e091225ac0850ee207a43a9818508f212643f1816107a31d4c042877103d2061423c849b0932105435583d10b260e0a241c15f08a111e60f480850ee210143bd424b8ea6084439f882104950ffe0f480850ee210143e843f98a1e162c2fb884b0f5907a60f4877a873b0b4416f839d0e9d0f8e2d789648697142447541e98fea1c9c108873f07c61df42c583f90e6e0d2c39880ab07fe1da421a84790d3e196437481e887ff084439f858b010a1dc41ff859910ae169c3a3893d0ef213843c885a90bba278c3ba434b87f21cdc3a980850ee20b443a7834b0ed20ffc2d384e10f890d2e39382110b32165c3a3834b127911e6108873f016622ac3554403886a1ea21fcc3f904221cfc1f1877d0b161fd439385990e8e1e44025865f0c42165c3b6897710bd0fe639382110e7e02cc3b4809d010a1dc405587c70e610f8e3a980850ee21fd439382110e7e0f8c3b4859907fe1d1c169874f11c21aac49e87c30f1a0394175809d0d1a163c3ba84b50b4d0f8e49e87270422165c2d1874705a61d3c1a5c2eb13b5092e169874e810b1d4c1f182d3010a1de43be85e304221cfc2c5877b049610742c9877f10ee1c1435d834a87c71dec271874f0ef61aac125841d010a1de42c9877f07c6117423083f18e221aec46343c18b6a023200bc29d0b6a005a1bec3c1078a04421a5c597118e1db21a4c0770691092e3bd824b0e9e0d2c1be8727010a1de4201877d0bc6084439f87f507e20fe42cc8747114e24f2125c75306961dec1be8727010a1de4201877d0bc6084439f87f507e20fe412582d10e6202ac0b787cc88071dec042877909be0df41a5877b08061d4c171873105a61d3c1fc824b0d6d100e3bd837d0fea1c9c108873f0b2202cc3a982d30e9e224c130847909c50df63bd837d0ed20d2c20183c886fb1dec042877904221cfc3a985490efa0b4c355874f05c61cc41be86950f7e168c49e87470bc21c6a1f1c0850ef217843ff424b87c21dec1a586ab07c60f243b4416987222434463845d085a120c3a58169071a092c2a9434b8ef61aac1a5876913e61df4108834b133e1da404287791352164c2cc82d30efe1d1c3a782e30bc21174398846108521a1a1a5c34b0ef6165c1f4876c86971dec04287790696137e2f0893c86971dec353877b09be1d3c04e80850ef2084439f834b0eea171c3be85af0c461c1c38286590d7611943fa80cd0e6210bc46387fe8b8f0d2c3bd82110e7e137c3a7828b013a1f0439882110e7e1dd42c785c70e4e100c46045c7810a1de4108873f01fa05bc3fa861d053e1d1c32f86bb0f9611742cf877e869702143bc83910ef6137c3a7809d0b8e1c9c35b873101aa03141ac87f506961df43e0c2e30ea50d2e108873f0516162c2d7829f0cbe1e2433f87010b7a259427b873b0f8206dc39b89b10982012c1a547f58e4e084418b46b78ef61c9c0b780850ef21adc3e586b50f7e24f423084e28d6f117449e45c78ef6137c3a780cd0e62100c042877904221cfc2c9877f08ba1adc3be85c70b4d1ade2c5842f10aa1adc47247cf8b16251a26fc1e904221cfc26f873b0fea1df404287790a12162c3e78727013a0afc3c8877b0f121c04475893c8feb0b4c3a947cf819a137c398873b010a1de43a9877b0b261dfc169877d085e1f5438286bb118e1aaa3e6c2110e7e162c30e84e38b321d1a26fc2cf0ea5054e145829c810b1dec108873f010a137c39b81a909c61d3c14581530e62163c3e6829d0cbe1a7431087530a9620a44178727001a164c2cc877f05d61d1a3e6c2110e7e137c3e7873682a71dec26f87370ea6084439f82e30efa1f3c108873f010a137c39b81a909c61d3c145858f053a1e24380865d0f261d4c3e6808509be1cdc26882110e7e06a40a985df0ffd)))) (q (q (ReplayFast.packedGroup 6 0xff61fe84c88917122c264448f891e1322246c48d09910e6e1cd84c889131224264446f88de1322238c471099111ae23584c888d311a4264446d88da13221ccc3990991111622284c8889b1134264444b88961322224c449099105f60be84c8890f121c264440188021322223c447099105fe0bf84c88a7701bc3b14539837e0002274c64303f913960d489d085630bac15844e38a06133c0d486de851b1b1c403419b911a066c05d828c811b0a2c2d7847313be196c37d879b0cda1efc04641b383660784103890289c306cc15444df85221eaa26ec181137d095612a897a89b702e421a885a89b3162c3c344d78b161f5a078c0f108a1135621a8932899301bc3b944c7849613d2262c207050614641258566898727540c541fd84da07f215dc0f1057512d616987508953068c136879f129912460f1806c8903228405d884288f3162c42942818502219a01dc03b0ca911d601d874c88bf00ec49544578076263a079c03b01e509d601d8274862b00ec18a435380760d4a1aac03b06a90cbe01d832e85fb00ec17e430580760c12227c03b10210bde01d82f680db00ec036440583c2079a0a2c45f028a12021ffc0ab11910c0e2a183030bb50fe621a858901720fe4151865f0f121a7438085710b850fe62be8583107d021621385e30b1213341908503010a15ec2bf85ba87ab0b343a84001904e00021e8c9b900010ece2f3800080a7014c000439d91f600021bac90500010dae47f800086b320cc00042fb9212000217ac81500010a8640e800083cb079400041e383c600020f0c1e1000109ce2a0800084c31314000424b8a760002122c545000108be2cd800084231684000420789b200020f4c4d70001079e2648000826714fc000410d8986000206dc4c70001034626a8000810b0c842c683ef0bc6109c3fe84a9076901be2ca800080771c8c2ca871e803b145c2b2400d884626f2004c133020500162c5874080031dec004873b010a1dc40f48753030a101417082df0efa1cc401d8001083a10d424d8769000a034447b83c6800300ec3ba82110e7e1d4c004873b010a1dc40f48405059e1d3c14582e10efa162c16f87310fd6132c0c280010a96215c13f873706162574173800d01720c8423a872f0cbe15fc34e83bc80031d4c004873b00020b8400e877c80771d4c004873b010a1dc40f4840500020b84037877c801300040f480850ee2002401d877d0ef61014037c8ed003b27b43bc40098922084439f8775035a002400e876901721cc411880850ee207a43a9876d00761df4287877b0fd6132c168874f051616bc037873701b61d1c15e87a507f219741d988d081b700743b4877504221cfc0d6876d00761df43a9800901721cc40f4877b013a11e40428771030a042c168874f051616bc03787eb09961c7c07884e510220f94499862f083a25cc17e406f83d202143b8877b0fd6132c108873f0ebe1d5c38e853912d500ee108873f001200743b480b90f821cc200ec009013a1dec002c1e9010a1dc420080050b2e16640864009846202143b881e904221cfc00487750b1e06b43bd84050fd6132c00e87690b321d1c14482a30cba1e4c4bc877d0a1e17dc26d841d11e900763bd82110e7e00243ba81ad003a1de437386aa803b07a43bd80850ee21014004877510ae1cdc00e89c90d5500763bd80090eea084439f869f0cb216ac271400984c200243b4877b000b07a40428771080200043a981850fd6164c476877f0ef21774409877d088e2384002849a801307a40428771003a00243bc84dd0ef50026265877b07ca0e84108873f0b2202143b881e90ea6061420283ff0b321cdc3a382bd034609b414482a10cae197c32e81d50d3a17ec42d83bb0406107419e83d5092900063a981e9010a1dc4108873f08f200040048769133e01bc04e877b0fd6166435582e109961d1c1d0873b01b61cdc15e824b0346195c32f865d03aa1a742fd81e70eea23b43bc826d07ca080c1dd803b067a21943f141e784221cfc3bd85990e8e036c39b82bd00121aac037809d0fb21da206dc75300021dec170873b010a07a435587710fd601bc04e80090ed2084439f896b07fe1dd40d686e680df084439f80090ed20004042877100de113c39880b9083a267c3a9847903d206143bd87eb0b321aac170810b09961d1c49e873b01ba0a24169874f05d61a3415e873712d60ffc1f28775035a0c8428288cd0e5d01be04287710ea6000423c81e9030a126c3bd87eb0222020c2e4836b0abe079a004c0850ee2000423c8447079207a406880850ee211e43a98001030a111c24d8009000a00763f5877a80130004042877108f22382002c3690ec20cc2000c4790ea607a4042877104221cfc3ab871d0efa162c00087690ef61fac2cc85930b2e1d1c3bf88c5051216a4398800507fe25ac46f8775021a188c04e80c30df61c1c1ac866d0f7e19640c482a3108206c439d82cf0e9e0bac43a8575058e0b1429a81190d8d0016108873f010a1dc43a980010ed21dec2cc8747051207a42c9877f0efa11e40c28737057a001408883c90796008420e865b0066068c3f64005810a1dc40f480010ed21d4c3bd88c50e621df42c9877f0b5216643a382110e7e162c23c81850eae1c7404e80d10f22195c3c487bf0e0221dc40688ef083a10dc24d8495078e0da422c833110e6) (ReplayFast.packedGroup 6 0x5741a7875503de07b40f884cb005e186c326865702a61d043d3873d01960eac33286670cde1c3c201813b047e13dc48386010876117a201c22f0f0a114c2d4829105d6132c3d3873d058e201c10f84730a960574204834f03de07b40f881d903b600bc201813b047d100e1f085a90eb6132c27b86430a2612f43168681135a17640458149023a17cc2e886010e4e1004394413b85d61d543ad876d0ba5032e1a7878d01ba039439480cb0afa1dac2c4860109ee0b6c09d85c28197034c06589110ed61ccc4838589080511ce2a5822f0f0a114c0ae84090eaa1d6c0f981ef03da07c426581db005e11cc3d3873d059a1d4426c85d385b61cca26cc2eb0522177c2d4842f09b2190c28085130d02174c38987110cd619cc30383ab058e051c2e844d985d6170437d87070cda194c3b6823e88e71d543ad8741000a0a243628733053a10244cb87890e02195c336879b0512177c2d482eb08e613641d5842b0bfd114e0ae8357069e132c3c183490fce14844b6860082bb132c0eb87d1045e1e140ae876b08a60cee19d878c88a705743aa84cb0f06134c3c087e713b2114a0aec1ed03e21f5c269815c86e3142445a415d8eaa132c3c089890fb61b0c1cc856f089e158c1d987830ed612ec25e831906da0dc424b849b08de05840ae83e10ede101c1d087dd0e82241c4d6891101351f762c4828909b6185c399865f114a04fa3edc3510c011f5e26581d70fa3134c3c087cd931212ec4c0860984961cb20dbc1b70e790d262698780837f06fc39e407980f20d2215bc06f0e810ad614882eb100d0a4e30482b705260ad2229c2e308a51f2613282028f8f09fc39e42cf859e1cf21c6c41d07190a4e14985f48f8b0c5425f42df85be1cf23e1c2e10e791f0605589a2881f13fc28885d68817103c205847c872f116c1cb47b7874a0e8c31e403b87ee00ea3d9c5b5058e275438f4087810e03ea158c5b505611b2e32c86cb11091eae137880e8f530a6448c87288f470a643cfc9370e511e6617189a88f1f0fd4394420983c608223c6c2110edd1e2e2d187488f0f06b4256477f85220bac2da82c70ff611823bec3f707911dee31d85aa8ef312fc26080d10a5d03de07b832e87830f040a94295852a25fa181c3030dd2125a3bac3f7078d1dce22088c08ee3099441a473d80de1cf200ac58708ee1bec38387010ca61b3400a457d880215f2049c09301ca0e7a3b6c05900ae1da614884c28ec721843a845958ec616541854763830e0c2a3b0c3f309a9060e32f865d0d3a1e4c473413b886a1cca044c469087a125a011c183009e022408880230276126a3afc63f0ba91d5e08d81170bdd16062c08579058d1d4e061809a837b01340de474f8736126a15dc2ff0575008e011849a8e9b061420081108e8f26843b542a58e821d443c189550701020e1e782a5010604423a2c4f7097506360c685c88e7f158c24b473b8802111c3d9473789ba0bda398c1e712f612f21d4c3a901ce0f5a371c277040e078c10542d58dc60b3416a433383d2205c2028352855f075c157833303cd05d60c2830a81ff03fc0ba81008dbf143c36f45e38bc6218a0bcc1e9030e05e4036827303c61cb62b881e68e4f02a408245f78bee1e92391c08900d91b7e0d686de8b9f000c06383310799164e49e8784899f111c2e44493807a080a146c2eb05220a321c6c459070e124a1b0c03312010c2622783090b2501d60bc846f0931017e22585c8802b1efc33685a90bba14140d2826d099e22b445e87db113e06741b084ad0aa216042bf807510ea00542a4838d00be062c38f84250b9e104a38fc119023618f238ec06f0ed51ba60bc818700d91b9e1cd84988d8b177c36246d98b5e1e8a159c58b05651b16217865a8d6f1b641bf40f180ce03c2355c0d30965158e0c381790ac51a9e4898982826f046404f8136895302ac2544689882e12fc0dc809b06a50076125801c8d0f17b42d5417580ee05d2341c3a107ca0ee229dc5e111a5130e29d84c2890314ec24041698a7605a232ac53b1215062e29d818a8c8714ec4e6463d8a761e3a317c53b13ad012629d8048802714ec00946238a76210a186c53b0619187629d89288c1314ec3cc43118a760c4202fc53b00bd17fe29d88968bfb14ec39641758a7605d2174c53b05d117d629d87448bdf14ec3e445158a76145221cc53b08710d3629d834c8bcf14ec2f745d78a7617fa2eac53b0d11174629d85f48b8f14ec30440658a7601922ddc53b0d0516ae29d85fc8b4f14ec36245a192ae1daa2cdc46f092d16661cc849a8b2f016402185f881b304a406c44a9858612a22cac17900d9164e23885da8b1b070c060457d830a042a2bdc39b060915c6108803882af124c24d8157030e158e036844f04e615b22afc2eb10350ce614c833889cb0b0c27241078b5e041a2a9c5b513e115262da85d4839f161c0e742b3857e18720a1c143056515162c3881e8a870d3c4e2417387ea05ca140c50513b906060c0828082a7162c0a945418b1e1f7229fc2bf12a1132615f86e888ef177446d445588ee1152229c47708a503ee23b80fa866f11dc19b44998932132224bc4970991125624a84c88927124c264449b893613220c1c1830991061e0c384c882f305e4264446788ce132221fc43f099110f621e84c8887710ec2644185830a13221fbc3f70991)) (q (ReplayFast.packedGroup 6 0x1bc1358057027201dc10185a512b104c633682b7051601bc390875b09860bac3c5403d8a320b7415b84cf00de1dac05c87210eb61fc427380890b2606a416987510b6a0a2c43086570cbe1974336869d0f260ebc2bf849f098e085416282c905da0bbc08d8321077a10cc098871f0bde00f42fc43af8fca0ebc2574303860612d2184c6570cda0ad2181c2dd030e1464267806f0ed60adc3f880b906061ddc3e1830910c206640d187ef0e710c2628c85c9083a197c34e83b7060b0c6417d4303830e146426787c3056e0a2c037876b017206b4397418780de1b0c225885c8267127427f84aa81970b1416382170ead001e2238401000d02260378089019611a429340cb819626a4181857b0609032e044806f087a149a044c18700de11b44d48309030a01bc0c38089019626a41818471089e04cc2b54309830e01bc184846d8732172421e86c2861326a403784cf030e0c243748089019601bc181849b08da101a184c27710f90c162ed85590b91061e29e85190b92061c2468308830f14f43a085db1352061c18247418a7a14643a0856b08e2113c4d447418a3212242e443098a3215ac03783090ea919c603787388b6316bc3388701058a0b1c2e182170236045c2d8473d845e164a252c57f094a0eea04bc1ad012d1cbe190858f05461cbc32f857f0d3a24e235bc2530d6d192605c89a2869b0d3432441438bc205340a187ca8e67196415180b90e45033e2c886570df6033a395c2db0a0d1c9e4cb85068e470b8c283470989ee14240df84bc8deb0b3c3a840cd819a141a373c2df0a0d1ac621e83d28d0b1e6428344498892141a2d6c26d0a1216b22f1c26d0346264a0bfc17f0a0d16b626985e28a0f01bc3994187830e1b9a0cdc35f06b1033e4a985ad0a0e13ec0cd85ba809b033c02681108c9b0a24250464b834a143c2a2461f8936125c227846f080d186612587d28bfb0e644f245e787ee10ec46145d385121cac3a140b3816610d41db87b50991174617587508b631744321448189021f922bec50f0642162405981ad0aee20942c1857f0f2a21022bbc1ad0a1e1a7c34d86590f26274c42044278a821d42193c50d064e10c447e84b087f3109c1f78846812f143c1fc4003800600cc04b448380ce120a2a7c0b903410ace05582b28a73089427a43a5874a02941dc453182de1ef430f893a8a5f0b6437a42318582039433140c183a2030202ac23100a906f60de873c804708c4011452584621de228dc5390e790dd61ba873c873b0e7439e4515846227aa0e8c23103a113be2bb873c86d70dac39e41c983921cf2115c2310455018e1188062844f089c39e4225844a1cf2274c2310a5d090e121873c89b308c4298427984f21cf20e6c231039901861188060845b08c411641d38462074a172c23105c9129e28d873c8483090439e427b84f61cf20ddc1bb0e790116022889485272504149447387fa125212dc25b0b8506862c885af086a0edc34f86990cb21c040d088608363029c43f41a18342129c26b41a18d321c0434a81a1036216442d7828b09ae19ec27e850d0f6d05de037878080d701ac0bb80f2829f06840d886c6829b053c0a6445f8b621a12170c8dd00fd09c61d189af0c321752087c2e104e213a439e4097821e025c08842d985b21cf2229c70f0bb109c617087ad0e790196032827088070a4433d43d388ce12521dfc06f0e510d9633283bf1355071e0e3873c86c71864321435f8a4a1cf219ac06f0f1909362aa824d0a9d0a361fe86aa84ff0bec3f389b50765088e07283e7020107ce24c849b00ea119c22782d1112215ba0f8c7090bb10166037805903db13443bb415d8b520a4417583ab12c20b1a092c5870b52143c2e140cb88961b0a02cc0590691026e14486c480b3114c0ae822f0eaa07bc0f681f103b2076c0eb802f03d611cc04d8751059e1d443c285a90eaa132c1188059024a01543b582cd0e820a2430b87890e02135c06540558876015419684bf004a0f3202ac43b069e084401c82d103ce018c139855b0ab21ba424d8497080211ac02a8722824b0b343a080050512185c32e87890ca21c0411d85c3042a107409d839b05ee08441658039024a079c139806c8277158c2b7849708d6113a065c2d10e6501663a887850b52102425187550eb6190c28085130c9616ec31982cd0e82001414486170cae197433d865104461d54108876f05a217f402c8732813708bc3c284530b520574204875b03e607bc0f681f109960764017829105d6032c37d87070f3619b432c86530756054c06e87410f4e1cf41638113012204ec11f84f70c8612ec25e85f3063226b400d809d0135032e117878505d60a44239854b08a616a40ae840909461d6c0f981ef03da07c426581d903b600bc201879b0cda0eac065873d0f4e1d040028153100e0b1c32e8091028e09fc2e184eb0a2a0884146835f06ca19242fc862b016a047213fc7bf0b521d5439e852504fe159c29985d908b209cc37487a7000a1d042a5840909461d6c20e8495066a13bc3f283d30ede0fdc0e44335828e02442d48221066a192421b862b0239032e3cd83ab0cda0bac148854b0b52102425187550eb6032c40382c70e82001410f814702a6197432883350a2608fc1b185c2866b1efc2dd86810bce18cc2ec86b10fca0f4c19a4403845e1e1423984530b52) (q (ReplayFast.packedGroup 6 0x21c2b2418b8802052e21d83c881d70b643aa401b84e6097c0f3400583da01bc3c5805905561d54002859300361fc415b895901d6141c16882df05f61d42075c2ab00360adc4ac80050fe201643b583490eaa1c843ad8593099602e419389ab0ea2195c32f865d0f120b4c167879b0d3a17ec38087830346213c33a88530b5210d40a582f109ae1a0c27b85010a261dbc075818b03f6099413585670bde092c20486c28317012c1a28271077103ae26583990bfa158c13281f303f60f841a183b6803700143b583490eaa1c843ad859309960b741ba82db059a1e0c28387510b1216a421a801b0ede03ac38388530b860c143f040eb85220bac2d480590cd619cc329876505721db416382c103ea07dc08d8091022e08fc1b180ea80370a4417584350b52016426583a107ca0d9433586730ca61d940fa80a503f2006a052c5a9058e046c4ea80b7014a062c2f986430df10d962c4869f0e0e0ed42e183190e89006e14882eb086a16a42c483b9107e1a5434f84f70a02144c336835909761ecc3b681990632006a193c3650ec90bee3b2868b10410a4e15b89190f81027e21785df08ba0fac16080e50a621a943d780a9013e0bcc35a86bf0f36180c14942558b52162c12a4005800a0bea12ac1a306e1007604d86e6800b07b4265806f000a07ac4d483270b26007412a85df056e12f40cc85a3066a1d244ac845d00b2026c038872684ab12f409d857104a904ee25d82730496260421d813b0736157403683030b290c9e0f684cb00de001425e89a903d606e44d689cf064e065421d83c90efa04ec245803907360954139806d069b048c20d42558ace079c2d18254832b12ec03789810f9a092c0ca43278b46132c0f6806f003a26a400284bd059a1d442c985df135a16a43a4805905d60a4419a871b0e2619ac3398921058e037430741958b4605760ca84f480ab01bc01c876f03ce168c0eb815c800b07b4037898909ee26a400e85930996168c19a874900b201540cc84b9000a072c0dc82cd139e1d441e683cb05d610ec34483e10bbe03741ed8920800b1d242d482b7000a256442286570f121e6c380884f101a170c07285df083a1ca420083c680ab01bc3a4898906be13dc2c985a903d60c9c0ae82b7000a068c42286570f121e6c380884f0eca19d418485c301ca1d4417385df083a1ca402a8401030a065424a84190595057603783270e92164c46a872907da012c07282cd0ea21d94118815d0cd2188408182db0256141a193c74912b20b0415b88d50e5107b603781ec803b007417dc4d302ed0076265806f0f0600f417d852104fe0cac125808700390c263dc835880ff03bc03f43058a4617f41cc84bb089e158c1b6859a85df110c2834007899e14ac28e800685c711bc036422185120f0423240f788ce03dc20d41a1888a20620a9c2c5058e088408d834c812f0c240a9408980de022432b80970172141c3aa82df05a2109a059c46708e5025e34a865700de00f43c1846513921d443b780970e5215f41678754812f119c037803d0f06161c1fe832f01ea1e443a4408980de0c8401e87830e421d6c3cd80890e52025c20e843f082a141c05c80b305c6164c3aa82cf0ea206841f083e50ede0cbc06e80f507561d22171c06f012e10fc28380b90b3a1dbc3ec859f0e9102ce05c85870a1e06b432485770cba0ef43c988d8812f01bc044872901661d444d48185012e060e1688506812f01bc01e87830172025c233876f0fb21e2a04bc49507c2025c16740b380de1d54145806f007a1e0c2c380b30a820a7c05c86e6816701bc0448729030a00f43c185af0cda1e6c190829909461d6c3c48701030620042d187390e92061c0d682830165061e2c384310a1a170a0c1c7890e0219743c9865f0d3a01bc01e8783064210242c38721064e08bc2c98183092a119c3b783a113920f94240418386421c841f083fd0ede0e8424089c881671e24380865f0d3a061414585af0b0e0c2c16f82e70a0e0b1c33b84350172135c08b83bd09fa09c2044c32100de00f43c1857d07e61d542d1874901661b9a01ec06f0a9616dc0448593007a102421e87e713521f0c16e818705c60efc3ad8777056e1dac18b82ef0ea2224c32b866d0f7e060c207878b0e2a17943bf4183807a10f44d482dd05c60efc15b831700de061c2d087c30fce1ddc0d6876b0fe20c841f989a30306197c32e869d0f26129425842ed84e6159a171c9a905c60bb41fe803d087a26a416e806f030e1fc43e187e70a0e1ddc15b876f0ed606b405c89c90d3e0bbc32c8762860711ac33042ef85a626a2176c03d087a26a40c282dd00de061c3e187e70d620b8c28387f10eee0adc3b7876b035a02e44e4869f0cb20b261698762830f00f421e87e7030e10043b94187830e26a401e82d305c6141c21e82dd00de1f9c0448593077e1ddc15b87510ede163c03785a30f160bac19c4187807a10f43f3834f07ee230a098c21b043e18f201ec06f007a1d5202bc1e1032d014e2b88404807b01bc01e84cb0a4e014c141856f07321314361405380de00f439c81ed007a132c3f389d9088e014a01ec2e30a0e061c0378303007a131439c403d80de00f43bb83050a320b7415b84cf00de1dac05c87c303461fc4169875110c219742fd865f0d3a0be432b85c9083a02242c983bd07421dbc2cb81310346) (ReplayFast.packedGroup 6 0x21e206dc3730876048a052c06f0eaa01bc2d1874906e613c4361843b0e3a0e0c20a803d01d613642ad8557083a036c39480a502c206ea06dc4f7007a01bc3c182cd0ea216bc1a8876f06ca13dc01e806f0f0616bc05685890b861c0434c87070c621bec33687210eb60bac05881ee806b056c01a837302c613c42ab855b007a058406d820a82c7056c2ac855b09e2155c2d1803506e600f4037879f0eaa05d4361838302c606040278243042613640e2806282c70adc03787210eb600f43c18263030a156417b806d02c612641f0840105ca0d7c3a8876b0eee0c842a741bb91aa1bbc3494161838613640dd415f88761b0a06bc0d7127d056e0b084a706ae056c01a82070b460dcc01e806f04821584247839b091a014c3aa830b05ee057c1aa81c10f3e074c17286e3017e21bc03641c18e561c2c438415f8b8a078c036815f123a1e7c39581c110e2084c06b898a81db042c07680ef00da00e40f181e68483081c037856d05061d520b0c73d006a056c01e837309b209ec10385a300de090410581e303c21d5416786e90b2a15b418382d9091212340af86e70f3e0a3408583df0f061d6c39087470ea21dbc15b877706420f942a7415b806a081c1b9803d00de0d7c28b815b03861d541418179061615b41cd82f705ca0e0c361415b86e600d428b835f02c2081c10581e103c6084c01e856d1352123c1cd830b00da057c0ad852500420144349875306290a36197803882c300d414189a880a315b4109839b00a105560c2830105fa0bfc1cd835b093100d6037875500de1ce401e82c906e606141b882ab057a0adc075872b014a105424382d110e221240608161051a00d2052c18506e600f405282d110e21004069898c814b00f40378783059a1d442d780eb0556061439c837309ee107421d85150ed616242e186fb0e0e1c043298699014a12642b0839b061611440018155042200d2052c66d007a01bc3c1858906ae0a44390875b07c20ff43b783a10d060ed418c873d0a4a0bac0cc80a486e301bc3c5435b882a0cc62d2837085db01bc170c72b0ea90b260378739077e0b043c5429789b20b6213bc06f0f061dbc1df85a906a100a6014873c824701bc361400b8016048c440412f84ee0bb2014c02907cd00fe288842d00ba0c743054029810e0b2401e806f0a961d6c39087770b1e0b4c3e187230ea206b4145803f099607b439c878b050613144b6812f069e172427b8297054602743508331004200a4109429788120bac2da86570cba19b43df8651056a0b1c3b689d5043e085c0898119022e08fc186884d08b2176444d8377085a182a097c06f098a25b4169875105d60a0c14585b50f8606b4391858f0e421d6c01e82970d860ecc2b3835b06d214cc1e6809d0546195c32e866d0f7e0ad4163876d13aa176410f82170232046c38f86ff061a1f7a01fc06f0592021c3bb803f0f1503d63b783fb01ea0b841e5403f85a61d4414587c3035a1c8c2c7806f0e421d6c01e82ab007e1acc1518869013a028c05a8739040e0a0c262896d025e1e8c0c6c16b0edd04be04e82eb0b6a01bc390875b007a152c22e83e907b61ad4364812f0cde1c342ec85330ace063414b412f85d616d41638769025604bc1c9847e87b70bac2da866d0f7e0ad44ea85d9043e085c13f403f85d616d432b865f0cba19b43c982b5058e275409982170232045c08d830d095a144411b862f07b600fc30343eb85d619b43df8553056a27542ba821f04ff17a436b4087807a09fc29080d113b2092c043418d8882063435043e785ba0ada164c2dd05910ece10386ac85930adc037876b00de0ecc4cd87770f8600f4391882f0d3e196405c81ad05910f6e2e385ef081e22621e4c401019a11241e443c78352200c1c743c5835217da1e0c0cd08920f3a1dec3ed10bd0ee620e864a85ab0f8c3ea82d4855f1efc0ea85e101ca11741f582af07ae14cc48b42af83aa1e6c072845d10460abc42743af87e6012c44e882a81ff0bc407f417d82fa0e0c24b41698bc205a2094c12908a90b9609482e480c704a4031413f827e141a0bec17d0a0d0e162268506870710fc28340c98192141a06ac0d50a0d04f609e850682f705ec28342d785ae141a05fc0bf0a0d03160628506823f047c28343078b960c1a19bc5cb066d0dd62e5838486e3172c1c143018602164a1b2c59d0b2503fe3ae80fe8613162c18441b1817206c21b1c58b06e1053e0d6814e86c3163c41c433985560ce2193c591064d09562ee825486270c4c441435187ce24d215fc2bf13c10d262c58790868b162c2bb415582aa120a182c57309490bee2c889aa85bf0bcc37e41f5858607d2006c589001902c61f980b085b701bc29442d180de2622127c24f13850a5e037852681d714bc075425184a21b6a143c06f0e4108be037875a832b02d4051863c80ab015406b8029055101561388739007a1e0c1988195139e0f0c1e28907037208bc0ab8559042201520cac27106620aa44d684b90ace15bc0ca8273073610ec1e4806d09160d32138c399125909ae0d688450f42049200bc7bf0cda0a2c00b8464800b08bc002402f86a2150a016c02d005e213c38b4227844e13d212fc5850b7907ee037877683f302ac34241f5815625320f7c2910eda1fcc2614191834a127c10d8297033a06440f7823a83e7113c1438360810f))))) (q (q (q (ReplayFast.packedGroup 6 0x13b402e812d0d2e0e9c209408f885e07ec28781ad052d008e3c0873d003216a40fd850f0b6e004c15b81ad0b1e0a1c11789a90ce21e2c2d18289006a1dac01183bf04f61e7c32b865f0cba1b1413584a103aa18843288793083a109421b80930afe023c2554093840e07ec2c7873d012a055c04983990dd2078c097860909b102561f083f70ede0ce407285cd07ad024e0e288c2811f02ac14481ad0b1e19ec2588343068208a441b810102da04d404985ab047a08642dd402383f60adc00980190e7a16a43c58289006a1dac4d487810ce20a0c2db80230e7a07ec2d480350ed6143c0d6858f050e08bc2ef8479085e1bec38387010e061c143df86590d9a1aec420809d016a028c01f808f121e097c258833f0682238c0a2840b090a11740b281710ede0e7c2d583fb048e03ca047c7bf0e7a07ec24e849f0c4618342f686b7072d00d628780b909ae1e84420401980de0b244d480290f01004e03780a7056e03340fd80bf03d60a1c11789a90ed6004c0bf81ed03020efc3d480190556023c2c7850f006a012c0d683c70f5a0c9418e86570cba17ec3c9804504021a443ac889f033a099c2bf84390caa252c20680df01420252047c28b0e4d00661df804b03d60adc3d4850f035a163c11789490ba621a41e386570cba0c943cd85fb008a1a443b882e8802707ec0f5873d0bbe004c3d484d10dbd004e0fd858f0e7a177c3f487070cb221a44a487010d9a1e042878287045e26a40f68759071e0c740fd850f0e7a177c3f487010d9a0e3c0bd80fd0e0e191c32986fb0f7e19b40d6858f03061d441458381106206442a98019017a023c2c082e706160994227823f0576004c0ff40a7856e033439e85a903f6143c05f858f050e26a40c1875103da0c841c786c90da61b3432c87011286061c2e180a701760ec421186230fc903364d48723059102fe15b89a900de05dc3c585a30d0a0b2417b817f017e1dac066811d0e4d0336224879f080203340e283cf12e2044208ec73d05d60a240fd81ad0c2e09ac04b89450cae103410b879b0cda157c1d586390122051c31240bf8e7a26a417b817f02ee0adc34282c90b5207ec287806f0f160a2433882830b46163c143822f023a1e7c185818305ce1d4405f813d0d921b4c366866d0cb21c0440389d51082061c2e1821f014e02ec211863c827b07ec39e89a902fe0c8414181830ea20c2c17385a90a1e0a240d6858f050e08bc258849d093e04f405380bb0bda189c17f86fb030e170c21185ba85ff19b41ed82c702921bca09ec1ad0b1e0c8428784b10f0e081c4748345060a10744e483e10ede125408580f307ba006a05fc17f0f3e0adc04e813d017e210432f869d1392081c0f0876f0c120ff405985990d85047639e89a903f608bc135842308621c9c0fd81ad0512185c32b879b0e7a0bac1d58097128a087c0488147023a18b42ea42f7856e1a14164873d0b5201bc3c58289135207ec2ef87e90df61c1c33687bf0cb2210439382eb056a15242ba8553058e16cc10f837f011e047431586dc81ab035400742db89c6168c4ac420d841a213a164c06f0f0508261fd89a5132201ac08882750412115a14bc0b910590a36047841284f70adc3c587830b461e7c42242639322269410940c981ba032212dc54b03f6035c3c183910b0e2162064c1d7057102fe06480bf001d090e39c878109520ada120c1e1139d074e2c380ad086a0fcc190825a83a30b141638217049e045c3bd41c5888a16620e0c04b05821904322864b0c42002607283bd07da00220ddc7010d9a0c842564181889205fc20080cd0782126c3a6836912e1058e37389a882c3228c2e141238d521b2c35140238802008a07cc43300ba0c6c1ae838b0d320d9a024c0490405020621e81850165007e040801e81b70e1c23d89ba807f0e2401f40d78f0213343bb40c785d61da419480ca804705d417282f70736008a060c2eb019502263c486cd06c1018e172806305ee0e6c0c04035835a21aa013c73d007a01bc3c1802705a21ddc16d8035083a1d5400182b704d61e2a013c06f08761dac01a802706be1ddc4d48089014b0b6415b402786ae00f41b984d9135201bc01e8783006a13dc20e82d108760e0c3b5802700060ada013c5890172009c32f87890d3a1c0434185c30ede16a41b240278f221e2a001c373007a0304013800280a30fcc1df40038006034401e8373052d009e1ab8050800703040528373007a000c2b687c7004e1454028c8710e55009e05280030ada1f1c0608373007a145c0138373014a145c001856d089e158c060803d039606e4028872b10e20d4c153800a80a30dcc01e806f00a20e0c168405190e2105424c8211080d000e02880c106e600f42b0848f0736123439582d9061621c428a82fd06ae009c25c81cb03720a9c1a986890006084407c40278a4a1a4c01382a880a303040528373007a0a0c395887106ae0b640b084d90376084c292802100a1030605280d7018e030406d8283133212342b640db81b6035c06384a70a2e074415440c181b6035c39e82110b46129c28b82070182048a06bc5a301b6129c28b82110e7a035c091815b88021aaa091c06f059a048a06bc1b301ae0d52091c73900de1d2401e806f0f061d4401a841d00de048c02c87650eee19943ce812482470a44175803500de0efc3bb876f0772) (ReplayFast.packedGroup 6 0x7ec2c3804c8107092c1ce404d840e000c39e82cf009a028c3a886570ede0bac3cd83f70cea020c0eb85e70c121b0a051c0030e7a1b9c16785d1067102260bb806f007a1e0a041c4450732055a026c9e10dcd00d63e1878280330cec3b5401584320874343400380de1cf400181fb003200d4390875b002a1d4402682b7059a26a2026c01900061cf40fd8035007f177416d403580061cf400c85dd0b5207ec2c3854b01ae1c843ad89a90a0a1e2c01a872b059a20343a886fb0e020bac148866d0f7e1b3408382c513aa117c2a485530232046c1bd830d11ae08cc4a74035807e006439c878b0b46000c39e85dd03f601342a580d71352141415b8035035a0a24200895b108202744c8874c807f00643c580030e7a17742d481fb0b0e16dc2a580d70e421d6c4d485050722020c15b872b05aa0b3412d86fb0e0622dc3a8826f0cda00fc29a82910181020e00183910e7a17742d481fb0b0e14140d689cb051220344ad88d70afe127424f86fb0e022104134826f0f7e1b3430e84ad063a0c9437f85d70bd2107c146401993521e0c16e873d135201343c180830e46111c00c81eb0e421d6c001854b056e090c1df8185080212543b982d308b21d44044874901e20cc2044c1fb034a000c282873d00ba1e92041c9a90f060f9c0fd80030a0a0e442a580d7003209b439e85e10aaa1bb432c858f10d21e2a00cc04d0f06000c2a580d70e421d6c39e89a903f614143c585a305ba0adc00c858f035a0a24223872301061ca43cf80ab053a048c32f865d0c421e4c25684ab063215fc3ba876f07da03941de833d07b1020e22389a90512152c0c2840105a6126c24a875108b20174151809d0105017617585b50cae197433687bf0ca21db423085d90a9a08fa00cc0030e7a1e2c39c804d0a96035c390875b03f6141415b858f035a0a2400c872900ba02a425684ab09f20c7419285790afe127c05380a308ba0fa404484210c46065409183a881130fa439e845d03f606b40018505010a231c35a86b903aa022415683d6814f1c843ad809d0546195c32f865d04221efc35d867d014e1dba054c78b051207ec2c7873d0e72152c06b87210eb61b2436986d10d9a1efc32c86bb0dca0a8c04e80a3014f0fa40b440a3935208243b740858bc20fc411c401983f6000c1c8873d051206b42c785e10a0a0c5c1fa829d01121e5c32b865f0cba1ae4372870f0f3618843c987ab049a050c25684ab0c3a0c9424f80190bd101763428782809b000c39e81fb0ed601742d485dd009a069445d404d83f6000c3b5805d0e7a16a42ee80a3056e02144cd854b01ae26a428287390f16029c26a876107ca203445d87290ede1bec0cc8185009a19b40f08197042a0ad41ea40a780ba07ec001876b0e7a16a42ee80a305da0ada051c1ad117501763c189a905ba26a43c5899b0ed6000c0fd82b7035a0a0414487330da500d6001873d0bba07ec15b879f0c99008e12e83748027257c07f400382ee004c01a89a900de029c3b580030ce201740f680a3045e0a1c01182110ede0dc40fd850f0e7a16a40d280bf07da012c16081c101ca02ec3488045015215fc24e826710f502fe2c38437063a1b3c2e140bb8582012c3ac81cf0da6180c00440a98d521a8c30180090a89000e0378283040e06cc4e784b30152000c24683b2815301bc4e783cd04e20aa42e78474814f028c39e805d0b5207ec28781d30045028e01a89a900de004c39480a70026028c395805d0ce207b40fd81a50e7a143c21a81bb0249028e009803500de028c053c15b0ed5028e01a80130e5601bc02e81850e7a16a40fd850f0b0e0c8421a81b3009a1dbc1f280a2809b24441fe810b009a03bc00740a387420582050c5b5080502562308291056a15d422d85530d79024e09882b4806b07ec39e805d0bbe008c3f487070c621bec3368035077e10bc0b7806f050e08bc4d480130f160b343a882eb026e1db409c80a9011f0a1c117875105220faa02ec9a900260b74164403582ee01bc3c58023006a0b2439e85df03f6161c21785a90b7e1c0436687070ca61bec336850f1352004c143822f00ba06940f686f9095a212c09983d50e7a031c0fd405d804600d4164873d0bbe07ec2c3842f0b5216fc37d87bf00de26a40098671050606cc103891100ba1dac13182cd04121d9c38d875080bb004c39e89a9006a0b2401185df03f6161c21785a90b7e1bec38086990a1e0a1c11783ef07f20c840b083a5035e160c1f583d4806b26a416e801280470bb4009401992c603840ee81730ef5004e037873d003216a40fd850f056e004c0d6858f050e08bc01181eb006a0efc3d482930cae19743c4879b0bf619443c987010df2170c212843703da012c0ce889f0f0e0804348830d0b76099c31d85ef03be059c179814d01c604540a840358e7a26a415b80130032008c02e85a9050e08bc0fd81850b46252414480350ed610040f6873d0b5207ec28781ad0b1e0af443483c50112195c32e841d084a10dc327870f0f361e4c24a86f9113e11642eb85f50cea269c2ec405d83f6143c0d6842f00ba07b4425405d8e7a07ec2c784790e0e19644348949011e1dac0fa87290e021b3432986fb085e177c0f585a90a1e06b4143822f0d66210404e80b5014603d43df873d03f6117445c825300ba07dc0ce889f04fd01763df823b047e)) (q (ReplayFast.packedGroup 6 0x1dbc1fb83d2815f03941068008808b007c4d987a302aa1d2414487290e4216a41d680450f021774284825506c6203439c819f03561bec3838705021a000432c86bb012a0a3c03384e909ce00b433d80af00e701cc39340af8f1e0e44157840b0c2101163d1874905121ca406880f5012a13dc18c815f0e72001443481a30096195c32f865d0f121e6c2fd8701008a080c40682650bbe05fc185818305ce1d441748097015e08d42f8415f81a200dc394828302be014c0f08273030608b40cb415f81a2025402a811505de00bc14485a9062a022408f81830ea20bac0af85df02fe1df409f876f00c201f413e817d0ada199c22c853308a5057e2d481510df619b43df877e82ab1e0c00f874902aa1e042ee87290f4626cc37382bf0156197c3c486210e02203427b813702b71ce402583bd0f1901ce175807282ab007c3c1814d007e06643d1801d0e91007e03785a3003d000e3848002810f021c00141518612000a017c02f0005053e0d08002800f001c001413b8276000a0a6c19b000500b60168312828f17f40014145837e000a0a0c2d1000504f60e380028273147c00141378a36000a099c1b7000504b63e68002825714b4001412582f2000a091c333000504763988002822b1a9c00141118dde000a086c1e900050006000800282170bd400141038542000a068c0d1000504061e8800281ff0dac00140f586b2000a079c9e9000503c6277800281df180400140df917e000a06ec86d0005035e4d6800281ab241c00140d38d26000a066c8130005031e4c08002818b245400140c1924a000a05fc1c9000502ee0168612814b00b431940a3805a185204fc8170005025625f8002810706d4001407f8396000a034c52b0005019e195800280cb12e40014055865a000a026c4bb000500d626080028067070c001401f8f0626a439e8003056e00d439480d3009a015446a81850e9a072c019801f059a01a403383070615015600182b7006a03ac394804d01a616a42ef87210e920b3439c875105220bac395842f00aa1f542e0878109ee144c28083590d8226b403286b500fe1dbc1f4845d04721d2c3898673019501fe1fd807e80cb19b43df809480ab10bc3a882eb05221c842ef85a90df61c0c33687bf0cfa1db415a82c70aea154c23085b30b5a087c08c86810a8e023c289831f0c15013600180d303d2205c0e1858d09c21f1201dc10d044d00d601a8782806f000c0688912806b1d5401a82b70e7a1cac3a482c1000a07ac2d482d9059a1d4402680a30ede0fdc01b89cf054e015415885dd0dda1c1c38984b7133a0e34230403787ee1d243be814b083a00dc2ee899d00761bea01bc0030f0200dc06881b90d4d015600189cf03721e0406886a706b212fc21d83c300aa15840ab40378f02000c06887cd05a204bc01b404d8e421d2404f8334807f000c068835f0f8e04ec2b34035800603f415b873903d2205c0e182a90482083a016c4a3000708bc2d180a5129201bc01f82b7000626a401a828903f6163c39e8065005a000c2d485df08f21bec383879b0cda1efc32c82bf050e01bc39480830ea20bac2a982b50e3615d423082c709da1dbc22c8119009a0fec19780b501ba09440c782b88153010c1a340a7858e222c38d402d805a029638e806f1352000c01a800301d60adc390875b03f6019404187510642153c1f2878c8107000c16789a880cb000c0b1403f9352000c16c402d9352000c373806500de0614200802d000600d401f87810f8e020c0fd802d00060194037803508020b6415b818512921e9432b866d0f360a244ac873d0b52163c3ad880103da0294053841d10d613f4167875105d6025c3b28159031e054a053c1fb0f4a195c3df866d0f360a2439e85a90006125422c82cf0ea20bac04b876502b217640c784ed02a5029628680be807f1cf400182d9056e01bc01f81fa80cb000c03280a481470bac14882c100960fb4072823104fa1994334866f0c420b1c095810280e71e6c01d827d0edd019603280030dcd01960fd802d035207b40518003017608bc14383bf058602ac025829b0cae197c32e87890cda1efc17c85fb0f261c044f382010492029c15582cf0ea202a41f68065084a10dc14581fb0352161c06085b90956067424e875f03bd0196454806502da01ca060c73d0b5207ec2c387bb06f223bc2a4850d0c6902a605581fb03520b0c14d865f0c42000c08284e50202050403240a7805a07ec1df82c3015606a414d86570e7a252405380a90ea102ee0fd802d0352028c0f5873d0a0617744ad84e30f4a1ea416187188147000c05140a98f360bac29f8334809b218408c814e805b19c40378755009a152c016806f01ae1004001873d03f606044db87c312aa1d6c390878b0f060adc14485870b52177423b86fb0e0219b43df86cd014e1d4417582b510ea041c22f81190236053c15280bf095602d431140a780060b3a016c003005a26a4051c7c3059100b600189a90b460b64016806f0f3d022606280d4805b168c001804d0e7a17740fd84770df61c1c32c82cf056e1e6c01687bf0cda1cf40fd858700061d0c3a886af053e088439280ab0dcd01360268670810705d417e81550e9d01360378755000605dc037804d080206140e2808302be10044614083894e020a026c17700060224037878b0b460b6415b8729126e) (q (ReplayFast.packedGroup 6 0x74086874900061dac00787290992197c34e82110ede246c0c1400f801e060a011c03300ad0086034805e803f00cc086809500060a0c069802101e500760868019800602fa007c283028e05d4088806280170c8c0544009821a000c13c8145037a034a003c73d00121d442da874905d6000c3b580070eaa00a43c0800b085202143c6400b8eaa1c8c0034005856a275410f80048013001c1698754800f1cf43c18003003100060198000800b02942dd400380de168c39e80090006002c00284470802037415b80870f021cec00e87490eb61c843aa84cf030a1c8c003808105a613dc24a814b00721d4422c809d003e1ce40d182bd00ba2532005c80b0005001639e8003056e021c3c08391003a1d243ad87210eaa17840058723004a1ce4002826d04221dbc007853b0aaa14d428584b508ba0af42f085b505d61c6c03880850e2607642108022804b000c3aa80c50e460adc04387810bc20a243ad8721003a043402680c70422139c3b782d308ba0fa43a885b505d61c6c04287130e2210b433986bb0e96032a005c003056e021c3c085e10eaa0e443a4875b0e42007420482110ede11740058739000a0af4136800f0a76155429a850b0e460b4c3a8871b00e21c4c0ec80238cb206544a6400f84da0af40d183e908ba1b8437686eb0f3607543df86470d760ea40a1804903f9002e086809f00720d5c00182b7010e1e042f082890012002c0f08083080a008c0cb400b8ede0d5c1a789a1001e002c19b884d0226049c3a885b505d6029a00fc10d06ae0d4c09181e101060dd412b820a803b1d543e180038e7a168c3ad8002801301bc2d1875b0e7a000c00487490e421d54394801f088e133c39182dd018a0b4c3cf82b703f200743a8876f05d603941f6853f0c0a198c332816d008219bc3b4401f80061d5416e80030eaa00a4394874900121e7c15b801f0e52090c391401f87ea1d5401487810bc20434108876f055e0394453861b07fe0b5c3a8401d87ee03da004c7c30ea9000e4d487830012007c4d9801d0e921e042ee802b0802061401289590e720434001880d0df61efc01780370a6615d43a8803b010604ac4d08121031613740a7806d048a1b0a01dc10d00020254278806709d100de086809f00a6003c4d084dd01d900be0a2802e804b061420087810bba007c14489b3004a142412a8055101a1ce40cc86fb0e0e0434000879b0cb202543c88067013a13a434784f10e59009620087810bba0a243738025033204cc32d841d01bd00962ee82890b5200bc39c86f1004a02744d083490312195c3c4866d0e0213ec4b382cf0ea20bac0a9402588021c840c58139004a00d40638037083a023401d8750806f037c112819704c214e2017c10d04f20094105818b03c22682015c01d0f0217743a48009003e26cc01589590e720434001880d0df61c143df86bb005e10bc4638334805f08443b7871b0e4d00ae3c0801f051200ac0cc809b00aa1b9a015c7810bba007c144872101fa26cc1d6802b0a12095402a880d0e72067c0d587070e0a043404f80010cb21aec04a879100ce0274274835709e2014c007808b017a10bc09488c7031900ae2ee87210dce10bc04686f4804b025407880c6803b16a4004801f13660a642a580d1005e1d24144803f0bbe0074012895903321ce407f82830256020c04580c3006e214c37d87070e0a1efc32c86bb054602d4047802b0252105c1ab8211066a00e43e788b905ce14cc165822b03cd00ae21785df0b5205ac06f83cd0ede0f84032845d0056036c23e403781a205ec02282ef028204b401b804c808b08443b7845d02f604ac061828301fe034404f8749005e0f340328045025a1b0c102824b021215a404c80fb00fa04fa022c17b0186060c08f8751027e0bac23080610e260964142866b019100fe0688401030a011401f83c900e6084401c80cd039a064c09681e7087604ec2ac849a80e71004141812b02ea030c39b82e4808b100406880f5022a009c06f849b092a02cc1cd855908d600e403681e503cd007600f82890a9616a44d985df004a066400e88450cb6195c3c489870856107c3df87010ede23e422e8696804b26cc0a681510e0e196443480250e7100de102837c804b0a0c068809f005e00dc04a820b04261b8c0f0804f062a01b4061800a801300243c1401583461bda009c0d102ae12541cd82e28013055400f87a313660a642d4804503321c843a487290512211432f865d0f121884328870100aa1e04009809b00e613dc0328141004e170c3ba8409086e1dbc1e6833907da0024159802501b20bc41798077008204d404585ef002a08f2039c0d10332211432e85fb01120344097804d0fa60ecc095824b0736031c036843b08d60d3202ac5a90bba0d8a009c1990e92211432e85fb0cbe188432b879b051201cc2ef844900aa01943ba876f079a03941f6827d013a004a02ac0d103320154044c7390276001402587c90acd0156068804d00aa05fc224802f02161f4c1d9812b0112092c1cd80c700c2047c09f407383321d2442287890e02152c32b8289101a23e428980730f121c0432b87bf0b5223c434b845d0f1901160aa801f0b521e8c4d987490e52011415f87890e02214c055834b0f0102ae15f87890e02197c31086570f3602ac07a84f70b86056c07a802701a204541418125015e) (ReplayFast.packedGroup 5 0x10d405c82fb064e1b6432b865d0f12076c0ec80590cda17ec15a82c709d6046408d801302a61b1c18d805b0086069c2fc4013834616c42898237092604c2006c781028203440038003001a0e14077400d8eaa001c3c080d1028204bc39c85a900061dac2c48749002600e408e853304961b0c1cc81470e7e1f1c22c81f110d1002e3a482eb057a0a242d480030ed61d6c39485a1112622c44b486570cbe038c070879b0cda188433f869d02b21d94163805907e620ac006800b061e00c433c81050c49002e1f9800b00f2169a007c755056e1d2439c82bd051200a400c8739056e000c3b585890eaa1d24003878101a2050400782cf10d2197c34e801d0d860e640a3844f030610d405c86830ede0ff403a401d81a2092c0ae860880271ba41fe8012801f0adc3a48739057a0a243aa80030ed6003c0c183a300a2136a00cc2b70e921ce415e82890b52000c3b585890eb61c84204801d0ea20bac00c85dd04aa033c404808d0f3619b400b801b88620eac3c485ff111100663a48751069e1ce415e80030ed616243c080d1004a006421a80b900361b6200cc0070eaa06143a4875105d6102415e80030ed616241c180b30ede0e8400c88690346195c04b88870f36137c10d821f075602ec07480e70c5100660688018804b1d241758024803b0adc3a48739057a0a243aa801d00530954167401d869e0adc3a48739057a16a4001876b0eaa1e04068818305f61e2438084d7003713dc077400f856e1d543a48739057a0a242d480030ed61d6c39087290b42132416781830cae197c3c484350f36188434e870109ae140428980510bae02c426d81050bea0c42004c2b70f0616a43aa874900061dac3ad8721001e177400d801d0ea200a400487b10f4200aa004c2eb0bba07ac14485a90b12002428483e30e6a041c37d8707082205243cd866d0f7e196415a89d508be06c415181ab0bd6024414a8921014618fc127401d8bba0adc2d480030ed616243aa801d059e14242de87070cb2060c015c10d0e920a24001876b0b12001c05c883d05461dbc0cc83fd005601ac06080d28057043413a82130206013c248401d8e920adc001876b0b121ca400e85090b7a1e84264401d827204da00dc00f0a9604340018755069e0d5c00e87510052006c004875480531d2417582b7004b000c3b5872912d21e3200ec357069e152c0868003059e006e27480ee801f1d54007810d000e1e0414181470d86050430c400f800e1d543c0810d0506051c001800f004e03ba007c7490eaa003c3a882eb056e001c3c08283021a000c3b582110ede00e44b4872902ea006c1818306801f0adc3c180070f02)))) (q (q (ReplayFast.packedGroup 4 0xdea006c34f00061dac3c187550012002c39584350e920b343a882eb01d6001c0c285a90b121c843c080d101de13dc01385c301661bec380876f0cda1a641d083e513aa0ad41d2868309be087c05b802c8017000439c800900061dac3c185890eaa1d2439482c10016004c00685dd002e04f409c8011006a10d418c800e802f1e0c2ee875105d60a4428480170e6a104408340138016000439c87490e520b0400480030ed61e0c2c487550812004c16c801789a61e0c2ee875105d60a442d4875b0e42142413683e3115a041c2a886fb07160e5416f85350f7e1b52009c34f00061dac3c080d101de13dc008821104ed00461708008801f134c05683f300960b041db86950d3e1a6c23186030c6e0ebc111810512f9003600380030f0203440a080ef009a04bc1cc814706da1ba430f400b8eaa0b34004400180121d5408680330002025400f836f05b213a4279802300161ca448882a880171c843ad874900121d54166875105d6043401982d90e56000c3b58783086a16242d4800109ee170c37d866d0e0e18c405681ef0022034a004c7830b52000c3b585890e921d6c39082b70512002439c82bd0032003c3a882eb0016177412a80cf101202343cd866d002e108c00d400b8e72002c3a482eb057a0a242d480030ed616243ad8721001a) (ReplayFast.packedGroup 3 0x2e417d868d0cae197c073866d0d3a23cc04940098e52001c0008755007a1e0439187c30e92000c3b5875b0e420adc3cf82890992195c32e866d0bf60054169875105d616d4193876d03a205b4023839504de01ea000c7490eaa000c3b5875b0e421e0c2c4800900021ce400582cd01d61d4414882eb0e5610d400680110bba134c284826d07c6041c2a887f90df6045c08d800e8023001c0c280030f0203440a080f501de035403f80d7028e24440f9400d80061dac3c1875500121cac21a8749059a1d44175829101d6000439c85890eb61c84204800d0bba134c284826d07c6041c2a887f90df6045c007c5370f7e)) (q (ReplayFast.packedGroup 2 0x68c3d6810f0cae19740ec866d0bf6194416382030bc6010c38f4005800e1d5400087c30e460b7415b80030ed602e43a4828900121fc401e87810eb61c84204843d01020b4c2e4876f0ea213dc1d083e501f2002c00286570d2a0a8c1dd81990632040415e8738800b0bac33680050141002e17583e50742) (q (ReplayFast.packedGroup 1 0x168c39e87490eb61c8400380030eaa000401e87c30e461e0401082dd056e1fc41448005018a1b0c16980ef09ce1d44265810d05d616d439c82bd04da) (ReplayFast.packedGroup 0 0xde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375672 : (runProg 6 (evenMask 217) (s2375672,get4 s2375672 0) p2375672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h51 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375672 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z994,Z2262,Z3338⟩,⟨(R u71 Z366 71),Z1225,Z2458,Z3663⟩,⟨Z570,Z1586,Z2762,Z3876⟩,⟨Z801,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),(R Z4162 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1046 u5 5),Z2333,Z3437⟩,⟨Z443,Z1312,(R Z2511 u51 51),Z3716⟩,⟨Z637,(R u36 Z1726 36),Z2790,(R Z3933 u60 60)⟩,⟨Z873,(R u57 Z2067 57),(R u123 (R u121 Z3039 121) 123),Z873⟩⟩,⟨⟨(R u36 Z156 36),(R u94 Z1120 94),Z2361,Z3509⟩,⟨Z469,Z1402,(R (R Z2592 u113 113) u122 122),Z3769⟩,⟨(R u7 Z710 7),(R u36 Z1832 36),Z2839,(R Z4031 u60 60)⟩,⟨Z904,Z2154,(R Z3182 u30 30),Z904⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1174 71),Z2394,Z3570⟩,⟨Z496,(R u94 Z1541 94),Z2688,Z3826⟩,⟨(R u71 Z749 71),(R u37 Z1912 37),Z2901,(R Z4123 u51 51)⟩,⟨Z947,Z2223,Z3272,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1017 u92 92),Z2276,Z3384⟩,⟨Z386,(R u57 Z1239 57),Z2463,Z3670⟩,⟨(R Z593 u92 92),(R u94 Z1634 94),Z2768,Z3880⟩,⟨Z811,(R u36 Z2022 36),(R u57 Z2952 57),Z811⟩⟩,⟨⟨(R u65 Z71 65),Z1067,Z2342,Z3446⟩,⟨Z451,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2562,Z3724⟩,⟨Z652,Z1731,Z2795,(R Z3957 u60 60)⟩,⟨Z879,(R u57 Z2080 57),(R u57 Z3106 57),Z879⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1135 7),Z2368,Z3524⟩,⟨Z477,(R Z1472 u30 30),(R Z2643 u113 113),Z3775⟩,⟨(R u7 Z720 7),(R u36 Z1843 36),Z2858,(R Z4047 u60 60)⟩,⟨Z909,(R (R Z2166 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z909⟩⟩,⟨⟨(R u71 Z321 71),Z1186,Z2411,Z3578⟩,⟨Z512,Z1564,(R u37 Z2703 37),Z3830⟩,⟨Z762,(R u101 Z1932 101),Z2908,(R Z4135 u51 51)⟩,⟨Z969,(R u36 Z2228 36),Z3319,Z969⟩⟩⟩,⟨⟨⟨Z35,(R Z1021 u92 92),(R u37 Z2291 37),Z3395⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),Z2479,Z3703⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1677 1) 37),Z2772,Z3885⟩,⟨Z833,(R u36 Z2028 36),(R u57 Z2956 57),Z833⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1076,Z2346,Z3458⟩,⟨Z455,(R Z1363 u59 59),Z2566,Z3754⟩,⟨Z661,(R Z1761 u100 100),Z2804,(R Z3975 u51 51)⟩,⟨Z884,Z2124,(R u57 Z3116 57),Z884⟩⟩,⟨⟨(R Z189 u100 100),(R u7 Z1145 7),Z2372,Z3531⟩,⟨Z481,(R u94 Z1529 94),(R u36 Z2663 36),Z3782⟩,⟨Z728,(R u101 Z1892 101),Z2881,(R Z4062 u60 60)⟩,⟨Z913,Z2170,(R Z3232 u59 59),Z913⟩⟩,⟨⟨(R u7 Z335 7),(R Z1206 u32 32),Z2418,Z3593⟩,⟨Z525,Z1571,(R u101 Z2729 101),Z3837⟩,⟨Z773,(R u101 Z1938 101),(R u57 Z2915 57),(R Z4148 u51 51)⟩,⟨Z979,Z2236,Z3325,Z979⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1027,(R u101 Z2317 101),Z3430⟩,⟨(R u65 Z424 65),Z1288,(R Z2486 u128 128),Z3710⟩,⟨Z605,Z1712,Z2781,Z3914⟩,⟨Z864,Z2051,(R u123 (R u121 Z3029 121) 123),Z864⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1097 u30 30),Z2351,Z3500⟩,⟨Z459,(R Z1367 u59 59),Z2586,Z3760⟩,⟨(R Z678 u30 30),(R Z1814 u100 100),(R Z2829 u51 51),(R Z3996 u60 60)⟩,⟨Z899,Z2140,Z3172,Z899⟩⟩,⟨⟨Z264,(R u71 Z1167 71),Z2382,Z3564⟩,⟨Z487,(R u94 Z1537 94),Z2680,Z3821⟩,⟨(R u71 Z742 71),(R u101 (R Z1904 u69 69) 101),Z2888,(R Z4094 u51 51)⟩,⟨Z919,(R Z2194 u59 59),(R Z3237 u59 59),Z919⟩⟩,⟨⟨(R u7 Z343 7),Z1219,Z2439,Z3644⟩,⟨Z544,Z1582,Z2754,Z3868⟩,⟨Z794,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),(R Z4158 u51 51)⟩,⟨Z990,Z2252,Z3334,Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z996,Z2265,Z3339⟩,⟨(R u71 Z367 71),Z1226,Z2460,Z3665⟩,⟨Z571,Z1588,Z2764,Z3877⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1049 u5 5),Z2335,Z3439⟩,⟨Z446,(R Z1313 u30 30),Z2541,Z3718⟩,⟨Z638,(R u36 Z1727 36),Z2791,(R Z3934 u60 60)⟩,⟨Z875,(R u57 Z2070 57),(R u123 (R u121 Z3040 121) 123),Z875⟩⟩,⟨⟨(R u36 Z157 36),(R u94 Z1122 94),Z2362,Z3512⟩,⟨Z470,Z1408,(R u123 Z2625 123),Z3771⟩,⟨(R u7 Z713 7),(R u36 Z1834 36),Z2841,Z4034⟩,⟨Z905,Z2158,(R Z3183 u30 30),Z905⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1175 71),Z2401,Z3572⟩,⟨Z499,(R u94 Z1542 94),Z2691,Z3827⟩,⟨(R u71 Z751 71),(R u37 Z1914 37),Z2904,(R Z4126 u60 60)⟩,⟨Z950,Z2224,Z3278,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1018 u92 92),(R u37 Z2281 37),Z3385⟩,⟨Z387,(R u57 Z1242 57),Z2466,Z3674⟩,⟨(R Z595 u92 92),(R (R Z1657 u92 92) u128 128),Z2769,Z3881⟩,⟨(R u1 Z814 1),(R u36 Z2023 36),(R u57 Z2953 57),(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1072 u69 69),Z2343,Z3447⟩,⟨Z452,Z1341,Z2563,Z3733⟩,⟨Z653,Z1755,Z2796,Z3963⟩,⟨Z881,Z2086,(R u57 Z3110 57),Z881⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1137 7),Z2369,Z3525⟩,⟨Z478,(R (R Z1499 u89 89) u125 125),Z2647,Z3776⟩,⟨(R u7 Z722 7),(R u36 Z1844 36),Z2859,(R Z4050 u32 32)⟩,⟨Z910,(R (R Z2167 u105 105) u122 122),Z3211,Z910⟩⟩,⟨⟨(R u71 Z330 71),Z1194,Z2412,Z3579⟩,⟨Z515,Z1566,(R u37 Z2710 37),Z3831⟩,⟨Z765,(R u101 Z1934 101),(R Z2909 u128 128),(R Z4137 u60 60)⟩,⟨Z970,Z2230,Z3321,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1022 u92 92),Z2299,Z3397⟩,⟨(R u1 Z402 1),(R u57 Z1250 57),(R Z2482 u128 128),Z3706⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),Z2773,Z3886⟩,⟨(R u65 Z840 65),(R u36 Z2029 36),(R u123 (R u121 Z3026 121) 123),(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1077,Z2347,Z3460⟩,⟨Z456,(R Z1364 u59 59),Z2567,Z3756⟩,⟨Z665,Z1765,Z2806,(R Z3977 u60 60)⟩,⟨Z892,Z2135,(R u57 Z3117 57),Z892⟩⟩,⟨⟨(R Z190 u100 100),(R u7 Z1149 7),Z2377,Z3534⟩,⟨Z482,(R u94 Z1530 94),(R u36 Z2666 36),Z3783⟩,⟨(R u71 Z736 71),(R u101 Z1898 101),Z2884,(R (R Z4074 u32 32) u51 51)⟩,⟨Z915,Z2183,(R Z3233 u59 59),Z915⟩⟩,⟨⟨(R u7 Z337 7),Z1210,Z2433,Z3596⟩,⟨Z526,Z1572,(R u101 Z2736 101),Z3854⟩,⟨Z776,(R u101 Z1939 101),(R u57 Z2916 57),(R Z4150 u60 60)⟩,⟨Z980,(R u36 Z2238 36),Z3327,Z980⟩⟩⟩,⟨⟨⟨Z61,Z1028,(R (R Z2325 u105 105) u125 125),Z3432⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1309 u30 30),(R Z2487 u128 128),Z3712⟩,⟨Z609,(R u36 Z1723 36),Z2783,Z3920⟩,⟨Z866,Z2057,(R u123 (R u121 Z3036 121) 123),Z866⟩⟩,⟨⟨Z141,(R Z1098 u30 30),Z2356,Z3501⟩,⟨Z460,(R (R Z1388 u89 89) u92 92),(R (R Z2588 u113 113) u122 122),Z3762⟩,⟨Z696,(R u36 Z1819 36),Z2833,(R Z4012 u51 51)⟩,⟨Z901,Z2141,Z3179,Z901⟩⟩,⟨⟨Z265,(R u71 Z1169 71),Z2385,Z3566⟩,⟨Z491,(R u94 Z1538 94),Z2682,Z3823⟩,⟨(R u71 Z745 71),Z1905,Z2889,(R Z4097 u60 60)⟩,⟨Z922,(R Z2195 u59 59),(R (R Z3261 u125 125) u128 128),Z922⟩⟩,⟨⟨Z360,Z1221,Z2444,Z3651⟩,⟨Z545,Z1583,Z2755,Z3873⟩,⟨Z796,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),(R (R Z4159 u51 51) u60 60)⟩,⟨Z991,Z2253,Z3335,Z991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z999,Z2268,Z3372⟩,⟨(R u71 Z369 71),Z1227,Z2461,Z3666⟩,⟨Z572,Z1589,Z2766,Z3878⟩,⟨Z803,(R u101 (R u71 Z2000 71) 101),(R (R u57 Z2929 57) u59 59),(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),Z1056,Z2339,Z3443⟩,⟨Z447,(R Z1314 u30 30),Z2544,Z3719⟩,⟨Z641,(R u36 Z1728 36),Z2792,Z3943⟩,⟨Z877,(R u57 Z2074 57),(R u123 (R u121 Z3041 121) 123),Z877⟩⟩,⟨⟨Z158,Z1125,Z2366,Z3514⟩,⟨Z473,(R Z1469 u30 30),Z2627,Z3773⟩,⟨(R u7 Z714 7),(R u36 Z1838 36),Z2845,Z4036⟩,⟨Z906,Z2161,(R Z3184 u30 30),Z906⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1182,Z2404,Z3574⟩,⟨Z503,(R u94 Z1551 94),(R Z2696 u100 100),Z3828⟩,⟨Z758,(R u37 Z1915 37),(R Z2906 u128 128),(R Z4127 u60 60)⟩,⟨Z956,(R u36 Z2225 36),(R (R Z3290 u32 32) u60 60),Z956⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1019,(R u37 Z2285 37),Z3388⟩,⟨(R u1 Z389 1),(R u57 Z1244 57),Z2472,Z3675⟩,⟨(R Z596 u92 92),(R u37 (R u1 Z1666 1) 37),Z2770,Z3882⟩,⟨(R u1 Z817 1),Z2025,(R u57 Z2954 57),(R u1 Z817 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1073 u69 69),Z2344,Z3449⟩,⟨Z453,Z1347,Z2564,Z3746⟩,⟨Z657,Z1758,Z2798,Z3964⟩,⟨Z882,Z2117,(R u57 Z3111 57),Z882⟩⟩,⟨⟨Z181,(R u7 Z1139 7),Z2370,Z3527⟩,⟨Z479,(R u94 Z1527 94),(R u36 Z2659 36),Z3778⟩,⟨(R u7 Z723 7),(R u37 (R Z1888 u5 5) 37),Z2868,Z4051⟩,⟨Z911,(R (R Z2168 u105 105) u122 122),Z3221,Z911⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1195,Z2414,Z3589⟩,⟨Z520,Z1568,(R u37 Z2716 37),Z3832⟩,⟨Z769,(R u101 Z1936 101),(R Z2910 u128 128),(R Z4142 u51 51)⟩,⟨Z974,(R u36 Z2232 36),Z3322,Z974⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1023,(R u101 Z2304 101),Z3401⟩,⟨Z410,(R u57 Z1251 57),(R Z2484 u128 128),Z3707⟩,⟨Z600,(R u101 (R u65 Z1692 65) 101),Z2776,Z3888⟩,⟨(R u65 Z849 65),(R u36 Z2030 36),(R u123 (R u121 Z3027 121) 123),(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1079,Z2348,Z3469⟩,⟨Z457,(R Z1365 u59 59),Z2579,Z3758⟩,⟨Z667,(R Z1791 u51 51),Z2808,Z3980⟩,⟨Z894,Z2138,(R u57 Z3118 57),Z894⟩⟩,⟨⟨(R Z191 u100 100),(R u71 Z1161 71),Z2379,Z3550⟩,⟨Z484,(R u94 Z1532 94),Z2674,Z3816⟩,⟨(R u71 Z739 71),(R u101 Z1899 101),Z2885,(R (R Z4076 u32 32) u60 60)⟩,⟨Z916,(R Z2191 u59 59),(R Z3234 u59 59),Z916⟩⟩,⟨⟨(R u7 Z338 7),Z1213,Z2434,Z3613⟩,⟨Z529,Z1580,(R (R Z2748 u113 113) u125 125),Z3861⟩,⟨(R Z782 u32 32),(R u101 Z1940 101),(R u57 Z2917 57),(R Z4153 u51 51)⟩,⟨Z985,(R u36 Z2241 36),Z3328,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1030,Z2329,Z3433⟩,⟨Z440,(R Z1310 u30 30),(R u57 Z2493 57),Z3713⟩,⟨(R Z621 u5 5),(R u36 Z1724 36),Z2784,(R Z3929 u51 51)⟩,⟨Z868,(R Z2059 u100 100),(R u123 (R u121 Z3037 121) 123),Z868⟩⟩,⟨⟨Z153,(R Z1101 u30 30),Z2358,Z3505⟩,⟨Z462,Z1396,(R (R Z2589 u113 113) u122 122),Z3763⟩,⟨(R u94 Z697 94),(R u36 Z1822 36),Z2834,(R Z4014 u60 60)⟩,⟨Z902,Z2142,(R Z3180 u30 30),Z902⟩⟩,⟨⟨Z267,(R u71 Z1171 71),Z2388,Z3568⟩,⟨Z493,(R u94 Z1539 94),Z2684,Z3824⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),Z2895,(R Z4098 u60 60)⟩,⟨(R Z940 u51 51),Z2214,Z3266,(R Z940 u51 51)⟩⟩,⟨⟨(R u71 Z364 71),Z1222,Z2456,Z3656⟩,⟨Z546,Z1584,Z2758,Z3874⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),(R Z4160 u51 51)⟩,⟨Z992,Z2256,Z3336,Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1015,(R Z2273 u100 100),Z3382⟩,⟨(R u71 Z370 71),Z1228,Z2462,Z3668⟩,⟨Z590,Z1605,Z2767,Z3879⟩,⟨Z804,Z2011,(R u57 Z2951 57),Z804⟩⟩,⟨⟨(R u65 Z70 65),Z1058,Z2341,Z3445⟩,⟨Z450,(R u94 Z1331 94),Z2548,Z3722⟩,⟨Z644,Z1729,Z2793,(R Z3955 u51 51)⟩,⟨Z878,(R u57 Z2076 57),(R (R (R Z3104 u92 92) u122 122) u128 128),Z878⟩⟩,⟨⟨(R u36 Z159 36),Z1129,Z2367,Z3515⟩,⟨Z476,(R Z1470 u30 30),(R u123 Z2638 123),Z3774⟩,⟨(R u7 Z716 7),(R u36 Z1842 36),Z2856,(R Z4045 u51 51)⟩,⟨Z908,(R (R Z2164 u105 105) u122 122),(R u94 Z3204 94),Z908⟩⟩,⟨⟨(R u71 Z320 71),Z1183,Z2409,Z3575⟩,⟨Z509,Z1553,Z2700,Z3829⟩,⟨Z759,Z1931,(R Z2907 u128 128),Z4132⟩,⟨Z964,Z2227,Z3317,Z964⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1020 u92 92),(R u37 Z2287 37),Z3390⟩,⟨(R u1 Z392 1),(R u57 Z1245 57),Z2476,Z3701⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1672 1) 37),Z2771,Z3883⟩,⟨(R u1 Z823 1),Z2026,(R u57 Z2955 57),(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1075 u69 69),Z2345,Z3456⟩,⟨Z454,Z1358,Z2565,Z3752⟩,⟨Z659,(R Z1760 u100 100),Z2803,(R Z3965 u32 32)⟩,⟨Z883,Z2119,(R u57 Z3112 57),Z883⟩⟩,⟨⟨Z184,(R u7 Z1141 7),Z2371,Z3530⟩,⟨Z480,(R u94 Z1528 94),Z2660,Z3780⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),Z2880,(R Z4060 u51 51)⟩,⟨Z912,(R Z2169 u122 122),Z3231,Z912⟩⟩,⟨⟨Z334,Z1198,Z2415,Z3591⟩,⟨Z523,Z1569,(R u37 Z2719 37),Z3833⟩,⟨Z771,(R u101 Z1937 101),(R Z2911 u128 128),(R Z4144 u60 60)⟩,⟨Z977,(R u36 Z2234 36),Z3324,Z977⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1025,(R u101 Z2311 101),Z3412⟩,⟨(R u65 Z415 65),(R u57 Z1253 57),(R Z2485 u128 128),Z3708⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),Z2780,Z3905⟩,⟨(R (R Z859 u89 89) u113 113),Z2031,(R u123 (R u121 Z3028 121) 123),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1080,Z2349,Z3477⟩,⟨Z458,(R Z1366 u59 59),Z2583,Z3759⟩,⟨(R Z675 u30 30),(R Z1813 u100 100),Z2815,(R Z3994 u51 51)⟩,⟨Z897,Z2139,Z3158,Z897⟩⟩,⟨⟨Z261,(R u71 Z1165 71),Z2380,Z3563⟩,⟨Z486,(R u94 Z1536 94),Z2677,Z3820⟩,⟨(R u71 Z740 71),(R u101 Z1901 101),Z2886,(R Z4093 u51 51)⟩,⟨Z917,(R Z2193 u59 59),(R Z3236 u59 59),Z917⟩⟩,⟨⟨(R u7 Z339 7),Z1217,Z2435,Z3620⟩,⟨Z540,Z1581,Z2753,Z3866⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),(R u57 Z2918 57),(R Z4155 u60 60)⟩,⟨Z988,Z2250,Z3333,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1032,Z2332,Z3434⟩,⟨Z441,(R Z1311 u30 30),(R u57 Z2497 57),Z3715⟩,⟨Z632,(R u36 Z1725 36),Z2786,(R Z3930 u51 51)⟩,⟨Z869,(R Z2060 u100 100),(R u123 (R u121 Z3038 121) 123),Z869⟩⟩,⟨⟨(R u36 Z154 36),(R Z1102 u30 30),Z2359,Z3506⟩,⟨Z467,Z1397,(R (R Z2591 u113 113) u122 122),Z3764⟩,⟨Z700,(R u36 Z1830 36),Z2837,(R Z4029 u51 51)⟩,⟨Z903,Z2143,(R Z3181 u30 30),Z903⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1172 71),Z2392,Z3569⟩,⟨Z494,(R u94 Z1540 94),Z2686,Z3825⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),Z2897,(R Z4122 u51 51)⟩,⟨(R Z943 u51 51),(R Z2218 u105 105),Z3267,(R Z943 u51 51)⟩⟩,⟨⟨(R u71 Z365 71),Z1223,Z2457,Z3658⟩,⟨Z569,Z1585,Z2760,Z3875⟩,⟨Z800,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),(R Z4161 u51 51)⟩,⟨Z993,Z2261,Z3337,Z993⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375672 ok2375672)
