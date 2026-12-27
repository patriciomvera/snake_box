import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1570478 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 55530236715013) (lf 140204578824415) (lf 141839281831940)) (node (lf 10268893333) (lf 1843415) (lf 3490145) (lf 10268893333)) (node (lf 1384489) (lf 1603340847750594628) (lf 109964048269376) (lf 1384489)) (node (lf 100617260679318) (lf 140203773452463) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 92919001325701) (lf 1925325) (lf 3178765) (lf 92919001325701)) (node (lf 14966595743) (lf 53332555767885) (lf 3441003) (lf 14966595743)) (node (lf 97318390292621) (lf 1892553) (lf 125359358771296) (lf 97318390292621)) (node (lf 68723570860061) (lf 1007699) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 11879587985) (lf 62128917192777) (lf 3350935) (lf 11879587985)) (node (lf 106113677893777) (lf 8265136760400524181660) (lf 3391869) (lf 106113677893777)) (node (lf 12819226791) (lf 62129722712165) (lf 12819226791) (lf 12819226791)) (node (lf 69823350956087) (lf 8523849851) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1237015) (lf 51132995510293) (lf 3375445) (lf 1237015)) (node (lf 55528088969221) (lf 1585320401457348688) (lf 1409068) (lf 55528088969221)) (node (lf 132504104607917) (lf 139104127590605) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200551833759) (lf 1711436586065559612) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 10872832132) (lf 56630687899719) (lf 140203706269886) (lf 10872832132)) (node (lf 50031738707987) (lf 1745097) (lf 3391845) (lf 50031738707987)) (node (lf 11342766245) (lf 1603340847750348836) (lf 126456722931776) (lf 11342766245)) (node (lf 3691323417) (lf 1657386792662171728) (lf 3691323417) (lf 3691323417))) (node (node (lf 95117487743109) (lf 5436448837) (lf 3326223) (lf 95117487743109)) (node (lf 14966841503) (lf 68725718556749) (lf 3457393) (lf 14966841503)) (node (lf 8707709976289488486540) (lf 1876137) (lf 138554572243056) (lf 8707709976289488486540)) (node (lf 139101174472891) (lf 13651140118577370775602) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403111059) (lf 12396716465226405969936) (lf 3342663) (lf 10403111059)) (node (lf 8264866511433774596240) (lf 69825498701911) (lf 3506557) (lf 8264866511433774596240)) (node (lf 62125695688745) (lf 68727060930661) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115691405487) (lf 8523833403) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 47832446984211) (lf 1531274456545656852) (lf 3490133) (lf 47832446984211)) (node (lf 1026915284316102818) (lf 15101321437) (lf 1638472) (lf 1026915284316102818)) (node (lf 8855234388183685070992) (lf 8855504637150434525356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 4362477601) (lf 139105000063196) (lf 4362477601) (lf 4362477601)))) (node (node (node (lf 11074117765) (lf 1646665) (lf 3227907) (lf 11074117765)) (node (lf 85837127663781805736280084) (lf 1646745) (lf 3539301) (lf 85837127663781805736280084)) (node (lf 58827831877675) (lf 13208400242012121219110) (lf 125357748158536) (lf 58827831877675)) (node (lf 9224227824150620029098) (lf 1657386792527724592) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 148437157003280) (lf 100344827939109294114897932) (lf 3522845) (lf 148437157003280)) (node (lf 53328528744465) (lf 121510733455517) (lf 3359091) (lf 53328528744465)) (node (lf 7449468967) (lf 1080990369708572840) (lf 7449468967) (lf 7449468967)) (node (lf 139101174472877) (lf 1859763) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 46730922074131) (lf 6107603027) (lf 3457353) (lf 46730922074131)) (node (lf 2617548835) (lf 69825364418591) (lf 3441023) (lf 2617548835)) (node (lf 62126769446953) (lf 68727060930605) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115691372703) (lf 16980599003) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 18143619768341) (lf 1761367) (lf 3424599) (lf 18143619768341)) (node (lf 56628003282983) (lf 6913040483) (lf 1867876) (lf 56628003282983)) (node (lf 12282388643) (lf 69826572574823) (lf 12282388643) (lf 12282388643)) (node (lf 869299194305052832) (lf 139104060407996) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 40133852274697) (lf 1477224663142154248) (lf 3416479) (lf 40133852274697)) (node (lf 1302559) (lf 16846135515) (lf 3457383) (lf 1302559)) (node (lf 1053944579064430763) (lf 16040911015) (lf 131955623329876) (lf 1053944579064430763)) (node (lf 1548349) (lf 1085498367919390896) (lf 1548349) (lf 1548349))) (node (node (lf 11678236816) (lf 15906611405) (lf 3522861) (lf 11678236816)) (node (lf 106113677910169) (lf 139103053717709) (lf 3449251) (lf 106113677910169)) (node (lf 12819243183) (lf 16040943843) (lf 12819243183) (lf 12819243183)) (node (lf 1135012671898730668) (lf 7986798679) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 86321931657363) (lf 14698586323) (lf 3244363) (lf 86321931657363)) (node (lf 1351717) (lf 140202699579551) (lf 1245208) (lf 1351717)) (node (lf 106114751783081) (lf 139104127639781) (lf 106114751783081) (lf 106114751783081)) (node (lf 105015911309487) (lf 17114816699) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 2214797333) (lf 12618104422856248573974) (lf 3375457) (lf 2214797333)) (node (lf 127005875314855) (lf 6913024035) (lf 2080894) (lf 127005875314855)) (node (lf 105015642841255) (lf 69826438291503) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734412161093) (lf 14093884496544902398014) (lf 46734412161093) (lf 46734412161093))))) (node (node (node (node (lf 1204357) (lf 55531042021381) (lf 140204511707358) (lf 1204357)) (node (lf 10805780631) (lf 1761481) (lf 3514795) (lf 10805780631)) (node (lf 2751782949) (lf 1603340847750594596) (lf 116561118134336) (lf 2751782949)) (node (lf 104465886920854) (lf 1080995317913796782) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 92919001391241) (lf 1925339) (lf 3162383) (lf 92919001391241)) (node (lf 10671579287) (lf 68725987057749) (lf 3375473) (lf 10671579287)) (node (lf 130304812916909) (lf 1892521) (lf 126459138850916) (lf 130304812916909)) (node (lf 68723839311917) (lf 811091) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 7674638256168252833928) (lf 53331750363153) (lf 3522881) (lf 7674638256168252833928)) (node (lf 123708011454621) (lf 1826911) (lf 3416479) (lf 123708011454621)) (node (lf 16040452263) (lf 68727060930667) (lf 16040452263) (lf 16040452263)) (node (lf 69823216705583) (lf 8389615675) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 47830433718291) (lf 1531274456545771588) (lf 3391829) (lf 47830433718291)) (node (lf 95119098552453) (lf 1585320401457348640) (lf 1490998) (lf 95119098552453)) (node (lf 106114751733905) (lf 139104127590573) (lf 106114751733905) (lf 106114751733905)) (node (lf 9371810785588751483038) (lf 14020088513050138345532) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 1089541) (lf 179227241021511) (lf 1148555359906676926) (lf 1089541)) (node (lf 102815008792731) (lf 1745049) (lf 3424613) (lf 102815008792731)) (node (lf 11879653543) (lf 1062975421309026468) (lf 131954281152576) (lf 11879653543)) (node (lf 4362412057) (lf 1657386792662171696) (lf 4362412057) (lf 4362412057))) (node (node (lf 95118293082253) (lf 7315529805) (lf 3522835) (lf 95118293082253)) (node (lf 1318945) (lf 68725718556701) (lf 3482023) (lf 1318945)) (node (lf 8707709976289488437388) (lf 1974473) (lf 139654083887216) (lf 8707709976289488437388)) (node (lf 103916399599773) (lf 2056419) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 12013723795) (lf 1080987069898653896) (lf 3375433) (lf 12013723795)) (node (lf 8265006124671624773784) (lf 53332690001951) (lf 3359103) (lf 8265006124671624773784)) (node (lf 62126769446959) (lf 62129722662989) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115691405471) (lf 8255266875) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 100615985488019) (lf 14832804051) (lf 3539285) (lf 100615985488019)) (node (lf 1026915284316102788) (lf 15101321377) (lf 1736788) (lf 1026915284316102788)) (node (lf 1466419) (lf 1957999) (lf 1466419) (lf 1466419)) (node (lf 11806208975238779502624) (lf 139105000063164) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 7231862348606289805445) (lf 44535120453701) (lf 3252619) (lf 7231862348606289805445)) (node (lf 8117414157133615939724) (lf 1008923978503880856) (lf 3359079) (lf 8117414157133615939724)) (node (lf 58827831861283) (lf 13208400238163494748198) (lf 131954818023496) (lf 58827831861283)) (node (lf 9224227824150620029082) (lf 16175194349) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 1302673) (lf 15906513101) (lf 3522851) (lf 1302673)) (node (lf 53330676293657) (lf 139103053766813) (lf 3391859) (lf 53330676293657)) (node (lf 7449600047) (lf 1925227) (lf 7449600047) (lf 7449600047)) (node (lf 139101174472861) (lf 137454121795762) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46731190509587) (lf 5704933395) (lf 3490121) (lf 46731190509587)) (node (lf 87650737709102135901454371) (lf 140202833862875) (lf 3473791) (lf 87650737709102135901454371)) (node (lf 62125695639569) (lf 68726792429645) (lf 62125695639569) (lf 62125695639569)) (node (lf 140200686117047) (lf 16980598971) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1677910037) (lf 12618104422856248672326) (lf 3473751) (lf 1677910037)) (node (lf 56628540153895) (lf 7181475939) (lf 1884262) (lf 56628540153895)) (node (lf 12282388627) (lf 62129856897071) (lf 12282388627) (lf 12282388627)) (node (lf 106115624206496) (lf 2089087) (lf 106115624206496) (lf 106115624206496)))) (node (node (node (lf 40134926016521) (lf 1477224663142137864) (lf 3449251) (lf 40134926016521)) (node (lf 4228112407) (lf 1810525) (lf 3506535) (lf 4228112407)) (node (lf 1053944579064422562) (lf 1071983720075411622) (lf 139652204838996) (lf 1053944579064422562)) (node (lf 35738222026797) (lf 1007735) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1187857) (lf 15906480269) (lf 3473719) (lf 1187857)) (node (lf 123708011454623) (lf 121510330736797) (lf 3187075) (lf 123708011454623)) (node (lf 16040468655) (lf 16846282987) (lf 16040468655) (lf 16040468655)) (node (lf 1135011022429847708) (lf 7986798647) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 117108525670547) (lf 981902380739747986) (lf 3342667) (lf 117108525670547)) (node (lf 55528088969251) (lf 1008928926708973726) (lf 1277980) (lf 55528088969251)) (node (lf 132504104607919) (lf 139104127639725) (lf 132504104607919) (lf 132504104607919)) (node (lf 105015911309471) (lf 2072701) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1677893641) (lf 14430134423) (lf 3408225) (lf 1677893641)) (node (lf 127005875298467) (lf 1053968771944571042) (lf 109963377180726) (lf 127005875298467)) (node (lf 855784546461073558) (lf 140203907735787) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 55530505183301) (lf 14093884496544365527102) (lf 55530505183301) (lf 55530505183301))))) (node (node (node (node (lf 1335429) (lf 1026937276964864197) (lf 140204511707326) (lf 1335429)) (node (lf 720660063086346376) (lf 1761433) (lf 3539297) (lf 720660063086346376)) (node (lf 22542605918217) (lf 1603336999258325028) (lf 117660629778496) (lf 22542605918217)) (node (lf 4362526761) (lf 1974385) (lf 4362526761) (lf 4362526761))) (node (node (lf 900812294652502148) (lf 15705260236) (lf 3211535) (lf 900812294652502148)) (node (lf 12819095703) (lf 53332555767837) (lf 3408241) (lf 12819095703)) (node (lf 8707709976289488486564) (lf 1974501) (lf 131956697071716) (lf 8707709976289488486564)) (node (lf 106115557187757) (lf 811059) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1543675923) (lf 62127843385361) (lf 3547567) (lf 1543675923)) (node (lf 106113677861009) (lf 53332690034775) (lf 3441021) (lf 106113677861009)) (node (lf 16040583343) (lf 62129722712109) (lf 16040583343) (lf 16040583343)) (node (lf 69823216705567) (lf 8523833451) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 47830836387863) (lf 1531274456545771540) (lf 3424597) (lf 47830836387863)) (node (lf 125905692565637) (lf 1585320401457250336) (lf 1523770) (lf 125905692565637)) (node (lf 132504104607913) (lf 139104127393965) (lf 132504104607913) (lf 132504104607913)) (node (lf 1581121) (lf 1711436585126035516) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1409392645) (lf 179227241136199) (lf 3187075) (lf 1409392645)) (node (lf 981886983952621714) (lf 1843401) (lf 3457381) (lf 981886983952621714)) (node (lf 11342766217) (lf 1892455) (lf 139650862661696) (lf 11342766217)) (node (lf 94905178124558541550665754) (lf 13577312605488510795824) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 112711552868493) (lf 6241755205) (lf 3490073) (lf 112711552868493)) (node (lf 53328528777241) (lf 139103322218715) (lf 3506545) (lf 53328528777241)) (node (lf 1433647) (lf 1974441) (lf 1433647) (lf 1433647)) (node (lf 139100906021021) (lf 2056403) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1220629) (lf 1728595) (lf 3408201) (lf 1220629)) (node (lf 8265006124671624773776) (lf 69825498701855) (lf 3383707) (lf 8265006124671624773776)) (node (lf 62125695672361) (lf 62129722662957) (lf 62125695672361) (lf 62125695672361)) (node (lf 140200686117051) (lf 17114833147) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 963857191877664914) (lf 14832803989) (lf 3359063) (lf 963857191877664914)) (node (lf 1368103) (lf 15101304993) (lf 1753174) (lf 1368103)) (node (lf 3959873587) (lf 62129856929895) (lf 3959873587) (lf 3959873587)) (node (lf 106115624304816) (lf 139104999932092) (lf 106115624304816) (lf 106115624304816)))) (node (node (node (lf 1122313) (lf 1477224663142154308) (lf 3326211) (lf 1122313)) (node (lf 8117414155484147122316) (lf 1794139) (lf 3408231) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 13208400242012120989734) (lf 138551887888456) (lf 102816082665643)) (node (lf 9224227824150619963546) (lf 16175194289) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 1433745) (lf 14832738501) (lf 3375401) (lf 1433745)) (node (lf 88521357631641) (lf 139103322218701) (lf 3473779) (lf 88521357631641)) (node (lf 11879702699) (lf 109412288176133265261609002) (lf 11879702699) (lf 11879702699)) (node (lf 139100905906333) (lf 8523800679) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46731190542357) (lf 6107619411) (lf 3162443) (lf 46731190542357)) (node (lf 11476967587) (lf 140202833862815) (lf 3506559) (lf 11476967587)) (node (lf 97318524526761) (lf 68726792429613) (lf 97318524526761) (lf 97318524526761)) (node (lf 140200686117039) (lf 17114816747) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 2214797335) (lf 12618104422856248672278) (lf 3490135) (lf 2214797335)) (node (lf 100616656707747) (lf 6778806307) (lf 1966192) (lf 100616656707747)) (node (lf 1499191) (lf 69826572574767) (lf 1499191) (lf 1499191)) (node (lf 106115489988768) (lf 14093884496544902529118) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 40134926082057) (lf 181426532859980) (lf 3514795) (lf 40134926082057)) (node (lf 10805829783) (lf 53332555817045) (lf 3539303) (lf 10805829783)) (node (lf 90673421238059478307651620) (lf 1892581) (lf 125358687682646) (lf 90673421238059478307651620)) (node (lf 68723839311931) (lf 974931) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 5436088337) (lf 1712209) (lf 3506487) (lf 5436088337)) (node (lf 88521223381137) (lf 139103053717661) (lf 3219847) (lf 88521223381137)) (node (lf 12819226795) (lf 16040943787) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 7986667575) (lf 1564735) (lf 1564735))) (node (node (lf 86321931657349) (lf 1744981) (lf 3391821) (lf 86321931657349)) (node (lf 55528357404707) (lf 1843297) (lf 138548935098396) (lf 55528357404707)) (node (lf 97318390276241) (lf 139104396091597) (lf 97318390276241) (lf 97318390276241)) (node (lf 140200551866551) (lf 1711436586065690716) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 2214797321) (lf 14967038103) (lf 3440993) (lf 2214797321)) (node (lf 127005875364007) (lf 1876069) (lf 116560447045686) (lf 127005875364007)) (node (lf 104465887019174) (lf 140203907735727) (lf 104465887019174) (lf 104465887019174)) (node (lf 55531042054213) (lf 14093884494345342271550) (lf 55531042054213) (lf 55531042054213))))) (node (node (node (node (lf 1335443) (lf 1026932878649892996) (lf 140204511576254) (lf 1335443)) (node (lf 1269787) (lf 1843413) (lf 3375461) (lf 1269787)) (node (lf 10920688686960707141640) (lf 13134568224772871192612) (lf 123158187999296) (lf 10920688686960707141640)) (node (lf 4362526745) (lf 62129856946257) (lf 4362526745) (lf 4362526745))) (node (node (lf 9887797112474236461060) (lf 1679437) (lf 3244303) (lf 9887797112474236461060)) (node (lf 14966579351) (lf 68725987057693) (lf 3441009) (lf 14966579351)) (node (lf 8707655931444491223180) (lf 1876169) (lf 138553766936676) (lf 8707655931444491223180)) (node (lf 106115557187741) (lf 679987) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 82814444134824463330082835) (lf 62128917192721) (lf 3227975) (lf 82814444134824463330082835)) (node (lf 123708011454609) (lf 69825498701915) (lf 3473789) (lf 123708011454609)) (node (lf 1450033) (lf 68726792478821) (lf 1450033) (lf 1450033)) (node (lf 106115691405495) (lf 8523833435) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 47832447000599) (lf 1531270608053633044) (lf 3473749) (lf 47832447000599)) (node (lf 774711505958748292) (lf 1585320401323032608) (lf 1572928) (lf 774711505958748292)) (node (lf 132504104607889) (lf 9298240007368016167116) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738356260897) (lf 139105067180221) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 13221568645) (lf 14362935495) (lf 3195139) (lf 13221568645)) (node (lf 1286173) (lf 1843353) (lf 3506533) (lf 1286173)) (node (lf 792726454291169416) (lf 13208400242012121219142) (lf 116561655005256) (lf 792726454291169416)) (node (lf 7010609527555859234970) (lf 1657386792661942320) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 95118293049477) (lf 7315497029) (lf 3522841) (lf 95118293049477)) (node (lf 53330676293661) (lf 139103053766869) (lf 3539313) (lf 53330676293661)) (node (lf 4228259887) (lf 1646761) (lf 4228259887) (lf 4228259887)) (node (lf 106115557073053) (lf 2056371) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 15944596496403) (lf 5839167571) (lf 3424585) (lf 15944596496403)) (node (lf 8265006124671490523280) (lf 69825364451415) (lf 3408255) (lf 8265006124671490523280)) (node (lf 62126769446957) (lf 68727060930637) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115691372719) (lf 16980599019) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1253401) (lf 990909030104334484) (lf 3408215) (lf 1253401)) (node (lf 56627600613411) (lf 1013431976714698912) (lf 1835104) (lf 56627600613411)) (node (lf 12550856883) (lf 69826572574827) (lf 12550856883) (lf 12550856883)) (node (lf 106115624304800) (lf 1139548160517701820) (lf 106115624304800) (lf 106115624304800)))) (node (node (node (lf 40133852209157) (lf 1477220814650114056) (lf 3350935) (lf 40133852209157)) (node (lf 8117414157133615890572) (lf 14967087323) (lf 3424615) (lf 8117414157133615890572)) (node (lf 1053937981860438178) (lf 15504007335) (lf 117661971955796) (lf 1053937981860438178)) (node (lf 9224227823600260169882) (lf 16175177905) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 1433759) (lf 15906480325) (lf 3522857) (lf 1433759)) (node (lf 106113677910173) (lf 139103322218653) (lf 3252619) (lf 106113677910173)) (node (lf 11879702695) (lf 16040960235) (lf 11879702695) (lf 11879702695)) (node (lf 864795044787617948) (lf 8523800663) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 46730922074117) (lf 5839151123) (lf 3195211) (lf 46730922074117)) (node (lf 8338730055520019054755) (lf 140202699612375) (lf 3539327) (lf 8338730055520019054755)) (node (lf 106114751783085) (lf 139104396091627) (lf 106114751783085) (lf 106114751783085)) (node (lf 140200686117023) (lf 17114816731) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1677910025) (lf 12618104419007622332438) (lf 3539287) (lf 1677910025)) (node (lf 100617059377319) (lf 7181492323) (lf 2064508) (lf 100617059377319)) (node (lf 93696104730988573316399126) (lf 69826438324327) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1613893) (lf 14093884496544902529086) (lf 1613893) (lf 1613893)))) (node (node (node (lf 92918464454789) (lf 1794253) (lf 3547567) (lf 92918464454789)) (node (lf 12819112095) (lf 68725718605909) (lf 3391851) (lf 12819112095)) (node (lf 90673421238059478307602444) (lf 1974503) (lf 131955757547606) (lf 90673421238059478307602444)) (node (lf 68723570860077) (lf 1007715) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10805715085) (lf 62127843418185) (lf 3522875) (lf 10805715085)) (node (lf 106113677893785) (lf 139103053652125) (lf 3375485) (lf 106113677893785)) (node (lf 16040452267) (lf 1941613) (lf 16040452267) (lf 16040452267)) (node (lf 69823350956091) (lf 2056315) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 117108525670533) (lf 46734814781461) (lf 3178833) (lf 117108525670533)) (node (lf 55528357437477) (lf 53332690051153) (lf 1376296) (lf 55528357437477)) (node (lf 106114751766673) (lf 139104396091565) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200551833775) (lf 1711436586065690684) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 10330320810210796666888) (lf 1761493) (lf 3473761) (lf 10330320810210796666888)) (node (lf 1035923583082487970) (lf 55531981545509) (lf 123157516910646) (lf 1035923583082487970)) (node (lf 104465887019158) (lf 140203773485287) (lf 104465887019158) (lf 104465887019158)) (node (lf 46734143692805) (lf 115457101795695841518534718) (lf 46734143692805) (lf 46734143692805))))))
set_option maxRecDepth 524288 in
private def p1570478 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10121c3c1fd05e20ee410485a90aae1184233853708560c3c1c38214882705bc2ba439d833207c21a9c25504ae14c21a3c06500c6104a12fc3c10546090410682c90aa5094e228839084a30dac18740e1876e0b241fa400185460f84262848b08ca12fc0fe858b0bd609441318353068e0e9c1ce825304be08742ef80e10001164e1aa85928bd707f418083a304c50946128829f0bd60f822a0c2c304e50fde0a483f70a820e3a2a9c55305c101c615183dd097e131426480eb08ca120403884f888db136c0d784e084d30a8c13483dc848f10ac23340b1848e02c42a740718546093c1db82c90b4a09d403882e2841b09041ee84c5098e13242278451090211b41c8838905c205240a98371041917ce151824107ba086c22784c48be3057c0fa45ef83a607ba2f6c33b03dd0c86274832109e509a6262846504d117ae262846504c510a61e181a10851163e1d1831288b30dec1ea840285eb116417a841084071224299820301c2163a2f4c19d09cd179e12882628bcb074c0bf45e385520d3c1ee45e181da0c42116c265045a099a2efc0db05ea097c20e43f78792070c1ba83f68973134c219830e859b0cfc1f4420d859a0832210c1bf0ab910360d885dc823f02b41528241097104761b883b507e900b601680d4804f047c08e80270222103421045dd83ea07bc0e8859c8b7b06f407685bc8bb713b42ecc28109dd175e10b83050bab122422645d3836a136a2e8c36106b208922e4c3c9037e12da2c9c0df060512e625c838e8b071204256457d80aa0a94132455d879212d2261c3f5096312c413944bd829a0d34120855c827704ec1c144bb83fa0c1225cc4ad09020b9a25bc3b70b0512d61da837107ed12ce22784a689570bc418944a983fa163a163c2c7059a1532250c3f107da0d5c1ae857c88eb06c42c4847507d9127e1a6859289330fb4241c3f108eb0f3c1e883650449105e00e846c841b105c106414f829e0e4222bc03302d1065e0b781dd032d09be11c823704dd055e0d2815702be072c01c808b031d11061de85c8800311040004447896e111a222c4bd08ad103e25e840e806312ec01840d3888a034a023c445008d10de22284368873111421c444f8972113a213c4c3084d108e26184228463130c118445d890611d2229c48308a5114625584a8886712ac24c442b895611421d4c4b50751109e25983a8866b128419a4423893e0cd2118c45d0461034e21980d2808f10ac0234031884600c220ac4270061000620a80008b9f05bc0bf417b82de05ea205c1dd0815173617883108b97074c0f945c9849e019c13a440b87b2102a207c40f0001158e0fe8216887f111421f44cd8082158a119c23300851076266841c8b8f0ebc203429985320a5c20345c581f2101c07b83af02f9170e16882cf0a99084e12f8262832b0b841098272831f06541d7818e8b8306940e681f084bf0e8c12f83048b7f093c13245bd80c2060a19dc1d1039e00e207cc409080e0ebc19d817d01f20e0a2ddc1df03c200e22dcc3e10742098a2dbc163007116d612782768b6709041c845b184aa0b1413945af898a0f722d6c06104ed11c6171841b883611c22d5c35d07d110d629b843488b70f0c15383e0843b116c10e4243848608622b0c18102fe05042b045a9849e07f413385690601169e17b82f90a61169615182648b4703b40c0459783fa165a2d0c3df0a87150c1c8459f84120c4a2cec15f02ae00e22cdc48d060115b605682e6891b15b4246442f86920f7a20fc41f085d10962128030826b0824178830e823304d408c459984820b9a22cc459043915562aa858a8b2f0bc41804595879a13e22c9c1fd06111646152858a8b1f0c141d182668b1b07f42ab458b83fa09a22c4c1b107e110b6241842c88db090410c425986060e7c1ef4193855e0962075c4cd08d903a60b781c703250016074800501d5161e05080410071096612c826e88ab059c0ad8038881b103422a821c87fb0dc4164839a819f0bc418140cb819600cc06743fb849e09d21cdc3fd07360fea2c2c4c508cb12e4232446386e20e2222bc4570439106620c846304cd072e0e481ca8b070b241fc458183ba05fa0bdc0f703b205ea2bfc3cf0afb0f44112457b857a06cc1f6457983de15de0ea81d70071153e15182e68927153c2494575838e05fa2b9c1e102fd15c61e683e8832f0f640cb456f87860f822b6c4ab098d03d607a8171030115ae0e984048397072c01c4569891a12ac233456781ee15960e781828ac704e42b0c09f007110c620f84308abf056401c455d87220c242adc4a50913130c244455986be0faa20dc41b08f9155e12782668aab0b9c2a2c54508c5122e25c848a8aa70fd42a8c4cb08f1153e26684a28a9b00c410e8425097a115a2a5c17d030202940364549857a0fb22a3c3cd07d512062418480898313042a2c4c308f5150e29c84a48a83132c25144978972125a29fc2a5015e0b8a265c4cd099514f624b84b909a114ee13a84b189a211a625c847088930cfc1f5442985560f8220ec4b10751105e22481298062105c214411b883a11a206ac12b0252035408d45398986130229bc4cd0925104e0008031081e12f421244118002104c208453589561232221c41f088506de0e981dd036d14ce26184628a63000410e8411096e1162297c3bd00ce09da296c18709b1) (ReplayFast.packedGroup 6 0x61c281400f86461364197800f079a13a427984ed05e20a0413f84ef09d609040fe801f043601ec03e8033067e165c0f484e6806709041e683e90536155200fc1fd048211342278533091211f4180833f07d20a6c2c5807905cd003e1e6832309b20cbc13884e909e60bc41dc8209003e0b0c019800f09de0a4c120826d07d20cfc014827904e601dc225844d0baa14dc24481fb04020c3c18980cf06da03441a9402989de0904161847301d610ac23c861f00fa185200fc32f09b20e14274832309e608241dc82f1079a101c20181df0b760dac1c1830f04420ce419b849509360fa41f5853308a6117403383b302e205cc004801f00ee16d42758287057a092c0db80cb02ba00a4021407780ee01cc30f83870482037627580a1850e13ba033c29b049a09ac13b84eb00e60992007c32f09b20e1413884e9064613cc10483b905e20f3419482c3006613bc120800f01da0c4c24d845308ba187c03b8278801f0f34033800e80670b0c10483b9050e0ba427583e9049e0cfc13980330b2d003e149800f05b5019e0f081ba801f087c11182af03260fb41f4820706d2048c071800f021d00ce22e848e802f0e1426c832f01f200cc0ea81d709ee0c8c1948297079a06cc0d880a109de138c27484f309b6090417883bb002e01cc03d805509d609fc27682090c3e112c0758537024d005e270834d09de02b427983bb05e20f341c281630b2e13ac13f84ed0412005c24d830f06d6100c16d821f04460abc1b483e8802f019c104834d077609041c2842d08a6117403f82150a5e09e400b81fb0586033c20180dd07060ccc1a9416387760bc4243848f01d614dc08d859109d609fc276820900ce049e187827902170dac30040a1850e0a0427584ed09d213cc26d8055070d00ce1c280f9065e00cc0ac81ed03e613dc1e681b3080e0bac0b1403387e600cc2ca84f680670e141918407080a0dac1c1822104460cdc27b8323052e0fa40d981b105d20b04277827f05b613b401980a1028e13a427984e309c2090417883bb04120d34249838c81f3074c20580f90a8e049c05b810b03e5102e0e980370ace102c1d78173080e09f403645478502151c01b8567081605cc036454783a603e417582d50b6e172a093c1d3024e058e01a803702b218da093c1d301f2049c085c163021600e40ddc0a70305049e0e980f903e6171c01c803f024e0ebc2f98624824f074c0f985c703da03e4191856b070608841118337067a0b6c13f827d058205fc0c183e902de042409381ba8983090426042ed89260e220f4c241091e122c24084a707220e240f4836b0c02185214bc3cd06460cb40b2854707da07d40f6823905da027c2bb85f50c120a5c11246098472088c19b82c1080609fc16d44c786920bc425f84c5098e14dc227848b08a20c4c10c8639072203b430445b98a6614e42dc44c1815a0a9c26082e689f714040c384fa832f01240cb440b81ee077c0be427b87b207740b7840b02fa05fc07b827b07060ce41d9458f8b1e09da051c19f09c1012602480a28c8303b42e6463f899e05ac21345f7884e133c070453b849e0ee416485f706e203b429d45f786e20edc2e685f7092e0184268817f037a0ff231ec47901d60fea31dc1d506fa101231cc349019d01ae0b9833b00d514b629684e680d701ac01c40a1807215dc0f980a1080d18de06481f28bef0b241b885cd0936125c22e84d10bee09d2035c06b02fd14b629684e28147028c03645f9855616fa261c54505c10d8e10483b7059217e41cf83a30985050609e814101ad0bd61b1854685e70bcc17a45fd8702075420240c1857e0d741f740b7818202dc01c4297852e0a642fe84028c6b163c139458786a610720b2c16302b205942bb81ef0b0e101c20483d506460e0a2a8c343058d0fe61fc855105c518ce0288057081d12ce1c884b3043518c626584b48c5f03ac2da45d58602175410a462d892a18ae29982628a7b0dc429e441b88360b82314c2cb058a1532128c2c304a101d603a82748c4f074c22a83950ad610242b9c3af014e15ca312c3af07aa0f5c0bf817d05b601b42048007063203fc19683828b8f027405085c68c2f030405b833b0c2d150e2a183e48c4717740f680c1067517ce13e817e84ab095416783b706e20824261437586ea0dbc2a64247848e086a134c34903fa09a403d85f28b430d242d044c189820f92310c01b048a187c259838e8a7b12d429e83148c3f082410c461d89020654131461b87ba1304170441b883609ca09ac3b706e204d22e3c5c702fd18662f781d3016e185e2ce81ec8c2b09041724613896a0e7c187453b82fa06040de80610a760e6a2a2c54504c5168e0b585a28c1b0f143064611849e09ca307c215061e14dc225455b84820bc41a581fb08c6156c180460d878e1532305c4cf09aa134c244845308a20c1410d838f0c13036400a8147021d181e139860587460c3a183c3a3060d17ee17885fa8c07124c1c746018586100a2ffc241071d124e249830e8bfb07541c145fb88de11cc244842b08660c1410b8105062517e6187849b092e117426882730bef0e8407045ed80aa02b415285548abf17d42f6833b016e157c0f645f58182058c0fa45df849e0994139853308dd16a618085758ad2098a2abc45d093511fe215847e84a30944201419d833a1392298c1410286)) (q (ReplayFast.packedGroup 6 0x5bc0c04203841209ca0f4c35107bd07860fe834904c6077e2c283dc83b307f412782c9041217ec13941d1824613ba088c523022214820c2c18509bd073e1db84ec830b139c0c284e2839313d40a884de838f14ac29481bb878212da0cac5070a16140428680a50a11063e1e683eb04720fb200dc01b0485054e02b8202826707240c7403d83fa00f2070c595055e0fa204dc1530c4100f606f84bc80630a8c1e083e1097e132c07080eb049e0edc1648273098a119413184c90902065425b813307f6026c17182e1007a1054223820b045200c422f8371049106de0d7861681d30ee40744187835e18620b4c3c704a905960d0845a82bb07842e341598c5611320a5c35b07d505261208214824f12341f1412389d2029427641118a22029428e40e981d614dc3028276819707f413340b3838e05bc0be407f80be016c004407d879e0d641f54079861a0cc2024c06100fd00b60e383d30091005e03c84f102920bc41da837100fa0c44076811102b2005c26f80e9048209fc27580cb03fa17b42ad84f70246136c09384e701661084272816f07a605740be801f037a00e425a839b00760e841e282c702960e3c252802d09120cfc2cb407d82920dc403c84f10222056400b84df01d2090424d853708a612042518463071e0d241a0834b09ee09fc27581fd0bda086c26d801900fa049c30a84e702960b1a0aec16f01ee07640be4149802e02c426f40e989da0294058c32309e501e600b80758652137a016c4a5095a14cc240857d05ce136c14d81ad07dd005e0c584e702b20074088802d002e13c41a4815d054e01d426d8147029a03a42704017805a062c2738159003a044418e84f30162005c03c816f09c902c60a98149016105761e08241041a0b2430d40e988da188a058c3c104820ed41b880a509da09fc27582a304be154c1a1834f058d01e6016818b09ce05641208111002e13940e3817d01da01d418e84f3076a0dc405285ff09da128c25284ad04fe14dc299848109d60c442a783a300f2169203ac18b09ce04440ac801709ca071c1e0824109e2032c1a485a109d60e440cc827f095a07bc276848101560b2430a401787820074120801709e60c74278834902ca16840de8199014606840f7861709b5005e00e8241076a0dc405285ff07ee13b425184a7095a09fc265844f090213ac00b821b03f202c42a8825e805b062c2738159003a04041208111070a13dc0c384f3063a13c403a83af077e0f3c2bf83d301d200b40be80ed01fa05741b283e703da07bc020816882bb00740c984db015a17b4275827f057213b42c482c909c20b9406f8485086e041a016c1bd039e074419d8165067e0d3427081b10b3a00b2074c147029a057427081cf067606c41b2802c80eb062c088815909ce13dc0c384f3063a13c400e824100de01d41b5836f02c603a40de81c709ca0f240b2814d09c206c420683ed07d6185c11c835b09b608942f682af09d5059612084b3072207f425184eb099609fc25b84ec81d30c742788163048208440ae84b303f603a40fe84ea81d3057418e84f102c60e442578437094609fc276820f076e0b2402484e5079203a41d8816b02e205cc18d800901da002c08382ff01b6161a0b1c33f069a058a074c17d02fe0c5c03083b3049a09ac13a83e908e60cfc1294049835205bc074804902fd01d60c584e702b2007412081650946129c25680eb0996113c240821b03fa13ac13f84ed076e0b2407082e5074201d20c3c10104220e1418683b506e2029419884ed04fe13ac0c383bf073e0f240b284e50946071c0b785370bc205f20c3c3710482061c1e8857f0ba2064c26d80ad054a047c173815d08f206f4318419383660afc1f8418786e2059425184cb096a06f40ae811f09b606cc1f683eb056617420aec147029a05740f6416584820e242ff833f029a058e1f5815d836213820acc11109d20a2414184eb09da0edc1278327064213c41b882f10a7605ac0b784e5079217da093c1b30abd044607c832f09d203e419184f3014a13b41b883b506520904037852d09e209fc27580cb03fa17b427b84db036617d408881bd039613942ae812385e2134c30584330c8104460f681ef02b202da07cc4e301a3062426f40cb878209a2052c37106c5019e02a859080870bc425d402985e2167a00fc181014a05f200bc3c107e9003e007832d09e9003e19484f1002e003c191838509b20cbc014828104fe007c02184e909de13941e1826909d5010e13d81dd02de17ca00fc34909f6007c02182a304d207f41cf83a10b5100a600b852d001e005c033828706920c8c26c832f09d213cc27784ed05e20ee41048241098e0bb41b580290bd213941ec81dd080900a617883b909de09041a4820905da0dac1ef83bf0742100c014854080cf0cbc27484d9001e13ac27683490646032c2794017801e0c8c26c832f002e0d240338287050213ac27684f309d2032e2cb83b9070e082424380730c5d019e00b84e900ce13ba03bc36d02220cd2033c349064601dc03384db033209041a481a709ca0f0c13483df09d609fc27684f3077208242634067869201dc26d85f50aee019a03dc1f503da075405b4077898206640d084e5039a019e0b281ec802f0ca4278400f865213c400b84f7001e14b2021c4ff030e141a019c1fd0482091c2c5401f89fa) (q (ReplayFast.packedGroup 6 0x9a209fc3d9032204fc202417b859209e2011c355004504ce1b6817a822b06ac05b8115026506ee10f822306d106e62b4858c825f0fd41cd812f0c1902361e983d1011906d61aa8258813b027403641ad88ee127430341a3802205ac27c419b8566089206ac0d5005600e20aac2a1053a09840aa41958896085a0c6c0550bf1062e01c85bb070210120c2c2c3021d04fe19e813f070505ae037800f02d50556179830481830a7c2f34073855e0892008c01100de03042778281050e055403984ea82f70bdc187405f80be025a0aac3f302aa09ea0bcc371061d00461f981e509b20a1414781cf002105ae0c584de82ab01cc1da84f302aa0c8c26f41558316136403983f3050a073a03bc34500ed02f61dd80bc829f0f342bd4139876a14f2084c3b90211038e1dc80e280bb0ed402e4077879601da057c3bd015d03ee0b880fa810306d4040410f8772043a014c3b9005104360d882f4819b093c2c68461041203ac2d6813880e704340c580cd09be0cb419784f509d20a04191832909da13cc2788209070e04d4039849b08ba16d209cc53705e212ac2d1841c82231064226410f849e080a086c4d9051e0332071c2090b6a155c18a40cd89de07941f980110183136400b818b09ea02d619684de804707f401183dc812b044c211408581c60302040c2bf06ca0fba008c01109f101761b885370996184a008c01109dd0086178802080230a2c275801109cd008e04084c48023008c008805c8103122c232830704c50176148828509c6070427b84ed010a13a2011c4eb0046025414282910a0a0cb419181948047008c04082850522136c27684e9019a06b402e84d509a611742288213041213cc18e831f09e213d41a68241029d02060408023854a023c1428291004613b427484f3049e02d418e847b057613c2040c10d012a0704142829109b613b42748081077e12dc26a845d04260824058408181820c8c040410d8022138a084c2090c6903de25f83e081eb07f40ac821481c70b1c25040cd836a1382060c0c107da0fac1598357044902f607985cc816b0b2429f40af81e600a2052c557062502560088184810f0a6c2f5408585920a8c15881ba8107119c1cf820c8103004c279405d89ca1724276405985e2164a008c4f9002213ba010c4330751004616b81e70022020407a84e709e60a2c14882850046017402c800880230a4414282d703ce00840f38011010613ca008c1e709e60044145829105ae079c04280870a1e02941968518810f0b240308291050a0fec2398469086613442e484e502de021c0be80ed06520cb408882f10a760c4c1048512810f018416483fb08d213442e484e508de12241488285037a0ff425b839f077e0ca41968111038e144c0fe8301035a1122042c291050a0cb40cd401185220a1416b81e700220086282832d0329004616b81e7002213cc010808385160a44142802389da13a427584db059202ba010c173030203dc05e810d0109004e09184f480230b5c07a81e700120084279801105ae0214009802302fe05ac27283c905160ca427882f1006217242678427049e13aa018c28509d9008e04f80cd03c5004e16b8085002203d40f3816f040e05fc2b084cd007e008c004828b05220a14084801306520cb4102821f0442096c17d83b307a6066c0e880310a31008e004819905160a4408480130652081411a82370256082c0d1401183ce13cc16b80f500220084004401185ae03d40bd815509ca008c148828503ce02140558083016a05ac1d7825f03c605e409c8329065a043c088800905e203640df83c901c600440cd82c90b920fe426b84cf053610fc244818d010e025410781b882230444292419b83a2147a0aac00903360084171815501c603dc087417b804605ec2e781db007102f601180bc85c7008402e8023010a02f605a80388047008c05e808484bf097c0c142d985e207f42ba8304815f082405782a508e2084a16bc4ef03ce13e427984df050a0a4414584ed09d2048c27582c9049e082427a8273064a13ac27882cd83fa17ea163c2b3057e0f3c1124213859218420d1c4f7034613820cdc4e5033613820f5c1fd091214cc109858a833b067427b40318592093c01884dd0a2a149c05782a503fa151417141e786460a14148828b03ce13bc27384f909da13ac26d82c9049e02bc15282e308f2121407584cb08860fec2e4806109ca05bc0bf81bd03760b1c18f8199039207aa0f3c28b0522079c0cc84ef09f2137c27684e909d600c427b81b5063e138427a831d007a13c20f3c4f909de0a2c14884e709da13a427582c9049e0b1c01882a3033a0ac40b781bb037a079c0bf82e300c218f2163c4eb09d2137c27b831f09ea0c7412084f103fa00f426184e10536126215dc1fd0c550ac612784cf09aa14cc22e861c8107020c05e8560852f0ac415d822484f7146c1db851681f7001c07d41cf839e13e213ac2d908110396072830a802b0054026808484db031405c803884d70f5c16b840284d3113410a4267854616ba132c36b02a1033601a80cc82a305442ff425f81ee00e212ac3d506fe15aa129c16f0b0103ee07d854a849b074c203827d02fe060c0b8853101fd06de0db85dc84970e4c2b542498b2a152211cc29b0471091e037800e84730cfc2b8420f859a0c0a106c5350601082e1e983ee840f) (ReplayFast.packedGroup 6 0x139c103832509e20cac27482f1004202a426c804909d60cb4050827f09be13b40c483b90412138c31381f303da057407e836b06fa0c3c05b849509b6122429c805909c206940b284e4809302a426c8021065613a400084e7040e0c9427880b509da176419682a309be03440f981ed0092066401a80370c7603241df808f024e11b2068c455072a09d2024c4df03e6034405b84e309b609341d78048816b02d412e80a9065609c413d84e90002139c103820907720c9427881fd09b206242fd84e3021e044416181bf017502a6192832b09d2081c278828b050a048427584ed054607f412783b904120b64131832d08c2119c26f8537085604142554021864a0cac274800109ce081c27881d3039a138c27283c302da02a426c828503c613b401080b48153000427381d309c60cb40684001865613a405a800102d61362000c32509e2032c145812101520f6c27583bf07b206740004091850a0242065c0b509ee0f34054832509e102a6090829105160a1427484eb09da081c12781fd05e208241dc80f6800b13dc1e6824709be001427581a309ce074427080df040e025e021848f0236019c26d81b30109001627b83cd02d6139c04b8005057216aa04bc3cd07e603840c4824b09c50016112827f0009013602684e7024202460d184d8809b13dc09085d90142136427684eb049e07f4026829b02ae09a40b7826309b615fc112846700aa058c0a58535070e0c2427080b101be137a026c0a109d61764276824f0242136427b804d01960e1c23380b10a6a137c12f847509c10136026805509b606cc061809707da0fc411d857e802f005c27c407f802e13d2010c3bb0041016e12781fd04c604540f0402387820a8c06f802280930074056805500ce03e423585e5083e0122020c20905e207f40958090800b0dec0548458800713ac0028289014214040d98002800b13ac27381b301420844001c0410492001402d807f04fe004c0014041857a1282002c2bd07e207042bd4003857a15ec1f883cf07a208941ae823b075e0eac00181ab016200140a08119051a035c09b8040828307d40f68141016d062e201840503ae09e20afc2a70ad902a620280a904f1050e06181f48007000c1f64033854a015401940f7859a043c161840306d6183c18782df0c5901a610482a3032207fc0fc806901ed04f60e9840708120ebc1ea820b028605f2082c1050ac501a61de80eb0a6e09642d8831300d2169a095c2390ba904960cb825281fb074c2b5840907ae09e207ac20906e20ffc26a84d308ba10cc13983a302f10176104805d0329014e02985a681cf08bc1158214818f06cc26d40b984da02e4107823703aa0f5c0738408813f06640fa81ef0aee07340af80a309c90246127820901e9005610484bf098a03ac22784650b6a187c2df8061002900e60c58039075e03f40be405d86e214dc074805d0b7a0c5201fc1f50256049401f809f012102ee05d80c7007103fe0c1817101fd047e0d781b68223189c2e540e7850a09e2048c13d0071013e0d281b903da031c0e54007809e0242001c329050e13ac2ca801109ce000c19282350b1216542bf84f5064e05bc1028013050a005c26c40038b2a004411a811101b20f441e783af0006089419384e709c2137c0c984db09d20c9410284f5029a001c26c828500260482003c371076a01bc00e818909c6001c08f85d8800f13b42a5820901da0c5421a81068007000c00380e6846b0f441e7836104490446194859500220a1c1e883cf075613ac2e8822509ce137c0c9830b064a0c9c10284db03ee08d427a84e90b120dc4270814d0222004c08f828509b1044609085d909b213b400e8055049e08240888216851b00dc22b4287850e08442ca8325040a028413f8012850f0c9c27440cd877203320edc3b903b506b61dc81ac84070ee4101417b876e05ea0bcc3b502f1032616e80c885030b74160427b85ba0a4a13cc2dd05b509be17784ee818f031c27740bb817613ba134c2ad09dd098617584ee84270b5427741dd85a613ba0b7c2b509dd055e15b84ee827f0ba42774121851e13ba061c0c309dd024e14684ee811b084c0be4041811a00e40208092815f0694057411588ce0e7c29a81e4815f05bc0ee813e8117055c2ce812101160452010c24f004202ba0efc2ab03be063212fc0df093d096e1ac85708487166423f841683b70f240e1837903b5006600c824284b303ac29b858e837f0df40ea840881070a8c0fe834901060e841d181be82770c3409d413f861a04fa0c5c18b09e503ee07d84f2849b0c34126425584aa13ca11bc5fd09e503f607e84f284270c64279420f870213ca106c37f09e503fe18680fe84170c341c14207863e13ca102c31d09e5020e0fe82a303c2020c13141eb8266170a0cfc3c3033d07a61e681d3080d052e0d8814a83cf0a8c2b7412f86ea04bc1c541b983ea07bc0af81ca83570f4c0d483ec833f067c0f4405f8372127a017c02f00bd04560d58115012506d629c848901be06d20f2c3490601049e093805883b7076c1ff83a30961078e14584ea824f0d540934109887610f4219845d0211076e25c83fe83a306c42ac400d801a011420841c7879a0fb20d0c4f70342136a0e0c3ad07a20f3c137822482ab0dcc078831482a7054c244853303d612a40288154837f166c1ee41918b72)))) (q (q (ReplayFast.packedGroup 6 0xb240e7832106560bc427a853b0c7e0472002c4e9050613b414484eb004e1364049800109f20f040388349065613d2000c00509b2009c00a84e7000213d400680910516048427684eb049e0814278808303fa13dc05884df007a13841e682410036098c261846705861144132840280370a6c15285d307d9003600084f5000a1364013801509ce0244145812109da13ac120801b049e08241dc83cd00560ca426f81c9004203ac29b802f021e16c413b815502660be416182cb080e100c0a2836b0416054404d825b094a129c2a68415053614cc22780e703f208c4006822c805713ac02084f080430f342518021047216ca013c29109d1006e00284d903c6000427a84f7002a139c00284d9010613c419484df0392006c0184021848211e425182e10216054200dc4f7054613d4120824f04120ee420d82c30036101c201814506d6082c0a8809b0c060ccc25184a5073e14dc29c81550bc618a200dc3b90482093c27b82a30412106c16282cb07b20f541eb84e5033a08940f38543044e12fc26283430a6e113c22281550036109200ac00509b2000427a828b09d600841948291040a137c14284e9024213b4120824f04120ee400a83bf07b20f3427284f70546106c161813d09c603cc03481a1017e027a00ac00509b20084102828509da0ee414884e904120a2c275824f000213d40908241004e13dc151841b0586101c2bb81cd018a139404f801503cd009e00284d90042081414284ed07720a4427482090242000427a832909be0a2c275810d001e138401381f903fe00cc01a8039041600dc0ea802b080e136c16182790bbe0a540294039874a13b41dc82090ad61014201818b09c606f4161829501e604242ef85a7008a05da01ac4f5029a0ee4104802f0896128c00d80350ad6100c27182c301e60294087403587720824120836b04160e34187812d068a126c314845d021d00ce110822300fa096c0d98280805f0ee410480eb0a6e094408740278412093c0ac81488043001426c828b09d6000427a84f102420a4414284e909da020c0fe8241049e13dc1e68041017202c426f800f04c6119c29a825f09c206c42f88578801f0a6c15280c707d90016002800109ea008405080930bb213ac27484ed001e138c0138205027a0b0c130813f0426077408785cb0bde11bc2ce85330a72138401784f70ba215c2017c18d09b6069c0cf84e4804f001400784e303a600842ec84ed012613a405084eb000213d4278804d004a11bc226802f09be00742b18209004e102420383af0119009e002800f09c601bc01085d9012613a4276800109ea028427584f1009a009422681d308de00bc26f801d0ac6082407d825503fa086c11f82450692098410985cb013e00e40a3859d006a138408b825f01be017c0928491091e015c02a84e50872046c0608026805f02c40c285c4801f01bc0ba800f01f100960fe824f0a6612242c682630182079402b805105520bca010c02500420c82015c1b3038e063c14c8224804300942748283065e00140378001004203e40e9813d080200ac13c8223041614c42b2817d009601b2015c1d3006e029c07f85e48043137c002800100410096002800109ea01240a3802509e20ca426f814d0056136c236807a8057000427a802509e20014024832909be0534270810d09ee0904056815f054e11ec1218539040a0824276827f09d610a427280af01f100960248147000a000427a8241042201bc17e80790162137c00e814d09c2021c1b5820f041a00cc275802509b600ac27b83cd03620fb40c7807280570d240af8583071100960a781af052e02dc0f8802f0b8215dc0eb802501aa00ac119836680671384041803309ee136c23683cd0102066c1f64087800213d4024800500f202c426f814d09c20074043827f04d613ac041803309ee136c1e6814b01020892043c049000a02c40a3808701f101e600082fd0422091c03c40878b96057407e404980de012400784de8093000427a8241003a01242788087094e022c227861f043613b40fe827f09d5021e02484f1003a000427a80050482028c27b83cd02c6023c275803303fa136c10d81b3089a0fb42998489010d023e13f808e81470d242d9408f87e60f340b1838d06d6062c10f8223055e03841b481b1038d022e02484f1003a000427a8101000a090425784a7086e113c10d81fd09d609fc047808b09ee028c15782b90316083411240a3803a04042b881c7036213840dd80df020e03e407681d303d2060c0538278811700140808049094a14e400084f5048213c40478237095a12041a4815f09b602dc051842f07ca06d41e1829b09c2139404585c08147027c002408f89e2001400084f504820efc1ec83cd09ca13dc2d081a10146061c07c4049840a000427a8049094e113c20b84ad0902129429c800504820824276827f09d6023c05484f70546153c17080ab058602d420383bf07aa0f8409d839c816b04040e980f8815313d4253844f082e082427683cd0202062412684e28093000427a8049011e0dac2ff408f840a0014037821104f6040400080f90ad604f41d7827d0bc90126002800109ea09fc2ff836b040a00860c484e30ad603f42b9813c800b05ac2734001864a13c400084e7065613a401084f701960f3419684d90c76137c00280bb0312044427140218002) (q (ReplayFast.packedGroup 5 0x974104801d001a13c417883b508ee11bc2398431091210ac2198019042e00a4187820103f603b4077813106ee02cc272801302c2059c22a815b072e138419d806b0132007c02c8183013a10942a683af09ee000c0f7840f07d2136c0cc8089053602b40034013800213e4002800f09b2002427a832d09be00342788473086600a41da820905e20c3c1b5801d0856086411e846f09120e6419f8103019d003e00484f5065a137c00084f9076a0034278800502420a1414584ed03b213aa006c009064a13d2004c009040a001400084f90022139c00680090162137c2788121009a13641e08349003a176405084ed039e13ac02d81df03fa009414d82a9053e136c237844d094a133c061821b047a091413782c307f601940974009801a001400084f9001e136400484f1009a176405084ed09d604d401284948013003406e8075000213e400b801b09da0b44002800f09b2005427b816904120f041b883b50022139c00e81890026026c271806100ba104c00581f703f207fc2728139062a125424b8008803700342ec4017802a13dc00084f907820014006811d09aa117408785da802b003c26c8005000213e41b883b5001a004427385d909da0824127832909be00740c484e3005a13941e48015040606b407a81db08e6071421584330c3e085c18a8179026608a412281ff01de002c1d2854d084a103c3198089008d0056002800f09b200342ec84ed0652137c0c484e3000213e400884e7005a139400e820906e20ed416782d10026002c18a8495093610cc229861f042e08a412281f703fe125c00484d30ab9002600784d900c6169c030800109f20f241b881bd038605fc2a68015076205cc0b88077067e002407284e0802b153404a83468017018407680ef01e206040c1817302e20cec004803b00160d1a009c01d04120dc41da80e90b6a038c225847301e2187c10b8433045209140f5400f824200361c280050422000427c800d09b2003c1428012801f003c00684d9000a081414584f1010613aa007c00109f20044273800d09b20014120821109ee0a142768123059202c4102828b09be13c427581fd007a093c27084c303620a6c241800e801b000400b400589d2001419384f0800b13a41418027000213e400884e7000a13dc00683c909ca005401684e2802b000427c801109ce001427b800d079213940d484e9051213ac049828309da093c164802709b2110423785330afa005426d400d800a13dc274828909d60a0c276824f0126000427c82c9004e136400884e7001a138c220846f0a6615f426d81b3002b021403f400d800213e4274828909d60a0c276824f0126) (ReplayFast.packedGroup 3 0x136400484f5065a137c00684f1000a000427c801109ce008c06f809709ed002e002800d09e2000c276800909ea09fc27581fd065a137c00784d9003a000427c801109ce001c226821b047a05841cc833f06be165c27b848b0782099a003c5330912054c033859701b2037c19f84e108da058401f81ec8007003c26c8005001213d419684df003a003427882f1000213e41da801109ce0b240c4820909c6000c10185b102f60e9c12b806100ca002c209802909ca127424d81db08a6006410b8129084a08040fd821d081e044c06d80d28007003c002821104e2002427a800109f2004427384d9065a137c0c484e304f6))) (q (ReplayFast.packedGroup 2 0x137c00684f1000e01542ec804f09da13940c483c9019a138a003c00909ea000427c801109ce13840b0800309b611b40a14003800613b400784d9001213d419684df001a13c41788005000213e41da801109ce09fc2758007092a004c270800b06d602f418884e3023e136c033810308ce14d40214013801e) (q (ReplayFast.packedGroup 1 0x2002c005001a13c40fe800f09b2000c00484f5065a137c00e82f10bae08242ed4001801213d400084f90022139c2708161001e13640028003065a) (ReplayFast.packedGroup 0 0x1213d4103800301ba002427a832d09be0034278800501be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570478 : (runProg 5 (evenMask 217) (s1570478,get4 s1570478 0) p1570478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h58 h64 h90 h122 h123 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s1570478 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1728,Z3251,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u108 Z576 108),(R u124 (R u108 Z2255 108) 124),Z3762,(R u108 Z576 108)⟩,⟨Z970,(R (R Z2562 u52 52) u58 58),Z4067,Z970⟩,⟨(R (R Z1391 u92 92) u123 123),Z2850,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z181,(R u101 Z1892 101),Z3372,Z181⟩,⟨(R u71 Z740 71),Z2340,Z3805,(R u71 Z740 71)⟩,⟨Z1105,(R u124 (R u116 Z2681 116) 124),Z4147,Z1105⟩,⟨Z1510,(R u57 Z2924 57),Z1510,Z1510⟩⟩,⟨⟨(R u71 Z368 71),Z2028,Z3613,(R u71 Z368 71)⟩,⟨Z798,Z2377,Z3874,Z798⟩,⟨(R u71 Z1172 71),Z2754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1560,(R u57 Z3106 57),Z1560,Z1560⟩⟩,⟨⟨Z493,Z2135,Z3707,Z493⟩,⟨Z880,(R (R Z2456 u44 44) u64 64),(R (R Z3999 u26 26) u90 90),Z880⟩,⟨Z1223,Z2796,Z1223,Z1223⟩,⟨Z1598,(R (R Z3181 u58 58) u64 64),Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1773,(R (R Z3262 u123 123) u128 128),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z618,(R u124 (R u108 Z2263 108) 124),Z3776,Z618⟩,⟨(R u116 Z1000 116),(R (R Z2567 u52 52) u58 58),Z4074,(R u116 Z1000 116)⟩,⟨(R u28 Z1402 28),(R (R Z2880 u52 52) u64 64),(R u28 Z1402 28),(R u28 Z1402 28)⟩⟩,⟨⟨Z285,(R u37 Z1906 37),Z3390,Z285⟩,⟨(R u71 Z751 71),Z2346,Z3829,(R u71 Z751 71)⟩,⟨Z1126,(R u124 (R u116 Z2688 116) 124),Z4163,Z1126⟩,⟨Z1530,(R (R u57 Z2929 57) u58 58),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z424 65),(R Z2034 u39 39),Z3651,(R u65 Z424 65)⟩,⟨Z806,Z2388,Z3878,Z806⟩,⟨Z1189,Z2764,Z1189,Z1189⟩,⟨Z1581,(R u57 Z3118 57),Z1581,Z1581⟩⟩,⟨⟨Z509,(R (R Z2143 u44 44) u58 58),Z3713,Z509⟩,⟨(R Z912 u90 90),(R u108 Z2462 108),(R (R Z4022 u26 26) u90 90),(R Z912 u90 90)⟩,⟨Z1231,Z2802,Z1231,Z1231⟩,⟨(R u28 Z1623 28),(R (R Z3205 u122 122) u128 128),(R u28 Z1623 28),(R u28 Z1623 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1818,Z3321,(R u65 Z67 65)⟩,⟨Z675,(R u124 (R u108 Z2269 108) 124),Z3783,Z675⟩,⟨Z1032,(R Z2616 u52 52),Z4108,Z1032⟩,⟨Z1495,(R (R Z2885 u52 52) u64 64),Z1495,Z1495⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1931,Z3458,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z776,Z2362,Z3833,Z776⟩,⟨(R u7 Z1148 7),(R u116 Z2696 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1541,(R u121 Z2943 121),Z1541,Z1541⟩⟩,⟨⟨Z444,(R u57 Z2070 57),Z3656,Z444⟩,⟨(R u1 Z814 1),Z2401,Z3883,(R u1 Z814 1)⟩,⟨Z1200,Z2768,Z1200,Z1200⟩,⟨Z1585,(R u121 Z3137 121),Z1585,Z1585⟩⟩,⟨⟨Z547,Z2170,Z3719,Z547⟩,⟨Z924,(R u57 Z2490 57),(R (R Z4028 u26 26) u90 90),Z924⟩,⟨(R u121 Z1276 121),Z2811,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1656 u128 128),(R (R Z3210 u122 122) u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1843 u44 44) u52 52),Z3331,Z159⟩,⟨Z705,(R u101 Z2310 101),Z3789,Z705⟩,⟨(R Z1073 u69 69),(R u116 Z2627 116),Z4136,(R Z1073 u69 69)⟩,⟨Z1500,(R Z2909 u128 128),Z1500,Z1500⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1939 101),Z3534,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z790,Z2372,Z3861,Z790⟩,⟨(R u71 Z1163 71),(R u101 Z2738 101),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1548 u90 90),(R u57 Z3013 57),(R Z1548 u90 90),(R Z1548 u90 90)⟩⟩,⟨⟨Z467,(R u121 Z2096 121),Z3665,Z467⟩,⟨Z864,Z2427,(R (R Z3942 u26 26) u90 90),Z864⟩,⟨Z1213,Z2784,Z1213,Z1213⟩,⟨Z1590,(R u121 Z3144 121),Z1590,Z1590⟩⟩,⟨⟨(R u28 Z558 28),(R Z2195 u44 44),Z3758,(R u28 Z558 28)⟩,⟨Z952,(R u57 Z2503 57),(R (R Z4033 u26 26) u90 90),Z952⟩,⟨Z1378,Z2824,Z1378,Z1378⟩,⟨Z1723,(R Z3234 u64 64),Z1723,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1732,(R (R Z3258 u123 123) u128 128),(R u65 Z21 65)⟩,⟨(R u108 Z579 108),(R u124 (R u108 Z2257 108) 124),Z3763,(R u108 Z579 108)⟩,⟨(R u28 Z972 28),(R (R Z2563 u52 52) u58 58),Z4070,(R u28 Z972 28)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z2855 u103 103),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z184,(R u101 Z1901 101),Z3382,Z184⟩,⟨(R u71 Z742 71),Z2341,Z3826,(R u71 Z742 71)⟩,⟨Z1117,(R u124 (R u116 Z2682 116) 124),Z4153,Z1117⟩,⟨Z1515,(R u57 Z2926 57),Z1515,Z1515⟩⟩,⟨⟨Z386,Z2029,Z3619,Z386⟩,⟨Z800,Z2382,Z3875,Z800⟩,⟨(R u71 Z1174 71),Z2755,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1568,(R u57 Z3112 57),Z1568,Z1568⟩⟩,⟨⟨Z497,(R (R Z2138 u44 44) u58 58),Z3708,Z497⟩,⟨Z902,(R (R Z2458 u44 44) u64 64),(R (R Z4017 u26 26) u90 90),Z902⟩,⟨Z1225,Z2797,Z1225,Z1225⟩,⟨Z1603,(R Z3183 u58 58),Z1603,Z1603⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z3263 u123 123),Z35⟩,⟨Z628,(R u124 (R u108 Z2265 108) 124),Z3778,Z628⟩,⟨(R u116 Z1003 116),(R Z2592 u122 122),Z4075,(R u116 Z1003 116)⟩,⟨(R u28 Z1411 28),(R (R Z2881 u52 52) u64 64),(R u28 Z1411 28),(R u28 Z1411 28)⟩⟩,⟨⟨Z287,(R u37 Z1908 37),Z3410,Z287⟩,⟨Z758,Z2348,Z3830,Z758⟩,⟨Z1128,(R u124 (R u116 Z2690 116) 124),Z4164,Z1128⟩,⟨Z1534,(R u121 Z2939 121),Z1534,Z1534⟩⟩,⟨⟨(R u65 Z427 65),(R Z2058 u103 103),Z3652,(R u65 Z427 65)⟩,⟨Z807,Z2389,Z3880,Z807⟩,⟨Z1191,Z2765,Z1191,Z1191⟩,⟨Z1582,(R u57 Z3123 57),Z1582,Z1582⟩⟩,⟨⟨Z531,(R u108 Z2144 108),Z3715,Z531⟩,⟨(R Z916 u90 90),(R u108 Z2468 108),(R (R Z4025 u26 26) u90 90),(R Z916 u90 90)⟩,⟨Z1235,Z2806,Z1235,Z1235⟩,⟨(R Z1630 u64 64),(R (R Z3206 u122 122) u128 128),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z1819,Z3322,Z87⟩,⟨Z702,(R u108 Z2271 108),Z3784,Z702⟩,⟨Z1041,(R Z2618 u52 52),Z4110,Z1041⟩,⟨Z1496,(R u116 Z2886 116),Z1496,Z1496⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1934 101),Z3486,(R u71 Z320 71)⟩,⟨Z777,Z2365,Z3835,Z777⟩,⟨(R u7 Z1149 7),Z2700,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1542,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1542,Z1542⟩⟩,⟨⟨Z447,(R u57 Z2074 57),Z3658,Z447⟩,⟨Z833,Z2411,Z3884,Z833⟩,⟨Z1201,Z2770,Z1201,Z1201⟩,⟨Z1586,(R u121 Z3138 121),Z1586,Z1586⟩⟩,⟨⟨(R u28 Z549 28),(R Z2191 u44 44),Z3721,(R u28 Z549 28)⟩,⟨Z926,(R u57 Z2493 57),(R (R Z4029 u26 26) u90 90),Z926⟩,⟨(R u121 Z1277 121),Z2813,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1657 u92 92) u128 128),Z3211,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z1844 u44 44) u52 52),Z3333,Z160⟩,⟨(R u7 Z722 7),Z2329,Z3791,(R u7 Z722 7)⟩,⟨(R Z1075 u69 69),(R Z2646 u123 123),Z4139,(R Z1075 u69 69)⟩,⟨Z1502,(R u57 Z2919 57),Z1502,Z1502⟩⟩,⟨⟨Z334,(R u101 Z1941 101),Z3577,Z334⟩,⟨Z794,Z2373,Z3866,Z794⟩,⟨(R u71 Z1165 71),(R u101 Z2740 101),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1551 u90 90),(R u57 Z3014 57),(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨Z473,(R Z2112 u97 97),Z3670,Z473⟩,⟨Z868,(R Z2430 u103 103),(R (R Z3962 u26 26) u90 90),Z868⟩,⟨Z1217,Z2788,Z1217,Z1217⟩,⟨Z1591,Z3158,Z1591,Z1591⟩⟩,⟨⟨(R u28 Z560 28),(R u108 Z2200 108),Z3759,(R u28 Z560 28)⟩,⟨Z958,(R Z2537 u97 97),Z4038,Z958⟩,⟨(R Z1388 u92 92),Z2834,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1724,(R Z3235 u64 64),Z1724,Z1724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1759 u97 97),(R (R Z3259 u123 123) u128 128),(R u65 Z22 65)⟩,⟨(R Z593 u92 92),(R u124 (R u108 Z2259 108) 124),Z3764,(R Z593 u92 92)⟩,⟨Z973,(R (R Z2565 u52 52) u58 58),Z4071,Z973⟩,⟨(R u28 Z1399 28),Z2859,(R u28 Z1399 28),(R u28 Z1399 28)⟩⟩,⟨⟨(R Z191 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3384,(R Z191 u67 67)⟩,⟨(R u71 Z748 71),Z2342,Z3827,(R u71 Z748 71)⟩,⟨Z1124,(R u124 (R u116 Z2684 116) 124),Z4154,Z1124⟩,⟨Z1528,(R u57 Z2927 57),Z1528,Z1528⟩⟩,⟨⟨(R u1 Z389 1),Z2030,Z3620,(R u1 Z389 1)⟩,⟨Z801,Z2383,Z3876,Z801⟩,⟨(R u71 Z1175 71),Z2757,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1569,(R u57 Z3116 57),Z1569,Z1569⟩⟩,⟨⟨Z500,(R (R Z2140 u44 44) u58 58),Z3710,Z500⟩,⟨Z909,(R (R Z2460 u44 44) u64 64),(R (R Z4018 u26 26) u90 90),Z909⟩,⟨Z1226,Z2799,Z1226,Z1226⟩,⟨Z1606,(R (R Z3184 u58 58) u64 64),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3318,(R u1 Z40 1)⟩,⟨(R Z651 u69 69),(R u124 (R u108 Z2266 108) 124),Z3780,(R Z651 u69 69)⟩,⟨(R u116 Z1006 116),Z2594,Z4078,(R u116 Z1006 116)⟩,⟨Z1470,(R Z2882 u52 52),Z1470,Z1470⟩⟩,⟨⟨Z289,(R u37 Z1910 37),Z3437,Z289⟩,⟨Z771,Z2358,Z3831,Z771⟩,⟨Z1129,(R u124 (R u116 Z2691 116) 124),Z1129,Z1129⟩,⟨Z1536,(R u121 Z2940 121),Z1536,Z1536⟩⟩,⟨⟨Z440,Z2064,Z3653,Z440⟩,⟨Z808,Z2392,Z3881,Z808⟩,⟨Z1195,Z2766,Z1195,Z1195⟩,⟨Z1583,(R u121 Z3132 121),Z1583,Z1583⟩⟩,⟨⟨(R Z541 u67 67),(R u108 Z2156 108),Z3716,(R Z541 u67 67)⟩,⟨Z917,(R u108 Z2474 108),(R (R Z4026 u26 26) u90 90),Z917⟩,⟨(R u57 Z1248 57),Z2807,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1839 u44 44) u52 52),Z3327,Z141⟩,⟨Z703,Z2276,Z3786,Z703⟩,⟨Z1051,(R Z2619 u52 52),Z4112,Z1051⟩,⟨Z1497,(R u116 Z2892 116),Z1497,Z1497⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1936 101),Z3508,(R u71 Z321 71)⟩,⟨Z785,Z2369,Z3839,Z785⟩,⟨(R u71 Z1158 71),Z2722,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1546,(R u57 Z3010 57),Z1546,Z1546⟩⟩,⟨⟨Z453,(R u57 Z2076 57),Z3661,Z453⟩,⟨(R u65 Z843 65),Z2418,Z3885,(R u65 Z843 65)⟩,⟨Z1209,Z2771,Z1209,Z1209⟩,⟨Z1588,(R u121 Z3142 121),Z1588,Z1588⟩⟩,⟨⟨(R u28 Z552 28),(R Z2193 u44 44),Z3722,(R u28 Z552 28)⟩,⟨Z945,(R u57 Z2497 57),(R (R Z4030 u26 26) u90 90),Z945⟩,⟨Z1341,Z2815,Z1341,Z1341⟩,⟨(R (R Z1658 u92 92) u128 128),(R Z3232 u64 64),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z161,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3337,Z161⟩,⟨(R u71 Z736 71),Z2330,Z3792,(R u71 Z736 71)⟩,⟨Z1098,(R u124 (R u116 Z2675 116) 124),Z4141,Z1098⟩,⟨Z1504,(R u57 Z2921 57),Z1504,Z1504⟩⟩,⟨⟨(R u7 Z343 7),Z2011,Z3578,(R u7 Z343 7)⟩,⟨Z795,Z2374,Z3868,Z795⟩,⟨(R u71 Z1169 71),(R u101 Z2742 101),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1553,(R u57 Z3015 57),Z1553,Z1553⟩⟩,⟨⟨Z477,Z2117,Z3672,Z477⟩,⟨Z871,Z2435,Z3978,Z871⟩,⟨Z1220,Z2793,Z1220,Z1220⟩,⟨Z1592,(R (R Z3179 u58 58) u64 64),Z1592,Z1592⟩⟩,⟨⟨(R u28 Z563 28),(R u108 Z2203 108),Z3760,(R u28 Z563 28)⟩,⟨Z961,Z2541,Z4041,Z961⟩,⟨(R (R Z1389 u92 92) u123 123),Z2841,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z1726,(R Z3236 u64 64),Z1726,Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1761 u97 97),(R (R Z3260 u123 123) u128 128),(R u65 Z31 65)⟩,⟨Z599,(R u124 (R u108 Z2261 108) 124),Z3775,Z599⟩,⟨(R Z993 u52 52),(R Z2566 u58 58),Z4072,(R Z993 u52 52)⟩,⟨(R u28 Z1400 28),Z2862,(R u28 Z1400 28),(R u28 Z1400 28)⟩⟩,⟨⟨(R Z269 u5 5),Z1905,Z3385,(R Z269 u5 5)⟩,⟨(R u71 Z749 71),Z2345,Z3828,(R u71 Z749 71)⟩,⟨Z1125,(R u124 (R u116 Z2687 116) 124),Z4156,Z1125⟩,⟨Z1529,(R u57 Z2928 57),Z1529,Z1529⟩⟩,⟨⟨Z410,Z2031,Z3645,Z410⟩,⟨Z804,Z2385,Z3877,Z804⟩,⟨Z1182,Z2758,Z1182,Z1182⟩,⟨Z1580,(R u57 Z3117 57),Z1580,Z1580⟩⟩,⟨⟨Z503,(R (R Z2141 u44 44) u58 58),Z3712,Z503⟩,⟨(R Z911 u90 90),(R (R Z2461 u44 44) u64 64),(R (R Z4019 u26 26) u90 90),(R Z911 u90 90)⟩,⟨Z1228,Z2800,Z1228,Z1228⟩,⟨Z1609,Z3193,Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3319,(R u65 Z65 65)⟩,⟨Z652,(R u124 (R u108 Z2268 108) 124),Z3782,Z652⟩,⟨(R Z1017 u92 92),(R Z2615 u52 52),Z4105,(R Z1017 u92 92)⟩,⟨Z1494,(R (R Z2884 u52 52) u64 64),Z1494,Z1494⟩⟩,⟨⟨Z290,(R u37 Z1911 37),Z3439,Z290⟩,⟨Z774,Z2361,Z3832,Z774⟩,⟨(R u7 Z1137 7),(R u124 (R u116 Z2693 116) 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1540,(R u121 Z2941 121),Z1540,Z1540⟩⟩,⟨⟨Z441,(R u57 Z2067 57),Z3654,Z441⟩,⟨Z810,Z2394,Z3882,Z810⟩,⟨Z1197,Z2767,Z1197,Z1197⟩,⟨Z1584,(R u121 Z3136 121),Z1584,Z1584⟩⟩,⟨⟨Z546,(R Z2168 u122 122),Z3718,Z546⟩,⟨Z921,(R Z2485 u128 128),(R (R Z4027 u26 26) u90 90),Z921⟩,⟨(R u121 Z1274 121),Z2808,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z3209 u122 122),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z156,(R (R Z1842 u44 44) u52 52),Z3328,Z156⟩,⟨Z704,(R u101 Z2304 101),Z3787,Z704⟩,⟨(R Z1072 u69 69),(R u116 Z2624 116),Z4132,(R Z1072 u69 69)⟩,⟨Z1499,(R u116 Z2898 116),Z1499,Z1499⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1937 101),Z3515,(R u71 Z330 71)⟩,⟨Z787,Z2371,Z3854,Z787⟩,⟨(R u71 Z1161 71),(R u101 Z2729 101),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1547 u90 90),(R u57 Z3011 57),(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩,⟨⟨Z455,(R u57 Z2080 57),Z3663,Z455⟩,⟨Z859,Z2420,Z3886,Z859⟩,⟨Z1210,Z2781,Z1210,Z1210⟩,⟨Z1589,(R u121 Z3143 121),Z1589,Z1589⟩⟩,⟨⟨(R u28 Z554 28),(R Z2194 u44 44),Z3724,(R u28 Z554 28)⟩,⟨Z948,(R u57 Z2499 57),(R (R Z4032 u26 26) u90 90),Z948⟩,⟨Z1367,Z2817,Z1367,Z1367⟩,⟨Z1712,(R Z3233 u64 64),Z1712,Z1712⟩⟩⟩,⟨⟨⟨Z179,(R u101 Z1891 101),Z3339,Z179⟩,⟨(R u71 Z739 71),Z2335,Z3803,(R u71 Z739 71)⟩,⟨Z1102,(R u124 (R u116 Z2678 116) 124),Z4143,Z1102⟩,⟨Z1509,(R u57 Z2923 57),Z1509,Z1509⟩⟩,⟨⟨(R u71 Z362 71),Z2023,Z3596,(R u71 Z362 71)⟩,⟨Z796,Z2375,Z3873,Z796⟩,⟨(R u71 Z1171 71),Z2753,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1557,Z3105,Z1557,Z1557⟩⟩,⟨⟨Z484,Z2126,Z3689,Z484⟩,⟨Z877,Z2437,(R (R Z3981 u26 26) u90 90),Z877⟩,⟨Z1222,Z2794,Z1222,Z1222⟩,⟨Z1597,(R (R Z3180 u58 58) u64 64),Z1597,Z1597⟩⟩,⟨⟨(R Z568 u44 44),(R u124 (R u108 Z2252 108) 124),Z3761,(R Z568 u44 44)⟩,⟨(R Z966 u67 67),Z2551,Z4043,(R Z966 u67 67)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2843,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z1727,Z3237,Z1727,Z1727⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1570478 ok1570478)
