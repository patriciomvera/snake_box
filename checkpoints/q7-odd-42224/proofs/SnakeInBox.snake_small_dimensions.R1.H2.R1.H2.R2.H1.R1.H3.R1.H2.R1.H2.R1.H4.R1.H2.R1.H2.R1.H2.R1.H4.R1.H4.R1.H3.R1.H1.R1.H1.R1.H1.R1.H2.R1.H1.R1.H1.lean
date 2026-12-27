import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2294977 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 1695844) (lf 123708011454623) (lf 123708011454623)) (lf 106115624206496) (lf 1071984270166999206)) (node (node (lf 86321394720901) (lf 12483354682) (lf 86321394720901) (lf 86321394720901)) (lf 8486285992611741450374) (lf 1925315) (lf 7584210991)) (node (node (lf 99516071190675) (lf 94569274638376) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 990910679573102740) (lf 141304224751857)) (node (node (lf 972865490711134344) (lf 105565599039546) (lf 972865490711134344) (lf 972865490711134344)) (lf 31339638497305) (lf 68725987057693) (lf 3408169))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 55531042054213) (lf 136905372803303)) (node (node (lf 1433745) (lf 819207) (lf 1433745) (lf 1433745)) (lf 1044931881915957412) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 7822122132367603810436) (lf 16644374568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 48934106603545) (lf 3252619)) (node (node (lf 51129237020685) (lf 109964048269376) (lf 51129237020685) (lf 51129237020685)) (lf 33539064504349) (lf 139103053717661) (lf 3359031))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 29139809902597) (lf 16644882534) (lf 29139809902597) (lf 29139809902597)) (lf 8486430125394151096454) (lf 16040960235)) (node (node (lf 9731940489) (lf 105563317338136) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 62128917192777) (lf 1024101)) (node (node (lf 118208171548823) (lf 16644407340) (lf 118208171548823) (lf 118208171548823)) (lf 8855234388183685070992) (lf 136903762043033) (lf 3211535)) (node (node (lf 2080595991) (lf 14228676692) (lf 2080595991) (lf 2080595991)) (lf 4362592311) (lf 1843297) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907596) (lf 14295916691) (lf 16846119099)) (node (node (lf 84628054144109948558278664) (lf 16644472884) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396149973036613654) (lf 1558297154291458074) (lf 3473689)) (node (node (lf 53328528793625) (lf 13893173320) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 15772475619) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677893777) (lf 16107823216) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231053472) (lf 1908841)) (node (node (lf 112711552966797) (lf 1105987) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128487) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622125) (lf 1540279456911376406) (lf 141304224686273)) (node (node (lf 32437539397651) (lf 12482895930) (lf 32437539397651) (lf 32437539397651)) (lf 1414164371881812010) (lf 123709890977949) (lf 3522857))) (node (node (node (lf 78582687194285503361908741) (lf 3359079) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11476967587) (lf 16644751446) (lf 11476967587) (lf 11476967587)) (lf 97926681079912863791333380) (lf 136904835915945)) (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 663631) (lf 132507057856689)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 53332287332425) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 117660629778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 1826911) (lf 3506487))) (node (node (node (lf 1122439) (lf 3506545) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 16913465468) (lf 95119098552483) (lf 95119098552483)) (lf 44535120437257) (lf 16040943843)) (node (node (lf 11879456905) (lf 10201194520) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 101553310987325458780586000) (lf 827445)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608667668) (lf 136903762026697) (lf 3326223)) (node (node (lf 10805829787) (lf 15033983072) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 12986944728738600517712) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 10201653272) (lf 110512261177481) (lf 110512261177481)) (lf 56628540203047) (lf 745549) (lf 139104127639725)) (node (node (lf 945840594210685075) (lf 10469531676) (lf 945840594210685075) (lf 945840594210685075)) (lf 7449485359) (lf 1744981) (lf 141304224768221)) (node (node (lf 84628054252200188107194376) (lf 12214362166) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12752183446) (lf 14832853147) (lf 3244315)) (node (node (lf 53328528777241) (lf 13422592072) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 59930162274341) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 16913129596) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 62129454243913)) (node (node (lf 253969) (lf 1695751) (lf 253969) (lf 253969)) (lf 89464347826474012186542088) (lf 100344827939109294114897932) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 11274936360) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 999917878962176198) (lf 141303956119745)) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (lf 137451705688234) (lf 123709890928845) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (lf 954875284410613892) (lf 132506789159081)) (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 1712335) (lf 9445818464107210014896)) (node (node (lf 47832447000599) (lf 109962706092076) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 123709622509781) (lf 3522821)) (node (node (lf 121506840682645) (lf 131954281152576) (lf 121506840682645) (lf 121506840682645)) (lf 33538661785629) (lf 6510338079) (lf 3522875))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 99135754527527676485861384) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 123155503644696) (lf 14027202705) (lf 14027202705)) (lf 90673421184014633310388236) (lf 132506252353741) (lf 17181909224)) (node (node (lf 1253401) (lf 12080242740) (lf 1253401) (lf 1253401)) (lf 12148048020) (lf 123709622395033) (lf 3358995)) (node (node (lf 10671579287) (lf 15436636262) (lf 10671579287) (lf 10671579287)) (lf 4228309039) (lf 12986944727638820388896) (lf 3342663))) (node (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (lf 100616656707747) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 116558702215196) (lf 15944596496389) (lf 15944596496389)) (lf 11879702699) (lf 121510599237843) (lf 139105000063196)) (node (node (lf 119307817394327) (lf 116560447045686) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558581) (lf 16846119067) (lf 3391773)) (node (node (lf 35736342700049) (lf 138551887888456) (lf 35736342700049) (lf 35736342700049)) (lf 96716463925156082222497824) (lf 1612349146718330918) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 126458065109076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1859779) (lf 62129454227497)) (node (node (lf 647215) (lf 14362001415) (lf 647215) (lf 647215)) (lf 128104447402149) (lf 14832738501) (lf 13577312605488510992432)) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (lf 35737416572945) (lf 999917328870719638) (lf 1157561459784024256)) (node (node (lf 981886983952621714) (lf 16644522042) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026797) (lf 123709890863261) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969251) (lf 16107044964) (lf 55528088969251) (lf 55528088969251)) (lf 98531217785703672605851654) (lf 1117020816129196200)) (node (node (lf 3288473609) (lf 94568200896536) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 1712209) (lf 2056419)) (node (node (lf 87421443301523) (lf 123156845821996) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 123709622509769) (lf 3227913)) (node (node (lf 990878240020267148) (lf 13423370312) (lf 990878240020267148) (lf 990878240020267148)) (lf 95509714830349899516968988) (lf 123710025195735) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (lf 810742502000967812) (lf 119310502125705) (lf 62129722662989)) (node (node (lf 1812111379) (lf 16644243480) (lf 1812111379) (lf 1812111379)) (lf 130303739125925) (lf 8855378520966094717072) (lf 16980599019)) (node (node (lf 48929945346057) (lf 123157382692916) (lf 48929945346057) (lf 48929945346057)) (lf 1396149973103861798) (lf 8265118743802991411352) (lf 3326231)) (node (node (lf 14966579351) (lf 2031811) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 9445746397716005191840) (lf 3457353))) (node (node (node (lf 24740957888517) (lf 12080701492) (lf 24740957888517) (lf 24740957888517)) (lf 100617059360931) (lf 1925325) (lf 1135039063399170220)) (node (node (lf 46730922074117) (lf 126454307012636) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 990910679573217476) (lf 25636487230)) (node (node (lf 720660063086346376) (lf 126456051843126) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558553) (lf 53332555816989) (lf 3227943)) (node (node (lf 87045020344130017658339344) (lf 14362992726) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208975238511067168) (lf 128108608413863) (lf 3359063))))) (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 88521223381137) (lf 15435874383) (lf 88521223381137) (lf 88521223381137)) (lf 140750441922736) (lf 1044962122311188646)) (node (node (lf 95118293082253) (lf 12885426183) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 1925339) (lf 7449960551)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1761367) (lf 141304224751841)) (node (node (lf 972865490711117960) (lf 12482797626) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953443865) (lf 105181121517887267174711324) (lf 3424553))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 14362116182) (lf 2885984291) (lf 2885984291)) (lf 46734143692805) (lf 132506789404873)) (node (node (lf 1695889) (lf 1106020) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 15906480269) (lf 141303419363565)) (node (node (lf 7822230218758660702340) (lf 138549740404776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751783085) (lf 53332287348809) (lf 3285391)) (node (node (lf 51131384569877) (lf 12885549120) (lf 51131384569877) (lf 51131384569877)) (lf 33539064438813) (lf 139103053652125) (lf 3408183))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 138553901154406) (lf 55528894308389) (lf 55528894308389)) (lf 8486466157489704943750) (lf 15906726115)) (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 53331750363153) (lf 1024085)) (node (node (lf 118209782161559) (lf 138550008840236) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497287824) (lf 123709622493385) (lf 3244303)) (node (node (lf 6375596059) (lf 14362001475) (lf 6375596059) (lf 6375596059)) (lf 4362592303) (lf 53332690051161) (lf 3473729))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (lf 56628003282983) (lf 8560262142083443753096) (lf 59930162339885)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (lf 1062944631225090188) (lf 14698602707) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 138550545711156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015642742935) (lf 14967087323) (lf 3490073)) (node (node (lf 53330676293663) (lf 116561655005256) (lf 53330676293663) (lf 53330676293663)) (lf 864796144299262110) (lf 15504007331) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 2031695) (lf 123708011454621) (lf 123708011454621)) (lf 140750441808032) (lf 62129454243941)) (node (node (lf 918820095555379332) (lf 1597575) (lf 918820095555379332) (lf 918820095555379332)) (lf 89462576903014139050622984) (lf 6241787981) (lf 132507192090855)) (node (node (lf 86321931657349) (lf 11274838056) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622121) (lf 12617996333166656798742) (lf 141304224555201)) (node (node (lf 50031738724379) (lf 13893058618) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881811994) (lf 139103053766869) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 138552827412566) (lf 15235063971) (lf 15235063971)) (lf 117111747322053) (lf 128108608430249)) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 647239) (lf 141303419347121)) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607919) (lf 53332287332377) (lf 3424517)) (node (node (lf 85837127663781805736230924) (lf 123158187999296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221912093) (lf 53332690034775) (lf 3522871))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (lf 99517145063587) (lf 99135754527527676485877828) (lf 16846282987)) (node (node (lf 14026940553) (lf 13892780056) (lf 14026940553) (lf 14026940553)) (lf 59926403915789) (lf 101553901283135817486237712) (lf 696373)) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482916) (lf 119311307448473) (lf 3408145)) (node (node (lf 10805829783) (lf 819267) (lf 10805829783) (lf 10805829783)) (lf 4228341815) (lf 106389051217826615441096736) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 10469212167) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 745551) (lf 139104396091597)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 51132995510293) (lf 1153060609606910172)) (node (node (lf 88520954929301) (lf 13087719478) (lf 88520954929301) (lf 88520954929301)) (lf 12282282134) (lf 14967070931) (lf 3277083)) (node (node (lf 35736342732817) (lf 126457259802696) (lf 35736342732817) (lf 35736342732817)) (lf 35738356260921) (lf 13134568226422339960868) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 7084274890716363292816) (lf 117661971955796) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1614019) (lf 62129454243881)) (node (node (lf 385041) (lf 1695879) (lf 385041) (lf 385041)) (lf 89464347826477860678582280) (lf 14027432133) (lf 62129856716849)) (node (node (lf 117108257235077) (lf 13892911144) (lf 117108257235077) (lf 117108257235077)) (lf 62125695672361) (lf 999917878962176150) (lf 141303419248833)) (node (node (lf 120409073885339) (lf 12483067962) (lf 120409073885339) (lf 120409073885339)) (lf 137451705688218) (lf 139103322218709) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1017906985415508131) (lf 16644833376) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1630279) (lf 136904835670185)) (node (node (lf 1140957193) (lf 16912539772) (lf 1140957193) (lf 1140957193)) (lf 58827831861283) (lf 1695943) (lf 8892402629997261095088)) (node (node (lf 84022336846697872777953286) (lf 13892943916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607917) (lf 119311441764553) (lf 3547567)) (node (node (lf 720662262378037388) (lf 16644571200) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810909) (lf 6376087639) (lf 3178813))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499013) (lf 128106595147973) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 10201366552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307651596) (lf 123709085556881) (lf 17181909208)) (node (node (lf 18143619768341) (lf 13893009460) (lf 18143619768341) (lf 18143619768341)) (lf 12148048020) (lf 136904298930329) (lf 3178773)) (node (node (lf 12819095707) (lf 16107044931) (lf 12819095707) (lf 12819095707)) (lf 4228309023) (lf 141302345490653) (lf 3375433))) (node (node (node (lf 24740152582149) (lf 11543085063) (lf 24740152582149) (lf 24740152582149)) (lf 100617059377319) (lf 1695949) (lf 1135039063399415980)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 119311307530389) (lf 140754468831452)) (node (node (lf 119307280507017) (lf 117659958689846) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813353) (lf 9224371956933029675162) (lf 3440925)) (node (node (lf 53328528744465) (lf 14227767375) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779568176) (lf 1612345848116068390) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 131955623329876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1613893) (lf 57731139051561)) (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104984289445) (lf 15906480325) (lf 111225344864161882050265136)) (node (node (lf 117110136348821) (lf 11275108392) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 1777753) (lf 3162371)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 139103322218653) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 2031716) (lf 29140078370853) (lf 29140078370853)) (lf 98531217821735768159698950) (lf 1117024664621220008)) (node (node (lf 5435957257) (lf 98966247473176) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 53331750395977) (lf 2056403)) (node (node (lf 100615582834835) (lf 11543543852) (lf 100615582834835) (lf 100615582834835)) (lf 132503030800529) (lf 136904298930391) (lf 3326217)) (node (node (lf 990879889489035404) (lf 1695811) (lf 990879889489035404) (lf 990879889489035404)) (lf 1564735) (lf 1008928926708908190) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (lf 810742502202318980) (lf 128106595147913) (lf 62129722662957)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 130304007577765) (lf 8855446076609906966672) (lf 16980599003)) (node (node (lf 18143619751945) (lf 12080414772) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973103861782) (lf 9150593986187843141784) (lf 3375385)) (node (node (lf 14966841503) (lf 16912449603) (lf 14966841503) (lf 14966841503)) (lf 106115691372719) (lf 9445746397716005126304) (lf 3490121))) (node (node (node (lf 42334217674757) (lf 12214255623) (lf 42334217674757) (lf 42334217674757)) (lf 127005875298467) (lf 1794255) (lf 1957999)) (node (node (lf 46732801155093) (lf 131951865233436) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 990910679573217428) (lf 25636356158)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 53332555767885) (lf 3260711)) (node (node (lf 88521357631641) (lf 15033172047) (lf 88521357631641) (lf 88521357631641)) (lf 11806208974138999439392) (lf 131407143526599) (lf 3408215))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 106113677893785) (lf 15436734566) (lf 106113677893785) (lf 106113677893785)) (lf 140750441922720) (lf 1071984270166769830)) (node (node (lf 112711552868493) (lf 12886007872) (lf 112711552868493) (lf 112711552868493)) (lf 1384489) (lf 1053962173398220994) (lf 7449960495)) (node (node (lf 99516339626131) (lf 100066832859176) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 1540282755513507910) (lf 141304224751809)) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 123709890978005) (lf 3457321))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 55530236715013) (lf 132506789404841)) (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 1044928033423917192) (lf 8707854109071898083468) (lf 141303419363505)) (node (node (lf 7822230220957683957892) (lf 98967589650476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849709) (lf 53332287348761) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 13893107776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977645) (lf 8265136760400524181660) (lf 3424567))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 55528088969221) (lf 16644964464) (lf 55528088969221) (lf 55528088969221)) (lf 1646665) (lf 16846266603)) (node (node (lf 11879456909) (lf 13087473688) (lf 11879456909) (lf 11879456909)) (lf 1053944579064430763) (lf 62127843385361) (lf 1024053)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 136904298930389) (lf 3260687)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 4362592287) (lf 53332690051105) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 647245) (lf 139104396091627)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (lf 1062946280693858444) (lf 14430134419) (lf 1711436585126035516)) (node (node (lf 84628054252196339615170568) (lf 102266795671606) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465886920854) (lf 14832853203) (lf 3522841)) (node (node (lf 18143888220177) (lf 117661166649416) (lf 18143888220177) (lf 18143888220177)) (lf 864796144030826654) (lf 15772442787) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 2031823) (lf 106113677861009) (lf 106113677861009)) (lf 1597507) (lf 57731273498697)) (node (node (lf 918828891648401540) (lf 13422362631) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347826477860678582308) (lf 5436448781) (lf 1080995317913600174)) (node (node (lf 99516339658901) (lf 13087604776) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 119311441748119) (lf 141303956250849)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371814563866) (lf 121510733455517) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 15033204832) (lf 11476983971) (lf 11476983971)) (lf 117111478853765) (lf 136905372803273)) (node (node (lf 1695919) (lf 2031623) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 778319) (lf 132506789224625)) (node (node (lf 30238650343447) (lf 11543273516) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 48933972287513) (lf 3449251)) (node (node (lf 88521223397525) (lf 12885721152) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311917) (lf 6510338139) (lf 3359035))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 99517413499043) (lf 99135754527523827993837576) (lf 15772442795)) (node (node (lf 11879587985) (lf 116558433779736) (lf 11879587985) (lf 11879587985)) (lf 90671650296583557193433100) (lf 123709085556937) (lf 141303956185305)) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482900) (lf 136903762026649) (lf 3457297)) (node (node (lf 12819112095) (lf 1597540) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 12986944728738600517664) (lf 3211591))) (node (node (node (lf 7379382255801213173892) (lf 10470088732) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88859811120685952352403462) (lf 876623) (lf 139104396091565)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 6241820693) (lf 140754468946156)) (node (node (lf 119307280507029) (lf 109963377180726) (lf 119307280507029) (lf 119307280507029)) (lf 104465886920854) (lf 14967070875) (lf 3326235)) (node (node (lf 53328528777233) (lf 131954818023496) (lf 53328528777233) (lf 53328528777233)) (lf 35738356260913) (lf 1892455) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 8264866511433774596240) (lf 123159530176596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630403) (lf 57731273269289)) (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (lf 89464347826477860678565896) (lf 14832771277) (lf 62129722499121)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 972895731106496662) (lf 1157563659344281824)) (node (node (lf 102815008776339) (lf 126456320278586) (lf 102815008776339) (lf 102815008776339)) (lf 137451504222362) (lf 123709890928797) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 1117024664621465800)) (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (lf 10994736874783114616866) (lf 1827023) (lf 9445818464107209818288)) (node (node (lf 84023517438318590189256710) (lf 116559775957036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833297) (lf 136903762043093) (lf 3383707)) (node (node (lf 990879889489084564) (lf 138551351017536) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723570745373) (lf 6376054815) (lf 3195197))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 810742502202319010) (lf 110514274869385) (lf 62129722712165)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 90673421238059478307602444) (lf 8855446076609906966728) (lf 16712007896)) (node (node (lf 13745439023113) (lf 116560312827956) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 136903761928345) (lf 3211543)) (node (node (lf 14966579355) (lf 16107724912) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 123709890961569) (lf 3408201))) (node (node (node (lf 24740957921293) (lf 11543830572) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 1679555) (lf 1080994218401956012)) (node (node (lf 46731190542357) (lf 123155772080156) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 121510330785941) (lf 7449862207)) (node (node (lf 88520954912905) (lf 123157516910646) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 1810525) (lf 3522845)) (node (node (lf 53330676293657) (lf 14228774996) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779568160) (lf 128108608643271) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671490523280) (lf 16644735060) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 46734412161093) (lf 62129453998121)) (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (lf 128104447385737) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 117110136283269) (lf 126455112319016) (lf 117110136283269) (lf 117110136283269)) (lf 62125695639569) (lf 53332287348821) (lf 3195139)) (node (node (lf 51129505521691) (lf 12885450816) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311931) (lf 139103053717709) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 24741763391493) (lf 16912449636) (lf 24741763391493) (lf 24741763391493)) (lf 127008023060679) (lf 7449960491)) (node (node (lf 5436219409) (lf 100065759117336) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 62127843418185) (lf 1859795)) (node (node (lf 118207768879251) (lf 126455380754476) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607889) (lf 136903762043081) (lf 3178765)) (node (node (lf 1302559) (lf 1695939) (lf 1302559) (lf 1302559)) (lf 35738356244535) (lf 1008928926440472734) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 1234000593027235859) (lf 92369446043676) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 130303739076749) (lf 14430150867) (lf 16980598971)) (node (node (lf 48930482233353) (lf 126455917625396) (lf 48930482233353) (lf 48930482233353)) (lf 1396146674501730326) (lf 6376104027) (lf 3408153)) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 9445746397715736690848) (lf 3539273))) (node (node (node (lf 42334217805837) (lf 12214919222) (lf 42334217805837) (lf 42334217805837)) (lf 127005875364007) (lf 1925327) (lf 7584211051)) (node (node (lf 83418980732527781374738436) (lf 16644276252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 972894631594852500) (lf 210014103650366)) (node (node (lf 972865490711134356) (lf 16644489270) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953542185) (lf 53332555767837) (lf 3326247)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744817) (lf 127008828350631) (lf 3424599))))) (node (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 123705863938201) (lf 16107044943) (lf 123705863938201) (lf 123705863938201)) (lf 1153027620231053472) (lf 1071983720075411622)) (node (node (lf 95118293049477) (lf 1597447) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663433) (lf 1679437) (lf 7449927727)) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (lf 26941189365801) (lf 1540282755513507862) (lf 141304224686305)) (node (node (lf 32437673631771) (lf 109963645616186) (lf 32437673631771) (lf 32437673631771)) (lf 34638576050203) (lf 139103322218715) (lf 3506473))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 46734412128261) (lf 136904835915977)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (lf 1044931881915957384) (lf 1695823) (lf 141303419347177)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 48934106505241) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 116561118134336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 9298167940976811278492) (lf 3473719))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 138554572243056) (lf 55528894341157) (lf 55528894341157)) (lf 57729796874309) (lf 15906726059)) (node (node (lf 10805715081) (lf 109961363914776) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 62128917192721) (lf 827477)) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 123709622493337) (lf 3293455)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 34638576148527) (lf 53332690018385) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 10200743943) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137507) (lf 630851) (lf 132507057873069)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 8043744303020015894674) (lf 141304224768237)) (node (node (lf 84628054252200188107210760) (lf 105565330604086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12752183462) (lf 16846135515) (lf 3195163)) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (lf 860289795624386718) (lf 1053968771877191842) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 16912449615) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 57731273498665)) (node (node (lf 918828892453707908) (lf 13422878792) (lf 918828892453707908) (lf 918828892453707908)) (lf 89464347790445215167578120) (lf 5167947789) (lf 1974385)) (node (node (lf 117108525703317) (lf 109962437656616) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 119311441649815) (lf 141303956250817)) (node (node (lf 102815008792731) (lf 117660227125306) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 139103053766813) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 126458870415456) (lf 15235080355) (lf 15235080355)) (lf 918844288368394372) (lf 136905372803241)) (node (node (lf 927837191354318982) (lf 2031751) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 909391) (lf 9445818464107210014928)) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (lf 97318390276241) (lf 53332287234073) (lf 3482023)) (node (node (lf 121506572230805) (lf 126456722931776) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311901) (lf 6510338135) (lf 3391803))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 99517413531813) (lf 99135754527527676485877768) (lf 16846250155)) (node (node (lf 14027071633) (lf 117657945423896) (lf 14027071633) (lf 14027071633)) (lf 90673421238059478307651620) (lf 132505178579145) (lf 140754200363224)) (node (node (lf 7896026205551422750854) (lf 109963242962996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148048020) (lf 136904298930377) (lf 3490065)) (node (node (lf 14966595743) (lf 15435874371) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 12986944728738332016672) (lf 3227975))) (node (node (node (lf 7379454313395251101828) (lf 11274616839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218610196643) (lf 876611) (lf 132507057627309)) (node (node (lf 46730922074131) (lf 13892812828) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 12544200349672429617172) (lf 140754468946140)) (node (node (lf 88520954929289) (lf 13893025846) (lf 88520954929289) (lf 88520954929289)) (lf 104465886920854) (lf 14698569883) (lf 3375389)) (node (node (lf 53330676293661) (lf 16644636744) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260897) (lf 1612349146718330950) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 14227898452) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1728707) (lf 62129454227529)) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (lf 92919941079177) (lf 15906513101) (lf 13577312605488510992464)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (lf 62125695672337) (lf 999917878962077846) (lf 1157563658807279808)) (node (node (lf 981871590655615122) (lf 131953878499386) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 139103322218701) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3260783) (lf 13221601413) (lf 13221601413)) (node (lf 24741763391523) (lf 15435874404) (lf 24741763391523) (lf 24741763391523)) (lf 98530627489893313900199942) (lf 1080992019110232232)) (node (node (lf 2214731785) (lf 92369177608216) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 1958095) (lf 9445818464106941382832)) (node (node (lf 84023517546408279781031942) (lf 117659287601196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751733905) (lf 119311441764505) (lf 3178761)) (node (node (lf 990879889489084556) (lf 13422362691) (lf 990879889489084556) (lf 990879889489084556)) (lf 95509714816837451367415836) (lf 105784551419033653416149022) (lf 3244349))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 774711505958748292) (lf 128107668906183) (lf 68727060930661)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 97318390292645) (lf 8265082710607389065360) (lf 140754200363224)) (node (node (lf 18143619768329) (lf 117659824472116) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 9150593986187843240136) (lf 3227927)) (node (node (lf 12819095703) (lf 2031683) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 9445746397716005191888) (lf 3424585))) (node (node (node (lf 42334217707533) (lf 12080021511) (lf 42334217707533) (lf 42334217707533)) (lf 127005875314855) (lf 1794253) (lf 1135037413930401964)) (node (node (lf 29138736029701) (lf 10469802012) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 121510599237781) (lf 25636487262)) (node (node (lf 119307817394325) (lf 12214632502) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558569) (lf 53332555817045) (lf 3277089)) (node (node (lf 53330676293649) (lf 14362001487) (lf 53330676293649) (lf 53330676293649)) (lf 11806208975238779502624) (lf 128108608643239) (lf 3539285)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 55530505183301) (lf 13282160193960349040712)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 792726454291169416) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 6641530511650192507012) (lf 131952670539816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446929) (lf 48934106603593) (lf 3227907)) (node (node (lf 33537319477269) (lf 13087801408) (lf 33537319477269) (lf 33537319477269)) (lf 33539064504365) (lf 121510330736797) (lf 3473717))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 131956831289446) (lf 55528357437477) (lf 55528357437477)) (lf 7896134315035445444742) (lf 1630363545496281130)) (node (node (lf 82209907429036952849055752) (lf 102264782405656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167055019) (lf 62128917192781) (lf 16779067602)) (node (node (lf 100615985504407) (lf 131952938975276) (lf 100615985504407) (lf 100615985504407)) (lf 7084346957107568115856) (lf 119311441666201) (lf 3162383)) (node (node (lf 2214846491) (lf 14227767363) (lf 2214846491) (lf 2214846491)) (lf 4362592315) (lf 1004422578034032798) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239321546787) (lf 8560262138234951729288) (lf 62129722466349)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907620) (lf 14698586323) (lf 16846250171)) (node (node (lf 84626873552489231146975240) (lf 131953475846196) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835849238) (lf 6376087579) (lf 3424537)) (node (node (lf 35736342749209) (lf 13422420040) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309487) (lf 9445746396616225063072) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 12482723847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 1794243) (lf 7584211047)) (node (node (lf 86321931657363) (lf 138548935098396) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 990909030104334484) (lf 210014103650366)) (node (node (lf 972861642219094152) (lf 138550679928886) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953542169) (lf 53332555702301) (lf 3375401)) (node (node (lf 106113677910169) (lf 819279) (lf 106113677910169) (lf 106113677910169)) (lf 141300197630113) (lf 1071984270166999238) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p2294977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc0c7c18f07c20e4a5c6c2b717192e4e33f8696972323345c7c6c711a51f7e3ef8470971b0f7c1c84b19963222ea5c5cb0f07f52e262a486d4970f0ae41ca4b85821e2e0e2d084dd09f52e061f083688eb31d6423887278e4e1f92597c3d7165d2dfe2d786fa96fb07245acc393072a07345ac4b7b84e60f7c1b24b798c5a1b3a5bbc6cb12292dd635e84fa96e71b0c46d44cd899a177a5b8c3a5072e24a2576c2a7044e0aa2414caed10512dbe1ea836896db18cc36a4b6b84e602ba5b2c54d16c92da651d8b678d9225825b2c10f02fd2d8e5b089550d86258a5b0c6cb0d8a287a5a1cb4312c12d7e5a08b5d92aa2d6e363895a96b30bec0574b15962a246a5a6c65b16992d5e33f85f096ab248c5a9c6c112352d4638786d6969f09341a84b4d92022d2e126834a8ee321543b84b49893612643754b4784ee0a925a2c6cb11992d0e3658a1c96831b2459fc6cb142d2cf621e851496771b1c51d4b3984e20daa59bc94f166b1b244f44b338826105422f4b318d9228ea597c3d9015d2cb613983db06d92cae17a8b29839a02ba593c6cb134d1e7e397879e964b12c425984608eeb1ccc3ba4b23864e02ba411c85510452c86125834a963f19b4376443188c2117c24984308e5b1cb440b4b1d92062c6e364891a96331b244694b178eaa1d9e4298766959b1efc3c9c8550f251fc62e88acd0fe12c563638914962704041a64b118d9222ea53eca7d10452c3e1a48a570f7d2c362a5810302fd1e2e3aa88530f152c2e53e877096131b741ca4b078aaa1b5a582c5490c662c0e38086d69383270400e4b018a9e2c022a8c5550aa228ca580c7030dad2bfe44b89f5015d2bf62aa854b143920964278824930b2614440801c8f1b1dac41c878c95f70ce41534af99292258c382896095ef155429f8a288ef720e43bd4a7584ca29d257ac85907ed2bce1de8a7695e32ad44094a5394a6278c577c6c713d12abe538877e94a71ca455589e514a629ec4634aab8a6a1b4a529c151158a1ca444789b90a062abc4b68131069a046c4768a53121e0dec36980eb0a3615144f381e902c62aac3ad47ab8f56141c3998802955f2b8c1a5834d044e2aba576c85b107d2bae1e586fa95d3058c3d0c7a110b61d6a573c09b08e21d0442987de95cb120c2d34ae386ce0dac0eb814c95bf2b7c3d04ae1883613f256fc73515bb1ef41fa4adb8b2a13ea56cc6dd15af168437747298e522b564f886c113d12b4e1e08a7594ea0fca568c7c51037207440d4acf8a9a1b52566c85510292b2e26e851495931a6437b8ac7956a20fa562c10906992a2e33f83f70df221665458858954316bc3e3c7c715421bea415c84f10552b0e39987aa958315f40f785cc957f03a454ec18507152a6e0f783f68e5327a436486c7129e27bc4f187010e061c144f689e713421ca435d84dd09c22a7454d88c7157b04541a64ab590b6216254dc9e50b5e223c0a881f50a4a2a6c4b68ab507760efc1b48987029a07441c94ab5953625b437d885910be1cd439687bd0ffa141c093836b156a243c18d8abb87060fe2394c9e913de1b1c4f186c9129e26e455d8729118d2a4654886f89577153408a84fb09fa1674217803d06a52ae608e83528e531ca44f486c713c61b244a78ab7911e26e4529c34b069a04245294ab584ba09dc4f5867f0be21be4558c82b109e217a394c9e913de1c144d0870313ce07d438089ed0d92253c44789b9121e0c6c1c1872907f20eec1e083bf12da261c36e839107260da41a5834d0d7e08c40728aaf80720072394c9e913de1c144d0870313ce1b1c4f187bd0e6a1fe442c87290a3614d44f285af0df6141c1dd83c1024e0da44b647298f7e1ca441187bd0e6a21644f489ef0e0a268448783830e021b5431b8aaf12da2ac437d83bb077e0d9c4c385f715671b7435f4ab18d92253c4f786d5153a1c0c4f3870113da1c1436389e313c226e42d485af13ca144c28881490bf217d41b386bf0db21b6c36e86e70dd20d2c24283e309f208d424e82f505f6106c17085eb0cb624c2557c8590f420f041ad86fb024e04c42d4851313c92ab60e880e502952aae2d78aa98e6a1fe42834aa78cfe1a62552c5af0b992a8e0f383fa95431ccc4324a9f8b421bc254cc5af15312a76304888f13c226e436086c713e2278c38087030e0a27b44f389a10c32182c48789eb0daa153429a88c713ca10fc2d78a9512da2a6e1bc83c1153304c437d835b152f217c3d2c84f0f492a5613b83670c0618142f083030d192a4e29a86d49523141c547c85f151b213c3fe4a8b90b61ef2544c4dd0a211e763ce88550eb91cde04d805f0e7e214439b4a8782360d42542c7d10e93026c3938748950716042e64a81840208440574a7f81d60d32163c2e505c208a41634a7d90aa1efa53dc54d0da529e642d882894ef0ddc187826507e229d61ac8a738f7a29c642d87a094df007414080df06d529b6006801704ad29ae31786d094d3213c3e04a678356069c03c8189030e2996004809b0e3a214c3a0472180121c7e390871e94c71ccc3e34a6190aa1fc252fc00908e21c7c42687e094bb164c3754a5b83260e5252cc7a106b5295e42a879c8f2f1cfc428879694ab093c1a54a538496094400e46258c4a09dc153448189020072528c2650be1293e25f857f0ba129362bc85ab0b99292e1b883791175) (ReplayFast.packedGroup 6 0x11fc00e4415882a0072206c40d0039105e20b801c88eb11d400e44138826007220cc41900391df63dd877c8edb1eec3b6473b8f761cea04dc80f0135002640780088fb720e441b4779909a1de23abc84d0ead1f3e42687ce8f93214c3ef471d90a61c723dac8530f691cc6428873080531f2401447898f921e223cac7c90f291c9642787248faf213c3eb463f90aa18fa3a3c8550e8d1ebe42a87ae8e7f207439f47d9903a20023a8c81d0fb51d0e42387428e9f211c422474d908e20b23a5c8470fb1158642d856081bb216c06e463f906a18fa2b0c8050ac11d1e403856089231f9c24840dd8ea2037205fc74b017d1d0e3a680be8e7f1d3c05f409b8e8e026a398c73f01351cae3a1809a80531cc401447258e5600a2004c7250011301e32086a30d19299e1d18a6697e718745f94a6f803229ba3cfc0430f3d2fc630e8bf0974714a46034b7d896e2e8a599c0ab16f92bce1cc8af288632ccc218473780821cda64dc5211751306e2c88c1a9883137c6204bc58a7a2f125d2c415174909b6022826c8267010c099426b808a09aa265c4a9099510a620784288d1312bc34445b7895a16da02fc04100bd10ee023843a8873011c21c4437808e10da264c4a9099104de0218136826b010c09a4c338e1a30ca5d6c4b7175901be024806e80db012403644d98962136226bc4b109ad136e25884da89ab12c426a414d809605320a7c04b029d052e025814a85030134140427f809a09fa141c04d050516ee25a85ba89cf105c273442f882610ba346c4b70d19179e20c85e68b7f12d42df45bd896a16f2221c415088510fe20a843e888310542204175809205d23a9c1af0ea52e7e25a8b9e955b012c5564c998a3227e264bc43d0bfd2ea609885068e8b1d1404d4755826a00245d48754992b06140db471d8e3a0022649c0eb03693246210844c9657099414847b18f921ec23d6c85b0f590cd60668b2a865f0cbc0574325866a0c94057479185720e42393c6df07211c7e0c680090e3e1da2238c2b508e21c9c3c84c8f8b521442001c18d00060ad2646c14906d1322e24f84a105c1322636f82bb0721321e45b824311a5321624a849f0d6916ce2da85b315cd320e050809f07cd320625a84b10bb931fe12e835898fb10f428b474590721d1263dc243127531e62b38569072531de4c885af131d31d621e8510827b04f42894c73896e12cc3024b6b86d20d9c09f8b6a98e309cc1b34c6f8aca158c2884c6d87ba0f6c0574247848e08ec48d4c6b809a013c3024c69866e2c8a633c1430301319603280d28cc3198432e8a3898c713043504c61824e16a42894c5f857208ca2d5c5ab0a09317604182030375316e09384330a111ce6426873898b3178c35f4c57889614143fc87d298ab04c40f485070ffb1734396c72d0ff9314e28a851709c616ea628c32d080505d6063802d02ea01b2627c7a102cd313629d8512811712840454b038c5e2c0a3f2c7e508e1312e36a86d30c5a1c5a624c2430c320a52623c167188b2f2c1fd4c438b4213ea620c58b0ae530fe2ca85430a0130f6261844e96530dac1b482ff16510d961b28297069d30ee40b85d098731554319806b08bd30de1bc83bd07e230d65398c28986718b4618c54f0dad1e7e096812914c91e163cf8784985f14ec3694c2d8e1e29aa615c27115c530a6098835a984f10d42f94c2586620c8c05747978f2e026a611c52f17f12f862a287110da51d962978be08ebf213c3af47338e661d923a0c7410135308612183810f3b0d243ce8168983f10d42f74c1d82360d3260dc6bb0bbe124c27c4a5983aa066239ac7350262296260cc6270d9d1cbe3978784982f026c3f488510e7d305617882c4982709dc1b34c118e0a1b42607c22715c529be00b80df14de0dac17f8368981b125c24a86f29817037c1a64c0994d20a523c1c84f0f05301e07a8be0980b2b442e84c038e0229aa600c29517ff0fe4534ca690f052ff626081f508a20fe45fdca690fad2fe626085d097ef051c1b54bf587362fd23f0c7e108e12fd60f383f48fe31fc45f34bf383ea2fc618d838300ba0a540b48bef8f0a211c3b04bed8ce22f725f5c5550da92fa629581f502c52f3e0728bce97cf14a421084ee97cb0eec1b34be183d22f825f1c52d17c301740b44bdf8aa61b4a5eec7050de52f6e0a1836882df05bc14f4bd984e20d9a5ebc23d05291f8e1cc83f28e4711c439187e297ab02241724bd384c20f1c1ac4bd18d7610ac29984f8979f07440cc4763903a1d8a5e6c36b06ce049c1dd816307e22f2e534875e97931874260844e978f050c1b54bc58c4e2e825e1c26506b12f06021804506b92efe307826505192b4e1d28ad2977b0e441c786e103a2065a5dcc58b17712eee2c985450a011fe642d87f884b70f541c9425584aa003c12d475381c21c6e2b4819681fb002407e871b10a21d4a5dcc4df09fd2ede09f80ae976b0f041f94bb38c961afa194c329015d2ec621584f8975f0cf419580ae975b033417b80ae975719fc2d786fc9753214c38e4ba7863e131c3504ba5888618ac21f4ba38c821a3418182fd07212e8621e8b3d0d7a180a10ec67f0c26294210bc217013e087205bc0b9016e0fe25cfc1d50ada16ea5cec961048628ea5cdca1b0e0e28525ccc30105ee0a9a3f9c84f0fe52e5e1e5835a972b1c1c58f4b8d971a)) (q (ReplayFast.packedGroup 6 0x33163638a3c996b1b1c4d641e58c120a4c1328cb4833b33244d989ef1492266447e80f5033a1c2c3848a33198a29120cec0f513de017450589d70dde1aec660813114520f2c07a805d024e144c2d486fb10ca217456187b10e6629841ac89c9071605a412f819d03ca1e7c21184ee99933324667c8e7173623fa666c9811736266a664c0f5199227c44da86d30e221c3c51a8cc5148d332e3d487d90a1133263698cc781ea1c143818701134226ac4d88cc58afa07a43b28cc3898230ee3af8c3a998305943ad8a71172d32fe18986a088231a843c18842860f01743bf87d3197a113c22884110956108c3cf8261060e0a4a65ec25f046e0a4265dc4ab150a10ea652c9cd194a32da65cc57d154932de3638976994b329c6598ca5196e237c47288fd116a237447f830f077a14b429583f311da23d43de870314e21b3c5e1862711f132de6598af31202241c45b892312420ef45fa852d0a561f0c48789190e9e1c0c36785df0c1218b448d84b9123e196c18a86a095e72bcc4a08943125222e41de8bf50a5a14ac3de8931127229c43818c9d97861b3c313893c95e70c3c57988db117e23641de83f30f7a1f0c538874f1786235464f88d10a5214744638b33119d2bce18781e70a5a14ac1fd87c10f0605644cc899b130e264438186cf0c4e264c4ca823f177d056618781e707f61f0c3a787c10f061ef455a8a710a56148429683bd15e632740ac8a29148210f45d08c7f93aa145a5d0c5a90df50566290815914562ccc52141598a4214ac5cb812702b232d43678703144228bc63f8ba0996b18243138295047e28da64ec9ef13e2279c4f587030bbe328c36784b913da182464e89e899670ddc1bc88b6994f32cc46f839911c932966528ca711be239447e88b511ba0c3c1de83f30f7a29c46148bc311e62ccc47c4ca7994e32be363891a994f329c45c88db117e230c43388c911b20c3c1de83f30f7a1f0c3e28a710f5a2ad43a7881b1786272446a8c9f1946234446b857d03de293c2e885cd071216c42d686f9098e18f45734ca781ea079c653894112520ef45fa87bd0f8229c43af8c29178605a449b893d00a2189c21e8430994f079c07a830f07f61ef43e087ad0ebe05a40b1805300ae049c098899f13ae282c4cc8a29077a2bcc6578a41043e2cf42728844933f0f040f380f5061e0fec3e0875f02d2015c02981630f7a1eb4538899f13b6283c4cd8ca7195d267e07a81e7061e0fec3e0875f02c605a402b80530f7a29c44cf8ca71312260c4e4879e933f079c07a830f07f61f043af816900ae014c0b187c510361efc53087bd14e22bcc4e48ca7025a04a465a899f0e061b3c3138a03139e1e7a65ac0f50afa174427784a9081e1e7a652cca511be239447e88b511ba23b447f830f07320ef402e83f30f7a1f045388783178623e465188fb0c3a0a5411f88f6994b3294659c39b075624a2652cca51202241c488890b121e22dc1de8bf501ea079c3de87c10f5a1d7c0b1816900aa01646578cb1855e0e22657c79f055a0e22652ccad11b6329446c4cad81ea079c655ccab077a24a44c3830f00ba0fec5e5816899570fd43de87c114e21d7c0b1816900a6017402b89b713be32a64e4879f194f097c1ac4ca5917222fc463830f077a0fcc3de87c30f8a29c43a7881b1786235464f88d10afa328c0f785d10982235a651c701194318843674c9f8e06177c36784b90c12188446988d7193b196c35049cd939a2552620c705180f1bcc608840508161aa45f9c2f507ce2e9604f834093a3146c1d1837b13e626fc1de8bf503ce0c3c3de87c10f8a30dc538875f0f06284c4e4853d0a76278c50a805d0eca059c0788ba513a21e7a5d2c07509861cfa5cdc7050da527761d1837b077a2fd40f3830f0f7a1f0453b8c3714e21e0c50c8a1313ba278c599cb9706b22b4e0938a6f84ba2f124eec05d0a5e285438186cf0c12285c4ecc23f052927364e6801704ae0d2a4eac127172d274612f823705152736090834c938b0dec4f989bf00ba05a40b389c501e21e7a4e4c26106b1271603a873f097213142618a151736177a4e0c911121629924dec1d101ca053a4dcc6bb09f5267e4e389fb113a29924b5c2b90e4e006a4a6cc89003124be3708572832b127c24d84fe81a70184069413989c204e40ca80e8921b15a4370839491d7060c0bc8537029d231646e824311ed222e00c88549113104c27f4887803220da442c52f17e521b60098a6e90d30dc4569485b814a2cca00ec8ab0039213e44f884e909b22cc426484790d2211a422c8af108920e643e8838906f221441b483590f220d242ac897138120b644d882c903b229c40e480f90da203a403c8a3100d20164388804900321d440047e7911e1f9a429c6db18811eee2598ba4890b224c242403f807e1eea20ac04f08291036444840c90a30c0c60344438966110a21fc4b3087d110625984408fbf224c3ef443b895610ea21cc4ab087110de25584368877104421d4439882210e221bc411086d121644584848037006c24240118022121200cc019090900764ea801c909f272400e484d93ba0072423c8c5003921164ec801c907325ac00e4837933e007241ac94d003920b64e2801c903b274400e480f91d60072403c9cd00392016486801c900324bc00e47e7937200723efc9bd00391eee443801c88ff) (ReplayFast.packedGroup 6 0x1ef43df87c5069a29c43d6877114c2206c0758359071606ac27785d104c2097c0c380b5004a2992238c51b08e2332447f899b01ea0e6c0f383bd07ea1ef43e08a710ebe30a45f18a2b19e714f44f84cc98a363324472894701ea079c67687030e0226444cb857d07820c6c1fc834b0f8a08d440d88850b9a261c29e8c769993146c1de8cc90e061c0467488e111ea23ec0fa831b07f21ef43e0834d14e21d7c0758c2917c623cc29e88ec99d30ef40f38bf519c71ef43df87c10f8a29c4530875f10363352664cce9077a079c5fa87bd0f7e1f043e28a7114c21d7c40d80f517c6146c37786f30db21b6c3388cd5003600642a787e688e30b244c689bf13e6287c47883bd0736079c5fa888b0f7a1f14381870114e21eb455a881b142a286c527838906b20e2c37c82eb0c7a097c0c584708f1732cc664878b11b2266447e8961077a03d40f38b4b17ea21143de87c114e21d7c1a68c2917862f8c07180df1452290459e89ee8f1732cc1648ce311b622fc45a83bd073633c4381870111a2235c18d8bb50f7a29c43d68ab5172e0d641c583890df21bec130825f0312061c31e82b50b5e1e2c09a4cf18dde1bcc36c86db0ce233be00d8019108d338e6598ce311ca266c07a81e719da1c0c3808991132e14ac2be83c106360fe43de87bf0f821f1453c8a610ebe206c10e84ef0eca05a42e885cd132a106c4c38051097231dc21e845c99db1bbc37986d90db619c4675c01b00322612671ccb3077a338c47f8ce90e061c0447a88fb03ea14ac18d83f90f7a1f045388ab50fae30a45e18b9706b21bec47988f9024e09742d48bc50a2e23b4219805d179133a637786f30db21b6c3388ce7803600644074ce3877a32cc07a81e717ea1ef43e08a710ebe30a45e18be30da6336c599ca2b14862ccc4f84cdf82d2058c02980571951336e07a81e7077a2fd43e0875f17c61ef45388c2917861f1440d87bf14c21c0c3948cd50a5628845998a2e99ab03d40b4816300a6015c66a857d0ba213bc254840f195133564e389fb195133264c688cd143e287447883bd17ea1ef43e08a71156a1f5c6148bc3142628646518a1b11161c0c50a8b9706b21bec093825d0b522f1428b89e3086632e602e852f1791222e37786f30db21b6c33884478036222a0cec9cd033a111c483890511ba248c4908cb91882242265cc8b701ea146c65983bd03ce2fd43de87bf0f821f145388a610ebe206c6148169122e14f429d890f123215f42e8844909dd111e0ce89cd088e25044a188b9124e301c620892a980f0dec46f80f51252146c65383bd195a2fd42a7853d0f8224e449b875f02622fa2223c19d139a111c4be897f117a25944718c071882259a603c3a301ea146c1c1830f03ce0fec3e087c50ebe206c0b4805d12da153c29e8975197225ca223c19d139a2e3c4e685b9088e2cea533c26119911dbe2d485cc888f32f422383a311ce23fc3828c06888f32f428d8a670ede1c1466788e70afa111c666c53d19aa26a2533ccbd06f6146c47f88b113b6283c07a8a670a9e14f451a8a2b0afa07a409881630eb61d7466f8a710ee20f1c66d835c8edf32f428d8c0714ce153c29e876f199a15f466ac5af18a9301e60388e6997b2604620899a94cf0dec28d8cbd198e27c445889db141e26d4388870f146a291c30e8a66997b03d41bd851b19aa27c445889db141e0174368860914ce28d429d8ce51455299e02e80f506f615f40f487650eb61d743b08a710ee21cbc0d58cbd00ea299a66ac0f50a3633546038ce299cb04c46604ce382620dec4d08ce180ba330266ac51b0ede14ec6668c07088f07a42be80f506f6220c4ce89a3134201743b2875b0eba1d843af8a710ee229843978817035613bc2e88075088e32f4533cbd314cd333660389aa8edf301c4d445b986f6146c653830f099a275c505899911fa0ef407a81e707e61ef43e0875f02d233440b144cd861e329c28d84cd0a9e14f42dc88e511ea23cc0fa8c368b730c3c1bd80f503ce0fec3de87c10ebe05a40b18131131e270c4fb83bd19a113361878ca706f6146c65688e510d623a447683bd00ba0fcc3de87c114e21eb455a875f185223cc29d88f503ea32ac0b380ef01f204b40dfc38907161bec157855f0e3d06764e68ca50ede06fc666819d12fa25fc5cd8966833b0dec0ce852d0a4214ac66a89b3149227bc5148a330e1613342ec86ef0b721b6466cc01b0032211266ac6d3199e26d43888a34999f1c1438189aa999b24244918b9b124106fe4a08943173624aa0cec1bf03391dbe46d88c105972e6c46c41bf837e26641d188fc837f33341d18cce833b067466c89b313ae29244568a0b133223f407a81bf0e161c245198a45079615f40f4831319be058c0b481270262334466a8a290ede1dfc409883f0c1206ac2e685a90a2e10f452082650cfe0a34165869899bf1d6c3ae8a710ee20d644e48cdb8356097c03a8a66837f282c45689d70dde1aec1e58cdb19822e5c02980570f461ea43d7876307160e240b181bf03120abc66ec2ad14c9336e09381311452144c59e85a914821bec54b8bc299b31b4c6628cd78e0a32d2537ccc114de04c44d44cd5879601446698a7119a22e5a669c7ef102613bc2e8841b0972118a668c05700a629c46544cc984be1e7a537c3cb198205a4093875b14e22f0c1ac8a6f135d))) (q (q (ReplayFast.packedGroup 6 0x12d425884b31412176c18d89fd03ea0fe43de8a71172e30a40938c98838b0ef400c801b003a201c18d8619038a10545cb8c2917860d64093882d103a097429d85190c0e16ec054868c838b1e9c53887a50e9e1ef442f86a107f21bec25c81f50b52176c4274093833a32cc04988e51316263445f81e708e21d9c38187011322265c29583c10636338c1fc4093833a32cc1de80931186219c46588b508e20e6c00f87670e061c0446888d706362ed43de8a710f5a2ad45cb835907161bec0e280db04be16bc3aa4093833a07943808703077a0b24659888508e2007c0048cdb11ea23ec0fa831b07f21ef43e087c514e21d7c3eb881b18522f0c5cb835909d623cc47c812704ba2f144764009877a22544df89f311e20e6c5fa87bd14e21eb455a8b970a720d641c486f90252024c12f863d00121e3c15a488593ea336c47741e5833a32cc0f2851b110a12d425889f511de176c67441e5833a32cc0f2888588e21d9e37786f30db21b6c338801083cb27d44778c8113fa14ac674419d833a07943b38885128d1d9e3b3888511751d9e3b38925110b045c0dd803506a51f6e3eb881b09d51d9e65984cd877a1f8c3de8ab50f5a29c43b387c283cb32cc65381e511ca24a44c688bf03ce16e407a8af3058b267c65541e5833a007c65981e517221c0c65382c511be24d46748c0715e50b1626683bd0e021c0c66487bd14e22f0c6148ab50f5a329c1c48b9717820d641578127025204b412e888519b60b145098bc5143107960ce801f19662e441de8ca703ca237c49a81e717ea301c07a8af30f7a32ac5388c9c899b13344e888f083cb0ef43f187bd156a1eb45388ca707122e5c5e086f90df60abc094812d095e16a444281e5099a27420f2c3bd0fc61ef45388bc30f821e0c18785d90d9e0b1431381e5139e3342162c1e7077a1f8c3de8ca714e227243e0875f0f8a0b143ed852b1959221647481be8fb70c3c47889e313ba2712162cca7142a23d40ac8cac833b06741628473014602ac23d8953011a06ec0db810503310b1665982c50fb624a44c688bf128e0f0418788850e061c044c8899703ea202a442c30f0dde1bcc36c86db19d619ac24b84a3132e264c0dd81b7047e03ac082819903aa176c4c881f5110a0fe44c387bd0a7a2ad463b86fa8fb7066c65983bd0fb622e446188670fc61ef45388ab519ea1c0c53b4cf5877a1f8c3de8ab50f5a29c41cc819b0de6194c6528b9719ee036c0e0823d037d1f6e1628cb30fb52a7638088758c421b423edc3bd10ea1c0c3808cc90f7a1f043e187c514e21eb455a875f0fae206c3ed876712622a7449c893f199b07d42754767877a27245e18c29172e2f0437c86fb025204b43b34875877a1bbc37986b90db21b6c43a8a710f4a1ef442f87e30df616a4569866b092e176c6644ad38032006c4004875877a30a45e18b9717820d64094812d04ba098443a8935126e24f429d893903ea333429e8cc915a624c2666c6210cd6180c00c801b08292b4e3de87c10f8a2ad43af87d710361be4275867b127e188430048758fc61ef43e187ad156a1be43b386fa858b32cc56982c50096013443a888110f20c3c1cc83bd07e61ef43e08a710f0630a45e1889b114e2f14651888f1156017430e8295193f08d41a54ad3833622e445f830f07320ef41f987bd0f8629c455a874f1786235464f8a7791a22e5c37d8ca5038a16bc2d680db031a2c5c09a42c599661b4c381870115a60ef41628cc9124a25544ac895f0f7a1f043e2830f073207d4538875f0fae206c61b8a77172e0d64275895712ba049c12e8bc5129d2b4e494898d1322265c18781f50782202e1fc87bd0f821f145388a790ebe1f5c40d821d132a13ac4c38c2906b20d6c569898e89d714ac02e861d09822f8c22884eb0ba10b161de8cc90f7a1f0c53887ad156a0b143edc3bd178630a45cb8bc106b21be437d8127025204b412e82610ece24dc5e2893c8ecf12bc0cd830f073232941c481850abe0ac40db818d00e21dac3b387db0e8a202c344805703e21d0c26385b6858b0ef466487bd14e20b1454e4cc98fc624e449f8c9383ea0c6c1fc42c5877a2e5c6148359024e097416289e5126e28842968399194a07d40c28c9319550b1666686b90d761b6436d85130b522e7c2dd86fb036a06dc054809f10ca03ac08282c5011a298c23a8233046a1f8c6644ccd8de2194c67a86bd09ca105c6668647046608d467b8cf98d8e24ea67bc30f073232941f981850f7e06dc3c9807105a933d62898515173e11040da810518b21052666c6bd09c6139420b801b094606ec0db80eb030a066405482c5046608d46528cc9926224e4442893e994b0c3c1cc83f307161ebc3df4a9d877a24d450a89e3061e0e640fa852f07e632ac3de80eb0f5a2a740da49cd94e22f0a3f1c30f0fc506761aa89cd033a329446584cd1265330e3828ccf0afa146c1bd8ccd198d32a60f4857d0a56330c5d1478b8dde1bcc36c86db0ce233623b7cbc3155e0a3229cc3cb06f632a45cb447199661e2c28d8471143a23644cc88fd12c20ef407a81e716962fd442287bd0f821f14538875f10360d346148bc317c6038c06f8a29148227bc29c843d146614642be876e88e3146c23888db117e22ec46688c310ce232445a83bd073633c438187011696234446b88470afa07bc18d8bb501aa) (ReplayFast.packedGroup 6 0x3102120c6db03cb006c00c80111069078665a89a6838b006c00c8011106d0566260852b10321d8443085d117c61be42bb857b01f219f452f41578f121f72049c1570796024a0abc94915f2254c5ee86ef0ece19a433886db01b3006c00c883481270b2405f87050126269a05fc6f3017e102c16d834a817f1bbc36d86f30ce219a44d287670036221a049c37b0e0a333c380899d134614ac4d8815902ae09041bd80331346267444188e701b230a45e18b9706b226a44d7812704ba2f144d0805d0982024c18e81c517c603ac0da81bb030a01c41c587af017d07163ad87610f5a1d0c1c580711929024e02e837b172e04b42958539197603e404940d98a561e8c3d487a5038a1ebc3b1885f0ed60e2c37d81c30abe03620abc37b0066268c44181e903c207cc3a2809b0e921dac3c787d1000630a45e18b9706b226a421d89af024e04a40ab825d178a26845e487d30f5a2ad41c586fb0abe0632001c7a30f4a1ebc42f838b07121bec37c855f0c7a000a0acc37b0e0a1c044d88033199e14ac4d1899d110605640f283b90483331c07a8cc30afa29bc028805300ae14e453887a519a6217c31386f90cfe26ba0f2c37b006614ac4d1899d11061edc3dc87cf038a30a45e18b9706b226a421d89af024e04a412e825f0e422f1402980f91342024e0b48093179107163d487a51036217c37d86f90b6216b433e87450e46131c2bd85d082b307a40f081f307721ed43a0403384c21a041ac8a970df100261aa88c10e0a0024620401f8de61bbc36c86db071606140da81b70066128c00c81228013232c00f400180022874365800113320ef446c8a1d196600244a083990fc61ef43e08a71156a1d7c6148bc31452290426685b911fa079c07a81591956058c21e81271742145a004c00112c228340048471037f094c1a5400996960d3408b810510890006000800916c1024629d86ce80130024365898c810f262c144400999660e5c1de8009168a021c3658895137e27cc49a87e304761ef41a48a710f5a2ad407980f70121021e1de879b14ae29c43df8c2917861f8c1fa83f3126e24f40fa831b127206fc49f4009872e32cc1648b45010e071436588f101e60d241208008838b0ef43cd8a5714e21efc6148bc317ea0fd41f988f311f207d418d88f511f606fe29d8ca2810f32cc5a282c9077a0e5c0cd81c50e061c0436581e50f7a29c43d68ab5172e0d641c4838b0df61be4094812d04c2097c31e855f031a1e3415a40019966000450f88db1336258c0438943073206fc47f85b903ce03d40ac82c4837f066c0df88da81232e5c0948090837f0ef43f187bd14e230a455a81bf172e329437d8129025a157c0c685b70eda20420dfc3bd0fc61ef453887c10ebe2ad43d68399143e07d42958a0f13b622c450f8cdf01de03e4048c1bf012214e2234c627085314f43674087810e287a211c05d063618745fe419d884228f20adc6f9071a0bac31e809b10761a22043c3bd11b632cc04388ff03ce03d45fa87bd0f8229c43af8c2917862f8c5994087810e0d340828b4b1099024e3a58760800332cc0ce80930002262c4c688bf02b60a263b38cec82b71c0c3808991132e07d41e0831b1015000600088bb02b6021e04381170375056e5a58153108d007e3b38cf080030ef465981c50e061c04000801f010e06ec0758117129625444aa895912be07d4295831b07f21ef43e08a710ebe14e402b816880031c0438183bd000205740fa822306360fe43de8a7102ba07d41de822306360fe40ad8c290f821f143af87d71036088c27582890a7a255c5a5815310590a264a78b4b02a61f9a111c95f1696054c00e415d92b22d2c0a9884e82b725545a5885502a704141a640018e021c0c1de82c9000230a40a989f9096a12cc63f4001877a1e8c3d387a914e21e943d78a610e5e1d2c3b187d90f7a217c0f283bd03360d5437c86fb095e16a400081f50a5616bc2d885ad07f20c64185831b12be289c454809b0e8a1e3c3b580d9071a18f415a821f003a041427281b5155a144a06cc18d01b204a40b14001895e0ef444e89c714620c6c340867f0cfa0fe40ef81f10e62026c3a287490f961e3c40687d1000216dc3f285210262142421c805d0c3a107425e8450800311a42ae855f071a0ad4000825f04460a2c146805d02ba056c30c842909dd079650a8c931435054e1de8bc318521c043818b9706b22f04093812d04ba09840f2875502a607d429583f906320c6c14482871976281c4e98a27147e299c5e280f913da05a421187610e9611320a9c3bd06b2098412e8b97025a049c5e08bc31852271c4fd8a21145e28c45e2831b13ce0fe402e852d0c3a07c40a985390e8a32ec211880d089a1f4c3ea8ab514c21bec277855d0b6d1d5638087bd0f821f0c3e28ab50ebe1f5c3a7881b0df21bec33d85a90eaa07d42d688850de21ae435d8513144e289427586010c4e2792442c52b095e194c3348671110a0c6c33e889f1386288c30c86a1174e12fc573489f8a2e144c02784e309ca006c20b4885944e28fc51c8bc50a2e27b4219805d0c3632423aac703113e2564510851309ca2d2c20b41e5942a286c5098a1903ea0c6c5e283f913c61ef43e0805d0a5e2ad43eb86fb179216a42198516838b32cc37786f30d721aec36c86db0ca619c433681e50ece071436941e5877a)) (q (ReplayFast.packedGroup 6 0x1e6a4eec6f30dde0d2c1a686d90db600e433a82570946005c113812106d62f3c0db4881928a259c05f8c4081b3036440843079102021c1a5830706990576113803904ad03665c78cb702ba03624e8c957113f0efc5bf41e592a607923cdc295052608d412e834f06d603ac093816488e30e0c476879b03ce03d444f40d987060c6c3798653077e11c44ab80d9124a1f8c3de87c3156a1d3c5bf86fb12b216a42ec85db0a9e12e44a7861d0d4111c61c1831b06961b441a682350c1211c43e08783051a09744e4c36706d6075c4e2c0df029911c637783bf0db21bcc1c187e30d8e24ec33884708bbf24c44768b4b020a1f9a234c1f503ce23d20aec38306361a3c3798653077e057406c892507321f8c2e287c312ba1d3c234894f0c3a1f2c3508959097214ec2ef40d992a61bbc36d86d90de61d9c33880d882bb0e0c1a586d30da20d3411a853b0a7a1824075803902ba1f043af8783052a0a3402e825d13ce0dac0938be882bb0e0c1fc8bf5199207d40ae88f4933f25bc00d8011003220e23e5c383063607d43e583f88e531c0439488b18d8e28e244fc28d04ba2f3244dc22311f51ca639488109117206c2e648878a562fa4442c50710771fe43ad48118d8e264a406c2ff0fbb089c14047db89821a7c425884310921ccc3ed472980021ca466b47d1829216ec288415982b21a7a3dac81b10911ece08288368e532e3c18d8cb70e521f443da8c9f0f651ede17f82808f670efc18d87030f661f743de8613156a28bc5bf8a248f6b0c6c39487d1193e1ca41df831b0fa21c0c3db87b50c4e1b5428d83830f661ef43e087f9156a1e0c4068b7f0df228b433d8619051a09741b58c5b0c09203644d8a230c320a3412e880b95c61f56605836a8f6b1c0c4f287b513cd1f46381895912ae1ed61df85af0f8e1eca394c7290f6a1f543e8853d0daa327c30483bf0fbb1ed41c1831b0e061ecc3de87c1156a1d7c3c1828d04ba0dac0938003145e29fc5f447d5877e0c6c38187b30f7a1f2c55a8003145d1ed618d87b512b91f4618d89eb0f6b19fc1df86f910b21eca394c31b0e061ca43e887b50f9601cc3cd47d1846a0d2c4ac47cb8f8a206c3e087d70ebe0e0c666479b846a0d2c4a747298e061c143db879b0c4e1ca23cdc0730f351ede1c1831b00ba187414a872f0f861ed61df87b387061c043818cc907f22fd40fa895911ea057408b834c8f370e0c18d89e713d207d41df86190daa0fe43e08783051a09741b583670292143c1f183030c091e3e5bf8972860317fc30183010d191e3637b878b951e14123aac5770af61f9232fc3bf07e517161df843987e60ee642c8002860f00e412b8017181d067626184bb04790566424881b0ba101ce29e80098c4e1b52001c67f0df100060008009143e236c4cd8a4900e61b2c00140938e561f3c21c40778fae210a001c96314fe266c1e5837b141e276c4588077146a14ac0018a4701261e8c3d487a514c21d8c42f807b0df61be436886210c5a28f452189f10d0e1a0c5f3857b0479024e1bd8bc310ea290a03bc6d306f6146c29d854f145627c40988ce080071a3c4cd89b506aa000c164840b17e61012001c52b07960dec50789db1162000c6148b9706b21b4c515812904be14f436889f1147a182402e819d098211443e987d50e962ad453081590df617145f340738d96292457c8a7f136a0dec1e5870f148e00cc3888a350a56283c4ed88b101260ee46148bc3172e0d645158a43024e04a412e825f178a27c430e84c1060e2ad437d86f90b5a19f403b80730cbe08f2183c52b06f61d6c03d830687730c4c50789db11621e9c3d487a50e9e1d8c42f807b0df61be42d7867d145608f432f84bf0d42182430e8cf30da9024e4da8711146a14ac1e5870f148e0dec50789db1162000c6148bc3172e0d645158a43024e04a412e825f178a27c402e819d0c3a130422887d30faa1d2c55a8a6102b21bec2e284ee80070dec1e580330a561ea453887a50ec6024c42f807b0df616c4398809b0e8a1ecc3c7876b0772000a004c00106aa00244c089990e0a021c65e4743802233aa392c6270c01002600483c68b73283437986650cd6109c266c6db0ddd124633686f2884f004466c438d941a1d9c3c542b581361d143c7876b056a06341c643c7967628721c3c65b147508f62d685b115cd01ee02b81f302d101de1bd8b97025214ac0398539047a01ea039c31300ae07cc26381690ec21d0c03b807314bd01ee1bd8b97025a14e43a480530fca12fc2bd807b084e1c9424842af80ba187414a40938afa07a41bd80330a561d6c3f78813099a293c2e685d10f4a16b442f86f90cfa16c42638ae6803f0dec0b4816300ae1e7a004c0010012024c1e5801e81bb0f241e3872b05aa0b3c03c8387055e1c843cf80dc8513014c148401f8512007a2dbc31100ea0b5200fc37b0d96157449a823b003e1e8c3ea885d18522f0c5cb83590df61be45098a19024e09742d4867b178a278c02e86ef178a278c35c86bb189a14642898601142a10cc28d86211792286a00fc55d126a0e7c4fa834514ae1ebc1a4801f01e623c22aec9f50ece222a275c933127e19ac25e44cd8a5617041bd81e919a912f60088ad288e31bbc36d8a010ece006c162c019100d0a263828b268127024c14481e08483254c37986ef0cca19ac120428986aa) (ReplayFast.packedGroup 6 0x360c0b287a906b60f045d4cc11130105964c781311ad2241c6b180eb0ec61f640b28ba900ba1c0c6188986933736144cd8d8b8e021b426c4c9470d92264a6c3c99b1b0b1b044c94d838a361b544cc4d699ac6264c36486c7128e26340848d6906951d0e4c5858b0e8536060f481629aff20444c64d7d8776204c6bdcab516fd34e621a8d389af32f0c53983f89a8f184c18d867f1a8d35de3ec882e8f6f1edc1b44d7586ee0f046854d7394e20f0461443f18f820fc26b8c5970de535be2c987030ddd35b614a8bef02cd35ae1698d2c9ad3094412589849acf09441a94d658ba21ed43504d6393261b241a68946884714bc2114d618e9620626afc38306360aba6aec6d90ddd356e33286ec999710d46654a6994d20a4a604cc0907f51d0e2ce87429753263c63b8ba899b30e7466c4d59830205fc10181249aaf0fdc3508d558e9e1f0a6a9c5351511133e0f2837d1881129626784a486770be419d4d5183220e4a691cc291a46326a19dc22d05850ca619d83289a9f1c3436786210c5a11026a6c3c106b5352e01c81209a8f09941e08d469a930da41b583bb04ba351e1fc85f10e9a1f0a5f2c67f0bdd2a1612e8be484c717c42f78263150a10da6a2c34f06d20dac11383db0501350e0e5814a9a8313e469fc4fb1a7b00ec21740f180a603c40b44bb798da0d9c1b4827d176d04ae097812b14c934ee11f8bbf139a1dfa69cc61504ca0ddc69bc5f310622b0c5e14d35822a0d4234bc6f7158e1a5a699c75f102d34c63a786a099b30ea41d683af128e24a4472834b049a33641a64d2f869a0d2c1268c909a5b16bc37b4d2b86f63452694c16702d2049c075836b069e097411a828a9a4f0ccc2054d25870603d40f38be29997332c1ae4d238fb21ea2690c8df02a6200268fc8f9022e342268ec8e3022e20e268dc10506a1346625484ab198601dc22747f58e961fd2551c31b1545345e1bd838312cd34561e58a989a272a5c6144d1198da1012687c94f0c4e257264ec34b069a094c1268c9c9a1b0f2c685cbc3152e000a2b0c18b0ac1342647c81051039341e21d844e9a0b16044784c91822e041442a43c9825a0f223a0c7c90e82324457346238c46340e2f1827b0c01340634286f8978322a44e98ae690f72f0443d48a193fe272c4508ae699ff1bbc379866b0cca33f636d8c409817102c605840497af08dc390805317ad33ee0c6838a846f08dc12f828c99ef0d64533835a83e307c43954aad955a059a60bc053048a0a52110c29504420a4a136c26d05252ab6556829287930f241ad44c9982e132267aca110036004400c884c992f19ec64b4cf383ea0fd2678c3bf06360e5c1f9444793ea111a66ac6db0db2232c0088cd499df1b6436d81c499db071433589b099d719b43388ce99412006c008801900390b1651c8a010cd6006c00882c499cf19b451c4ce384ba17c2670c6d90db6079266fc6710cd2079266dc313063624aa3a0c3d307a21d0266cc105022e261266bc05703e205a266ac8cb0db21b6c6774cd3873633460f783f497ab09345ea801a999b041408b8846999315dc2e64cc7808601040b34cc3895212bc34f4cbd891612242774cb3882e106435f4cad895212b42e74cab8e161c245184ca59786056a64ec105003932560f98c948ac315dc2d68560993312bc25686f6992b015c18e84c70e7d2d162d88b4499270f34648c6810df100060008b149883244c6204c7f90c21d342f74c7b972e1e845f4488784a60d4a3bdc1310b5e221a1dec3bd07ea1ef453887ad156a2e5c1ac83890716303c37d86f9025204b417682250abe0634135877b0ed5316e1cc839b06960d3448088dd007204145a588049883004400d80191009303e1df8002800300046034c0b87ba2eba603ccc5143d05660f4857d098205625fec54f00112fce1dd8368979b18746314bc98ef209b2000c001078d2e8633f86f68cab19f432a8698968b0f3c37d4ac98c2619fc5644085810a0b1a599c0a9013e0d0a579c67f00060b4e563869881b30aac16940bf8fca04bc3a44001800203644b880bf16bd27761df87e2888f0044223465f877e2fd205fc8cd131a2bcc36886090aba24d44ee8a1b0c5a278c50b805d047e02fc2ae893507060c3c1cc865e93bb26344668af30aba1a3c4ee4af38e0a1c0c38089a7142a286c1c181f5077e0c6c1fc87bd0f822ad43af8783113e000c5098a1900e6278c02e861d0a5e1e6a06cc6cb01b12b4e205840507ba3092556c25d024e0dba0e2c9a5038929de0088ce6913708ec63d47d18fa21452394c7bd156a1bf2111c3c3078a1caa06cc0010e5203641118b5e911f1ef455a889e8cbf302432f488181ea15f45568ba28447088c44080bf8da202fc37986ef06960d344ee86a90cca19ac36d80390816095c4d2801a84472e3c1118cb688e31b1c47b422394ee1b4430486d30a361bcc377834b060e0d3436c86db046a00e41df8ad30a9e226c238830f09d619b4111867114120064090447187060fcc3e08783052a0a3402e825d08e2223c0828ae291370e641cd84eb0cda226a569c5590c5a22c2556c75d14c22f9a53bc6d30a76146c37986ef06960d3436c86db01d600e453b898b132e19ac3a14a77870622c4336866b09d6095c1878399044e006c5e681f513f90366394800116be0364440868f017e2772537c7890e66)))) (q (q (q (ReplayFast.packedGroup 6 0x2334468851d119d384e4a48375118105160a283689c2325fc36089769c1f1b044694e0d94962512700c927062a25ea67dc63300d60aa2034c069055131ae3b58cfa83a307d41c18df881ef07440a6405581ee01540b447d584f60daa037c06f030100b60be802d03011a962fc84408bf717ec484837f116d17ee1be8381118111661be837312cd0ea650a832f8d8e28b2064c2a101920a920ebc2771c02075c1b386290daa0ea413b83030766180c027832e876730c413b86290bf636bc03086a5054d0ea613b86291b5231ac197c43f0aaa2b8a0ebce010faa18a436a827718e60034009801706d60d9c0eb83a91b52116415282a704b20bd419743a984ee0d9c1dd836b0276075c09380131c021f5431486d50a3630c463980e70e1a1c3c38083290c4a01441d483b3146a1b144ac43b38766382e4ad8e098d82258a1d9c3b31553234c36088da87670ecc0f480f302c21d7c3e08aa887670ecc1d389b4955307a45548e07935a2ece36089b495530dfc1fa43a991e622d447a88e111ce23fc2d7837f07522aa2073c36706060dac0738daf17661a32702c2771b52380e287836a9c0318a436a85350faa2d7a030c04904ee18a46398da90c061ae42f1836b06ce32cc0eb830300c202ba3eac6290daa09dc639836b06ce012c0eb87d5168e143c6d4860306061ae42f18a95015e32cc19480610c492d1e13b836b009618a436a8ae317d605cc21f8b470c060944125841888b3116421f4a778d8223fa3eac2770fa923be4778a769bff18a436a498f886a148c2d7898e9a83137429885931a8137f61bc8bb49bf728343358665084d37e602e852f02d137de36e86e119e937d617d82ff046537ce05580ad07cd37c61d1838a9bdf15e42d685cc9bdb13042e44337866e0c9c63680af1bd704fc1b64de982762c326f3c1430a6e2b2a6f2c6530aea1bca0cfc19f034617426f1c5790b5a17226f0c13f0301377e2d1866b0de1377610481fd015d376e1a7802d00d937663de8cf29baf137429a84fa9bab07d41fd4dd38c162bca6e7c5351b9d374642c8cf29b9f36cc36a8629088236f26e6c88502cd372e38886d69b9310d42854dc783e60c740b386a10e9e1d82532c26104be2992665c1310a4e332a6e2ca631005174e6ca85d309f52b6e1328adb0005370e5618c289b8307d45bf81670e6621926dfc6fb15e217326dec4dd0a6a354c5658d9503b213ec2b185ba95b72a5c1af4509826210d4284471d82362b6a169c2d30df1114607780f90e3901de350807708a136ee08785009b732ad40014b518c5e2d426dbc5410da5315e2108c569b6b15245bc4d99841207f46368d98987730ec0b443c5878a2b9a6d9c633171136c6340867d15cd36be2f0868c97970fd45e581669b5b13043088b929b5707a45414da98c5218123fac7f508a1369e29e8b6c9b4b08d46af472d8e5a14126d1c51306d60bfc0ed83e297cb182c5f24b578c162d5a60fc67f183d368642f86fa9b3f09ec1b74d9d8dde1a9c3784d9b9aee142a6cccc250805365e26085ce95d32ba41ad4d958a2a14440ec80df0295364e40f881714c636341fd4d918d261be26c7c7d90a0d36363c1875f02d20d1c14a4d8987f6361e56885ce9b0b145c62981db19192a461b3836b0776049c548473d888614f4220407f8e621cf403f469d87f2355434e4d8387820d626bfc44b0bde29e43e94d6989ba13e26b2c12706b5358e086834c9a4b20ac688c85f00051e2e21a878a99af178435f4031822613f4018817e98ef162c27d44298c5a10a2554c52519e62aa43de4b078c5a2c1a622c6330da130c631486d098332b441fc4ba987f221645d54b238982187434f49998982266255dc65b0d3129d636d858b0ddd266e2a48c18810f021c49449998a5217424c8c1f51575263e2f7882f13131f6428249878a5e13043f8c0f503d215f43f84985930a344463681fd1646100a4c2c209066e102a4c1c6d90dd921fe1878d3a9077175c0e785be90230ddc18d83c114e91d0e1c1831b03ce311469241239afe36240918d63021204744c241239332048c6c341658a8a1b4a0afc12702bd048e09186091ad2241c6b181650e021c144cb8981063620444c68743130e189c4c989950d9219fc4a3811b022a2d2c4728ca7117e24a41c1865b1546355434c4743902226340b2870513021c0c4c88701132e35a44838d6301d6264c3648947022a22fc367c52f070621fa0b2c1651afd0c1e2be84c10a5207bc6b241659b121b3c4cb812302ca0c1c4c9416582ca021c3348742860f358c08a88bf023623943048d69120e24a4189823f15561b4c4c7851b0a8a13dc2a48991060e261c0f4896500ba0dec0988d6c8d9f264c363898d1316059433586650e86133400d41658dda1bcc36c87428247358c09188bf1afe04546c441239332361c4cd89971b0620ec0b28c1113021b3c09186d490ff07d418d805d098218740b487610ebe1d3c3e088170d3e0fe437a85ce82471c0c4c881f502a2003c00b8d69120e358c07585350a7a048c4c38c9f17e11b3e36785351afd20ee6b4890707062ea20b2c98f1336265c6c1821f1ad2241c6b180eb10fe260c4c4816512ca1b443818705132231dc4c081f5063620ec61886f710ca298c39983f902d2335c1e18053025530c633d867f1a06265241dc5071076058a0b2c98f0262) (ReplayFast.packedGroup 6 0x29e467183669c43168c3794e0d860a100a700c6530dd9373e6e78e011c1a15245af4e0d9b9e383448183831c8a1b4a70fc4e916bd38361c08b1a9c03243c1c0894e9b9f054407b8b3695531c144c247d19526137429a862908821ade6a987d109af11dc2b18dd71a7a13e2152c15109ae1adc07b82a51d051ade4b0837512f90a960a886b71552304472182a495532aa41ba8be78d9225da554c4d70c523a046158e1f02a2170443c8dcf16bd135e26b894506f6240a26bc37507022412152c4d712c50a8606480f70d6e0a8455482a518623a143588e0d17ce14bc2608c2b1cfe2aac73e87f11cd638841bc8b2102a6380441b4e0d8d8e059473e4c2b8c2219fc4c742a58d6e0a946154e019b963882615c0f701921adc6158e01164220da700c6b70d622b143638e7c98572aa4150837918562f9c358861714aa3804493865b1c1a2c8441c4c2b8e0630aa706c379155239ac1838e0c955325ec1bc89b0819330b4535870115520324615cc2b1ba53886471837911cd30ae36086b0968f18342f94897802e30aa064c0c9155230b453587011c863882064c897155229ac386862f01ee1b5406485591d121c045a38ac51099262621a8988968f18bc36a851b0e1a2d1c1a64d059b7e16bc5114b478212046c5a3882d109e1f9c407881d0b5e1cb66d584350e5922ce3fc8504912f2aa4535870d185a18bc34780f7152622cc4f18e531c4e285444b8e3503ea14bc06482a510aa13940a3836b06d209dc1dd84411d2216a45cf8dbf1a0a03a2459caa914d61c343808c2d0c5e1a3c07b86c31cba27c471089b5116614bc06481f5054a2134272814706d60da413b83bb08823a442d48b9f01d2041471188fe854b09441a540c9849609c406482a49d2313940a385189c0b381436a4e8f898607dc2e84e8d8986173a745c1910371309e3068c269d13094455c4aa994d61c04554478b8a4616bc3c58b7e9c1b2b1473e4a5f883e109452f4ddb91a215143d94a4b8b5e1412152cddb05491ade7068a4b11811ac64d6837912ed135e74488da892f1ac435b8497019e135a744c37512fd3a1e47b81171ce13a164d7837912f13a0e4b68375129d3a064ae837512f139fe4d4837912e52f9e4ba837913551fd621084c10fea2f9a73ec97106f2269a73dc1f50982355a73bc24b04a2105a730c59f0b1a004224cc4fd09f612642174e219c42258a725c04b009a0daa6e9c97f06f226d2150c9a106f225b2017c2a1005e0a9a414c95906fe26aa1f5c8290d3103de1f58e4b12b60fac6e98db301ee1b1c71a4e4b87d6374c07b8db30d9638d207bcc450c6630446d98dd307d6392c36180f69c972d844aa40f78c663044725896281cb039407b4e359c6a255272fc95d06fe26ba72dc6cb142938c633f86570c16148434c83bb107e0d9c53c825d0be138a64ad837f135935ae305867f1ad5374e1f58b1890170f0c34386f887d70fac71447b38d8e2332290c6571ba50fae31987b30daa153c6d983eb1cc2369c40589a9134e26ac1a58521049609440f4883702a6239a405c6330f66304436a854f0a361b446d98e611b4e0d2c1a682511cb6075c09080131c62202a72dc34d1cb61b0c72f47b38f6639dc6d98e2c9cf31b044034e778d861eca73ac1531b962c844274dcb822e359a3d9c3eb1b4e18cc6d986d116da372c720854f0f660d2a739c3cb16fd0fae7308da706f20fac73a8db316da25c428d854f142a39cc50c882b142d39ce6d38e729ceb36cc50943eb9b4e0fac72b4d098d8628aa1f5c3eb1a113896360897e9a132db42a7832e87d739840fa8da707d61486290834b069a092c1288e251ce220ac6848e7383ae054c5a34e71900e041447b4e258b5e1484274819b0afa048406f8e249cdf0eec6df43eb8b5e1b0c0fa852106f225fc73580f50afa173440f8dbf0eea0eec1f583bf034e048c0c28e6d8dba0e4a735c8e302a60d2c1a6824b1a3939867308c449cd322c450d4e6785fe100a732ce491cc71b0451c4e618c661b5472885491ca6331438088b09cbf22cc08281171856213272eca350e0228c272dc897020a30ac6484e599426395e3638a229cab1b0c51e4e53943e1c0450d4a918d8e2852415c5af105619fc12e8a90999f269c18a893490170fa4382880b199e28f45158a4304ba20aa728cdb31c5d393e3618a169c9b26b418a893a9c970dfc6d986cb1c8120ae33f85f11b1e20ac093885f06d20eec5d54e499c921c3c3828a469c9326c438089b49c8f1c3438889b09c8b2be4721c6c50d82256a720c9a70e0a287a71fc6c1144538f627d84f90212104a71dc6c114591ece2748ccf180e1c144d4870512ce16bc3d98c5511cd333e6678a349c030de47004e398c9a0bec1614e37809201341534e3586fe269a719c3d5080538c62a48e2f8d8638b63608a169c5732dc4b847b39c1a092c12887b3069938a66d98b9085072bb41414a4b949622f2713c9a70e1e286a682c1051a0938965f98dbe9c4715f46df4e2186fe26d270fc97306ea255a709c6c312a9051663681449c1b383470989669c1b0dfc7064145828a02ba70ec6c1135931562be8c549c3725fc36189709c331b045214d8f8b5e19fc2f88d8f105d0d861e583609c2f1b0451545f18c1617c26e5c51b1c2a372c4d388c10a4226a270ace151c2e28542928a129c2f14ac2908a209c2b)) (q (ReplayFast.packedGroup 6 0x26b2782c9531e071b245004f0193ea3bfe3638a009dfb1c0c2cd86ee9df71b1c49a4ef98d8e286277bced30d92397a702ca371c0a28b277ac60b1de7196c18a8aa69de32a4c5c4843e9d63153c29d843e8cdf07d402e866e85730ae43608eb11696256a231c54f0c4e118a758c6c50571301e13d836686e70dcc4be445988b225241bb894485733ac476c82b91dae301a647ca79156a2f945d08433191d3bbe5388ab51a9a2f2663086fa85ef0bdc34642dd88a6181a15cc2b905ba0b8c1268ed916bd25ae5e4822285bb3ac404482dd12d53bb652486c512c13bae51d86c114913b665c98ed91d913ba651b86c912b93b9e3628a469dcb1b144af445d88c6117431384429dc7257c18d89029c4b3a9c1e08e249dc3246418d8a309dbf0abc26084109dbb1a3c761861712353ab635f8b7d0c0e137421f42dd8572005475880890106006c59785e51d5a1b7c0e98b8d07ca37d418182dd0ca138fe71f8a2a97530c6c5d44edb935626c44d08c2b135d3b6675886dd0b421bc476bc6710cd2006a5c9c24d150d2b1e0018ac717253b565168ed38d92256275cc919121e245c75c891c9da3257c001895c8f1f1e3c4ba4ecf8d82248a766c6c512b53b2e7658ecd146e184c51c4ecd8c1e186451f4ecb9236247c305891c9d93390c763c9631d8b1b2451e4ec39d86186430e89e89d8728e430d89ec9d831b144da4ebf8856167c27c4b8b81e6079c5c54ebd8a82155421f4ebb8dda127c377405b80b630f275ccc2b123d3ade1e583589d6b002c00a87e695cb11e45724eb38b1616744cf4eb183261b845c34eaf996e30744b842c185823ab21ebc66b133d0bbe37d82ef0ded07ce0f9805702cd0afe1eb82bf07213ab636f83948e4f191c3934081841202040dd4eab8b1e1bba754c6ed1bbe163c332899e827b139409e4ea7878225da752c7c719e53a8e50d8e5316f13a862c081ef0b5e148c6df4e9f8c5a2e2274ec2271099341e30e831b00ba0e0c29683f90cde1f04132826104be1d7c3eb816902ce03e422881310f3e1f342628d0687e31e0c1f84e61849a094c4264d3784ca183c69b4dc789f6398424c49d98c3627625ffc1670f420d7a337cbff0525052e26e8a891b2a076424c800d0295199e337866719e91a2e15d86670d161942497c193125d351e0328178905714744154cf180ae371a1dec37907791fd629487f499330ddc6a344238706108a33cc37d19e119ce33984790cf103761d180dc8e8332643a04dc7898e371a3edc61d0fb52f5e1bd8bd699ef0dec67b4d8d870236320acc52d02b1297e2078a5e8feb185c3fa419d895a067262ac52b18a936c62578db095d30dd45744a65808a2992095c043025516ce25685b29af30ddc6bc4c7b86f231ea11ec4ad0479397635e8e5c828b004c0a24bc1940e2f0260fc28500011dee1bc877a938321bc4e04b299c962ca244bc015112d147e3058c1e8a13147c2844d4f809e353a67fc70919fd21b6006886c99970dec66542a182a20a8265dc047197513ae67584ea90b7027c42d42a5854a2482648c11b192133360868ccc99d719a46754ce799ce24ea74dc709092112f649984bc884f28342134139820604e2352c04d0d4937de36f8df68e7b013c39e47bb809e1eea221c04f0885110602784409d3308b41404b1f8e022c7a6b3c1111acd2b860758ae09d2f0aec1ca4e858cd21bb26c0c1310a4a360256fcadf06b13a0612b83509cfb18bc38686d6999709946654e5f929e30ac4ab4e0593d230ac5114e038f820fe2551c3831545373e50e84dd145136be33486f28ad7076c2b585ba9a470f5c1ca82290585224e2d78d228fe30d341b580eb0fe101860308b31112534c63628a4897330f541b344578a32115c289489380c225823e8c119020e20d2152c38112c101866988e7d1636018473e8dcf088a0a942e08e85168214d43e8804b1126013c0528c528fe3049c0b0406180c23a046e78445054a17044538e5f0fa2286451b8a05114e130429786c30fe2290c55488f880c33a04152868f0c5209dc70286d501ce380c3018061173236ba74ac6c7134d3a066e78445054a1a3c0a88e95087e3a0274ace7d1b9e3a14749c6c9146d3a166158e838d92288a12dc3d50dba096a740c62904ee18140738ae39c962b8a21fc04f087d32366368c8d015d39f60a882a51b9e34c44818e7d10f211142e087d116bd39fe36389549cfb21e4222868f12ae10fc615895d0c5209dc30280e715c534c66988381070625246088e0a9cbb13e427d803b01be1062698ce431a6138362d78d969a630e041c189491b9e187402e8285098214bc152868f15f2258c3698e5d12ba256c69886d919c21b747068e7d06ce09f473f86710806101406683409cff14bc71088e10fe225542ce8bdc9cfb254c43c83bb07b60f746368e7d0ca6196c4928c25010938364a98879060a0c4c706892507b631b433880849a630e041c18af9054a373c4a489631cba25744ad86d312a621e430e805d098214bc7008d31077639f4189892515a61bbc3768d99093e19a447081e50fe2162c4aa4e7d898201dc3508421107e255455a853516fe255a698c95b1c0218742608e0d00ee34c421089549a633834369853512ae16bc1b383690bee049c35f84f10a0e1bac3ff86531a61096e12d80e506d1397614284450d1e39162f6863699c7) (ReplayFast.packedGroup 6 0x284438280a3186228142678a01015a18cc4f08c2b0d5e27f2056cf0f18222842055c96f1e1e11cc6fb8a11014602b405589a507ca360c4a98a5508fa3c5437849bb8e0a1bb2499c7030da5244e010873688fb133c34780a308fa11cc52a8674912300f421740a38146244a3efc4350a091bd6051891304ee18a463940a381462832337cd23072518761328b56894f0814200447b8ca60b42183c1f506360e0430e805d1b26365a051c0a31e09081e270841681473c44051870313fa0c1c49984cf040e269418d82851402186432d847b12de0ddc1e08d3b140a3c8c31389e109821a844258a6313222ed478b88ca88f711f423984cf0d1e19d405680ab06960d3401c82570452089c1b383e30dba0e543a986f0860f0d2c1a68d4b02123c02109c11106a5081e05187051e21028e3ef89a5060e25bc1e084cf06363c9c05189fd0dea27e45378f2481471f7c4d2830712de0f04267847308f611f410388ef1376224425380ab01462f7c465821303ce32042a7854513c2341c4fa43078cde27f461787df134a11cc23d847d040e23bc78189531e4e133c18d83071196079c369851b0da20a1405680ab06960d345f889c513c20dac3edc6270fb90c1e369851b0da21824239847b08fa23bc2678bdf14f615544fe89f50b4a27840f7857d09820c1c2e88653103e298c1fd83af0de62842103c6d3040e27f437a89f9099e1f7c4d2831b1e4e1f6c4b783c11412232c537cc35132128262a68f008fb73c0c4a98d630da2081c4fe8d55040e27f43ef89a5119607d478189530a36133c5f889e08deb133c3ef89a506363c9c7818953096612d46a989f50da6146c29e854113c2232c30e805d0f9607d43ed83c10dea25bc5378d96840f1f7c4d28f0312a630bc4fc8a09040e232c65489e10a9e1b4a654c4cf0a4e07745f8c34b069a08d40758bf0941312c425a8c810bb615142cd89f50d8628423efcf010fbe12c425a85450bae164c78847df9e26232c3ef896f1e06254c14284cf0d1e02b405580a313fa31544fc8a0913ea0d2c5628c1d1a9608541a0840a98ab12cc25a8f1894130a14267868f08f602b4051847d08e616bc6958c55024623bc1a581530d860d346a58a111bee0d0437781b108151f7e7928f0312a61b4c368828508f611f42398151141227f43ef88ef1aaa07a46544d55899e14f42a486271aaa27e26f9c82b140132a6239847b08fa0a1478189530da21b4c0a887df11de133c50489fd0a36182479384b3096a278402e8ca913ea354c4fc8df30b5e24cc6cb831314df29bc40f47df899e1a3c25984b702a60d341a581170fbe089c1158ae30c0e14f431b4f279e4e27f479488cb070628244d24f299e4e2f7c4fe4f278cde25bc1bd8f259e26232a337c4b3096a19bc78fc9f91e33354c780466f8da61b44267866f13c215243138d559aaa27d2337c5af0a063c0c4a986d10c121b4c500866f099e1304222851b0b8211ec23e8473119615646f98c1d126623bc189865b03d21a843da8d969be70d2c1a68d4b162604242ac4d55940220ac5024c2194f62d7a333cd550d3d133e50684cf134a199c4fe8a0994021abe5f08f1a8ccf283450084b3096a199c6f989f88ccf28043608a110a063c645048a0d096e12c433384cf134a1c3c357862d0b8218bc48989e10c4228144658ccb12de1b4c2ac805d0a5e1ad41998933140211ec23e847304b6262c37985a109ee23bc1a681e90746254c0798c209e33283450484cf134a1c3c789ca010cdf29ec78d44cf940228343338a09096212dc267862f0d5e1c043608a10899f0fa45008a0d0cce282425884b71e1e284438086af0c42133c4b78f1f1e25133e5048a0d1e1e284425b84b10cce1c043578621140a18b44f08913099e27f461789f919962f7c46544cf9226283450484b70962199c7878a110e021abc3108a0504ca0f0431689e10d6a0c1430484cf14023c644fc86d30a8219bc4654f19886a34da534c25d14d1133e1f48a0d141211ec23e84731e3218bc3108913099e0ddc4b78f111e3f28343338a09015a028c25884b70e021ad478f833e9e33283450484b70962199c35787011e213c5e4d2847b08fa11cc49983a50756254c6b188ee99a30e9c6684f15815a02ac23e839107260b0c3a9822906a13c361878bbe9b9309941af4dc58b5e37226a5c24d04a61f7a584c34b1a960d32333c66714191aa62c985d68ccf199c50046779b8a1412333cf191e1a282423e84730cce19dc3808f250d522c2478986d3050a12cc05584b506960d3401c8257044e0dac0b689c51be7354c78d4b098c4228146f98f130e0224cc584830f080626926f9c0ab1be63c4c36e8d9d1e2e0e52584c96f12662c244d283771e292c264b78701126611ec055840b08060eec69d837b11962c4c1028197161237ca792c47d08e6362c33b4f23896602b425b85ff18e6178c13f4667941211ec67586669e431c3c3684f1f8696094c126834d10da1f7a333c6c10ccd3c66504847b1e3233ac78786669e333c644894b2580d62c926c1c3711b053c6623e84731e3219da78ec3bb16fd3c6678c8a089e371b1c4fa4f199806283261bc1e7186d3c5e3a9834c9e1b11ec056847d1e2233ac16282c304523c3278ac3c11a753c4e36489529e232844787c6c114013c36364834b12a53c2e2d1858f00353c264a48f078d92))) (q (q (ReplayFast.packedGroup 6 0x19dc1fd4f2d8dc63cc2795c8fd0a9a23c2085c10b1e561b2c62e8f6502460efc44f886514c61ec41b0838b03ba06147968afd03361b8c2ab84cf021e06d27b2cafd1d323cb62a68b409d333cb42ab4c5d945215345094a958db2364a2cfc39106ce0be617c8e98821709ec1cb83a502462cc43658e4b0a9a150436e86e315fa284c50c893513c62a5415c8c2b0216167c2c78c5c8ca30aec328422d845a3d927b6c8f9086a23b27b4c3df06da0be41c84ebf80923afa116c36f045a0e421d0c1ef19a60fd41d089469ec33d847b489251ed70eac4704f699ece0e9c46f4f67874a0c3c1f94f6586de0e4417c82809ec70c3c1fd4f6187e60fd418781ef11bd3d7e7258f5d8dba0d34080811119653a36515882d075a094c49b41ed83da3a32049c4ab01253d6e55a8b7f1385088e395822306160fe27acc58b0b3a13c466b86bf090a004400d801908312dc65b886ee9e7324dc44f892896e31bc43368718920f2dc44a383991249078e0f185cc8767241c481427b9e7209ec13b83b306d63d5e09d816d1e873c8c1a7427b9e72146c7a18a3313663d3447e81ef04f62bdc57e85af0afa3cde2e688130ff22ad428381271e6d09ee79c8f4304f63d5655e8a1c84f713a42ab814306d609ec7a9c34d1ea3040408888449e9f1b743764f4d9ac63ce27a5c6c314913d0e7a18a9d0a9a3cfa7a4cea1143d3d0e2a681e10a9a358c1d4855514a615542a685410a363d0c50989151436285c47885af1d860c6c26081ef1b2e20643a786a10cb624d47a3c34b04a609347a2c34d020221527a1c34d020204440b6836b04f63d0636388069e7f3cec79ece2d143d3cee3618cc49d7b180c30285e105ed0ece13b8ebd0c520eca79ccf3516d13cde78e83689cb7153472d4f358a9a2d7a085c0ff02162152799c3bf111f223c6694f319e5e1f1440d85cd1b2e15d423e4f2f928229241fa83fb07760c6c64489fd08f93cb62d08ad90dba1c640c786f10b7a37ec26f892e9e57150429b8b429e531ef46694f279bf61bc2792c4e5028e03a45cf8e909e47092c12888449e3f0d3c12884989e371b5436986210e2d28362728147141a03a2787cb21069a3c3c1a54cd78db2335a76cc5e31db13c6608d8b829a97005c6a54f17821204746594f1593520e0c48b4f13828614dc6f3803108293c462ce8f018022006c780494d890a253219bc277066d3c3e01c88449e1709dc19b82a6980f301c4224f05841a07fc0574f038a6e2e12780c019108d3bfe00880190036201a6ddc5a11b7516462c884269db309ec30142198142086276bced70a3a14a44f24ed79426148c4f14df780ce37da75fc067015d37de101818296470c6c5914c6d8c5218cc22043b38c0618141b5836702760c0c1d945f98bf22a4a472c70d194117e66f385f9178d1eee26e8c6c8c03181c3dd860087430e841d3839711c937ce009800b103937762c785a3133d0e864c083a111cd371e2c785a3084d370e2ce8d86896713a425884b29b3313742998ebe8ae7138c2b94d938022006400d882c9b0f0064008801b109d361624280190036104a6c1c0190036004440e4d558dde3aec2c584269a9709ec5714d3d885a1402483c397120d33b64d8866519d91456025804f0a292fc65f88ad29a4728542cd88f09a0f1bbc334858f088d09fe113827e99eb0c546ea4ca98b3a071264dc59313f13236646890f0c1a2472646c61b0c1e27aa640c4df188131ce0fa8d8707e9052e26e814b0a2931b62d086f1007613e4338842e8147028c78542b981460ae2634c0a31b8d31560518c6898a7028c76b4c2581463b6219bc0a3066d2aa60518aa8828b028c0a24c0b814632324c2c0a313092fc60518d9897ab028c6c24bb781463772569c0a315a52ed60518bb68653028c1944baf81462f525c6c0a31815004605180108033028c00c476781461d9a5c4c0a31849006e051801a96d7028c636433581460cd25acc0a316d50c9605183249653028c5944b498146314a597c0a3175d2a060518a80964b028c5ac4a9581462e32547c0a3165d28460518a94815f028c0574a0d973e144a504c6ef1d761bb477e858711de19a446f494d814632244a68011196528162d084b10576237a500c5a90df900ee27c803b09f527f62c5859d084d27e627c84fb169234f2065c0cb01a20a9a4fac62912351a2e2f086df0d1527863138b88934b10cc565498b8db21b6c213496f89c624ba4a9c6d91d09232e06d818d162e04da3d5ca49146a14ec51546f58e1a1b4a354c7010dd5167e729893519d61bb22c6c70111f5076e36f8483173e16ec0ed8392899f287447e85a11491122e2e6848b0b9d12de29e8c7c896b1b7437844b3943e23fc2cf858d19e912c62d0858b0b3a23ba23eca491282291436e866d0de10d861df839707e9028e5068f0f142212c425a80a313fa1c0c77f89f50a8a1aa2055c5091b86200a051c0a3099e281450080ab119602b478d40ab899e281437a896f08fa149409880aa815b18a456740ab815a133c50286f512de028c25984b71b52097423e86af01560d844c546af8b5e1eaa267c47d0146133c61589e10c661abc5c489f48d5f133c05689a508fa30ac4f086af1196254c6f9896e92a716bc1e08c9b151e2eaa357c0a30c66155459246678e0630ba23ecc5513f111ce33383f8815b12cc25a8f1f1e1e) (ReplayFast.packedGroup 6 0xc453d8701159e18241ef85ed06fa255c6878ee312be16bc29184c1018e251c431886110361d3c6cb86a103de194c2b188e0818f29ec380895f0bda2b3c68784c10062255c291895b0c121b7406388e103de365c40c874f16461a8433d86530cb6249425a858b0b3a07942f0865086fb036c0858b5f006229ec380837d02460efc7768e8288bb043c2d084fb09be33ac2b1437d82162d7c06d803107be29ec3808df701b6042c0638031159e189c74185af06fa0c6c22e86c913d223dc29185f888bb0e9c6c480c79c961b74567862714f61c0408785a11b76063c27d8b75096a031c26f849b1d5a10bc1b1872700210f7e53d870110b225744ab8ee312be16bc1ef8123128e0efc4328ac914c6194c2b188e1164e2a6a1efca7b0e0225745bd895b12be3b8c4ab86dd1ab223840f783df08ba1ef41fb83bb0b3d117633f8a79156a17c45428baa87bf29ec380895d16f6356447086dd159e256c4af867f1dc6255c43c86090756167c49283bb07be0f845d58ebf10c21d343a785f10d321a7c12e865309720dac378845d02761c6c2168b870825216653d870106fa216409183bf072e34c4776cb7f10ca298c33c8df78d9228e2698ca250b8a289a42ccd3106fa29ec3808e830b5e35646fb86c9146e28e447b831b174207bc42c83fa9bef0e9c6c4c6c911ed356672586dd021e063c6fb859f07be02ba698ca7b0e0218dc5674563821e158a2fcc4c103de36220bdc8f911f630ac4764031828613742fc817b0062040c6ac8d309d3320ac47b45c5863617125eac14317a939be36e82b91c9632ca72bc937126230ac49f410b9466042c4d94ca98b1632a271bc14314ae2f543ea810102221052085c10b01b629045b48abd1c6e28a42d78a1d1ac623f40f7857d0a3a3cda71bc14314ae1f547a849d19ebe1b741a58017001e178c11489d10adf1afc1ca856f09cd368e1be83a504762c3c7b349d182862f543ea8414928f27444a34a4d89d2335c57e84fa8ad715ac1c9410b9466042c4d9445589162934573410b81b60f1c085892102460efc22a8115021e258447e8d3106fa223c5144455869a036c2f684e912c20df422a8eec9a63050c26e8da306d134264ee893682170f1c6848115021e24844b088fd06fa07bc1d3810b1a61356636e814309ba0dac7258cb3045e2aca684c34d16d109e60a18bd51c962d841b583690882005c0078279044e0f840578ebf06963562664cf4b14392e762d78dbe818f05fc0be8f69018e02ba52bc14302fe05f40638b288ac716844dc86f088ab048c1df8a1d12c211540cd83a10f7a2ad444f8a2902f7050c0bd4455943a1b8c47e84cf170a26e427d8a2909be227c4328a6313ba19e44a08ceb0de1042e4b080eb02161efc52b8b9d0691042e371810b1e5d05ee56584dd0882144c27d84fd0ac611542dd81cf02f52bf625888f084f716b4664410b874a3d8a06dc0db0a9a0ea406d854d0aaa042c13d8afd1a1238dc4d789a11db6269c615867714d538de2d7854d0a36395c1a78e370496094450c881d1ac604ec47c836903de15f47374e578a9a146c080810d022205b41b48b3907762154711880e9c6f16bc2a685550a36358c71b89e311e230ac21a81ef143622cc53588131506394a71bc5550a823cec60186c7101534262a08c5d9cae31725c0cc2b14352dee72f895e96ef1b2c4ab4219839a08641f14b2787360e5c4704b1792ae0e9c4794afd9e6a036a405ce0514711a9e5118ef7144d036e06d8a328407092c128884e8267080c09941c18496094441b40db81b6042c7ab81c0878b092c128885483db092c128882c8383036c085827b03822cec57e41c18882070455e855683832ce47a88f251e85036e06d89b2826707ec05740db84f6146c59389611416275c4568a41143a2bf429b89ef18ba10d42d780db024e142c546885f113e048c09988fd1d3234c2099c4350b5e142c546885f0ff2204c0f78def03da122c69686fb10161a0c1e240db9a62287429b8c5d0b5e09ec5208afd13de10d445689d71416146c06d8f2b03de14143c687f9151a1a0c343881310be37bc0f6848b078a1bea06dc5af0216146c1aa815103361a9c09183bf113e0e5c43288630f621f641c5850b0b56036c0e0818d162e04ca353c10f04061a9a444c41711111a9e2d08b7b0dba2b5c5c086f10e3202bc35586a71c6d080e032820302f12c9e2748b42901b1be440586830479042e08589b30a9a078233bc6c31c91042e33b810b0a9a0ea23fec369101a0daa33bca330217042c13d8f2d16ee155428d8677164e16bc6b186c3148627c447f843503de15f43fe8a4a964f19dc2a08d088cef155428d8d630cee048c1df8b270b5e227c43187d914963db4711c1ef1c452c9e2a0834d06960404088816d164e20b2796c10b1cb72cec7aa4b77869a0d2c0808111022a05b442a8b27844e0daa33bc34d069605b41b582271ebd042e085894913661534593410b8216256472d8a328217042c79a89608217042c33b4b618f6e0daa33bcd310a9a2d82085c10b06fa19da085c10b0cef24842a68b7682171b8c13d851b02161b2c57e8f2b03de3cb42a0854d18ba28644f18c2b086a286c7298677126a19b47a78f649e5b0e9c0f78afd0a36290450e89ef0a6e28a42d784350cee3cb47b2c123113e3cc642c83608cef16bc1d381ef061e)) (q (ReplayFast.packedGroup 6 0xc45f383c1149a29cc3de8cd111f2275465181230cf223ea539c3c11ddd29361e0826517861e9c3d2874d10be1bec2d48d53086617cc3048a9293ab2e1426e88f90f8e27540818113101d275626e8a4c8f8f178c559408b81163baa09cc1ef075e0fd2045c9211a1e0f0409c8b31026a2f540188b23145225843e388fd111e048c3e388fd03de00c41e08aa10dba23f45918d5907f22504182831b16e2022c3368a448f8f1a7c2d086bb09be38dc377413982723baa3acca71156a2f241ad474193aa144a32cc0db1a69117e6b28b3c8273248409a8bd5166200c45c284dd12c2045427d89fd0272335c52041398b1623f40f7897d07822c8c1328659193225046758d79060a29cc045c9fd0db2045469a82bb08be094c1c882e10272022c05083e48cb30c3c6bc4135826a07822e3c6af06b504d609a8b1487730ee4669413d9b621be209ac3c717aa2d747298f3f06ee0f043e385a90b5e04d470e8a130f8604f43a784e312aa396436a8a1b1a16182418d8a190c4e278c50b84c10d42196c49a8b4b170e0d2a271c6c9142d04d63e385af0b520ddc0f7857d0d9639646858b0d116216bc36a81ef07820ddc2be831b07f21f1440d8999026a27943138a24826b07bc1bb83c106360fe43e2881b0f861d3c3de8ab50f5a29c42d786d50c1216c42d684ad0b52066c0a8813d1a62189c4f489b71d6a195427187410246171c1cd8b9707161a840c486590eb204d2698c9cf146e19543a085c70d42196c49e8b4b1c360d2a3a0cd310b6216b452785d1098e1d02586c3c112ba255c5868ee307f21ef43e28c7d103626644a74d0b8b5e16a41bb83c103360994685895f144e04f475f8517009e138c539c12314e6334a75fc3770336049c0258dc909c629c479481228f8f0ddc1e08ebf0f8e387275fce5911620ddc1e081ef06361f1c1fc44e38dba3d741a5822b04521afc1c8839509c63ae60e981969d5319fc18d85af0b620fe423987bd0982131c53c8262907308a441c4729863619fc39483f89d4304444434b5d96ba17c274cc24d101d3a5e3808b789b43368475b4e838dde3aec376858f0cca111a72cc7010da52bd6492895f0e022c7c57a82409aa328e458f893a97d7189c5f54b0d92ba328c4af421d8e02377c37786ed0b1e19940f241b3878219fc37e88610e9a087207fc6dd01fe06446a8839505760adc58681b3036a02242c780189caf064474b80189ca700c44b88031196d36463808ea90ddd1e661328eb6813702f404d8d910f320c8271bc6f11bf61c6222fcb4f04a62112218c431007a117a6d0c7a51b4131f65388d6518f9386e129881c8ad731f459e8b9f0ad535de05d85d097ab2f542a68d771465370e2c58dc29aef2f542a689b317aa153449080311e9a2f5427485370a961534795897d078235dc51489ef1d4229226bbc03117aa153429b854b1e9a13a4795897d164627bc1e08a291a72290428d81ef078216bc60c8aa10dc6334c6ac81230dba3d6423e4c19863630646cb4bd597aa0ea2539ca731d6d356618783ab07e52f565ea81e09a0b35dc2f94bd59e9a146c0188bd5120a245446e83c10afa07bc4908541173a245a5eacf4d0a3600c41e385410aaa2f546828e1b078235645098f4913c535660f7857d0d862e745154d059e561b0c47f4bd597aa150428d8d591a0a0f047154d059a0a284c5508e1c9a0b07bc2be86c71a0938760f78cd307f2366e091830f06361b7449a8b1f143536267b08b1f1dc535662388f2a9a63010c022835e9a1f00c44be4c43806e10ba5eac3771c552e1e129885496bb358c5af4b2393660ddc4be4b0d839a0f9257ac5a319c12b063778ebb0dda163c3328c4093a319a400c80110fcd259633d825d0c0912661e083bf12c9036e24c803d09f900c606d803113a2295c5608b6d1bfe1b5422086d30c5e2f5438b880b0dc60ea457a8ef90d8e278c6158e5295eb1b1c5094a57840e295c54d4ac193a200c406d8ac1078e081e0358063009204541a7824b040e1262560c9d10062036c52b83c7153704540bf834f1ace012c1258e77082613f252bc101027605fa4e8c0db00622da46ff8ed516d200c406d8a5715362b3c6d989d10c5e167a54dcb5d14af00c45b480db16be2b3c6d989d10c5e1b2440548198c5e20624e8c14314ae137459c81031e2521e658681130829216637786ed0e4e371a40cc329054d1a7e0878c428ca3044c42245f98d8e28722cfcb7b12b915be72b893c806300c42b78abd075115be0188ed482171b2451640318062042c55e8f3e88b7387472443df86d20d9c093827984ba0df210cc4350a461412085c031157a078408580db00621b4c3808d630dc61b5413c8123077e15bc313821907be16bc5bf886510c6298c40d845b03de0e6c1fb859f122a0c6c729459f8a3a2b0222dc8f111f23a6447d43df87be245a10cc6d502862f541b4845b043206022b7c10b01b600c413c8123077e1b4c3808d630dc615bc71b8ed71cb216bc5bf88631036167c6b185f188e223c22b7c3bf08822f5475c8ed707be16bc5bf88630fb2206c2b7859f83de2b042e78e530982278a2b7cf6d14950f7e1df8a25144e23cc607831b03de0e6c57a427993a23d7c36e8279002e0d2c11582290add00c678480311d91031e36480c686fb309c29184351b35031e3628a3c80632c7406d810b16be) (ReplayFast.packedGroup 6 0x13bc65e840f0e6128161308cf706bf240458f891e84c32c34493415584c20a2c0aa835e937b1b1c4e5447b8dba0e4437882ab08f525be1a680e11e1d254e1d583fb1616069a043c6ef0dba021a398c44905061cc2486c38d12a6371a3f4c6dd121a3c9a0bdc1e302f51cc626587eb0fd21f246808730804b15f407a81f50a561a3c06483f50f7e1f043e2877114c21d7c40d81ab004a13ba342c5b11b7d00960128684929b0084342490d8b1e25ba3dbc0df0f6e2fda447cbf70241202636e8122840f1c041038cd50b461f8633586f28f2f092c12888468e531ca41a647599aea235239dc41d02791ca65908ccc8e47018c5c746a98dba1bb43778ebb05b219a448680188053014c01446a78cfa1f82342c52b09de17440b480bb197a1124265805f0e761fb232cc0c91365171e36e86ee85071be414186fa85471ef43e08a710ebe0d640b4825d00a20a8a2c6c74d0ec1160e36e8e82897f12fc39444db8262171a25fc6131d5103463e2881b0f7a2ad424580d10b9912f62ba857d0b1a1bba0c9c6dd06420e4c49f81930e02377c6ad84bc86431b740e782b919120e4c0c9894c857b1e5c190429d8af612fc2e842838b6236c2137c5a30b1e3c02103c7011bbe1bbc376858f0cca3c020e7c5a30ce21bc20bdc7590df10346068858310121c8c37d86f90b621a143a240d18b5a1bea031c02300c60344065895881a3018c08540cb9642359c056cb13109d018e01180630d52018c4a48ec100c603440118031039e26a40bd854d015a2c0c14180cb1db507ee26f8c76839f034401185370e2e05ee4d9806381a2008c0318eeb14f6136c56740ff9526136c555406381a2008c018806301fe15340568b0305061c5c065859f022a081c54d84e11e3d053e0bd88f28267073c2dd40ff80c6008c32c896080c703440118031068a2cc42a680ad16060a0c38b80cb111e0f041b880ff00c604cc66887bd156a2dfc1e0837119a21ef455a8b03144a000c51341338a9a2c0c056817b0d4d018e2a6810f0d3e168403184e1137a053c0fd81b480c71534087869f0b422d940be86bd09c2012403181dd02662b3c44483f504de0a7411987bd05560af43d6838902451a9e2a68b03015a1a9c51240ff8a9a0d141d383a5072e15bc09180ff02f62c5a447c97908c325ec4b98c2b12d9032e2a6806b0c6630e4230842b01951c5e14184dd1b4e354c56581d90b7611dc2c585119a7e35a2063c575018d136e3178716850731b436a40d18a22008c1098b5e8197136c05080d10506032a288c511196921a632d82d28a53196c5794511878e008c288851d0a521b2c4348b211626359c4168da70fcd21a64ab8da7129d20d64768da711e5144672983c1078e008c5af8b211626359c20a8835101e388c2d485af105a150428b85110696012c73b483596262c846e58f4083c716c40f1475987f21744174809a83ef07dc1fc80bd0ba1084e5908b1310aa0f1410946a996422c4c6b388368cb32c847a94459862a2fe456883f6874307b41a94219895e12b437e413983de0eac1fa40238272008c10c8abd12b108764dc8b708433008c085413980460ea209ac8630fb20862063c5af0a4637b2011c023026a2af4784408b8b16035a011c08b00462d52045c0230062022c1bb8e108117008c045813517aa00c4063821d1c220f0422c83a10782196409c8abd11c1196655e896288b300c470883c109ba11642b1c7590f79116622c813908bb1b0447b445989ba258c08a8c4b0cb10e863de8a71156a2dfc5e18f1b1449087601180c7043a358c721421d9ac6258a0d9c0db06a5031e0638023804604d458d8abd1205008e09a803100462af422c4023906a022c09a8bd50062008c0d981230932087422e83a10ac6223c4708115169e0d4c5628253101d158e4ab8115169e0d4c562825310590e861d08563113e223c43288df14c627722b1c93711e62894567830f1ab2328c30486270f86289c51189e50e9e196c631445d82461a7c26f8d63128e219453189dd124a337c2b143a184ca2f0c6d08a710b5e1ef4684421d92e625144478d6311c506ce55e8957128a16bc1e081b315420e820d9cabd128a1b7434f8dbb0b4203fc35e821d0de2257c5be849b036619d44ae87270c8e0e540e983e505fe1c947564023906a022c09a8bd500622c8c1e080230246117450287bd19a219e447988fb0b5e328c6d0826511f1117609183c10d3e168435d86c9140a1ef47b3867908ba24fc67386a880470f041a28023140a1ef47b38f6119a221a2502c6c907822ad45bf8a2290d31b7458f88f311f616bc0d988f901fa1f1c43484fb0076040c407486981fa335c25840fd8dba137c27080d7140a0aec378867111dd035e1c88eb90729008e36e83c109d205440cd85a10de2194c07f86c912760c3c11d8f67074a368c43487bd0f7e011412f8a71156a1e4c6a68b7f05aa035c4e1802301f903fe6dd86dd0b421bc424d869f09be03fc3348484964700c45f34b0d963e25ea526c49b0ce903fe34f8563184a03fc26f84170ce219a400849d58f7a2ad43c74835826a00c455e8459026a2f545c2808b09ba00c44ea894507820e843de8a71156a27344ae8a4d1bae00ec08188350f8e048c539cbc9172d293626e858b0b3a335c0f243a191c20e8436e88e103de36241fc49d5826a2f545c2808b09ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3472010c34b1c9600e41148cb2800f0f1c391852b16be2d0403180210afa001c02f809b069a03ac05e803f14aa300c49f40d5820a07da05ec1f500f60c6405bc75f1c05026e2be81f50a560c7c1fc87bd0f822ad43af8b7f181e1bec2d484ed02d2058c03d8059024e088c487891d096e245a02fc5750246021c36e87010de202dc2ba86dd0de2194c2be81f50a560c7c26383f90d3a1ef43e087c50cfe1d7c40d85cf0b5216bc27680d502d2058c03d8059024e088c48e8905122e243c29e8c7c800f018c5a0872316be0f1c01085770af615f42ba852b017a078c00382b502f60e140fa86e300c6000410b81ad020a045c02f87bd0f822ad43af8b7f198e0b9c066821b01522ccc19f87010921017e0318217007e0e140fa83f9060a026c02f8d1510660b9c4328733158605a41438eb685cf1bec2d482e705d21b6c36c8ceb0de62ebc380801c85d31bc458f8ceb0ae6289a173c6f90cf61bec496893f1e722034380893d0852188424b409b8696392c1af86db0db213ac379809b0e02327215ac34d16bd001e0fa852b000e07d467983f906360ad215ec8e9020a045c20642b582f6316a003c7bd0f821eb455a875f04322d1437c8c93198e04f433e8005000d078e2ba8123010e1b7438086f103c602de25e893f016e0ae41a88d1b03ef045c00e41e382461b742be81f50a5603540f183f90f7a1f0455a875f198e058c1a6815b024e15dc2bd857d0f9607dc3bd812d1aea04f44e789c3136e0ace29e856a83ef249c471887d0572041408b8cb283c7048c2be834d0636056e0ad813791ba240415c8105022e201206ac34d069605ec01c80d506360fe43e0875f0f06058c093836b04ba089c14686191ce1035646e8901020a39ba05ec06316821c8c5af83c709da008205bc6dd097a24fc16c8a5b19d500860fa852b004229fc05d80b7076e07da05dc7c10f8a1d7c40d8d7702d1017e09b8260807f2374480891f0e022c7c33686f30db61b642d18c4080530c7c2638c0507f10086014812303ea02ec32f802110e621ac1a68b4b02a6045c01f40218052048c0fa80bb0cbe0fe42958dbf0b5e16c42d684ad14fe02f4409881f102a29c455a873314c21be40b4816309de0ba4010840f0e561ce43ab80d500be0af429c81e3026f1b6c36c84eb0171017e2078021063636c420e805e81ab049c1aa834d069604dc1b5803901aa089c7a040bd8052048c0fa80bb0cbe05ec05e4223869a2c8441a8dcb02a610542ef882d0a7a145a0bdc34d02b72c841a58a550072348205ec52b03ea17440148a7f024602ec1fc8dbf0b6212b40ad80bd02f6241415e82e905ce1be454b8eb682f707d405d865f07f214ac6df85b10b5a12b418587450ed6088c36d86d909d602e463d8129031a05ec29581f5056a36fa111c5b1095a07d41fc830b0e8a1dac32f85ad0a56114463d8129031a0acc0bdc05302d21d6c53887ad156a329205ec1f507f214ac6df84ad063624140bd8c7b10ca2174094873314c202f40b4802109dd056e0fa80bb0cbe0fe4679852b1b7e16bc2d884ad06aa316c725830b0636088c3a287570ed60d7c36d86d909d610dc09b8be90eba2984277840f02b510de1a6834b00720354090809b049a028e3638e708137095c49f80a30135056e3ab85af0b6216b4256852b026e06345f4875b0eba1eb455a8a6102b632f4406435f86960d341af8017044e09341158ae306d624fc35f87010a1a1b4a1afc03904ae32cc58f830d820a23ea15ac9bd0b6212b429c87a30f4a1ebc42f815b101a121c3638efe85670d7c15a81f507f2114432f85b10b5a12b418582230e8a1dac0c682b2856b24b458f89d285671f3c2d785b1095a281453287a30f4e1e943d7874d10be056c40684bb086e17cc3078d50817b17441fc8dbf0b6216b4256830d06360a7434986950e922704485817b0fca2174159863e817714ac6df85b10f8a206c53f87308173238c4bd8ddd01371c043794007800e0ad2014c1f50a5602ec53f8685013600a405e80b918750ede699816881371b744398a55163e21bc18d88a8805302ec53f86dd070a1cec1a68029164229541a58039100203840718e6d072a38e4559402983ea14ac22880291026207c40a8a71156a1ccc530821902d213bc20783b6805307d42958cad0ba21cc4679802912022c7c48f830d1332026c432885d0e6629840b4891309dd0ede0108dbf0df216b41748a9b0e56107439c8cf700bd00a629586e306160c6c3a487450fda1ee41db8d511102132c2338cbd091212343f787f7005229c4502473b81761b741a6834b1c9600e439d8b2114aa32cc06f80e101c60dac1ca8ab30c9a0cea39dc34d069600e453f81f50a562c0c409881f102a2ad4531873314c20864679816909de103c0108dbf16fe1be42d485ad159e0ba439b873b05792c0e1a6834b007229fc0fa852b195a17342d485af0e6233cc6578acf870a1b8c185831b0e8a1ee41db819b0242005c06f80e306d62d845598a9d0bfa3a4451347318a56174413d87bd0f7e1f0455a8a610ebe1cc2419c043008201145ff461f83ea1a12228c90503c70c6c13040bb83ea14ac1fc87bd0f7e1f043e28ab514c21d7c40d81e30ba22b3c05d8a7f02d1097e14a828b04ca097c22888330d8e187a567c52b0ba209ec53f87309537086409e8a048e6314ac663821902d2) (ReplayFast.packedGroup 6 0x288a145c5970ce21bca0fbc05d0a5a3b0c0a887030d8e28e44ad8977146e0c6c3688c2f0516352c3e082e707f2079c0fb430b8776126436e8e6d07221bbc3768ebb0ad2191c4cf42fd85663dac14342e9863609b41f942e79c960eec1df8367024617dc09642e3800a3cec38185ed05a318dc36842bd8dda1bbc75d86650b0e3bfa15bc39710121c0c1d383a514110ad646b875911790a1e49283850dba3d3c0438ebb0cd20a1a159c59b0b8d0a1e2c381e484bf17043d586f4844727dc25584af095a1e3209bc8dd12020a1c09b80c904be3a2c0448222853b332c4bb419191f2064449e426d85161f020f8c8c71a72233a0efc1df03e10886110826c85171d7c3c1879a81070ae4041426b871208941354287826e0d4206ac34b069a094c1268e70810703541a88253003a004c041428385ca0b8c15b834284f7015c02e84c883230ae46f98d1f06a2094c40e80838322097c74581b50112020c59286e10445097e2c485990447395c36f80188437248c5238a431aea25fa10bc6c1146d07de743834c83e70c6c21c405380a62cea0aac3bf07362a2a034c631065201a4057405382aa0fa402986c71c51014e1a683e902aa0e0c1bc803f02a2001479d8703185e014c36889c905320d2a029c05302a9078e5468d1083a716e42cb8587084e37ec4c141ad8d8e28da0c6c065030505ee18a8aba82bb1c0c5ef415b84a6093442241559676051e0028b8f0aa624cc79d412d95660d2c1a680e30072105a07ccf23124103be46e8251101d0326064824f0496094440040c99202094c1268804800b001470f409b8136258205ec1290e3d02ee5788d96800b327c002409b813622ea002c3e909d2001479d40b9875a0ebc1a6815b19b102ce30486d0814714f4625409b80c20e0c4af80c9120501fe27281470a25010e1dd83c1077e25d4012c12300431b7473680210721001e64584a1190a0bf41634005865e1c8c2958b5f00c60f1c0028379070600fc1a6834b01d600e4003819b0242005c06f836906d60eec17f8e230b5212b42d685af00fe048c1cd809b0592010c12b802501ee075c0518a2680870e6c29581f50afa1a1418a845907ee1ef43df87c10f8a2ad43b88a610ebe206c64981ab09de0a7403c8075081e0a0c39b804302c1026e00b819b01660a0404d8a9d123d02ce52a80f703ae24dc051c4411d21026e1408f1500e6246c4c3890e80ff0d3406f836906d60bfc07180e1002e1b741ca8ab30c9a0b0c52a8b611e2a17f474840078706001a02fc7e10035014e1c18cae807f0a844824007869a0d2c01c8caf1642028a002c3c70e4607d42958b5f000e00141dd83c1077e048c7368185007e03d42be83ab12a6069c18a830f0ee61dc43af87f3102a05a44a684ee80430d340708020807f1b741c88e6d069a03840108d1d04520d2a002c1f50a56001407a857d027202ec0aa400583ea14ac029812307320fd43de87c10f8a1eb455a875f10362d145bf827b000a0d541a680eb02c6232c1c5400583ea14ac1cc83f50f8a206c13d87c10ebe331c3de8ab50df22dfc5a282190f5a29c40028029172e3adc1c4838b05da0ac402f8129031a05a43b5876d0e8a02ec05e8059007e1d5202fc1f507320fd43de87ad000a00a41c48a711d6e089455a86f905da0e2c29587c5103609ec3e0875f198e2dfc5a2821901f203bc0c684ed0ed21dac2e8805f0e421d14261803f9216270c6d389b6805300fc4bd86db0db20f5c05c400583ea14ac1cc83f50f8a206c13d87c10ebe331c3de8ab50df22d1410c87ad19260a740148005017a0ef47358904800b36c43a2800518d500a629581f507320fd43e2881b053a0c543e0875f198e1efc3c980f909da00a42e8807f0d220b52029c52b0dba0d34075815d016604b404d80bd00a504b61a580390359014e29581f50dba0c3c1fc87bd0f8205545388ab50ebe15d410c81690dde014c38089d319ed02ce1a680eb02ba1dec1aa86dd03ea14ac18a83f90f7e1f043e187930ebe1d3c0b4816300a2049c0968029098e02f402c80b30aea11ec3788653174e1a7416886090cfe0aac1ca81d307ca0bfc17a82a7122e243c159891c825b07d429580eb0f821d7c0b1812d0f8a206c14e827b0f7a2ad4419813d08de0af459086c7121600cc450415d869a1b740bd803f069600e40ae81ad9642300c186801c82bb03ac36e82c903ea14ac04d830f07f21f043af8163024e05720bdc34d01d61b7416481f50a560c541fc87bf0f821e4c3af816902c6049c0bd8029098e02f405985750de2194c34e82d10cfe0aac1ca80e1035a2c8468f8d1d04ee0daa0d6c15d120905ee0fa852b01d61f043af8163024e1f1440d829d04f6331c3de8ab502f62c84735800306d609dc68f417b8dba049c10c81f502ba25a448284bf027a1f2c4bc812f12da0acc4b9415d869605741b541558f8a206c0fa852b0d0a1cc208bc21919ed017e0fa852b061e0fe43e2881b0f821e0c3af883300be015c0f9828b1d1e049c098825d04ca097c4e189b7178a273a04dc91f11ba1c04560405f8a56187c0fa80f9061e0fe43de87c10f8a29c455a8783103608640aa827b19ee119c23786c7114100fe4bd8d9111c5001e5af8063000e0eec1e083bf02461b747368391007e066c1a680e1004204840df8926807f1b741c88e6d069a038401089270f22)) (q (ReplayFast.packedGroup 6 0x8c1bb80d51236051c51685af07d2194475386b11d491946511802306ee035448d8147145a27a434285af0a4e066c6d581d7102628dc308c7f90fbd051e51183e90a8a39f46ff8a39146e18444bb8ea70d62051a308c5451bfe28dc4f48e7d14721844023ca5507d224ec726804681ab19441d683af01aa24ea328c9e9004601741c18a230a4e194451681f50b5e0f7c752897707760da40938167188e1d7c187881712762a0c06a465193d2008c02e8a230a4e1944342cc1d11ed19461c181e70ca225dc7538131179519462a283830daa0bb43048a39063609b4551463f8d5e30a2318c03b1c79187e18d8cb917f626422efc38311c623b447a85c580ba0f7a2cccc1d11c5164649b88f305722a1c38e84e11d190f9626e8535075e0eb41f484f3069a0d2c38e8ac5023a0f922c4c5cf1ac2113a2c2c4f90076041c209457b823a042400e457783ea3a946308bca8ad7257c38e88fa8a43270c4b483df138d13ce29a84491e361102264c54511c9115629a814a889314d426e86b687c714bc2938a2087bf0f0409884c886ef02ac79e43298b0a1642117c1030ca1008e117802316d100f601e8412863f0f0c4b5422f845e0ca41f4806307be0c7c51e4329804608bc1bb86c906510f7e011822f06ee1b14194411382260072194c95b0d820f7c4b142fd85fa1bcc19486ee87bf0fa4031870314f50dde1bb80ab09c50dde01182b5881e255214ac55300c508be0118b18837b06f446b42078c3208fc32d8d5914fa17aa018c66b19a9008e207802300623d520f8c65b047e1efc3e087c310461e0c3a785eb052a1124350403180462af401841ef90220c6c29089768063103c01183e900c638b40ae8a1e8047008c20788cd11b200c445b81b386960d340848796806322f41e083771c1e236c01888d5153a235c18d81f10daa24cc46986090c4e234446384c1183a22d40f783f90f7a1f0c3a786a11af6196c46788b909ba2d2c10381b283e3383c46d803111aa2a7446b88bd06ee0f0428d85450a6a152446888cf118e16bc60c81ef183a22d2018ce0f11b622f42f682b50e021b4c1e085350a9207c2011c40f07d2008c11783df143a248452b854700610f7e117840f07d20f7c55e8a1f02ba00c21efc40f045e008c716854d14ae2d4a117c023081e233446c88b71b66231c70788db18061ca42b988d703ae234425f88d5037b30ac4674023881e06f47aa81bd050a0fa4117815d004508be207856b037a2af450f41bd881e15ac46688d911b600942b988d1037a235454e88d706360f7c29a84dd1e322a4c03988b50c12231c46981ef098208bc5a587c71172329c32d8d5687bf352c117c34d040f04740848846837b15cc46888c310ce0fa42bb88d71d3e1c046c58207118e1b4c5558609116a234c28d88cf03de16bc21a898f07be22cc34186870fa6204c02d8455037a0d3408e810909e62724423822f05fe2acc1f145778ae62344725831b0aee16242bd88d28b13137478c88b503de055445f834b069a2acc36e858384563c5a2bdc025119e2eac430874d16ae09744e4834c8aef14d42a488cf1856231a2b9c545126515ae7078abd1c5d14e633d82d28a5b0c3c309804685db1c340b240478cfe197434c82d3107e0eec6714045808e01142f941a594e21eb455a8eb707121be4176863d034a1a243be883c8a2f2564143c703050d13b61c1837f1205126632682310bcd0b3663e845f0b521af464b86fc84d70eec1df812312de39b2012c3bb077e0092110c3bb0782126473686dd06960d341c8803901c220e20efc35507062ab4110877903bd07ae0ad8350834b09ac75b40d98dba07ac03a80d901d60d4411a85b7059a194c15586f1072a15d40c281a881b31b740d581a50aea061437883950ca60362020c4a900810c1e297830686e30dc456f44bd86fe12f2272c51d149511566568454899314946e0427b86f229ba020c04104f5131e36e885880670f4401944bf8a6a1c5a25ec3a71715074e38381d2896f2b642c144978c1e294223dc39b186d00fe68b803e8127011c049446f841a351a233c04b1cb911662c98dc288a31b744dd4439888a3b7221bceb11a9d105624e8c42881f02ac59d4083875e020c47d440d83222652041c3ad073a24fc041899687cb3a6446f41479a26000a055c6c7028e02ac51b4147800a3cec3818c31028d0f5e365895a8157387c36380051e761c0c0a38053185e0edc51189e902ba234c1eb89771d4e02aa1ebc6d106960d3414c89c8876f18cc580435f8a9e2db21a1ce63148d0cfe0018ab10a3d051e0a38cae865f28dc2e28a38828f3cec0028319028d0ca66708671120d0c7e3818bdf11a50c662a78932861b0e5406b800d002e038474041478d96051a15ec8fb0b8a23e20a3c2bd028d0b9e54e834d069600e44368120857b001479d87030d1e1b1c15e86d90db60b146b88efe85c71b741598b950dde1bb475d85870cca0064008801b04ae04841a84147828e294c4a741f79262314c4e8412d9a960d3409685f71391051e0a38f3b00a6001417181f7000a3cec38186c714720b9c186812307360e6447b893b0b363bf41458daf0db63bfa186c6dd05661bbc3768ebb11ee161c1d58eff0cd224ea173c31b0782001438180530e8637f447b87bd0b36171c77e8a71156a048c35d8b970df6049c09885a9189a) (ReplayFast.packedGroup 6 0x257a014c02109d21b740a88d6f07c603f401f8029025a1a3c38084b71d761bb437784690cca162c00c80111882006c6c984eb0fce0174098830f016d04b636e80211ade054407e8029025a243c4f289ed13ce0c6c13d412d8dba00846b7815101fa00a401f83e3025a24647708a2100ba04c405b8c1d08d104b6096891f0b8a289a096c439025a136c48b412d83ea017418d86cf180203ac11a8350805300fc1f18977120a25b44b989750c3601740fa85af183200a413083ab01a903f61a5834d1c9627241138f1680432d7c0a88021007e02ac48a8a1312e2278c66585270262017450c80fd0ab2285465181f50b5e306450d40fd922a1b740a887031dfa0b8c4788a1b03ce0c6c05b40218dba00841a5834d07c2392c4e48039138a089c6598b6104ae04b435486d50e061562043c04700460efc09186dd010e0c2c07e81930a6a137415b84be829329ac50d40fd87760f04043830b01fa05240a88be70dba0da40728392833f15bc49c4149928a300c609859f0ae6256207ec30b16bd021e043830b01fa243c4a789e9048602ac4f1853515561c044f6828706361ac207ec08706161a4436e83c307820eec0c9853509ba0adc5558701050e11a40a483ed033e0e9c1d280fd11ba231447d852f060e01747618c611ad9067e26e8535128a240c4ac857712be23842248ec309821b3c219819f086e205a0a4c1930a6a2aac380828709ba077c1598148850f137428a86dd0b421eec26486f1050e35a20a4caab0dba14d426e82b702920ad4190c7011bed052636e853509ba0adc482890108921e445598393088217f45cf836f00fe052438d8466856b10e418d82b4856f1c0c64d42b580ba11a41fd8c090f82090c462875f145a03cc0e842b38a6a137428a86dd05921a542d08ad909921bc46b48701050f2acc2f28a4c83bf1b744a2890312b6254443b82b300ba186c4928ab30f220c8458f8c890bce23844af8ee30bda2a8c3e0875f0f06077c143857683272d0415a40878326021a0d1c919123e15142c98a5d13f219ac3328c8083271a441e083bb02a20fb41f7830b0156064c4a789e312da0e9c19d88ec83270544055869d03460adc5a085170e1a064a28bcb41074e1b7458b80fd11be23742d78b1f060e23ea0d1c1510d3a1b744a2890312b6255c4aa89250676017430d8527163e0e4c470895f01ca0dbc12e82930f0e1d8c40d816903462fe428b469d874a0eac4a2895506762382185c0250441021e34886dd07820efc1dd8151061602ac34e8087121e253c4f189e912da24c4121833b163e23b44f6831b0979021e37e808716bd1c3619d8975120a25cc2d78306810f1b7404386c91236288c2d783071aa1021e364808714590cee190833a81fb1b7446f88f501fa1c0c2a28c9a810f1c0c2c980868dfb1b740a889451206256c492805d0c360c8458f839311c2257c77180e5154629a41b7469d86160f0434e86f592ee1ade36489448d3b0b2418580ab0776054434e890f129e278c187889b06761ac625e88ec8d3b0b241858691077605445af833b0d2a0ace15981f50d251a563648247123623dc18784bc8d27240c4ad861b00ba035219dc6dd0b4239b4378839101ca1c9c19d836e8567240c4ad89590c36017438180d50566079c470430b8d220f04012890512da25cc18585270e061c04021897b03ea16bc18d8dd515a2365a348c15107d20dfc01f8025013625643818165015638d2344c11d02122112023c0471dd51a165628f0e8ca307740f388fd150e165408d815b0376138432840d5847e0352328c41509fd174e0558a1e8b0b0f0426d4577929e14bc4ac43e387c6279c1f1852513c902462a284dd1aa6174c0484563939a079c56e403f87d20de401f44f38b52354a12fc0ab1229011e023825f1d8902e61d380b88993161427d425f8d8a011a07fc41b1ad102e61bf81e701e62c3c1fa404786ee008c0a8804712c603fc29a80b908aa110412f8dff1245097e011815106ee03fc023896301721154220897f07d2374c29a8a3d04be3c6a21bc52f00ba1d7c3eb81d115c2113212fc9f10c36008c02e83c10a6a1374281825f0e3a291c47f831b03ce0fe43de87c103e21e0c4a18d5f052608d412e815f02460d4408e8109109a178c62f415f956a29c453940b98a6a137428183e909e6097c38e8a4711fe057c49180b91e3d057e1f286d50c1227c402e815e87cb0eac1a58ac507bf39844a1415f86360e0c0f38c9f181103fe023896306ee03fc4918147869a02e659080b881ff011c4f880231456258c1bb838300ba03fc4bf814707be28d20a3c9f11456332c5218131078201741c185270a8a1324523831b016e07740f388ff023616540dd84150a0102de05b816681ff011c4b18377004605441a6834b158a047474e89c881ab0c3c60440b9958a0474426404786ee008c0a883e90d82256c05c853501aa246c07f8a931bfe0bb43048c6d146e28e4023845481ab0ddc05c84dd0a6a27a401181510706017406a89771d4e11542198441028e28b4297861f147215dc1ce83ad075e048c49d88f70d16046c634414780460e0c26e85350e3a10dc47b8a39075e158c55140d593d201741c184dd0a6a0fa427983e50daa1c74176860911ee28e40f38aa306361f04604875f0f0608d4149834f04ba03ac0af836a81730ddc06a80b91446))) (q (q (ReplayFast.packedGroup 6 0x20720c9c43f14aa05243148a10829338140cf86170732196c18a85291cf628ba07ec57307c60a140a883e90dba29545908c1d069603f456282510542080c0f680ef10021f9c2d784c1075631ca05fc0bf019d04d60f380f315d102fe0108087008e008c09a8c03029202fa0afcdcb02a62c8442a41298c2e13042978bf507361ef43e08c7314e21eb455a87d70b5a3adc5cb83890df2112c09482250cfa297a0a4c3e914aa2c841a680ab142e285450d89351922185c667865b11e20eac73d41358042021c0238703185e30c417380ab1426285c50c833f0291036e3238394819f02ac13640c99432286c6ba89708043033c58e80cf0046011c04380210cce21c4055891501b6048c06487011555032629a8f1911ba0e6c48789190a5e07d448f8439098203245fa8c730f821f142d487d710362a245fc84330aea03fc22540c9921e247c21c84dd0a6a246448d8871007e2a4c55584490c6e17d435286bf17ee1ba41a5863101922d3418a8e7a81b7137429a86dd0696036c55940cf8042011c09a87011556064c02381350e02008455580cf026a021c023802305ce057c09182e700ba1c041c180ab142e28540fa81df126a124458f85670db2111c2d188f119a61f043af8a7f03a1077e1cc82b282bf1c0436e86ed0cca1bbc58f80ab00ba0e0c50b8a15096e24d457e81f507560aca09ac0230042021c02380cf03be048c0af812d026a2cdc29a82b5170603ac3678ed482bf3b0c1c182190a6a137478c828713ce27b447683b919a627ac3de82e302be25b2171c5351e3223b44f484dd0a2a112436a8aab0bea1afc3748d690c62106c5a5820712610a1e29a8f1908d213741c1805d050e28c447d852f0736334c5e587c1024e269421b42878a6a3c641c1831b00ba11a464f8c0083bf0b8c09a853515560a1c0ef82b50642257a15ac46907060c6c1fc87c510360ad4297861f1b2e10cc27942b58706256447a83a7056904d676180bf026a39a2171c6dd043214d426e8ab30a2a0d2c06dc58301b5086676180bf01a204d602e8383081e0c6c50b8895137e28544c881f50a5e130421187c318023064239841f0bd21d3c2d885ad174e36c2067c0210cce011a05fc40f13c5009e4af8a2714620e5c0d14021810e011c01180210246009c59b8027015613b401080bf019e245c48a83b3026a24640d1cdd1113d04d6380868f0b8215142c981a30db21b6c10c8c40819f02fc01380cf0d1e04d40fa8ed4826b13b409a83610f7a2ad43648a23113e28b209ac4ed12ae2564799813507321a4a136cb4112a90866268883b1835033e02e80bf0e021a3c01384ed16be15142c980b90a4e033c0ee81e70bb216a437d886514c6277409a86c919ce1bca09acaf511c1033e2c98701026a0d8417e83f4817f009c2768021017e0f8c09680cf122e24641d984c10b5e31ca067c0b900ba0b8c18d86790f7a1f0455a8783113e312451640bf804e2c74013805d16be02e429384ed025a164c2a287030636033c0ee85d90b521bec4328a630cf20bf41f940b994461b244ab40278172009c48789e5070615cc4f38f33183a23b2013c0b906160f8c01387010432246c488886f1216245c48c81f50b5e227c6df886510c615d453187d9103612442e7848b1202130c1cc83f706122a7448e8c8d086a263c2d5850b0d0602fa10ccc1d00ba0e0c1f18469043209b42ef839b1e662f2c098897484db1c04479839b068e124458f859d0b162a5210cc46907061c04368860904da0c3c10c893911be3ccc49b42198e021b4c24880b789ee0d32013c30b07c6009c48b891f123216bc44f81f50175009e18583e301723b0c60e805d070611a41e18c0107f202dc3de87c10f8a2ad43af8783103608640b48d290526009c290833b0f1e299c09884c50e7e288447981a10ba10f0e18d8ee1144e3ccc47d426d870609b41fc434794460acc49b433b923e289c4bd88fb00ba149c09881e7189e2e5a185c57301710ba647988e3199623e209ac5930a8a1c0c3de87c1156a1d7c37d81690b5203ac2eb8bbb03f626e4268842f14ba199400840cf8b26151438183f90f7a1f0455a875f0df605a42d480eb0bb2175c5dd8493019e136205cc15105ce02e41f1855902690ade0558a14826b0adc65180ab1426285450c85af026a227a15bc0d1015624545098a1507060ada173c0ab13c50ace18783f113b103460558a1a81731c0c05c80ab122a284c02e852701a23bf42cd86d90db61bcc335844681a324541c1815111e2079c1cd8bcb02620b9c4b840b98e06170401086e302a202ac48a8a171426286c1c18ec30636017429380b911e2348c77e8c1f0de61b6436d81dd088e0fe433881f1126902e618d8383073611ec1748970805303cc3ce4021804200a4068870105662c6c38086dd0dda1bbc58f8665113602e425842b38dba3aec37686ef0cca162c0f241df929e27a4476824301710346010802903be0f8c27684e90dc60acc487894f13be26dc44689e913ca27b44f38ec30636090c2d781f5132212f4600805701a10ace09686dd163a10e427682b30b421bc432982e3061607d4085430b80ba0c6c1fc8c010f82090c6c68e7b14590b8e4ab8959056f16bc0fa8c188567017418d843909da11a41fc8c010f821f143af881b02d209841a382b484c3255c706895883bf1b746b7412d9bee) (ReplayFast.packedGroup 6 0x1824051812101563a8c50b8a191a5e0c6c33f88691269028e00b87b68123008c010825f0706020c15b80cf012202ac5098971078234546cd827a8123097c0a8834b004a0d344e48193044e0a0454e80d101560c6c5098aa11321020e010803b86320012013c03b09f210ac6c2402180423b1c00280d507d2028c0138021000a035429e80ab143e137438e83e511fd009e00280d50a7a0fa46258021000a035429e80230156287c26e871d11fe0d2c0f38ac5004e0f7a010c021000a04d406a40219c86001406a853d004605446198021073a0eb41d78083024638bc26e871d11ee237418d81370b3235d40c88627087a024209bce3100e6085a010c00501aa14f40048023000a30cc06a8e2f00420d1429e813716a613740d18a3f12f615ac1e08562826f001406a853d1c5e137438e8c33158a008409b8b530d8228e40f98a36834b0074126893e826f0eec1df836906ce048c17c8bbc81ab04dc06a8ec6826f390c06ac00506ee152406a800517fa04da0cfc6bd0bc618c209bc02302a200140cf803f18660ddc2a481a50436008c1ce83ad075e048c2cc840d0b220f04098808315b621c448088dd026e16545c984df0991069610d8b531cc6068e71281ef042d067e1a5834d17fa27243ee8193939202a417f89c506d105ee4a2895d12be0f046dc8dd882931c046da40c98156032209ac3e9014503561f48c4a817f1a3c1bf831b065e090c25e82bc80a31b044ff40478d8224ea013c00518660d0c002835f000a008418a83fb0f861d3c3df88230f7a009c51e89230cb6186411f80d50d4205ec2f58051097219fc20d84631485009e55a8a71004600142a786c11236009c753897700061bec6148a370b5231f451140278a5a2ff451b4021800a008c0a8838301ee2d52002c02116d2008401386850009009e00280211476009c60e88fc804f0fa401180470042009c05f8005146607d4029892113de0174274861b026a25040a48123077e1374297839b0cbe2f2c3de87c1024e1eb43af8df901d60d4c55f815a82931b745b8858b13fa168415d8ac501ad04d637183e901aa02e41cc83ab0776048c47e84cf1cda131c5cf87e90e31014e01180bd00a6287207ec1871be1001601080bf000a287205fc021008e103c50e80270a06373c2988593115e18c405f8b4b128102fe01080270a06011c0e98a45081e373c50e85310e3a23f42c984f91a82126c37886dd02460efc01180bd17ea27bc51d8617062a07c401740bd870600ba04dc3bf0345021e01181f50b5e173440f877514c60eec6448393128206141d581a707f603cc1878961005f1a144904027804228ec5b380270042103c3428a1c804f008451d8b67004600840178a3303ea05442ad8047004e13a44f7892100ba0e0c51d8a290dc60fa40438123077e3ccc0ef88fd099e250408d821c810f0084490802f1466011c01181f5145227bc29380270b5e021c52281510ab628ec30d805d07061b8c04d80b9128211f433689fd0d1616bc51d89ef1242186c02e8527115e290431c8ccb086a263c4be85890cf612e43598c8907c20c9205cc30f047e300204dc0470dba0084490802303ea28a44f785270b5e021c522805d070622bc0a883bb078239b44be80e50136367c1b78f1704ba0d4c0fd82351bf60a4437887870aea222a04dc0470dba08b2043c02303ea008449089ef0d9e0c1c6cb80eb12c2207c1a987891b4900be023802103a600bc09183bf0042009c51d89ef1242186c011805d070610fc5148a450c760c6c19f86c91482258404387e307f219444a040878f7a1f0455a87830df22594149402f804228ec5b380470dba00840138593147627bc490861b004601741c1843f1452074c3788b7d148a18ec329831b005e2904302825d0526021c3bf8d7312f9021e52088af1db217fc78b86bd00ab0d4c27f8195112100be28f867f07d5009e1e38021808e008405f80270cce12fa013c0fd017e00841428087008e008c0a48135024600bc013868f01360f8c0cf8193072e02e40cd810b03ea33cc3de87c114e21eb455a8f5b0ebe21ec1c5878f168a1bec02a855f06e206945cb82670179064e4ab89591a2a2512013c09b07c60a140138193072e02e40cd810b03ea33cc1de89d4805f026c21f8151112e300c0138193072e00bc67987bd156a303c44f86f9144a19ec13b8da8805f10fc4f38a21145a0cfc517862904ee36a475e802f01ce213a0c9c3e3129e25640fa894715e2098209acc03032502e604d86f5017204c426d813511e9064e04d83e3087e064c0e8819f03da289c51884db12f5067e0cf896c83db074404d80b91daa07d42d78d9710262ad439a878e83a31b7413b8c311bfe304c7ac8da910a21bc20cfc3e313ca136c4f3419390163b4c364859e813705441f4837f013620a20a4c0bf0ae6011a07ec0bf0042011c2b984bf008e00846018021017e03f4094cb210af60d3207ec047004202fc2b98087004603f4091812913ca279c44f81f510ca298c52a893107320c541fb41298ae60f8c1f48193054205242f6819f03a23ccc0948a2283a30fa41508e6b1a2a30744794129898207d4799839b17ea27dc4e1889912e631cc3de87c5025216b455a881b08761be452787cf0d4d067e1f482a1144225d439a87bd17ea39d447a41499c0a05241278b4b158a0d4c08e882d067e)) (q (ReplayFast.packedGroup 6 0x2dd42708921046a194c20d842b085a07ac42286190bd619d44a08227104a19044218ef314820b746814021801228ec0108b67001228cc01181e70336020c04884e9115e00141f4804100862504029807d010e15d42ce858b13fa262c03f81230736026c5148dcf0d7e179478b8a0d03d501fe4a08a3303b60aec64480d7077601fc51485251739021e0518b7080fb002404180530d1e008c0f380910dc6001428d8533145216bc79981230dba11f42ba89fd010e36fa021c041001228cc01181e70106024427488af000a0eac03e80430d0a2484187823f07f61efc3e28823103602e42ba859d13fa262c05e8a291b9e1afc2f28f17141a13f42168844817b149455240b98d0a24842dc80b901461bc205cc8af0ca637ec35184df0c6213e4311841b1482183c2f5407d87561a3c01181e7010602440048a0b13ae0014222851b0a6628a42d780431e66048c3428921061e08fc1fd87bd0f7e1f1455a87710f26206c06c85cf1bde122c2e684cb0aea1fac25a87c90ca60b3c31e86f68087002402940418106024400483e90e3201044a0838d0b3a27f44c58e84808300245198a4500820d540488a0b115a275c01183ab0cb6014c3428cf512421ef43df87c10f8608fc30c8ab50f261e0c3a785b7026e0b5414686550d323bcc175822500fa08f418f86fa80430024041802103a62912010c00914762d9c04880230012010405e802080830c6c18a892114aa2502010c009147600840028083012202ac2a185930046079c45783f90f861d3c020894114aa1bc449086530cd219c430c84270d32137c33f863118b22902020c02303ce002451d802107f21efc3c980050106024405585430b26010c0208122808728ec32d83ab0592066c3428921047e081c167841b055613e426f830c80830eac01181e700420fe43de8ab5000a002404180910156150c2c985c109d222bc6498c0f0df21bec520867b0b52067c35f804309c216d40208d031e2e34f444440ab8a86164c051c6bb1762262a021c0431451010632d81e707ea1f0c3a786090c561a84490823f040e3024244804080430244041800900460eec1df802104d6048c4a089210dba0eac18a865b047e2a8c1c887bf05561e4c167409180120f1a041c0091dd501ce562815b0695010e6e78c74804300142a1800907760efc0918c89065200843c886bb0dc213e42158426804322bc31886bb09c23c5c0f54009801200846d3800480773b9452340218076008201fcecd147900ee002854916da0022010c021015600140118151001203dc4b88a13078204c41bb803b056e385431f40218012001401181511b6600840eb8277019e00960a98ae2804300140048db30046054407b863307d202ac50c80210ba6362c1db80d1056e033c33f81f506960d3452a83c5142e333c06f860b1a9100860028e510013001401181510042020c01280090146010c6de8433087a00fc48283c1123e247448d8d2517c900fe0028009004605440418025008636f421e8433007e0084051854900e6032454984531ad2168405c809102462c9c05f817a817325ec1e080b8812307d418d809107823a9c4a288e3048612f2064c0230106008401280050a92002478c84690146010c0a88dbd087a01cc219803f09ba032405c831b0122264409187bd14e22ad46dc86fb12f216a43a040b9947225ec69b8a3e81233b2c1f4831b13221ef43e087c30f8a29c455a8db90f061d3c4e78979146e305c08b80b100ae32545d380b9180201c4329893d046a0a0a039c0d51461010e0128009000a008405185490106008c03980911232247448f81f501ca13b448184dd000a008c0a8804301c2048c798800281cb1524369834b069a2b1407f811d100902460118083000a008400480a3004a13742a481510086024476a80e1024604b418d89910f7a2ad46078e931da1038626e8515156603842d08d99096a132432182b90ce9038636e80e10bce005c0078231023e07ec06b40e18906193406b839501c22832048c021004a002426e8043000a152404180a300463c64369834b069a2b1408e809101fe15ec072880681ff137411586bf0db21b6c3748bd10035039678c838309ba0c6c4c887bd156a000c47c881d169608ac49e86bf040e1ba407f4091804611a45188ee1145e213c47a822b15660554091404387760efc09186dd156612641c84009800a00942a48009000a008401285490046010c0488e97010613b409a80e507821adc7534091804a00144f08083000a008401281490086024458e80e59daa039409641918d92257a072c023063626443de8ab516fe000c5124091804605441dd83bf02461b741c980e50459010e00280250a92020c0118151012200fc09a89e1008504de6ea8acd059d04d648c8917120a14942c24043804a00840028149004a30740118151000a00942a48091007e020c01084690086032409a8137144e28fc29281310d5e372209bc31b1aea264461a8a24826b25cc4bd8ba912f1010e01f8a2100863b844ba8c3507f103565178d7512e90326110802081230d2c1a686d51392064c3ed4025812200940674091810600140108091014614f4011825f07061b8c05580c9142a25c4751862707820c6c4c887bd14e22ad416640a38e0210a2012c005012214f4010825f0dc6008c0a8834b004a0d3436a80730072) (ReplayFast.packedGroup 6 0x29b4157812113d6150c27c41ed91aa02e44bc83cb019a05ac5178215026602a40f68ac51432081e449820683db00e40f68121068216743f0422d869a0ffc0bb86d31481081e1038a2484430ffc110891d044b0a6c3688a4084430dec52088d502ee1b4a10ec403043728dc10cce190e0a2902103c5190a261cf45204197832e2b1436e81e183c2290a0fac2d705e20b0a0cbc6dd14861b841a5834d007207b440e824b04520e3c0cb8c1d03c1065e0cb80a9013e0724202840106821c3c52041f38e16164c37741f1881610141ee8c5483df100c202832b150102e652081eb03e607c41a5834d00721b4436981ef0172066c09080df06d60a643fe40b98da607bc368834d0696229c47c8d1f130a054c05c822716d62b8c104853d171a18da0f9c705148607840f8c34b069a00e45628115103a089c51b8ae3155600144d787051c3103f61e780fc83df0d2c1a68b13007205b440e8b210ff907b6129824d103907ae00289ae83cf043c0dd41e18d8628620efc1e90051076e1258a8683a703544d9417f80d614dc0a18de7167221e40bf41cf8ada29620bdc58102f5021e2dc80870db227f20c4c40b08060834547418787160e240c3818919b901be0e781d10e1e2c1c4f1887514321b4c5ef8a150a821e2c509402d805a01ba0e8c70f14f5073e50d81ab0685071608a8ee48387135c2dd41c198fe1bfa0d5c70514f505ae0b580df1a8506a612a82270c01069e242801b00220064209841709f1068e33182d5091e17aa0c9c5a115ae1bcc35d86db0db213fc0ca8011085d063e18e8292825b16bc098852700ba07a46e6411f81e6360206acf0901aa0d32074c131023e1d6c538835c81ab116c4d880d5134218b436b89ad01aa26842a48e9481ab26b407480d51d2903a622d86d281ab26c407480d50a9a04b41a5894881d326b474a845b155603a44d4819308b626c4535890914f623040c789ab01d61b4408d86211392239c4d7825d0eca16346134193831e26ac075845b12ce1b244a48063118214bc0d189a90d8e04c44d3811b11ce36043ad87f9032624246188dc5135d064e03188c112ce116c4d88ccb0325068e031844508b626c474a84550a6a3284220419390ea26ba0c7c1e105da26c20c2c34d01aa0d2a031c9ad00c62eca0bdc65d076a1b920aecc9111e1056e26e86be82ab16bc285414d82721bba0a4c3cf0716070c37d41398b163c4209bca8f0e4d04d617f829e825b19642fd405380a6272208fc0f51b0103fe3628e4881ab26b406a80e98d92252206cc6f30dde1b6c629406382ba018a06ac039021220dc11580d509ea381c2ce858b038a1b6435f40d58072042441b824d0452036434789ad023603544c086c1136a12d436e80d701cb11dc241867481ab08d4075811501aa046c4738039021220dc126892b01b2381c4848cdb135a196c4608883134626744d980e512ce345c06e82af177e26844f089ae81bb0e8c3bf878114e21e4c2db82d501ba01e467b40e581aa242401c8109106e0934113892b01b2336c4d6865b0c3204544608573139226ac26e8aab0a6a13e407f841b13420174260852f00ed038629a8d6881b326b408d80e101d21b044da80e501b103a607486c1195226d2074c9b115ca199436c86e30dda039672489b281c326c417689b281b71b7c06b40d98de61bbc36d8cec81ab04240e040d194f22ad45ab8a850005033e00289410e0a24aa064c6dd0db6066205fc1cb029902f627084df033102e611383668157162c62040a3839e341c376409b8a6a2db45498c6d0295024632b8a1681130d5c5a340879ab63552041cceb09d6199449f407f8a32115c2204073858a199451c405383260a02021c6db003100c636f80da80471b6477f400980621bca002c009000a28ea010c009004225f41e0802306f22a62002c009012200144a086c900e62582002c091000a0024011802112fa0de41e0808300a6164c5198a99145214cc2748dcf0b4211a437184cf0aea0eac09c87bd0f7e1f0453887710f06010c520807f1242021c0d581a901d6061404480f312c102261a88f231aca03a2043c009000a0244274802112fa008c1bc83c10106164c5198a99145214cc37184cf02721ef453880431482282c4eb807500f20d641ad826904ce1e7a03fc23f1e19014e0048b67010602440048005004600844be83790782014c5198a99145214cc6b4842b13161bc437783e90e321aac6ce8dfb010e25042748dcf09f603ac0fa8f19021223f41d581390f7a29c40218a4110fe248407c87bf0ee21ef455a86fb054616a42e18853030a069a029c00916ce02440048053183a23f41d5807d80e62502029c0830122001400480ab0de2150c4578053128219a4338842709be2d2c318405381060244002800903a629142a1802112fa0f04011837909d20c546fe87bd0f8629c43a78ef514821cd4021ca291b9e117a020c22713910086041809109d21b8c004800507d2008447e84cf0082010c4a0890d16e21c64373898b085602242524043801228ec5b38009004223f40208a3301061b8c04884e9099e001401183e900a6010c0918399013628a42998f188087046c36e8ad9031e12d438c8dfb09be07ec49785330b7901060048a3b16ce00140048083012202ac2a186e309d2008426788fd1476074c08d871d0d0a2a1c3788a45187e)))) (q (q (q (ReplayFast.packedGroup 6 0xf6c048417f85461afa0a5c17f04ce379a0a0c22508060f6c18a412f860e019405240ff87fa37ac18740d9827e0122021c0d90ece2f74377884f0ce2010a044cc231ac232e202cc059152631b45558449000a391a02cc53509ba2a4c555819118da052c6a98141000a391c0e1403b824e06940c8851b0a9a15242a28a2711ae27b421f8a31025e04c4044897b0c120a8401d88fb16de265c09b8611086a07040f487d31026016407f86830bde262441741c1879a1a1c0e040ff81fe172c25d8bc10b56062c3a387fa81ff15e42bf8bc080b3016461e403b861a307401d4089824e0644513813112f60fa43688e490112307407f895e811328c40938191144e23ec04481d6834b0fa473286d2832314d45498c6d159502266d985af024e27b421a8523032229e455a86fb07760da451c808912f506464098dab1506235c0ee854d038a05f209bc5a90b5e354c51340db880a0bcc0e580cd0091035e0f7818903fe0872007c99701ae003c5238ee506962b140d282c90ce5035e4cb89b10642120c322864701b601cc06b819081b7191c32284830076035e5628c1d01ad003e4d88325065e003c00680db15b21c1452240db8906036a040c081026d0cbe4d88321001f00ec007857b06a2094c3394329948a01bc46b43259362191c1a1832183e207ac52241f18b3a162c674400b801607c2103c00b040d05c6005817083df002c0f7431f80162fc20cbc00b032d06b600581ac826f002c09b403d801600f20c4c00b0311067e005819e80d3002c034431d8016206218cc00b11110bb600582ec862b002c78242e380160b8a187c00b18a90c360058aa88617002c73b42b98016302a143c00b176d097e0058ad28487002c15c422580162e3210ec00b1711086e0058418830f002c23f40af80161202053c00b08e902960058b6a813b002c19a409180162d62027c00b175901360058b2e8097002c5474049801602ba00ac3a3030d004e0488a1a8017087445780150026002c0258243109e0c2c02686330fce201c024821b06aa029c052809d009e30ac4168dbd0619012e00a800b0026090c427821d061622bc02686330fce01240258541185620b2025c0150016004c10e88af009a18cc3f380490616090c42780a5009e012c6158b491059013600a80130016089410e88af0486213c1858049014e029404e8c11109a097c3f38c2b105a2a4c026425f802a004c005821d115e0894608884d014e029404e8db3009b1b0c57f4049843a012445780a7009e013415082bd050e192434642218d92201a10ec0150026002c10e825f1099087618a821b002a004c005821d061e20b445788050486213c0528005106e29ec423837b153234ac1dd81231e9e07ac56c82210e36191c1c74315802a004c00588af04be21343828224861f22bc027804b0a6a2b2a186c6c715fd0c2e02488aa83e717b40f940b990ea02e20d4c1a901710c265f580b880a717b40294307982602e203fc5ed00fd0ba62f682e8833f067c05c414f8bda053a180ca9d01710bf63ea80b885f3335c05c42ed866e02e2175cd4b01710b9e60380b885c73c2c05c42dd8c0202e216bc9f501710b4639280b8859b37fc05c40e781ce02e20ebc1d701710b1618080b88587266c05c42bd9b5202e215dcc3101710ae65da80b8856f17b46a242b58bda21b2159cb3d017109f613e80b884eb09d405c42ab887a02e2151c5e3017109de13b80b8854318a405c42938c5602e2146c62701710a062f682808517181c05c42878c0602e2141c5f7017109ee2f080b884d717b422142698bda18d2133c5ed0881098631280b884bf1b044514243802a002c009821d04322f84457421d802a004c005821d10a9012600a800b0026012410c4231886a34142724049915e18bc026804915f508862c58220845b01745954225802a004c005821884431674242421d8d8e228a10dce4b10f908660028836840f01ac0a18207165a3c1210bc3d5072101ee1e4807b17a632ec65c41719e0a05c459642078a7e319a0f7c40b080a0cc454741eb8dba1c143774197835a08245db8a8f032d06b6202840b067a2a3a05cc0b91dd105ae1ea84a6805314bc02e8028817302e40f5416587961b0c03740b9817228da096cbe317de0aba05cca41043202e451781651df102e60b58a3f0d82290c10c8a41035a1b443698c2d0c5a247405c8aab1df102e605c897906f627ac2e08151144a156409688f903c3046c0c9416b843229040d6816b077602e44bc868f03c224741bd82d103da2a6451241ed8a7a1b4a0f0c1ed1df100c61a6834b07b21d4c018866e835b235452081ad0e0a2af40f041ad91aa2c4c0f78a41035a07ce36986d10aaa18da0d6c16b11aa29041dd868f035a01ba0f7cb211ace20720b5ca3702d63be20cbc32b080505ae1a681ed158a065c0b5811d0236045440e8b4b146e08642018e19019a07cc37786ed1d7608542c580a91b0619941a041ed958a2c84744881c82d705ac0cbc21b080905ae05c8979032e26541a6834b0d7605ac10e8221042e290c36d83cb045a23540f688f9183a07f41058a190b76081c51741ed843a0ffc1a58225033608740cb8995042e290c11688d50db21b6c6c180b907fe25e41a5834d04420c1401c80eb046a1aec50189cf114e229448e81ed03de165c1458a3f0de624f4329849b01ba) (ReplayFast.packedGroup 6 0x6743504077860a0d140cb8a1b137e077404e82870402072c478836912e20f2c68a8a1303da1b4c50b89e31d86146c02e84c10d4201dc41f884b109210945388ab50e66206c08b81631846068464a42df800a269c50e8b4b078a23341a281971436028c16c898d081607741a680eb1c5e287c37986ed0aea159c36c86d3088e0e0c04283cd12e106fe17282df018606fa042c47908060f6c04280a4837f07341db40a39c5e287c7a383c90ce219a422386db0dde15941c480a305b22d2c0df8855069629541a682db01be00144d3840b0806073410a80a119060dac35f828105050f3628d83cb1b7e16bc509853d13c6308c409881f156a1ccc0018163057624521e4c6d11439058e1bd816302d204c402e8a1303da278a1e2cea11e890f0e1ac83bc87830aac63742d99c5e0b621dcc3d503de100c0c6821c85b3287c1dc86db1e9e15742b4839505b20d2a1dfc201042201221dec005134d0ee650f86dd143e1bb475d8669088d0d6627181979e4218b44f1862f122a255438780b90d1e065c201840b077601bc466822d12e2327c0d6422d87b602941a5834d0da60a1c10880390502223c1cb41ad84ca0dec1168aaf06b1065e0cb898d1e42285c31789150c121c3c05c868f060a0ccc0268935047e06b42028225077625c403782b5119906b6182809d03fe072c4668369056a25c20cbcf210c5a278c317891512aa1c3c05c834b032e06b41a68235007203ac1dc8333009a29b40ff81208773077420181891c66012c466897104220dec6fc8bef04590ede17d8048876b0cec1a8843e833f15b41c6415784760e0418982af02ae32e20adc19f02b5071600289b2804300840e2401580420052095c0210255098e0108262866f0084573433580421f2218dc0210e890af6010872a803f008400f4281844e0a0204bc343012d0ad61e5826506f61dba14cc0a917490a4e1a682b5161105060a08224844715c40cc4051800a24aa010c02100a2283a04ac4dd0a21008615e809500420d0c505809986a21b4a04bc3770de5025619b8097000a268c0108a0b0e0a369c04a4097922200842558a0b012e281c00289a30e0a36dc0f688c913be32e43e98ab5066e12b45d0409794160cdc0108701085202564ef86d3155627fc28d8334804302544fb83370532008404c8a07141618cc1114095866e02541498a79107e008404c8a071222391404b831b1345025e4fb833705320254149882f0fb2025c4f98a0b076715245cd42239856277a010c9f70532282c0108c1113450266505829913ee088c31689df0a460262111ca0b0e02026428d86d6813327dc19b8095052620bc3ec84ad0956141204bc4ad09561474282409593ee0a6404a89f30a3a088a04ac33708da11ac2328099012e02541d98a070c1622821d9ca0b066e27fc306860f13be2c1448842999416001419b846d08d6119404c8097012a0ecc28d833b0692277c4f9829911410ece4d183430da50cde1da83b313be12b425584a9141600144d1870505761b4c60880b91222146c3048a07066e1b1c4f98a7b1192017468c8589060a077420543378a3612b425584a906920d4419b43b588da025404c846508d6025c45043b3857a282c1468c1083af075c1d7c3610ddd07161d181c480530e04014422d8c2a08b208fc375023d079e10281e6831b07340c6433f86ea30a20ebc33f03ad0eb63878b0687570d8469143a98b821c521d3c5c10aad08562e08214873b17042d3439b8b8216921ccc5c10ab50e5e2e085588727170426a438d8b8216ea021c5dd00850e2e2ed80428423084402142018402010a1c4c58700850e0e2ea8042841f083c021437f8a62010a1bcc4d300850dde2cb804286e3166c021436f8e26010a1b2c54700850d862c9804286bf154c021435b8e0e010a1abc71100850d4629d804286931514021420b8416010a1a3c70300850d0e3858042867f150c02141d78d761b6436d81d686370c6c66143078a4a0c1a19dc54f00850cde4f98c5713ed0cd614c89f2864b1f640aa43078262142a15ec00513450a6625784ab095218342108d7e852712ac25785ee8193032402480cd036d02f605e84fe84c3047444340e781ce0af20b7c31504e605bc5964203825e09820c6c1cb06d105b61558d94826708340c6411185e609fa085cb2d08de0c54052836502f103763c2834881970a4c03582e2815b0a3436a407f86f61e62021ce3b008600144d54043946628d438286d30752010c08580b712b1010e19288f5021625645198a350e0a22744e389fb03d61bbc37981230d761b6c36c8c110ca60d341a586d30086361c07582351272044451680ad12ea032c468807f158a152410189e71232017418980dd06f6276203fc0390e0a1b4c0908a6d01be0a84319829b0ab2102c099807e819728d45198705145a1b4c2a68a90815b28d4085895914661c1437986ef0db61b646c3866b0da60d3414c80cb02da07cc17e80ac853328d4085895914661c14377834b18221b6402186d3064a0cbc59086330532080c1838bf70ab10cbe1a5834d00721c1453682571612089c5558ae2864b042c4ac8c1d075105060a0832183fe0132088ca3119561f82056c10b12b204440564307958a213c1018ab883af116401341c5996200520e1c0650301069627884f50322060c048c065014a02420c8c315041a)) (q (ReplayFast.packedGroup 6 0x100203dc00b030600e4065813f061e04ec222803501f201ec422826915d901ee03d80f90306023c087810d061a2d8a047c0cb027e0c3c005803902761114057824f0496029c04740af801600e4065813b006a04942748a7b0e0a02bc5ec803f077601bc6158e16811f0e4c0478c64815f02bc0c380a7073a069a07ccb510016032c09d828501ef03e45b4407b819604fc187807b06c60a9c07b8445006a09a406cc3570da501ee03d834306ae3baa065cb2d062a01940c080cb031e032c596831500ca05e422283a7167208ba065c0650a9a032c1af406580160a5c03280a506d9032e596831502f230b401a80cb1702284a065cb39006a032c069cc2b1cd1032e0058039105a013c5bb40698a8204ba00accb10029002e034800b02c605ba03dc133081101a603480ff04e209cc06c807b06ae0d0c7a580ca80f701a407f827104e6036403d834b0e0a258436580ca80f701a407f8273062a01ec089803507d2034c5248e49185628f44f8882b1b66287a069c06901fe09c413980d901a6040c36180ca82070fa438781030cee389a069c06901fe0974139831500f6044c2d780350d1e30ac5d083a910c21d34069806b19f604ce6f0830e822728a43828e3e80f7050c0e1807a81b30c5409980d902f903fe07f8091053d01a6089806b00d203fc14f406982262bdc01a85550aa2152c03581710a360974139818d024e04fc0348a451b1e28ea0c6c27102f204be7a88b42822700d408980a507fa019414f82a904e20d8c366846f01963d2c3848268822704bc01a8bdb022609741b48127027e05cc18782a90d9a27bc28d830f05521b345148435031a0c94417418d861e0aa43668a29086a18242f9412f86be0d941a18cc8822703fc1b68173053d034e4f68b5713d1032e1178a1c806b09dc1768035025e0a7a01ac12f05da080c13b8243014200d4027824b04a22f1c089403584860284176820304ee2f1c1b5813b006a092415181a90d1a120c320864b0196034c17182a11dd5034e17c81a50de1032e273817e806b09dc5e3836b0276090c10680a105c60a841768203019600f40898039006a034c0c1818d0d1a11e41c9818f86ca0f1a0c6c20d03060b8c15082ed040609dc06582dd031a0e4c1b282e305422d0a0c6c6bd092a0de427f83a6822702bc10d868d05b9040e081811282ef1b741d586ee82c70c9c18a415f8b8e3d3c63c807281571994055415d8cca04e208bc10309c200342d0869f03ce13fc2a5849d085d042e084811d014d03365a580cc80ef0d0c005807704020c3c20140f7867203dc1b7840281ef0dbc03b40cd958a098440740c3928a3abc47140b98e1e02e2051c315030502761c8839507b21c6a042c2450511015e02b818e80f7029463882b8809f040409d810a804b0894719818d0099004e50e83c3142e004c50d8a1d000a269c7178a1f010a245404e898d009e0eec1a5834d14da03ac01c8257044e08ac36986d10a36028c4668121004a0a344f1807b12e20bac17e80a50a1e1434104828b05f20bdc205407b802624d4189823f06f60abc3bf878714e21d8c3a88c29142601ec04c4025810a004c50e834b14da0d3401c80a30242233402786d104ae089c1dd8935143624541898a171c8a07b4012897106f634ea051ca1d010a07cc50e8db70696004c042834d0072095c1158227009e0eec50b8a1b122a186449a83130cb60c2421f85390515013e50e8005134e100c00980850532101402780cd06820bcc0ee809d131a285c50d89150c3224d4189823f06960d3453680eb0072095c11586d306ce146c0bb8971119a048415a816304160a2c16887610866278c3a58cb8813b00144d38e2f143e287400984510dba027475d87270ce9021600289a71c5e028c4c6809d0109028e00289a70426287450d8a17193e0aec3058013126a196c051830508060eec0618ac709821b4431989e28187028c18284030776004c49a831702be23c415d860b0cb622544df809900ee284c4b880c3104217ac05a89e3084a147c01087b11061030e4668a7114f230a428f80f713c5028e15d867f002624d40af88f10746182c32d8895137e028c34d883f1096210455a879510460b3c16a81a305620ab403a80c281470aec33f860b002624d432d80a310961a6205ac63306761b5a051c2bb0cfe004c49a815f11e20e8c32d8895137e1e5416782d505620ab424680b501462ad4061c0c3047a2e82061c895137e02640198a13077616cc37f40a38cfe182c32d883f0d3102760098a1f0dba3d3c01886ee810b100c202830f10b6072436f838f06962c840fa4077814a0844005403388061014100830e802728741e1803300ee004c50f4077800a269c5a5834d192223c41e288cd01d6286c019865305b2263437986ed0db21b6c2ba844706961b4c1bb825303d20f3442a897101be097c0428331165100ce01983bd014601dc48a824f18a20cb40df840a80ef28745a583c5119a0d3405182d9050a0dec4b886d104be0d2c129885501c6037c1b4836b165202741ed82810506030c35f82e10c9e0b1a019ca1d05b226341a28895137e00144d381971696286c1e288cd05be0c14191832d043a245403b825f080a25c41dd80331a1a1b443698609051a146c16989e30cfa01741a680eb198204c45098099022e1d940ae41178eb61d8455a874f15d6) (ReplayFast.packedGroup 6 0x252445d806b0c5e240c665894512b61ffc3a68c2704ba018419e832b014a05141b680bf0809018600289490182020445d805712be01ac3178903199625144ad87ff0e9a309c21a860d0bde19ec030805d0a5e1d2c22784b9089a106c546885f10061ccc2228503017a1b4c1cb86b5013e058407586c112c619943358bb903c9027e0ee8f1d081102064ad80810a9a39fa035c05712be02f4368405780ae256c721806a80c3049c12e836a80af027c0308057117629ec7094061800a015c45d8af91841015e4ad8e7f00c2030429784c1088a00144a4894b09d203244ab8e5f0b5e03144a2809f0da20aec4ad860912060174721896301a623840f485cf1026207c55a87330f120bbc37d816701e20eec093836d04ba015c14882390255034e18f8018818b03244ab80610262345406281228193027c55540c5813e0304297844512ae397c2d7895b110a030415d890300ba14bc0b381e911c22b6470440c192b602044a785491cfd029e212812a811b0ccc023406b811a01ac1a48b5e80d7029c4b18e7f01820d845ee867119c201aa060c3610d1e01ea04fce43014d00b604f81ff03b200b205ec70f0119029e0028af881030204046c0051291020e1f5849680a304c402840819736382a038c70f16f100de4a28abd1c5500be47b803714ee23f447b82850e0a2c84017806d8d8e004a01bc8f70d92238201ac6c711e100be56280ef1572203a00dc6ef1d0a12c200cc0191662006400d800d1e0e2e6c2a48b34804f15240134019803600340178019003500be01a8549069200bc4d04035983a2e6c4a4400d801a006e50e86e300233904009826c801b111400680d90022006c01a870503262aac0878037061a30b415d846106ea06f201bc7050326043c56b8c110db61b642d086f3068a00dc3358cd50702310201bc7050326041c08c8ad70db2168437986751c8a03240534035888a00d4036810f03261c242d081e700e2045c7818047148a2484514837304760c4c615808102460e7c01b88650f2a0e1c16a40818dba05ac10b80c505e20d0201bc10f040a06d41c28b7f0776129c1738299006e02f2036c345054a236200dc445002200bc00ccc1d12c10036222801901b20034017801b157a2582017c0170b421c143798ad703261b6408d81070fa219d424d80e116f6032200dc0d9001a006400d8046805714bc46c401b8056006c21c84c112c200bc46c8a3b062608fc01ec65b08220aba00dc5a100362582015c445002e291200dc03d01b5005e2d0870903c20902006c0d9003216842228047068a006c0c987050e1200ac54f86bb0dba1b6c4dc84ff082a06ec0dc81e703fa0a1c10483ff01062f3c1cc82230a32003400b843304ce01b412c808d04ea0a7a015c44503261c14040802a811b2914490815711b102062d0849b0946065428081e701a500ae22281930e12039438285a10cea03dc27f850109ba13841cc81e7040a06d4015808d013e0314060819902d623aa015c205036a0394040802b179e05e207bc44503261b9c2d08415085e06ec0dc800d03fa0a1c15f819880370d1406c80190b42041c59887050de62b5c36c86db01ee006c24d866b01c20324364808f144503262d0870515ae1bcc36c86db003619ac25186b903d60aec12a80f9182a0a6411982f3019103e620584031bea0a1a07bc1070232088207ac6dd1325036660e8f088033004400c80d915ad036e08d84ff09c20c2c54340198b4233bc00c80d9868e26ca00cc6f30cd601ec1a489b2802316840cd8343041601ac0bb86bb0db21b6c06c801b0032069c0088349108903662d086f3181a0654251838b020e073c0db40d389ba0e62067c6b904f61bb475d867481970d0c1b08d5c803f03c400f40af89ba05b40fd806481470d0c0eb4067822a019c051408383aa067a01ec11b03b60d4c0a9803c80f70ebc37986bb0db2293427c407981b6100a032c4dd0a660192035c343075d019615582b300ca2a22034c549015901960ec838c808f011c034405184ca0d72023c05112760194492804712022c841a68efb158a04744004047808e01ec05788df00ca249449d806b00f224c402e8083019624d408e834c819715f407a87f480f3250449d86e300f2033c77d406b92821b8c03c80cb00d6033e2a486d281970a140578065124a2504371807900f6011c0a8893101061a3c36980cb0dba0d341a5832f125229b44938d2b024214d449b40cb8dda1bbc75d8675090602dc1cd4083928224ec3718079127e02e406586ed0dde020c2c58efa81970a140578065124a250402381510dba0d2c1978929046a249c1e581ac815f0194492893b015e046c77d40af80ca0d34492409186921b4a03dc94100f6014406c894080f70d24035404780d622e40238a7b1281011e0238079819e250a035ccf9126901a6023894280cb1b2449d401580f201d400a404f924200d651d85f90d0a2da2005c065009e002c01a89e314f61c1456a4035809e002c0328aee8017002c01a806b040e18cc6d9855504d610c2027c285001603dc03289ef00d6013c6f48b4280cb00d403d814b02862cb40328b39062a0604034817880f7002c14280cb027603dc065813f00f605c40b980af006a0d7c2a680d3012102be187870f063a0d8c204409198ba01ea047cc2b147101ee0488191019604fc187807b014a))) (q (q (ReplayFast.packedGroup 6 0x7a400e806b002615f44f480eb1472000c09180e10292246c4bb837b004d000e00e806b002627a4069834d016e0364743857d0a5603ac51c81e91846205453084ef083a207c3998813156a066c4e581510da60e5c28186d10ac2000c16b802700ba02241bd8161086610ec4bb81270f9a2c241b483351d220eec33e8a008007391400183bb026d03364f4891b12ee391402e837b011a05a4201875b07762732023c1ed051a3a1c511891b008e25da05bc01d00d6004c36380c080d7007403583bd07d238bc720406b8d8e1b0c06087051479009e6118d331bf1007600e80d9028601aa00ec0fd0e0a007405b86d2803b03f4069870501de03645628129003a2aac55e8bdd0dde04ac18c810f0d76005436d882d02360d2c01385af0a4a033408f81f703d2100c6be8d96803b00740f8812a825304a405b8b9a81fb0d2c07c80fd158a39e41ef411392fe044c46d412591da0ba445a41139456332c4f840d38296024403680c1069a052c069833b0da5034e0a580990226288c48d89e9024a024406986d2824b0d7c369411381ee00cc089840b077e05d409a40ef8db204f2069c14b0026034c0778b7281a70d4414280d30296004c0928ccb196d04960a5805d0a36004c07581250276048c65b813386f63392092c14b076a004c1c183bf024a100c17f830305161ae43778f3a81a703640a5813300a6034c4e4414b86ae03040028357068e2eca074c49b093e13e2023c37b04ca03a2003c007008d01ee164807a81cb0b2407240cf8592033a006c2c90019006616480188037006c02340cd819a011a0a4c3b9008d0516164829881af035c023414384c2011a09fc2c9065d00c61648030827b3a14023413b83de011a09cc2c914d904de62880468267097c023412f9a4e011a095c767008d04a674d8046824b0c8c023411f85b6011a08cc669008d045e164867482270cb402341118592095a087c671008d040e336804681fb093402340f984a6011a07bc24f008d034e13e83be80b32914005c0bf14721b1c005403b8db63aaa005c00b02460314094895f07d2003c2288ee6801703141f480d31cca01644bd800b11ae289c6d989ed0a4e10fc01d82bb012210d451c8155026e0df4546825d10be3c741b340d381a623ec06283cb0652398c02c8a2707d23924094895f067e1e8408f809081a703141f480f712be1b145238e4900322b5c06986db19d501666d3805881ef054c5908dcb0039038652a804681a7388437686d90db633a2064c01312a9031e4d680c9132502a605480c701a502a600a80a90b162e42069c015015302a437740c781a600540548ebb0dda3c0433286410c8623645cd8b910da215240d984f7155639141a9843f051609fc0888e6681531c1446c400980120574376401591b21b6407e88d7171e233409c88d30152011c32d80ef01ee22d406988bd0dba22fc1e58cd5090e1aec1f488671186046406388b70c3208fc189801515e617ac161841b118e038427c88cf0a3616bc07c40fd8db21c245c788cd0272002207bc0a907d22e3c00c40c785761b443058ac70c66130446340a98dba335436c8671000e235c06388b7065a02a45ee88d88153335433886dd0db203bc374826f0942322c16380a101520bec10a8406800f19c43848333000e3a6a063c0f7018e231a07bc0ef0d1e335433886dd117e234c36c86b901a622f407b88cf1ce62364431886117ba1f643a681390c3a233414684e508660b1207bc8d9023207b2063c0d3117a03dc0778cd50ce21b7445f88cf1ce623644318bdd1036031a07bc2cb01ee304446c40f7888a234c3478285021e18ea069c8d9022622dc08c811701ee2e6c36880b90a360a3446b88d30206231c09286d90dba335445f87b3090e0464368860907d203bc43388c309d22aac09c80d3119e22d42d780f917da011a07cc4c10cb60e8c07f8697107e212c424867d0d021eb43ca881b01fa16dc07c412581de236408c811701ee02e446b8b9b0da20a3446384c10226040c46986090a360fa445b88671186380436388cd01a62aac45a88cf04b616bc45f86970cfa1a04092804706260e8c07f883f1096210442487ad0f2a208c40d80fd0b6e068c07c41259d0a053208cc70501ed045e08c80051182045c46c811317362c6466a866b1c420d3400484f70525046646c811915562e4208cc8d9000a230408b8b1f01de044c5cd86d111a618b41cb8ad7065e2c4208bc8d311b21b4c36881131c8a15243d941158082014a089c8d91806235c077800511821c145cd86d1057618cc46988c71856233c087c5350f65041e1898aba820708d4643834b117503fe32d8cbe81f3130418d823d066e1ddc6cb8de303f100561d18821104e1eb455a87951be2052400a818b027a0c5c16a40ef91b203bc07bc005118103be4698ddb1735036e19d80708013002437740d99696011a064ca3d14721c240af40c586b2286a060c005135902fe00280d4810f1c2404383c6817b0a8c10d40838c32020a056ca2b12460fa44f885490da602b41ab8e49062628f432d8d6a807b08fc30d8313098200f204fc6cb00ad020652986c500ad01ae562821880c3258402bc0051292015c4af80b900ae257c05e806116b602444aa406180c2255c02b895f017a2aac5af4061810222ec060852f0b5e1f7c04080c10a06015c4af80bd000a) (ReplayFast.packedGroup 6 0x11413140718c3203fa037c619020d01b6001807c80d71b741d7405187120142033c0051c81002e003800a80c7042c0ca405f915a001c454405b91b2001c46b405793ae001c4e9405386ce01e41b4405186861332026c0271475003607980fb001a0022025ce4f147900562a58014808f163c004404389be1b6c35f403b817a0d3401c834a806f042408e882c806300c436d835b07121bba01ac27715c500c600381c506b600c433289828063001c6fd8097084d00b608d80088033248458a801912360014016890880330064562834d183a0d2c08e880504522d4c49185c70dba022a017c34906c201ea00cc019024500b63828ece80332d540028909157a22dc2748007003a000c00c870500122aac48b8b9b012204fc28d85490b5e07a4482890f017639ca00ac015048500a6522802780521b1c0134029804e3954014835f000e0a540168a39000615042aa851b0e0a27a451184c1011e16bc15d891b08720c4c01781230062204c41f8ded1bca1a82018c5af068a1fe455a85071ce62dfc0938bf3006d00be382845103d6035c329857506261a843da85c8805b027c0134029804e1b0c0028063173628f2013c02d004e00b401486c9018206ac51e402d805200460028010805338b43628027957a015a012c3a5076200640044023862619745e6401b8416002200bc3570131002600488fc802b028403340098be2001c00b800511ce0054004845d11fe2aac1d9814e802f0024238809111e1005647b8035001223dc22e88ff002a237400388fb00d223b4048802314f6015c45a8381000a00f447380ef0966005c00d4023801229ec45a8003068a024403488ed11ee117447f801511ba001c47d8005007a239c1bd813f0185002622e88ff0e0a002200bc6db17ba046408788ee802b00bc004c00511cd001e01680091c1e001a004c0070d821a3c00280d50172001c347800501aa1c3c004801714450026004868f000a035400380150b5e008c47b8e43183a011a011c52f0e59005e5558e2e802b1a3c00280d50e1e00540488358802b1b0c0034009800e1a3c00280d5001201c42a4804680130204003c68f000a035438786d3000e1a3c00280d506920314363868f000a035438786d3000e00544f4868f000a035405c870f147a008c47b8009005a0a141a48351018a009c0268b5e802b1a3c00280db01a90026347800501aa1c3c535891a800f002401480071806246a003c009004a00a4347800501aa1c3c01188f7005a234c06280b9050a010c4f480070206005402b8031009a00ec4bb4007805a234c02e82850d1e1c3c01188f70a56114400b81230db21b6c77f8007074600ec4bb804d00ae08ec1c081de80770dec03f87a11745008e01d80730dda388401140438d1e001406a862d1e4100a60048a3c804b002451e80090d1e001406a870f004a1bcc2668072804b0024347800501aa16742c580731dfe1b6400bc70f0dd9005611d80288013002436380150d1e001406a8359002e00942ce8cfe804b009436c8cfc804b1c3c37780ab0dd9005e3478005185a035200ac68f000a0354387800914d6248a004c68f000a0354387802d002e236c36388cd002a002200bc68f000a035438780171556010a00bc06d002e0a14347800501aa1c3c01680030172012c0cd86d10c5a22344db89f113ca00940918051027e25b2028c60f047e09941bd805107960ad43d187a706221ebc3978085004101360cd8003005a04fc662404b8d1e001406a8345002e013460e8e9f11d9005e142868f000a0354387802d088a1b2402b80030172012c029805b00be005c09f812480bf1a3c002804d01a9016e47f86d3183a0e5a029c68f000a0354387805280971a3c00280d50d921c3c02580539556013636381968097066c347800501aa1b2405c80570006186c22282850e1e00b40128123009604fc4ed8a2b0b5e10d40e0804d069e0adc09c812704f22b8a026c4350c360174297828500a6272410f825d184e0df44178751089a016c053404b8d1e001406a86c90172015c0018445050a1c3c01681130d8e0d6402586d90db60d341a586d3023a13dc02f811080973aec37686ef0cca162c7598ccb1b250096142802506960d3408981390072171c36e811104520272014c1e9076200a2023c6c3018900b6347800501aa30b4347806b0d1e02240258123005a02dc023868f009a059451e404d8096048c05b80470d1e1b1c1e5806e809702dc0468189067a012a016c0b703a2011c05b83011b6e00b434780c5008627a448d8a230c2a0994118403180ae000c37183e9024603d406385c700621142021c68f019a02da016c68f017e0d7c10786d70816083c02686ad005a010a066c6c7018902de34780be811b10141908188808f1a3c02380898e1e02fa036c6c900ad011e02380570d961a3c05f8a7b06b101ae1d680be808f29ec009868f000a0354363814112ed009e511829d11a5007602c891e8007007403580130d8e000c06c834d069603e44698101100d000e06c806b069a054400181ed004e011c1a580f712ee014c14686d0808f009c00180d9003a01ac009834d01a60d543688633008d009e00e806b00d9000e00e806b00261b1c069801d00d6004c2958151016e03641a680eb0da23a1c0f4800314d602e4046812f080608b4066400381a60d3405b80d91d0e)) (q (ReplayFast.packedGroup 6 0xd9c5cc83bb014a048c5bf80b1158e2d146498cba800700040098007098201c44258789107e2ad40058005012e009c30c8313047e0a14001868f0e0a2aac21f8019019e02a402e828f04ba0a2c33d800f00a634b44b94019811e118200bc0130016001404b804700c2009c00a80170152236a00bc00700020dec01e40158016011c030800314a5004e00086c1000a025c005801306ae02440064013809600640058005012e000c003800d004e005400982bb059a0a8438285351de200d44bf40138006012c0058019001a2adc00380010cb636b4009883f09ba14d46474015800a025c01383550136004c15d8705028d004e55b8c2b16422b1401b83a0801b012c00580730019002e02683c7000627bc0028097000e1a3c524804f00160d0c1b0804b019601ac37786f300f6045c09186bb012a015428d836500c628a407588d900ba04cc4be80410695002e003804f06260f1c00189ef0d1e0284000865b09821a844258733008e0184005897d06960d3455e802d0d122364015822700ba07a43f8400b808e01840008003000e1a3c050804f047e196c18983c7157a00fa001c04d0006004c0028097004e002c2228015050a007400d8017014602b200ec01300d2000a00dc00700021864189865b0cfe01bc41f88491ad62b245798a790b52071c5f28045086601d46a98c95119d005600980030a92012c5b68018802700043608003002300043638010801b019c009400380021b0400280971492013c142804b078e028c00d800312fa0d2c1a6801502721a2401d82eb00860192001c01b000e001404b8a4900960f1c0518001009e186418988ad13ae002c222865b001a048c36e809f157a28a446c85af0a4a04c41bd81e9153233c41e883d3057a024c0018803060d00361aa801b000a025c52483c70146013c00e88d91a56003200ece5b0095006e003804f0626000432d867f010601bc4be80d1107d003e003868f003e0c0c36c868c801b022c514400b809a012c011800996be0d141e3807300ce0322003c04d000e001404c804b006600c41a18a4500b2009c00b802f0072001c018805900a20d0c00d8009013a1bbc0a286d90b7e0032003c0010d8200a402d807703d20004003801d047e00140e9804b148a016402f8057068a00cc4588e49009203245558653001e289c292800b004a0d3404782eb0af5002e1d1801d06aa0dec1e5800b0f461ea43c987af0ec616dc078802080ef012c003800500021b0452283451162392401180c8805300a4003c001000e1b040194007800e001404381d280e71b1c000404d8d820002025c061008f1b24000403f91b227bc1bd8ede806729240038a46804b25f4003897a803f1bb475d8641022d0036018800900960e2c6068116801725ec6148a268003002c000803e8017030400587051475002e0068a3b003e285c5558a23008e0aec00586d30a9230ac4f4400d923600044ad804d11a60e040198247004a0fa451d800714720c4c369801f142e15244f482af001a0372023c033147600bc02340258002256c01986cb004900ce019800101de043c77f8a7516bd012e00486f28067260c0198eff003e285c2ce86f2808f007c50b40338db600044ad86eb0b162cfa00fc3d70003000451d40038f121ccc11b8bd701da007a000c0ab135a000c1ab8001147a024472740038006011c011c02d0699000e0008a3d000e28e4001803312360c4c330817b10ae1d3c01189e91c9e01a43098aa6808f00040254033800228f45908033014e201c1a9811d1c5d00ce0008a3d158a393a000c007147202ac4d680030e0a0004019804d008e0c1418984030816246c0e6834b014e2b141a6807301c6037c36d8c11173631141c68c6d0a320e5a023c047164201dc56280a71572201a03bc0ab135a1c1402382bb009a234c0198001000e28e40098c11188a19fc304815913d101ce3828003000e1bbc3768ebb01ca0232023c04d0066000c01c80ab135a1c1403986ef069a02ac02389ac80e702ac4d687051556288c00180070066013402480e50ca6246c469800114721b6407a834d1a5616bc77f897715920bac08540498e0a000c379834d0072011e27b8b9a806702ac4d68705000e28e4001834d069601e403e8e87014e089c48d83130066011c039808501023bfc202840b0db20b040a282f50dda194c05983bb07ce2bcc36989c906d614340bf4033800e28e400180ab135a0d2c1a6807d014e246c1898705005a004c03c88d3046a03ac37186ef0b8e03d46088c1f03ba022403f8049006625dc1ed8052806718240038a39056a0dec146812d13d1000605589ad0e0a1b8c0018027005e00cc04e801b0012171c608800105360d2a019c0ab135a005c5118705000600bc009802711a6001c51c8033077600e415d80b500ee27a44bb81e30a1100ce0018705005e009c0198038805f001c01740ab87d20302053c2510496201a050ca451476185c4f7409586fe025202ac6bb00a9027e299815b0782019204ec01b0815022e29980ae80730d2c1a681390072022a04cc9b1006226d204ac4dd01d2025204bc0971e1100d6003827701ce00d204bccb5030a0ef2047c34d022a0d2a046c19b0735022e0cd812080130dc4004408983fa0022042c1af001102060d8800880ff0824004407d820a002203cc10d001101ce2d18008808b) (ReplayFast.packedGroup 2 0x2012c001806c8003000436080088007013400280970016000c1ab86d306920042001c0070002004c30c8313047e002c00280970cb6005c025800d004e00542608071107e212c4218ab50f121f5c00188db12fe017465c828f04ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294977 : (runProg 6 (evenMask 217) (s2294977,get4 s2294977 0) p2294977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h89 h92 h94 h114 h122 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have good : Claims4 f s2294977 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,(R Z4121 u114 114),Z794,Z794⟩,(R (R Z1653 u92 92) u94 94),(R Z2642 u123 123)⟩,⟨⟨Z284,Z3908,Z284,Z284⟩,Z966,(R u101 Z1899 101),(R u63 Z2815 63)⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,(R u71 Z1174 71),(R Z2169 u122 122),Z3301⟩,⟨⟨(R Z597 u92 92),Z4050,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1408,Z2345,Z3509⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4140,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1726,Z2678⟩,⟨⟨(R u71 Z321 71),(R Z3927 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1018 u92 92),(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨Z488,(R Z3996 u60 60),Z488,Z488⟩,Z1205,Z2227,Z3322⟩,⟨⟨Z670,Z4067,Z670,Z670⟩,Z1506,Z2374,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,(R Z4159 u60 60),Z878,Z878⟩,Z1814,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z361 71),Z3945,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,Z2028,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z526,(R Z4014 u60 60),Z526,Z526⟩,Z1231,Z2259,Z3384⟩,⟨⟨(R u7 Z716 7),Z4086,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u63 Z1560 63),Z2435,Z3616⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,Z922,Z1869,Z2771⟩,⟨⟨(R u65 Z418 65),Z3962,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1126 u94 94),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨Z568,(R Z4031 u60 60),Z568,Z568⟩,(R (R Z1367 u25 25) u59 59),(R (R Z2299 u41 41) u61 61),Z3436⟩,⟨⟨Z765,Z4104,Z765,Z765⟩,Z1591,(R u121 Z2525 121),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z798,Z4125,Z798,Z798⟩,(R Z1657 u92 92),Z2647⟩,⟨⟨Z293,Z3913,Z293,Z293⟩,Z977,(R u37 Z1906 37),Z2829⟩,⟨⟨Z476,Z3984,Z476,Z476⟩,Z1184,(R (R Z2194 u41 41) u59 59),Z3305⟩,⟨⟨Z605,Z4054,Z605,Z605⟩,(R (R Z1469 u25 25) u61 61),Z2359,Z3515⟩⟩,⟨⟨⟨Z61,Z3784,Z61,Z61⟩,⟨(R u65 Z843 65),(R Z4144 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1735,Z2682⟩,⟨⟨(R u71 Z330 71),Z3931,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),Z2898⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,Z1215,Z2234,Z3331⟩,⟨⟨Z676,Z4071,Z676,Z676⟩,Z1513,Z2382,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3831,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z891,(R Z4165 u60 60),Z891,Z891⟩,Z1831,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z3949,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,Z2033,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z538,Z4019,Z538,Z538⟩,(R Z1309 u25 25),Z2263,Z3390⟩,⟨⟨(R u71 Z733 71),Z4090,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1565,(R Z2456 u64 64),Z3620⟩⟩,⟨⟨⟨Z186,Z3896,Z186,Z186⟩,Z935,(R u37 Z1875 37),Z2788⟩,⟨⟨(R Z436 u89 89),Z3966,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u7 Z1139 7),Z2117,Z3187⟩,⟨⟨Z572,Z4036,Z572,Z572⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2311 101),Z3445⟩,⟨⟨Z771,(R Z4108 u114 114),Z771,Z771⟩,Z1606,Z2560,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4129,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),Z2653⟩,⟨⟨(R u7 Z304 7),Z3918,(R u7 Z304 7),(R u7 Z304 7)⟩,Z994,Z1931,Z2862⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,Z1194,(R Z2217 u123 123),Z3309⟩,⟨⟨Z631,Z4058,Z631,Z631⟩,(R (R Z1495 u89 89) u94 94),Z2366,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4149,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1763 u114 114),Z2692⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z2907⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,Z1222,Z2250,Z3338⟩,⟨⟨Z691,Z4075,Z691,Z691⟩,Z1517,(R u63 Z2392 63),Z3596⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z904,Z1844,Z2748⟩,⟨⟨(R u71 Z370 71),Z3953,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1099,Z2051,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z546,Z4023,Z546,Z546⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2267,Z3401⟩,⟨⟨(R u71 Z742 71),Z4094,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u63 Z1571 63),(R Z2461 u64 64),Z3651⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,Z945,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z451,Z3971,Z451,Z451⟩,(R u71 Z1158 71),Z2144,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z579,Z4041,Z579,Z579⟩,Z1395,(R u101 Z2322 101),Z3452⟩,⟨⟨Z775,Z4112,Z775,Z775⟩,Z1627,(R (R Z2616 u49 49) u59 59),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z4135,Z808,Z808⟩,(R u101 (R u65 Z1704 65) 101),Z2660⟩,⟨⟨(R u7 Z316 7),Z3923,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1000,(R u101 Z1936 101),(R Z2881 u64 64)⟩,⟨⟨Z484,Z3992,Z484,Z484⟩,Z1199,(R Z2222 u123 123),(R Z3315 u127 127)⟩,⟨⟨(R Z651 u69 69),(R Z4062 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1502,Z2370,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z868,(R Z4154 u114 114),Z868,Z868⟩,Z1788,(R Z2697 u114 114)⟩,⟨⟨(R u7 Z340 7),Z3941,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,Z2011,(R u121 Z2939 121)⟩,⟨⟨Z520,Z4010,Z520,Z520⟩,Z1226,Z2254,Z3353⟩,⟨⟨(R Z703 u94 94),Z4080,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1526,Z2409,Z3602⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,(R Z915 u114 114),Z1853,Z2765⟩,⟨⟨(R u1 Z392 1),(R Z3957 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1109,Z2060,(R u121 Z3136 121)⟩,⟨⟨Z555,Z4027,Z555,Z555⟩,(R (R Z1363 u25 25) u59 59),Z2271,Z3430⟩,⟨⟨(R u71 Z749 71),(R Z4098 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1582,Z2484,Z3656⟩⟩,⟨⟨⟨Z264,Z3904,Z264,Z264⟩,Z954,(R u101 Z1892 101),(R Z2805 u114 114)⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4045,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1400,Z2333,Z3501⟩,⟨⟨Z779,Z4117,Z779,Z779⟩,(R Z1631 u64 64),Z2630,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z795,Z4122,Z795,Z795⟩,(R (R Z1654 u92 92) u94 94),(R Z2644 u123 123)⟩,⟨⟨Z287,Z3909,Z287,Z287⟩,Z969,(R u101 Z1901 101),(R u63 Z2817 63)⟩,⟨⟨Z470,Z3981,Z470,Z470⟩,(R u71 Z1175 71),Z2170,Z3302⟩,⟨⟨(R Z598 u92 92),Z4051,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1411,Z2354,Z3510⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z4141 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1727,Z2679⟩,⟨⟨(R u71 Z322 71),(R Z3928 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1019,(R u101 Z1941 101),Z2887⟩,⟨⟨Z490,Z3997,Z490,Z490⟩,Z1210,Z2228,Z3324⟩,⟨⟨Z671,Z4068,Z671,Z671⟩,Z1508,Z2375,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z879,Z4160,Z879,Z879⟩,Z1817,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z362 71),Z3946,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),Z2029,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z529,Z4015,Z529,Z529⟩,Z1233,Z2260,Z3385⟩,⟨⟨(R u7 Z720 7),Z4087,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u63 Z1562 63),Z2436,Z3617⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,Z924,Z1870,Z2772⟩,⟨⟨(R u65 Z422 65),Z3963,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1127 u94 94),(R u121 Z2102 121),Z3158⟩,⟨⟨Z569,Z4032,Z569,Z569⟩,Z1384,(R u101 Z2304 101),Z3437⟩,⟨⟨Z768,Z4105,Z768,Z768⟩,(R Z1603 u127 127),(R u121 Z2529 121),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,(R Z4126 u60 60),Z800,Z800⟩,(R (R Z1658 u92 92) u94 94),Z2648⟩,⟨⟨(R Z295 u69 69),Z3914,(R Z295 u69 69),(R Z295 u69 69)⟩,Z991,(R u37 Z1907 37),Z2833⟩,⟨⟨Z477,Z3985,Z477,Z477⟩,Z1187,(R Z2195 u59 59),Z3306⟩,⟨⟨Z609,Z4055,Z609,Z609⟩,(R (R Z1470 u25 25) u61 61),Z2361,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4145,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1749,Z2683⟩,⟨⟨(R u71 Z331 71),Z3932,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2900⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1217,Z2236,Z3332⟩,⟨⟨Z678,Z4072,Z678,Z678⟩,Z1514,Z2383,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z892,Z1839,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),Z3950,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1095,Z2034,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z540,Z4020,Z540,Z540⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2264,Z3393⟩,⟨⟨(R u71 Z736 71),(R Z4091 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u63 Z1566 63),Z2457,Z3632⟩⟩,⟨⟨⟨Z187,Z3897,Z187,Z187⟩,Z940,(R u37 Z1879 37),Z2793⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u7 Z1145 7),Z2135,(R Z3205 u122 122)⟩,⟨⟨Z573,Z4037,Z573,Z573⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 Z2313 101),Z3446⟩,⟨⟨Z772,Z4109,Z772,Z772⟩,Z1607,(R Z2564 u49 49),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4132,Z805,Z805⟩,(R u101 (R u65 Z1692 65) 101),Z2654⟩,⟨⟨(R u7 Z305 7),Z3920,(R u7 Z305 7),(R u7 Z305 7)⟩,Z995,(R u101 Z1932 101),Z2869⟩,⟨⟨Z481,Z3989,Z481,Z481⟩,Z1195,(R Z2219 u123 123),Z3310⟩,⟨⟨Z635,(R Z4059 u114 114),Z635,Z635⟩,(R (R Z1496 u89 89) u94 94),Z2367,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z859 u89 89),(R Z4150 u60 60),(R Z859 u89 89),(R Z859 u89 89)⟩,Z1765,Z2693⟩,⟨⟨(R u7 Z335 7),Z3936,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1041,(R u101 (R u71 Z1997 71) 101),Z2908⟩,⟨⟨Z514,Z4007,Z514,Z514⟩,Z1223,Z2251,Z3339⟩,⟨⟨(R Z699 u94 94),(R Z4076 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1519,(R u63 Z2394 63),Z3598⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z907,Z1847,Z2753⟩,⟨⟨Z386,(R Z3954 u114 114),Z386,Z386⟩,Z1100,Z2052,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z547,Z4024,Z547,Z547⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2268,Z3412⟩,⟨⟨(R u71 Z745 71),Z4095,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u63 Z1572 63),Z2464,Z3652⟩⟩,⟨⟨⟨Z259,Z3901,Z259,Z259⟩,Z948,(R u101 Z1889 101),(R Z2801 u114 114)⟩,⟨⟨Z452,Z3972,Z452,Z452⟩,(R u71 Z1161 71),Z2147,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z581,Z4042,Z581,Z581⟩,Z1396,Z2325,Z3454⟩,⟨⟨Z776,Z4114,Z776,Z776⟩,(R Z1628 u64 64),(R (R Z2618 u49 49) u59 59),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,Z4136,Z809,Z809⟩,Z1712,Z2663⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3924,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1009,(R u101 Z1937 101),Z2882⟩,⟨⟨Z485,(R Z3993 u114 114),Z485,Z485⟩,Z1200,Z2223,Z3317⟩,⟨⟨Z652,Z4063,Z652,Z652⟩,Z1503,Z2371,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z875,(R (R Z4155 u60 60) u114 114),Z875,Z875⟩,Z1791,(R Z2699 u114 114)⟩,⟨⟨(R u7 Z341 7),Z3942,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,Z2022,(R u121 Z2940 121)⟩,⟨⟨Z522,(R Z4011 u114 114),Z522,Z522⟩,Z1227,Z2255,Z3359⟩,⟨⟨(R Z704 u94 94),Z4082,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1553,(R Z2432 u127 127),Z3613⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,(R Z916 u114 114),Z1854,Z2766⟩,⟨⟨(R u1 Z398 1),Z3958,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1115,Z2061,(R u121 Z3137 121)⟩,⟨⟨Z557,(R Z4028 u114 114),Z557,Z557⟩,(R (R Z1364 u25 25) u59 59),Z2274,Z3432⟩,⟨⟨(R u71 Z751 71),Z4099,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1584,Z2485,Z3658⟩⟩,⟨⟨⟨Z266,Z3905,Z266,Z266⟩,Z958,(R u101 Z1895 101),Z2806⟩,⟨⟨Z456,Z3976,Z456,Z456⟩,(R u71 Z1169 71),(R Z2166 u122 122),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z594,Z4046,Z594,Z594⟩,Z1402,Z2340,Z3503⟩,⟨⟨Z785,Z4118,Z785,Z785⟩,(R Z1632 u64 64),Z2632,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z796,Z4123,Z796,Z796⟩,(R (R Z1655 u92 92) u94 94),(R Z2645 u123 123)⟩,⟨⟨Z289,Z3910,Z289,Z289⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R u63 Z2821 63)⟩,⟨⟨Z472,Z3982,Z472,Z472⟩,Z1182,(R (R Z2191 u41 41) u59 59),Z3303⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,Z1447,Z2356,Z3512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z4142,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1728,Z2680⟩,⟨⟨(R u71 Z327 71),Z3929,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1020 u92 92),Z1957,Z2894⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,Z1212,Z2230,Z3325⟩,⟨⟨Z673,Z4069,Z673,Z673⟩,Z1511,Z2377,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,(R Z4162 u60 60),Z880,Z880⟩,Z1818,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1073 u69 69),Z2030,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z531,Z4017,Z531,Z531⟩,Z1288,Z2261,Z3386⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u63 Z1563 63),Z2439,Z3618⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,Z926,(R u37 Z1873 37),Z2781⟩,⟨⟨(R u65 Z424 65),Z3964,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1128 u94 94),(R u121 Z2106 121),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z570,Z4034,Z570,Z570⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2307 101),Z3439⟩,⟨⟨Z769,Z4106,Z769,Z769⟩,(R Z1604 u127 127),(R u121 Z2532 121),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,(R Z4127 u60 60),Z801,Z801⟩,Z1659,Z2650⟩,⟨⟨(R Z296 u69 69),Z3915,(R Z296 u69 69),(R Z296 u69 69)⟩,Z992,(R u37 Z1909 37),(R Z2856 u127 127)⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,Z1191,Z2200,Z3307⟩,⟨⟨(R Z621 u5 5),Z4056,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1473 u25 25) u61 61),Z2362,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4147 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1753,Z2690⟩,⟨⟨(R u71 Z332 71),(R Z3933 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z2904⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,Z1219,Z2238,Z3333⟩,⟨⟨Z679,(R Z4073 u114 114),Z679,Z679⟩,Z1515,(R u63 Z2385 63),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z895,Z1842,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z368 71),Z3951,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1097,Z2048,Z3095⟩,⟨⟨Z541,Z4021,Z541,Z541⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2265,Z3395⟩,⟨⟨(R u71 Z739 71),(R Z4092 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u63 Z1568 63),(R Z2458 u64 64),Z3644⟩⟩,⟨⟨⟨Z189,Z3898,Z189,Z189⟩,Z943,(R u37 Z1880 37),Z2794⟩,⟨⟨Z441,Z3968,Z441,Z441⟩,(R u7 Z1148 7),(R u58 Z2136 58),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z576,Z4038,Z576,Z576⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2317 101),Z3449⟩,⟨⟨Z773,Z4110,Z773,Z773⟩,Z1608,Z2594,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,Z4133,Z806,Z806⟩,(R u101 (R u65 Z1698 65) 101),Z2657⟩,⟨⟨(R u7 Z306 7),Z3921,(R u7 Z306 7),(R u7 Z306 7)⟩,Z996,(R u101 Z1933 101),Z2875⟩,⟨⟨Z482,Z3990,Z482,Z482⟩,Z1197,(R Z2220 u123 123),(R Z3311 u127 127)⟩,⟨⟨Z637,Z4060,Z637,Z637⟩,(R (R Z1498 u89 89) u94 94),Z2368,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4151,Z864,Z864⟩,Z1773,(R Z2694 u114 114)⟩,⟨⟨(R u7 Z338 7),Z3939,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),Z2909⟩,⟨⟨Z515,Z4008,Z515,Z515⟩,Z1224,Z2252,Z3341⟩,⟨⟨(R Z701 u94 94),Z4077,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1520,(R u63 Z2401 63),Z3599⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,(R Z912 u114 114),Z1848,Z2754⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,Z1102,Z2058,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z548,Z4025,Z548,Z548⟩,Z1341,Z2269,Z3424⟩,⟨⟨(R u71 Z746 71),Z4096,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1580,Z2474,Z3653⟩⟩,⟨⟨⟨Z261,Z3902,Z261,Z261⟩,Z950,(R u101 Z1890 101),(R Z2802 u114 114)⟩,⟨⟨Z453,Z3973,Z453,Z453⟩,(R u71 Z1163 71),Z2150,(R u63 Z3231 63)⟩,⟨⟨Z583,Z4043,Z583,Z583⟩,Z1397,Z2329,Z3458⟩,⟨⟨Z777,Z4115,Z777,Z777⟩,(R Z1629 u64 64),Z2623,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z810,(R Z4137 u60 60),Z810,Z810⟩,Z1723,Z2666⟩,⟨⟨(R u71 Z319 71),Z3925,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1012,(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨Z486,Z3994,Z486,Z486⟩,Z1201,Z2224,Z3319⟩,⟨⟨Z656,Z4065,Z656,Z656⟩,Z1504,Z2372,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z876,(R Z4156 u114 114),Z876,Z876⟩,Z1799,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z344 7),Z3943,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,Z2023,(R u121 Z2942 121)⟩,⟨⟨Z523,Z4012,Z523,Z523⟩,Z1228,Z2257,Z3372⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1554,(R Z2433 u127 127),Z3614⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,Z917,Z1866,Z2768⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3960,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1121,(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨⟨Z564,Z4029,Z564,Z564⟩,(R (R Z1365 u25 25) u59 59),(R u37 Z2278 37),Z3433⟩,⟨⟨Z758,Z4100,Z758,Z758⟩,Z1585,Z2486,Z3660⟩⟩,⟨⟨⟨Z267,Z3906,Z267,Z267⟩,Z961,(R u101 Z1896 101),(R u63 Z2808 63)⟩,⟨⟨Z462,(R Z3977 u60 60),Z462,Z462⟩,(R u71 Z1171 71),(R Z2167 u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z595 u92 92),(R Z4047 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1405,Z2342,Z3506⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1641,Z2636,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z797,Z4124,Z797,Z797⟩,(R Z1656 u94 94),(R Z2646 u123 123)⟩,⟨⟨Z290,Z3912,Z290,Z290⟩,Z976,Z1905,(R u63 Z2824 63)⟩,⟨⟨Z473,Z3983,Z473,Z473⟩,Z1183,(R (R Z2193 u41 41) u59 59),Z3304⟩,⟨⟨Z602,Z4053,Z602,Z602⟩,Z1461,Z2358,Z3514⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4143,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1730,Z2681⟩,⟨⟨(R u71 Z328 71),Z3930,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u92 92),Z1958,Z2896⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,Z1213,Z2232,Z3328⟩,⟨⟨Z675,Z4070,Z675,Z675⟩,Z1512,Z2379,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4163,Z882,Z882⟩,Z1830,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3948,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),Z2031,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z535,Z4018,Z535,Z535⟩,Z1305,Z2262,Z3388⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1564,Z2440,Z3619⟩⟩,⟨⟨⟨Z185,Z3895,Z185,Z185⟩,Z932,(R u37 Z1874 37),Z2783⟩,⟨⟨(R u65 Z428 65),Z3965,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1135 7),Z2112,Z3186⟩,⟨⟨Z571,Z4035,Z571,Z571⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2310 101),Z3443⟩,⟨⟨Z770,Z4107,Z770,Z770⟩,(R Z1605 u127 127),(R Z2537 u114 114),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,Z4128,Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),Z2651⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,Z993,(R u37 Z1912 37),Z2859⟩,⟨⟨Z479,Z3987,Z479,Z479⟩,Z1193,Z2205,Z3308⟩,⟨⟨Z628,Z4057,Z628,Z628⟩,(R (R Z1494 u89 89) u94 94),Z2365,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4148,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1761 u114 114),Z2691⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3934 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z2906⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,Z1220,Z2241,Z3335⟩,⟨⟨Z685,Z4074,Z685,Z685⟩,Z1516,(R u63 Z2388 63),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z901,Z1843,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z369 71),Z3952,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1098,Z2049,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z545,Z4022,Z545,Z545⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2266,Z3397⟩,⟨⟨(R u71 Z740 71),Z4093,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u63 Z1569 63),(R Z2460 u64 64),Z3645⟩⟩,⟨⟨⟨Z190,Z3899,Z190,Z190⟩,Z944,(R u37 Z1883 37),Z2795⟩,⟨⟨Z444,Z3970,Z444,Z444⟩,(R u7 Z1149 7),(R Z2139 u41 41),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z577,Z4040,Z577,Z577⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2320 101),Z3451⟩,⟨⟨Z774,(R Z4111 u60 60),Z774,Z774⟩,Z1609,(R (R Z2615 u49 49) u59 59),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,(R Z4134 u114 114),Z807,Z807⟩,(R u101 (R u65 Z1703 65) 101),Z2659⟩,⟨⟨(R u7 Z315 7),Z3922,(R u7 Z315 7),(R u7 Z315 7)⟩,Z999,(R u101 Z1934 101),(R Z2880 u64 64)⟩,⟨⟨Z483,Z3991,Z483,Z483⟩,Z1198,(R Z2221 u123 123),(R Z3314 u127 127)⟩,⟨⟨(R Z647 u69 69),Z4061,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1501,Z2369,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3822,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z865,(R Z4153 u114 114),Z865,Z865⟩,Z1787,(R Z2696 u114 114)⟩,⟨⟨(R u7 Z339 7),Z3940,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z2910⟩,⟨⟨Z519,Z4009,Z519,Z519⟩,Z1225,Z2253,Z3351⟩,⟨⟨(R Z702 u94 94),Z4079,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1525,Z2404,Z3601⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,(R Z913 u114 114),Z1852,Z2764⟩,⟨⟨(R u1 Z389 1),Z3956,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1103,Z2059,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z551,Z4026,Z551,Z551⟩,Z1358,Z2270,Z3425⟩,⟨⟨(R u71 Z748 71),(R Z4097 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1581,Z2482,Z3654⟩⟩,⟨⟨⟨Z263,Z3903,Z263,Z263⟩,Z952,(R u101 Z1891 101),(R Z2804 u114 114)⟩,⟨⟨Z454,(R Z3974 u114 114),Z454,Z454⟩,(R u71 Z1165 71),Z2156,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z585,(R Z4044 u114 114),Z585,Z585⟩,Z1399,Z2330,Z3472⟩,⟨⟨Z778,Z4116,Z778,Z778⟩,(R Z1630 u64 64),Z2624,Z3715⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z811,Z4138,Z811,Z811⟩,Z1724,(R Z2668 u60 60)⟩,⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1017 u92 92),(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨Z487,Z3995,Z487,Z487⟩,Z1202,Z2225,Z3321⟩,⟨⟨Z664,Z4066,Z664,Z664⟩,Z1505,Z2373,Z3568⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z877,Z4158,Z877,Z877⟩,Z1813,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z360,Z3944,Z360,Z360⟩,Z1064,Z2025,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z525,Z4013,Z525,Z525⟩,Z1229,Z2258,Z3382⟩,⟨⟨(R u7 Z707 7),Z4085,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u63 Z1557 63),(R Z2434 u127 127),Z3615⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,Z919,Z1868,Z2769⟩,⟨⟨(R u65 Z415 65),Z3961,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R u121 Z3149 121)⟩,⟨⟨Z567,Z4030,Z567,Z567⟩,(R Z1366 u59 59),(R u37 Z2291 37),Z3434⟩,⟨⟨Z764,Z4103,Z764,Z764⟩,Z1590,Z2487,Z3663⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3907,(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,(R u101 Z1898 101),(R u63 Z2811 63)⟩,⟨⟨Z467,Z3978,Z467,Z467⟩,(R u71 Z1172 71),(R Z2168 u122 122),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R Z596 u92 92),Z4048,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1406,Z2344,Z3508⟩,⟨⟨Z790,(R Z4120 u114 114),Z790,Z790⟩,Z1652,(R Z2641 u123 123),Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294977 ok2294977)
