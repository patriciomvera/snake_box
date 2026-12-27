import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2459664 : Store4 := (node (node (node (node (node (lf 73735) (lf 3522841) (lf 73735) (lf 73735)) (node (lf 1564735) (lf 13422362648) (lf 1564735) (lf 1564735)) (node (lf 6376104027) (lf 123159664394326) (lf 6376104027) (lf 6376104027)) (lf 1153054011731837136)) (node (node (lf 5436088337) (lf 3227975) (lf 5436088337) (lf 5436088337)) (node (lf 581699) (lf 688156) (lf 581699) (lf 581699)) (lf 105785658228184424664121374) (lf 8523849851)) (node (node (lf 1279072873855819802) (lf 3277151) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1925339) (lf 131953878499386) (lf 1925339) (lf 1925339)) (lf 15839568098) (lf 208915598884956)) (node (node (lf 1351139264859291660) (lf 3219847) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 132506252353681) (lf 14362001487) (lf 132506252353681) (lf 132506252353681)) (lf 132507057873125) (lf 141304224686305))) (node (node (node (lf 1207006483456327693) (lf 3522861) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11732696719070832476190) (lf 15033171992) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 68725987057749) (lf 15033221216) (lf 68725987057749) (lf 68725987057749)) (lf 2056439)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (node (lf 13826064583) (lf 16107044892) (lf 13826064583) (lf 13826064583)) (lf 123710025162911) (lf 8523833451)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (node (lf 5436448781) (lf 109964048269376) (lf 5436448781) (lf 5436448781)) (lf 925799) (lf 14093884496544902529086)) (node (node (lf 1581201) (lf 3441021) (lf 1581201) (lf 1581201)) (node (lf 14698602707) (lf 16107044943) (lf 14698602707) (lf 14698602707)) (lf 132507057823949) (lf 3547567))) (node (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (node (lf 1581121) (lf 16912449560) (lf 1581121) (lf 1581121)) (node (lf 68725718556701) (lf 131956697071716) (lf 68725718556701) (lf 68725718556701)) (lf 974951)) (node (node (lf 1261025489527685128) (lf 3391829) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5436416069) (lf 11543273516) (lf 5436416069) (lf 5436416069)) (lf 1585320401457348688) (lf 16980599019)) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (node (lf 778319) (lf 123158187999296) (lf 778319) (lf 778319)) (lf 16040960235) (lf 9445881521099734106334)) (node (node (lf 4362543129) (lf 3383707) (lf 4362543129) (lf 4362543129)) (node (lf 186923151433796) (lf 17047347326) (lf 186923151433796) (lf 186923151433796)) (lf 69826572574823) (lf 3211535))) (node (node (node (lf 13825720464) (lf 3547567) (lf 13825720464) (lf 13825720464)) (node (lf 175926223028256) (lf 12885426204) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160135155916) (lf 16912449638) (lf 123160135155916) (lf 123160135155916)) (lf 2089207)) (node (node (lf 10404369013426501148690) (lf 3408215) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 745551) (lf 12482936890) (lf 745551) (lf 745551)) (lf 123710025212113) (lf 17114816699)) (node (node (lf 35736342700049) (lf 3449251) (lf 35736342700049) (lf 35736342700049)) (node (lf 1958095) (lf 138551351017536) (lf 1958095) (lf 1958095)) (lf 68726792478765) (lf 9445881518900173848766)) (node (node (lf 1532077) (lf 229400) (lf 1532077) (lf 1532077)) (node (lf 9076798002144061571222) (lf 835668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1974385) (lf 3162391)))) (node (node (node (node (lf 188423) (lf 3326235) (lf 188423) (lf 188423)) (node (lf 69823350956091) (lf 647192) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029675162) (lf 14362132566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007735)) (node (node (lf 1319057) (lf 3195211) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 14362001436) (lf 680003) (lf 680003)) (lf 105785658223678075989245982) (lf 8389615723)) (node (node (lf 1279072873855819788) (lf 3408225) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 128657491869900) (lf 138550948364346) (lf 128657491869900) (lf 128657491869900)) (lf 15839568098) (lf 208915598770268)) (node (node (lf 4228243499) (lf 3375485) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 15033172047) (lf 1728595) (lf 1728595)) (lf 139104396091627) (lf 1157563658807279808))) (node (node (node (lf 1207006484530069517) (lf 3277119) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12953575583) (lf 15301640216) (lf 12953575583) (lf 12953575583)) (node (lf 53332555767837) (lf 131956428636256) (lf 53332555767837) (lf 53332555767837)) (lf 2056419)) (node (node (lf 10256777031044682629126) (lf 3211601) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14362984647) (lf 16912449564) (lf 14362984647) (lf 14362984647)) (lf 140202833862815) (lf 8523833435)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (node (lf 6241755205) (lf 12885549120) (lf 6241755205) (lf 6241755205)) (lf 843849) (lf 14093884496544902398014)) (node (node (lf 1974465) (lf 3506557) (lf 1974465) (lf 1974465)) (node (lf 1531274456545771588) (lf 16107823216) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 139104396091597) (lf 3326217))) (node (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 35738356228129) (lf 17046683672) (lf 35738356228129) (lf 35738356228129)) (node (lf 105181121531399715726917660) (lf 138553766936676) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 974935)) (node (node (lf 1261038684137005078) (lf 3424597) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 13960290502) (lf 11543371820) (lf 13960290502) (lf 13960290502)) (lf 1585320401457348640) (lf 16980599003)) (node (node (lf 35736342732825) (lf 3375481) (lf 35736342732825) (lf 35736342732825)) (node (lf 909391) (lf 125357211287616) (lf 909391) (lf 909391)) (lf 16040943787) (lf 9445881521099734106302)) (node (node (lf 1531963) (lf 196615) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672326) (lf 14362001492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 69826572574767) (lf 3244303))) (node (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 1441187619047669792) (lf 548892) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1826911) (lf 17046683750) (lf 1826911) (lf 1826911)) (lf 2023639)) (node (node (lf 12483543195) (lf 3178845) (lf 12483543195) (lf 12483543195)) (node (lf 876623) (lf 117660227125306) (lf 876623) (lf 876623)) (lf 9445746397716005191888) (lf 2072701)) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (node (lf 101553901283135817486237712) (lf 139650862661696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 68727060930637) (lf 141304359002353)) (node (node (lf 2072763) (lf 11543085080) (lf 2072763) (lf 2072763)) (node (lf 9076798001593970114710) (lf 16107044948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7584211025) (lf 3408153)))) (node (node (node (node (lf 581639) (lf 3391773) (lf 581639) (lf 581639)) (node (lf 69823350956079) (lf 688152) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 131955757547606) (lf 1810525) (lf 1810525)) (lf 974931)) (node (node (lf 1712273) (lf 3260747) (lf 1712273) (lf 1712273)) (node (lf 11953940561512800755778) (lf 15033171996) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 140202833862875) (lf 8389615707)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (node (lf 5436448837) (lf 139650460008506) (lf 5436448837) (lf 5436448837)) (lf 1933541) (lf 1153060609606910172)) (node (node (lf 7449600047) (lf 3391869) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 15302516836) (lf 5839167571) (lf 5839167571)) (lf 139104127639781) (lf 3285391))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 17114325179) (lf 835608) (lf 17114325179) (lf 17114325179)) (node (lf 68725987057693) (lf 138553498501216) (lf 68725987057693) (lf 68725987057693)) (lf 2056403)) (node (node (lf 14429708439) (lf 3244369) (lf 14429708439) (lf 14429708439)) (node (lf 44535120453701) (lf 17046683676) (lf 44535120453701) (lf 44535120453701)) (lf 140202699612375) (lf 8523833403)) (node (node (lf 10671579287) (lf 3408241) (lf 10671579287) (lf 10671579287)) (node (lf 663631) (lf 12885590080) (lf 663631) (lf 663631)) (lf 925797) (lf 14093884496544365527102)) (node (node (lf 1974417) (lf 3539325) (lf 1974417) (lf 1974417)) (node (lf 186923151433810) (lf 16913129596) (lf 186923151433810) (lf 186923151433810)) (lf 139104127590605) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 3506497) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 175926223028280) (lf 11543085084) (lf 175926223028280) (lf 175926223028280)) (node (lf 139103322218715) (lf 139653278580836) (lf 139103322218715) (lf 139103322218715)) (lf 8523800663)) (node (node (lf 1261038683667218440) (lf 3539285) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 14497218761) (lf 11543412780) (lf 14497218761) (lf 14497218761)) (lf 1585320401457250336) (lf 17114816747)) (node (node (lf 53328528777241) (lf 3408249) (lf 53328528777241) (lf 53328528777241)) (node (lf 1712335) (lf 12885737536) (lf 1712335) (lf 1712335)) (lf 1941613) (lf 9445881521099733975230)) (node (node (lf 1126004372998013082) (lf 229383) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12618104422856248672278) (lf 15033172052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140203907735787) (lf 3260687))) (node (node (node (lf 1140957193) (lf 3227973) (lf 1140957193) (lf 1140957193)) (node (lf 175926222979104) (lf 647196) (lf 175926222979104) (lf 175926222979104)) (node (lf 69825498701911) (lf 138554572243056) (lf 69825498701911) (lf 69825498701911)) (lf 25233899576)) (node (node (lf 14631026843) (lf 3277149) (lf 14631026843) (lf 14631026843)) (node (lf 12175328519692063703106) (lf 123157785346106) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 9445746397716005126304) (lf 1711436586065690716)) (node (node (lf 15704883371) (lf 3539321) (lf 15704883371) (lf 15704883371)) (node (lf 132506252353741) (lf 13893173320) (lf 132506252353741) (lf 132506252353741)) (lf 68727060930605) (lf 141304359002337)) (node (node (lf 2072769) (lf 12482723864) (lf 2072769) (lf 2072769)) (node (lf 123709622509769) (lf 16912449620) (lf 123709622509769) (lf 123709622509769)) (lf 1657386792662171728) (lf 3424537)))) (node (node (node (node (lf 1188989885118226438) (lf 3522845) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 69823350956063) (lf 14362001432) (lf 69823350956063) (lf 69823350956063)) (node (lf 68725718605909) (lf 138552827412566) (lf 68725718605909) (lf 68725718605909)) (lf 1007699)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 98531217785703672605851654) (lf 835612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140202833862871) (lf 8389615675)) (node (node (lf 4228112407) (lf 3490145) (lf 4228112407) (lf 4228112407)) (node (lf 6241787981) (lf 12885450816) (lf 6241787981) (lf 6241787981)) (lf 843877) (lf 14093884496544902529118)) (node (node (lf 1974445) (lf 3416479) (lf 1974445) (lf 1974445)) (node (lf 6107603027) (lf 1695846) (lf 6107603027) (lf 6107603027)) (lf 139104396091621) (lf 3350935))) (node (node (node (lf 647185) (lf 3375425) (lf 647185) (lf 647185)) (node (lf 17114325151) (lf 16107044888) (lf 17114325151) (lf 17114325151)) (node (lf 68725718556749) (lf 15301656676) (lf 68725718556749) (lf 68725718556749)) (lf 1040503)) (node (node (lf 14362591383) (lf 3342673) (lf 14362591383) (lf 14362591383)) (node (lf 44535120453641) (lf 105564659515436) (lf 44535120453641) (lf 44535120453641)) (lf 1843297) (lf 17114833147)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (node (lf 647239) (lf 117660629778496) (lf 647239) (lf 647239)) (lf 925769) (lf 14093884494345342271550)) (node (node (lf 16510337174) (lf 3359103) (lf 16510337174) (lf 16510337174)) (node (lf 186922681647172) (lf 17046683727) (lf 186922681647172) (lf 186922681647172)) (lf 69826572574827) (lf 3162383))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (node (lf 1441187619047669792) (lf 12482723868) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 139103322218701) (lf 16107044966) (lf 139103322218701) (lf 139103322218701)) (lf 17114783959)) (node (node (lf 1261038684137005064) (lf 3359063) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 647245) (lf 131952938975276) (lf 647245) (lf 647245)) (lf 1585320401323032608) (lf 17114816731)) (node (node (lf 53330676293661) (lf 3424633) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695943) (lf 131954281152576) (lf 1695943) (lf 1695943)) (lf 68727060930667) (lf 9445881521099197104318)) (node (node (lf 1581243) (lf 11543085063) (lf 1581243) (lf 1581243)) (node (lf 12618104419007622332438) (lf 15301640276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 131957436268750) (lf 3326223))) (node (node (node (lf 5435957261) (lf 3342661) (lf 5435957261) (lf 5435957261)) (node (lf 565315) (lf 1695772) (lf 565315) (lf 565315)) (node (lf 105784551419033653416149022) (lf 139654083887216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2056315)) (node (node (lf 1279039888305635340) (lf 3211615) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1925325) (lf 12483084346) (lf 1925325) (lf 1925325)) (lf 15772459235) (lf 208915598884972)) (node (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 13422461000) (lf 132506252353737) (lf 132506252353737)) (lf 68726792233005) (lf 141304358904033)) (node (node (lf 138551351525548) (lf 12885426200) (lf 138551351525548) (lf 138551351525548)) (node (lf 14564376776) (lf 17046683732) (lf 14564376776) (lf 14564376776)) (lf 132507192107217) (lf 3490073)))))
set_option maxRecDepth 524288 in
private def p2459664 : Prog := (q (q (ReplayFast.packedGroup 6 0xca40d0825304de09440ab82270206056c0e4816f02e6085c04d804901ce090204dc0590135055e01a808304ee0a5c05681a1006a067412a810302b60c9c043808504ca041c03c819d04aa040c0ab806100b20cb2056c17104f2068401a80ad03ed05c60418035033a0954081832702f5054e01a827681b306a40d580d8814707240e58173014503660c380d8826306c40d980c281ab014c06a81f6823b085c04a40d583fe00ca062c33103ed00d60388034816b040c0fb4099822e071202bc1e100ad00d614680350522000c0a4828f03c2051c145805782ce03541924035851a05241478003006a052c14080fd016900d60d0828701ca0cf408882788037041c0e0400380060a2400d8057018a00d202bc08101060af403d830d054a08840d08111038209b413481e904660c6c180819b044601ba01ac221012d006e0388288800700d402b80990102021c042809300e20a0c13982910212000c125828704d209ac1a18233048e006409b801b051a079c0a4814b045e031c06d409980e20a441768109049609b410b809880af00d40b8808100ae04c41ac825d03d20654183811d02a506560cd806f005209c20bdc27b00f209f20b8c17100af04c4148403582f6015c038835904ba085c03d82a5006a0af206cc0d904b105ee02b807100b60cb20b8c071033a016c1974057851209e4085817100f609e413e8057035a06541478099041e08541378247039205ec09b41958302059c0a241818516051c1464171810601ec13e416d84ae0d620b0c0d301a207320a9c25b048e0ce400182aa8227044c099c1d9033904c60d081528247060c1724025804a060207dc01901ae0d0a07ac08d069503ce0c88193060503ae08b816d0681012e025833a81bf012c06f40c38096030a045c04b0115035e025832a81ab012c11b401980960062026c04d04a903161098257033902b61988094809702b402582e6815b035c06a80b2814301c4029832c80cb0cbc0ce404b82960b72023c183037d008605080fa802b05840a140058332012a001c10903420704131826f038e082c0728195023a03cc134823301d609ac12380ad041a019407a804701a6000c09981310042048c1048005018a0054114817101b5028e06880a283e30a740f8404b811e012a0a0c169028105960b281f481db0444076433b81160d0c00c41d182a20742193c15d039d0bb602b827885d7044419e404d82060982017c04d005d0b9608481c08567044418d410d8342043214fc29f018505660d18159037d012e025806e82af055c0d181be8463039407940ed80a603b4118803284030444100826081bf01b400c40b581be02d20e3c195023a071a158c185033909de088826482a704240a94261834e07da12fc175036a07420f8c275053607c20dec05b0139056e087815b03790906000809f03e101861598277056207c2004c00900c108f617680c28477059c0e24135826a07d60b3816d03cb0bac061413586220b941a94113832603d206cc0cb01b1031e06380c501e1040606680d10269032e07680cb01dd03660f2823d0225028e073801503ea08ec12080d901ca0cec07680cb0225027e051809f01dd012602880490065039e073810101d9094606980d1038d088e0148032806b020c19340018006000401a415182a205da110c05b00a60a9210cc10b01d908360ca83468157023419f40a981ae02aa050c0d70151001606780a10009080e106820283db08340f641eb841a07aa104c251044107ce1308222802b097c00a41ef8432082200ac1ef0029048e0f980148243076c1ad40db819a036a052c09f0149047e068812281b3034408f40a781a20482003c001000d001600280a68057000c015402381b2008a0bbc0d902ed0d2612c81c083eb07d400a4343833600b4037433d84020702056c131015a03ca125c1a1038107d612581f48643065c09380fd0692075218dc0e501d908960c782248117022c00c41d98416094a0ebc1d90312075a132c1a1031e054e13281c080bb054c02e42278342072a10ec2510439043608681c0817b089c05e431580ba01d2132c2650642067212cc18701d908061a880ec83ff0cf40ff41fd84b207f20f4c1e904010bc60d782f106860cd418a81af028e0c6a19ac16d0316050a193c053012d08c619a823084e3016c019422583220c6a0f2c0bd03ca0892124c24903fd08de0c5813f064e0712105c271046d022600a808903ea092c105435b82ea058c0c04359831e06721abc149054d0d560ce8191054d0d4e0b580c28047008c00c41cf834206fa07ac0e501e907360e7818303990d46134823384b208ca1a7c19b00dd088e11180bc865b0cb40ce434d83ba0d2e093819703a90d260c680f8868f04740e54345811a01ba1a1c1b10366030a133c193033908161338204868306bc0e2433f837201d2196c32d01390cf6124826a840f07a4103433b81ca03ba0fcc25f03f107c600a80bd03e2098411142478492091a19cc10b00ae04ca137c27104dd0cde014806e84af096412b433584ce07ea0fbc1110381079e00a81e703ed0cce086813286630844081c26704c900ee01d8102865f025c196c25704b2084a10bc1e9042d0cae04780188653099c1184327822a045c061432582ce050a191c19903a10c861338254861f0c5c187814906210c5e0a68147062d) (q (ReplayFast.packedGroup 6 0x52c00540318062030a019c12f0231004609d801080630454008402b81fa0042014c1390021009e0948010804704940084021824e004200fc117002100760ef8010802f0784008c289002e0044168401b82da09a200bc06b0616004e0a4800a8023000c17a400180060002005c011057e01dc00540118022002c03e83188023004c134823300220c0c15382b305f1004e153826105f1004600580110336002c037806901450046034808a80170be416a80030519002614c800580aa044416582c7002208e40fd8243026e0ccc00982350466081c134800900860984086801b03860704022801f0192060c0c381a3017a07cc0f68203045608fc01c811f004e002c01880f702ba0012009c11101e2015412c81c104da081c0218011048604dc00f80c701620b540a4814701b6029410e822c80230ca40818348801f0004142400780060244003801105ea078c02d800f00da03ea008c1df0006003617d814905f1001e001800705e6064c0ce825d042e06f400682f4800f000c17e82b501f6005c00382b9034e00440df815d00da0bea008c00304d2095c0ce819105f1001e0cc81b9011a07540e9812d00ba001a006c00301220034008805305410046001800f85e6064c196400d80fe06e407a4005815e036a001c071000600141568053044a00a2003c03d015500160098053000a001c03880230052025c0c8800d0612077418c400780e2004c0298005000e025c0148087001b084c12b821106520042003c01300a6001400780970052084410981850326081419481fd01de032c08e8037029e0534052821b043e07e40f58007001a00740158027007d003e01d800f00060bc40198021038a04540f2830f027e050a010c00305e206640e88125062e0082019c0eb061d003e01d800305e200d401980a9001e038409080c3022a049409d80b301fd00d60198199024e097c061834d011a023c01a403b8026008c18e803b031606dc0da823d0632008c0a38141062500ee0098023063a003c00b80de801f066406b800e8047014c00280290306008a01ac11501d2049c01d403382d60262014c00500c9008e0628096802701c4009402182ca04d40b18310802700140568354800b01c40028003055a014c112832c800b01c400980050102064c010822106590086001819905e2077401a81d4800b004c00280810332099c12e81e9066e0474155401380260a8c02980f30659004e009808100060bc41a682210102000c178834d069e00a401981fb04920ca412d835500220252009c00501ce0014183808100a20c72008c2b1043100260858040800b0024002807100910016002801103120204038806f0052015c1ab4005800a004c0028009008d00160388009000a0b04154804d00450016008808100420012011c19d06aa0614100400580e206d40db819f031203cc037819d0052095402b81030382041402c800501ba0a7a002c1df03ae04f4002802280b304ac06f402183be008401680de8043049c0c4818d06420082028c34301bd0046004807100220126050800304aa040c16282610559004604080110092004e0d3801304aa040c0e0810904c20a92009c07100260252024c04900a2014c1ab82a8806b046c01a405180e202741968213030a095c10083548093066403881df0696075408d80f3033a09540818261006a0a8a008c0090022011e15e801380b601c40de832d0422040c0914011810200240098010806b0cdc041401383be0d2c15d816f052d00461608149057d003e0ef81d502560062004c009010201c400782e300b6040412182450206095c091819c801f000c17780cf01a201c401a82e1037202ec05c80b70026004400780d3019a0d2c0ef82e9008e01e4030404782ba05f4126824f0206095c023819c806b064c099823080130124029809f0092014c00180850092024c02d805100a6000c0048193033a0954081801b02b201ec156829b03e608fc05380830052056a004c0490126016c02c805100a601cc0408003006a0a6c13a835502ba022412e825500c607bc081801b02b201ec00440a1844a0672004c0bd03da002204ac19d010f0644184407b821e021a024c07100f60122043c15f038502160dc82ac8107064c089403585460ab41548035054901ee04e832d0422060c05a405781aa061c0764049813a084c12b8354806b077c1a5401b834a006a001c18f00e2067412e8217012a00d40018083058601c413b82968007063c038819d04ba085c04a803500060aac0248003031e01c40ce8085010e0954081825d042e09940ac8107021e027402c81f08093000c04f403580e2063c0ce825d042e01ec00180490129000e0c780a0800300d40c08001051e015c0014035806a09e2001c18f00060a1201ac0350521027e03c8294813705a40a24015827e005201ac18f02a500060b88035000201260418296806b063c05081568003063c0ab8071033a0954194825d03d2000404f815700e2063c0ce825d042e026c129826f02c2095419481e9000604bc01a81bb01b201220b8c07b006b05e40c7803481b3068406c416f83260282075c1dd01d5056e0cc834482af052414640a3805a0062024c1cb0092028a01ac035063200d40a4831c823b014c01940e782920c62056c11d04b900d6056803504ee0aa2056c035015a067412e81e904aa) (ReplayFast.packedGroup 4 0xc92018c07d028e00c201cc03905ed00f601e82c8807700ec16740418542002c0208299000609e2020c14900d60aa201fc29100060bf201ec28100060b7a019c14700150026001800880630bdc01e82d28053017c018402580be017200dc05f00fd0066033801a80230a3c008801900ee0b5a00cc00305f5004617d82c100220aa400c831d0402039418280690095006603e801185ae0bec001828e801f00640058011001e0a4c012808f01bd00460078293001600440ed802582920a3a008c1af002201bc0ea804f01be06bc0e9817702a202fc0608033038900460088013051d008e007827e80230044149800f003301f413f4011802e004400f816302ea048401280290032023c0eb4011807e05ac0b180c30046010400b8011006a0a0401580a9016501060b581630186008c0d7801702fe0c8a01fc017068100f6001828a80770a1c00182f28073000c0c0401b8016006c0a4806b056d00c60178314803700c415a400d8526003400182fe801b0b6c009806b063d001e006806b059a00e401e803f02ce01ac166801b05fe00ec003401b80d6006c01fc1450079006e1668039007a059c17e81550036073a003c007050900f6005814705ed00ee033800c806f00dc11d403980e20a1201bc335026100c613d8003055d007e00f8030806b))) (q (q (ReplayFast.packedGroup 3 0x1ac008404582aa00fa019c09b0065005600a8032807f0514019403982ce00ca01bc071001d00ce0198038801f00dc007400d807e0032015c04706850096016802b0062009403a402b805a00aa01cc03905a601ac1874021806e00c4037400d80420032001c003000d00ae01b8048804f037c01580268087011402180c280970b5c00b82d8809300c4024400d83aa0032024c1d30019011e047800c808b06dc0064043836a003201fc197001900de0cc800c805b06e4006400580060012000c001000d009e0cd802d004e03e2018c08d0019007600e800c80430084006401f807e0b6200bc00b0062005c01b801f027e) (ReplayFast.packedGroup 2 0x44402281c2800b002c0a4804700020b5c0028017003a006400d802d00620084012800d005d0016023827f000e0b5c020800500460b62002c047000900060098011008e00040bc800900960684003804105d600d407180e5007a009c01d4009808e002400f8023807200fa004c047000e002401140478026)) (q (ReplayFast.packedGroup 1 0xcc00d80df00860084018802b0051001e0058003000a01c40a48019051d000e023800500060004003800f003d001e0058191033a095408180070082) (ReplayFast.packedGroup 0 0x47000e000c0028001006e01c4009828f002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459664 : (runProg 5 (evenMask 217) (s2459664,get4 s2459664 0) p2459664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h52 h58 h60 h64 h66 h84 h90 h91 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u90 (R u84 (R u66 Z904 66) 84) 90)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u84 Z1422 84) 90) 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u94 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u92 92) u122 122)
  have u74 := (R (R (R u90 (R (R Z1338 u82 82) u89 89) 90) u92 92) u122 122)
  have u30 := (R u94 Z1500 94)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u66 Z480 66) 74) 90)
  have u78 := (R u90 (R u74 (R u66 Z483 66) 74) 90)
  have u106 := (R u90 (R u74 (R u66 Z486 66) 74) 90)
  have u83 := (R (R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92) u116 116)
  have u88 := (R (R (R u84 (R (R Z1022 u68 68) u82 82) 84) u92 92) u116 116)
  have u87 := (R u88 (R u83 (R u71 Z1161 71) 83) 88)
  have u24 := (R u88 Z1182 88)
  have u115 := (R u91 (R u84 (R u83 Z952 83) 84) 91)
  have good : Claims4 f s2459664 := ⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3439,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1553,(R Z3948 u76 76),Z1553,Z1553⟩,⟨(R u37 Z2278 37),Z4140,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z2906 u116 116)⟩,⟨⟨(R u7 Z343 7),Z3645,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z3971 u78 78) u106 106),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2406,(R u57 Z3106 57)⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z3754,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨(R u101 Z1901 101),Z4061,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R (R Z2588 u98 98) u116 116) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),Z3868,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2057,Z4116,Z2057,Z2057⟩,Z2780,Z3304⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3534,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1579 u27 27),(R Z3953 u76 76),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2341,(R Z4148 u115 115),Z2341,Z2341⟩,(R u121 Z2935 121)⟩,⟨⟨Z493,Z3689,Z493,Z493⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3976 u78 78),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2415,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z723 7),Z3763,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u37 Z1909 37),Z4067,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u60 (R u52 Z2652 52) 60),(R Z3233 u64 64)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z3876,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u121 Z2102 121),Z4124,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2791,Z3339⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3615,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1606,(R Z3958 u76 76),Z1606,Z1606⟩,⟨Z2348,Z4154,Z2348,Z2348⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z3708,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,⟨(R u52 Z1830 52),Z4003,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z2456 u44 44) u64 64),(R u121 Z3136 121)⟩,⟨⟨Z764,Z3854,Z764,Z764⟩,⟨(R u37 (R u7 Z1973 7) 37),Z4072,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u101 Z2729 101),Z3258⟩,⟨⟨(R u60 Z1413 60),Z3881,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R (R (R Z2143 u10 10) u44 44) u58 58),Z4131,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R Z2143 u10 10) u44 44) u58 58)⟩,Z2811,Z3384⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z3620,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z3965 u78 78),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R Z2377 u78 78) u106 106),(R Z4160 u115 115),(R (R Z2377 u78 78) u106 106),(R (R Z2377 u78 78) u106 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z625 u5 5),Z3718,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u37 Z1879 37),(R Z4056 u106 106),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2463,(R u121 Z3144 121)⟩,⟨⟨Z775,Z3861,Z775,Z775⟩,⟨(R u101 (R u71 Z2000 71) 101),Z4077,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2762,Z3262⟩,⟨⟨(R u94 (R u90 Z1531 90) 94),(R (R Z3939 u76 76) u78 78),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨Z2219,(R (R Z4135 u106 106) u115 115),Z2219,Z2219⟩,Z2859,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3449,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1557,(R Z3949 u76 76),Z1557,Z1557⟩,⟨Z2325,(R Z4142 u115 115),Z2325,Z2325⟩,(R u57 Z2919 57)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z3663,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z3972 u78 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2408,(R u57 Z3110 57)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z3759,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z4063,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R (R (R Z2589 u82 82) u116 116) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z1143 7),Z3873,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z4118,Z2064,Z2064⟩,Z2781,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3610,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u91 Z1585 91),(R Z3954 u76 76),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2342,Z4149,Z2342,Z2342⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z519 u27 27),Z3690,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z3978 u78 78),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2418,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z736 71),Z3823,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u37 Z1910 37),Z4068,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u60 (R u52 Z2655 52) 60),(R Z3234 u64 64)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z3878,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2138 u44 44) u58 58),Z4125,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩,Z2793,Z3359⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3616,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1612,(R Z3959 u76 76),Z1612,Z1612⟩,⟨Z2353,Z4156,Z2353,Z2353⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z3710,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),Z4006,(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,(R (R Z2458 u44 44) u64 64),(R u121 Z3137 121)⟩,⟨⟨Z770,Z3858,Z770,Z770⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4073,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u101 Z2742 101),Z3259⟩,⟨⟨Z1447,(R Z3895 u76 76),Z1447,Z1447⟩,⟨(R Z2191 u44 44),(R Z4132 u106 106),(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z2815,Z3385⟩⟩,⟨⟨⟨Z334,Z3632,Z334,Z334⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z3966 u78 78),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2382,(R Z4161 u115 115),Z2382,Z2382⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z3742,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,⟨(R u37 Z1880 37),Z4057,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2482,Z3158⟩,⟨⟨Z777,Z3863,Z777,Z777⟩,⟨Z2034,Z4078,Z2034,Z2034⟩,Z2767,Z3292⟩,⟨⟨(R u94 (R u90 Z1533 90) 94),(R Z3941 u76 76),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2222,(R Z4136 u106 106),Z2222,Z2222⟩,(R u52 Z2865 52),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3452,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1562,(R (R Z3951 u76 76) u106 106),Z1562,Z1562⟩,⟨Z2329,Z4143,Z2329,Z2329⟩,(R u57 Z2921 57)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z3666,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R Z1735 u2 2),(R Z3973 u78 78),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2411,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z720 7),Z3760,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u37 Z1906 37),Z4064,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R (R (R (R Z2593 u82 82) u98 98) u116 116) u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z1149 7),Z3874,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2067 57),Z4121,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2784,Z3324⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3613,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1592 91),(R (R Z3955 u76 76) u115 115),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2345,Z4151,Z2345,Z2345⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z538 91),Z3691,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1819,(R Z3979 u78 78),Z1819,Z1819⟩,Z2420,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z742 71),Z3827,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z4070 u106 106),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u60 (R u52 Z2658 52) 60),(R Z3235 u64 64)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z3879,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R (R Z2140 u10 10) u44 44) u58 58),Z4129,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R Z2140 u10 10) u44 44) u58 58)⟩,Z2796,Z3380⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3618,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R Z3961 u78 78),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨Z2358,Z4157,Z2358,Z2358⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z3715,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z4008 u106 106),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,(R (R Z2460 u44 44) u64 64),(R u121 Z3142 121)⟩,⟨⟨Z771,Z3859,Z771,Z771⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4074 u115 115),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,Z2753,Z3260⟩,⟨⟨(R Z1499 u89 89),(R Z3897 u78 78),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2193 u44 44),(R Z4133 u106 106),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z2834,Z3386⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3635,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1632 u24 24) u30 30) u64 64),(R Z3969 u78 78),(R (R (R Z1632 u24 24) u30 30) u64 64),(R (R (R Z1632 u24 24) u30 30) u64 64)⟩,⟨Z2388,Z4163,Z2388,Z2388⟩,(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z3746,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4058,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2485,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z3864,(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z2051,Z4104,Z2051,Z2051⟩,Z2768,Z3293⟩,⟨⟨(R u94 (R u90 Z1539 90) 94),(R Z3944 u76 76),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2254,(R Z4138 u106 106),Z2254,Z2254⟩,(R (R Z2883 u24 24) u64 64),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u20 20),Z3458,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨Z1563,(R Z3952 u76 76),Z1563,Z1563⟩,⟨Z2335,Z4145,Z2335,Z2335⟩,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z398 1),Z3670,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1788,(R (R Z3975 u78 78) u115 115),Z1788,Z1788⟩,Z2414,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z722 7),Z3762,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u37 Z1907 37),Z4065,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u60 (R u52 Z2649 52) 60),(R Z3232 u64 64)⟩,⟨⟨(R u88 (R u84 Z1221 84) 88),Z3875,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨(R u57 Z2070 57),(R Z4123 u115 115),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2790,Z3328⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3614,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1598 91),(R Z3956 u76 76),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2346,(R Z4153 u115 115),Z2346,Z2346⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z3696,(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z1825,Z4002,Z1825,Z1825⟩,Z2435,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z749 71),Z3828,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z4071,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u60 (R u52 Z2664 52) 60),(R Z3236 u64 64)⟩,⟨⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z3880,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨(R (R (R Z2141 u10 10) u44 44) u58 58),Z4130,(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z2141 u10 10) u44 44) u58 58)⟩,Z2808,Z3382⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3619,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1629 u30 30) u64 64),(R Z3964 u78 78),(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨Z2369,(R Z4158 u115 115),Z2369,Z2369⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z3716,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,⟨(R u37 Z1873 37),Z4013,(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R (R Z2461 u44 44) u64 64),(R u121 Z3143 121)⟩,⟨⟨Z774,Z3860,Z774,Z774⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4075,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2755,Z3261⟩,⟨⟨(R u94 (R u90 Z1527 90) 94),Z3901,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R Z2194 u44 44),(R Z4134 u106 106),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R (R Z2855 u87 87) u115 115),Z3390⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3641,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3970 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2404,Z4164,Z2404,Z2404⟩,Z3105⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z3752,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u101 Z1892 101),(R Z4060 u115 115),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2519 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z1076,Z3866,Z1076,Z1076⟩,⟨Z2054,(R Z4105 u106 106),Z2054,Z2054⟩,Z2773,Z3298⟩,⟨⟨(R u94 (R Z1550 u78 78) 94),(R Z3945 u76 76),(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨(R (R (R Z2273 u76 76) u106 106) u124 124),(R Z4139 u106 106),(R (R (R Z2273 u76 76) u106 106) u124 124),(R (R (R Z2273 u76 76) u106 106) u124 124)⟩,Z2888,Z3437⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2459664 ok2459664)
