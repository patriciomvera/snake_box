import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2403052 : Store4 := (node (node (node (node (node (lf 286739) (lf 14430134419) (lf 3350935) (lf 286739)) (node (lf 2214846487) (lf 436900846807679008) (lf 100066027552796) (lf 2214846487)) (node (lf 35737416622125) (lf 132507057823949) (lf 125357211287616) (lf 35737416622125)) (node (lf 69823216705583) (lf 852056) (lf 139654083887216) (lf 69823216705583))) (node (node (lf 2751602697) (lf 9076798001593970114710) (lf 10200743943) (lf 2751602697)) (node (lf 123705863905425) (lf 1892455) (lf 11274936360) (lf 123705863905425)) (node (lf 7084346957107568115856) (lf 62129722695729) (lf 16107044931) (lf 7084346957107568115856)) (node (lf 4362469408) (lf 2072701) (lf 4362469408) (lf 4362469408))) (node (node (lf 1204243) (lf 119311441764505) (lf 14362001415) (lf 1204243)) (node (lf 88859811084653856798556166) (lf 860263) (lf 125355869110316) (lf 88859811084653856798556166)) (node (lf 9076626847213796245654) (lf 2023635) (lf 16107044943) (lf 9076626847213796245654)) (node (lf 6912925767) (lf 17114734785) (lf 6912925767) (lf 6912925767))) (node (node (lf 118209782145171) (lf 105180088500219139439820828) (lf 100065759117336) (lf 118209782145171)) (node (lf 15637749927) (lf 9224444023324234498218) (lf 139650191573046) (lf 15637749927)) (node (lf 16980074653) (lf 974903) (lf 131955757547606) (lf 16980074653)) (node (lf 7315628109) (lf 3260687) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 1335443) (lf 50583441154130) (lf 3293515) (lf 1335443)) (node (lf 6375858207) (lf 6913040483) (lf 117658213859356) (lf 6375858207)) (node (lf 62125695672361) (lf 139104127590605) (lf 139650862661696) (lf 62125695672361)) (node (lf 106115691372703) (lf 8389615707) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1187975) (lf 729175) (lf 11275395112) (lf 1187975)) (node (lf 1400995) (lf 131407143297191) (lf 123156577386536) (lf 1400995)) (node (lf 12550856883) (lf 1007735) (lf 17046683715) (lf 12550856883)) (node (lf 1581233) (lf 2072827) (lf 1581233) (lf 1581233))) (node (node (lf 10537345171) (lf 14967070931) (lf 15301640199) (lf 10537345171)) (node (lf 100617059377319) (lf 7047258153) (lf 105565330604086) (lf 100617059377319)) (node (lf 106115288719513) (lf 2056371) (lf 17046683727) (lf 106115288719513)) (node (lf 7046995977) (lf 16980385985) (lf 7046995977) (lf 7046995977))) (node (node (lf 17593863946248) (lf 139103322218709) (lf 13087473688) (lf 17593863946248)) (node (lf 10994736874783114616866) (lf 68726792478765) (lf 116560715481146) (lf 10994736874783114616866)) (node (lf 16979959965) (lf 7986798679) (lf 126458870415456) (lf 16979959965)) (node (lf 1695943) (lf 3227927) (lf 1695943) (lf 1695943)))) (node (node (node (lf 188423) (lf 9003002018649834406084) (lf 3211615) (lf 188423)) (node (lf 35736342749209) (lf 15772475619) (lf 131951865233436) (lf 35736342749209)) (node (lf 62126769446953) (lf 69826572574823) (lf 14362001475) (lf 62126769446953)) (node (lf 140200551866551) (lf 16980599019) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1302663) (lf 729173) (lf 12483354682) (lf 1302663)) (node (lf 15369314467) (lf 9076843046387410583718) (lf 138549740404776) (lf 15369314467)) (node (lf 12550824083) (lf 1007715) (lf 14362001487) (lf 12550824083)) (node (lf 1630403) (lf 572024230805094462) (lf 1630403) (lf 1630403))) (node (node (lf 10470228114) (lf 68725718605909) (lf 16107044871) (lf 10470228114)) (node (lf 6715398561535624495238) (lf 132506789404901) (lf 13893025846) (lf 6715398561535624495238)) (node (lf 1531963) (lf 9224480056518695862450) (lf 125358553464916) (lf 1531963)) (node (lf 1794253) (lf 139654084690112) (lf 1794253) (lf 1794253))) (node (node (lf 10805780631) (lf 69825498701911) (lf 117657945423896) (lf 10805780631)) (node (lf 3288719399) (lf 68726792429645) (lf 138550948364346) (lf 3288719399)) (node (lf 1564735) (lf 17114783927) (lf 126459138850916) (lf 1564735)) (node (lf 1080987069898670284) (lf 3277089) (lf 1080987069898670284) (lf 1080987069898670284)))) (node (node (node (lf 1368199) (lf 8191327264458147414166) (lf 3285391) (lf 1368199)) (node (lf 53330676293657) (lf 59380608049250) (lf 100066832859176) (lf 53330676293657)) (node (lf 132503030833321) (lf 140203773485287) (lf 15301640259) (lf 132503030833321)) (node (lf 1581121) (lf 17114816731) (lf 1581121) (lf 1581121))) (node (node (lf 1187857) (lf 6510288921) (lf 1105999) (lf 1187857)) (node (lf 15302230178) (lf 62129454243941) (lf 13892943916) (lf 15302230178)) (node (lf 135802505339063) (lf 2007267) (lf 15301640271) (lf 135802505339063)) (node (lf 6778626117) (lf 17114833137) (lf 6778626117) (lf 6778626117))) (node (node (lf 100615582834835) (lf 68725987057693) (lf 17046757502) (lf 100615582834835)) (node (lf 57177356419080) (lf 131957033582820) (lf 125356540198966) (lf 57177356419080)) (node (lf 12953542813) (lf 2023543) (lf 139652204838996) (lf 12953542813)) (node (lf 1794243) (lf 3350935) (lf 1794243) (lf 1794243))) (node (node (lf 32437539397651) (lf 140202699612375) (lf 131951596797976) (lf 32437539397651)) (node (lf 7449468967) (lf 132507057873069) (lf 13893107776) (lf 7449468967)) (node (lf 35738356211759) (lf 7919698008) (lf 131956831289446) (lf 35738356211759)) (node (lf 14430150867) (lf 3178801) (lf 14430150867) (lf 14430150867))))) (node (node (node (node (lf 9518817198302440767492) (lf 14698569875) (lf 3195211) (lf 9518817198302440767492)) (node (lf 4228128799) (lf 15101321437) (lf 105563585773596) (lf 4228128799)) (node (lf 35737416622121) (lf 132507057823917) (lf 126456722931776) (lf 35737416622121)) (node (lf 96114251522628260181950494) (lf 2056315) (lf 139654889193596) (lf 96114251522628260181950494))) (node (node (lf 92919001391241) (lf 1777753) (lf 10201653272) (lf 92919001391241)) (node (lf 123708011454617) (lf 61029942616163) (lf 13892911144) (lf 123708011454617)) (node (lf 450611) (lf 16175194349) (lf 16107724912) (lf 450611)) (node (lf 12953575609) (lf 8389607532) (lf 12953575609) (lf 12953575609))) (node (node (lf 1812127763) (lf 123709622509721) (lf 14362402902) (lf 1812127763)) (node (lf 88859811120685952352403462) (lf 7047274537) (lf 131952938975276) (lf 88859811120685952352403462)) (node (lf 9076653869361651826838) (lf 2023603) (lf 16107823216) (lf 9076653869361651826838)) (node (lf 963883583311200390) (lf 17114603713) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 118209782210711) (lf 123709890978005) (lf 102264782405656) (lf 118209782210711)) (node (lf 15637749897) (lf 1941613) (lf 105565599039546) (lf 15637749897)) (node (lf 12953428125) (lf 8523800679) (lf 138552827412566) (lf 12953428125)) (node (lf 778319) (lf 3293455) (lf 778319) (lf 778319)))) (node (node (node (lf 1597587) (lf 48384216547396) (lf 3342667) (lf 1597587)) (node (lf 14966841503) (lf 15504023779) (lf 123155772080156) (lf 14966841503)) (node (lf 35737416605713) (lf 139104127393965) (lf 1695939) (lf 35737416605713)) (node (lf 140200686117047) (lf 8389615675) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1302673) (lf 5973401625) (lf 11543830572) (lf 1302673)) (node (lf 1466531) (lf 9076870068535266394310) (lf 125355600674856) (lf 1466531)) (node (lf 12282388643) (lf 974947) (lf 17047249022) (lf 12282388643)) (node (lf 680003) (lf 2072813) (lf 680003) (lf 680003))) (node (node (lf 14295441555) (lf 16846151899) (lf 15301927012) (lf 14295441555)) (node (lf 127005875314855) (lf 925801) (lf 12214362166) (lf 127005875314855)) (node (lf 101717107875993) (lf 1859795) (lf 17047347326) (lf 101717107875993)) (node (lf 12175328519692063703106) (lf 16175079617) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 48380659310614) (lf 123709890928797) (lf 10201194520) (lf 48380659310614)) (node (lf 129205167038635) (lf 68727060930661) (lf 117660227125306) (lf 129205167038635)) (node (lf 105565599924380) (lf 7986798647) (lf 131956428636256) (lf 105565599924380)) (node (lf 1827023) (lf 3195163) (lf 1827023) (lf 1827023)))) (node (node (node (lf 319495) (lf 1761367) (lf 3318163) (lf 319495)) (node (lf 35736342732825) (lf 15504007331) (lf 138548935098396) (lf 35736342732825)) (node (lf 62126769446929) (lf 110620845065368920025317422) (lf 14362894422) (lf 62126769446929)) (node (lf 140200551833775) (lf 16980599003) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1433735) (lf 5973385241) (lf 12886007872) (lf 1433735)) (node (lf 15369347235) (lf 9076870068535266164902) (lf 139649252048936) (lf 15369347235)) (node (lf 1499191) (lf 1007699) (lf 14362992726) (lf 1499191)) (node (lf 1728707) (lf 572024230804963390) (lf 1728707) (lf 1728707))) (node (node (lf 14228357266) (lf 68725718605853) (lf 16107233392) (lf 14228357266)) (node (lf 1384489) (lf 128108608659625) (lf 116560447045686) (lf 1384489)) (node (lf 549473243359494186) (lf 16980549861) (lf 126458065109076) (lf 549473243359494186)) (node (lf 1925325) (lf 3227907) (lf 1925325) (lf 1925325))) (node (node (lf 10268893321) (lf 105784551419033653416149022) (lf 123155503644696) (lf 10268893321)) (node (lf 4228259887) (lf 68726792429613) (lf 139650460008506) (lf 4228259887)) (node (lf 35738356244535) (lf 16577781975) (lf 131956697071716) (lf 35738356244535)) (node (lf 1008921229322190992) (lf 3227943) (lf 1008921229322190992) (lf 1008921229322190992)))) (node (node (node (lf 1630343) (lf 9076798002144061571222) (lf 3252619) (lf 1630343)) (node (lf 87046200935750735069642768) (lf 57181383442500) (lf 105564391079976) (lf 87046200935750735069642768)) (node (lf 106114751733905) (lf 9372026984762365821102) (lf 15302418532) (lf 106114751733905)) (node (lf 4362584112) (lf 17114816699) (lf 4362584112) (lf 4362584112))) (node (node (lf 3288473609) (lf 6510288921) (lf 1695879) (lf 3288473609)) (node (lf 1368103) (lf 7047274597) (lf 116559775957036) (lf 1368103)) (node (lf 7010591510958326464662) (lf 2007219) (lf 15302516836) (lf 7010591510958326464662)) (node (lf 6778691653) (lf 17114833121) (lf 6778691653) (lf 6778691653))) (node (node (lf 118207768879251) (lf 68725718556749) (lf 85772107743256) (lf 118207768879251)) (node (lf 57177826205704) (lf 7449976939) (lf 126456051843126) (lf 57177826205704)) (node (lf 16980123835) (lf 1040503) (lf 123159664394326) (lf 16980123835)) (node (lf 1925315) (lf 3162383) (lf 1925315) (lf 1925315))) (node (node (lf 50031738724379) (lf 9371954918371161129118) (lf 138548666662936) (lf 50031738724379)) (node (lf 7449600047) (lf 139104127639781) (lf 116561118134336) (lf 7449600047)) (node (lf 35738356211743) (lf 966760) (lf 138553901154406) (lf 35738356211743)) (node (lf 14698586323) (lf 3326257) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 1204359) (lf 1744981) (lf 3244363) (lf 1204359)) (node (lf 4228112407) (lf 8302034753247350751392) (lf 13087506460) (lf 4228112407)) (node (lf 62126769446959) (lf 139104396091565) (lf 131954281152576) (lf 62126769446959)) (node (lf 106115691405495) (lf 8523849851) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 253969) (lf 5973401685) (lf 10470088732) (lf 253969)) (node (lf 1335331) (lf 61029942616103) (lf 116559507521576) (lf 1335331)) (node (lf 483379) (lf 16175177961) (lf 16912449603) (lf 483379)) (node (lf 12953575601) (lf 8389607516) (lf 12953575601) (lf 12953575601))) (node (node (lf 1237139) (lf 123709622493337) (lf 15033171975) (lf 1237139)) (node (lf 100616656707747) (lf 7584161893) (lf 139649520484396) (lf 100616656707747)) (node (lf 9076653868811560468630) (lf 2056419) (lf 16912449615) (lf 9076653868811560468630)) (node (lf 1035941177349128326) (lf 16980517089) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 1253401) (lf 139103053766869) (lf 105563317338136) (lf 1253401)) (node (lf 8560118009301034123400) (lf 68727060930667) (lf 13087752250) (lf 8560118009301034123400)) (node (lf 16980123821) (lf 8523800663) (lf 139652339056726) (lf 16980123821)) (node (lf 909391) (lf 3326223) (lf 909391) (lf 909391)))) (node (node (node (lf 1597603) (lf 50583441154116) (lf 3227987) (lf 1597603)) (node (lf 1318945) (lf 15772459235) (lf 125354795368476) (lf 1318945)) (node (lf 62126769446957) (lf 9298240007368015970476) (lf 14227767363) (lf 62126769446957)) (node (lf 105015911309487) (lf 8523833403) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 1433745) (lf 6510288981) (lf 12214255623) (lf 1433745)) (node (lf 1859747) (lf 9076870068535266394278) (lf 126455112319016) (lf 1859747)) (node (lf 12282388627) (lf 974931) (lf 14227767375) (lf 12282388627)) (node (lf 811075) (lf 2089087) (lf 811075) (lf 811075))) (node (node (lf 14295474323) (lf 1810525) (lf 15435874311) (lf 14295474323)) (node (lf 127005875298467) (lf 7584161833) (lf 13087719478) (lf 127005875298467)) (node (lf 106115288604825) (lf 1859763) (lf 117661971955796) (lf 106115288604825)) (node (lf 1695949) (lf 139654890127584) (lf 1695949) (lf 1695949))) (node (node (lf 48380189523976) (lf 139103053717709) (lf 13892780056) (lf 48380189523976)) (node (lf 1417261) (lf 68727060930637) (lf 123157785346106) (lf 1417261)) (node (lf 138550948757660) (lf 17114783975) (lf 138553498501216) (lf 138550948757660)) (node (lf 1958095) (lf 3326235) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1122439) (lf 4353827965996922093590) (lf 3309933) (lf 1122439)) (node (lf 35736342732817) (lf 1876069) (lf 139648446742556) (lf 35736342732817)) (node (lf 91882494582086001678942224) (lf 132507192090855) (lf 15033172035) (lf 91882494582086001678942224)) (node (lf 140200551833759) (lf 16980598971) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 1695919) (lf 5973385241) (lf 1105987) (lf 1695919)) (node (lf 15369347241) (lf 9076870067985174806694) (lf 100067101294636) (lf 15369347241)) (node (lf 531458844581576742) (lf 811091) (lf 15033172047) (lf 531458844581576742)) (node (lf 1859779) (lf 140204578693311) (lf 1859779) (lf 1859779))) (node (node (lf 1237015) (lf 68725987057749) (lf 16912539772) (lf 1237015)) (node (lf 57727649128487) (lf 132506789404841) (lf 117659958689846) (lf 57727649128487)) (node (lf 549473243359494170) (lf 16980549845) (lf 131955623329876) (lf 549473243359494170)) (node (lf 1794255) (lf 3252619) (lf 1794255) (lf 1794255))) (node (node (lf 7969822190145161576584) (lf 123710025195735) (lf 125354526933016) (lf 7969822190145161576584)) (node (lf 7449468971) (lf 110016382146554406048989228) (lf 13087801408) (lf 7449468971)) (node (lf 35738356244511) (lf 16577781943) (lf 138553766936676) (lf 35738356244511)) (node (lf 5839167571) (lf 3309863) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1122313) (lf 9076770979996205891734) (lf 3187075) (lf 1122313)) (node (lf 106113677910169) (lf 59380406698052) (lf 11274838056) (lf 106113677910169)) (node (lf 132504104607913) (lf 1974385) (lf 15435874371) (lf 132504104607913)) (node (lf 4362584096) (lf 16846250171) (lf 4362584096) (lf 4362584096))) (node (node (lf 3288604689) (lf 729113) (lf 14227767303) (lf 3288604689)) (node (lf 30239724216359) (lf 7047274597) (lf 117659287601196) (lf 30239724216359)) (node (lf 9076653869361651925158) (lf 2056439) (lf 15435874383) (lf 9076653869361651925158)) (node (lf 6778560517) (lf 17114833089) (lf 6778560517) (lf 6778560517))) (node (node (lf 100615985504407) (lf 68725718556701) (lf 92369177608216) (lf 100615985504407)) (node (lf 11879653543) (lf 7315742763) (lf 131953610063926) (lf 11879653543)) (node (lf 12550774941) (lf 974951) (lf 125358687682646) (lf 12550774941)) (node (lf 1053962173398220994) (lf 3211535) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 10404368998033204142098) (lf 1843297) (lf 139648178307096) (lf 10404368998033204142098)) (node (lf 11879702695) (lf 139104127639725) (lf 117660629778496) (lf 11879702695)) (node (lf 69823350956087) (lf 966744) (lf 139653412798566) (lf 69823350956087)) (node (lf 14295916691) (lf 3277119) (lf 14295916691) (lf 14295916691))))) (node (node (node (node (lf 1335431) (lf 51133264076869) (lf 3260747) (lf 1335431)) (node (lf 6375596055) (lf 1859683) (lf 116558702215196) (lf 6375596055)) (node (lf 35737416605737) (lf 132507057627309) (lf 138551351017536) (lf 35737416605737)) (node (lf 106115691372719) (lf 8389615723) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 9961593105864873607174) (lf 6510288983) (lf 11274616839) (lf 9961593105864873607174)) (node (lf 1368227) (lf 4353900032388126785574) (lf 117659019165736) (lf 1368227)) (node (lf 3959873587) (lf 8892402629997261095088) (lf 16913031292) (lf 3959873587)) (node (lf 1581247) (lf 8389492828) (lf 1581247) (lf 1581247))) (node (node (lf 1466515) (lf 6376104027) (lf 15033491552) (lf 1466515)) (node (lf 127004935774371) (lf 860261) (lf 102266795671606) (lf 127004935774371)) (node (lf 106115288719529) (lf 2056403) (lf 16913129596) (lf 106115288719529)) (node (lf 5973254153) (lf 16980517057) (lf 5973254153) (lf 5973254153))) (node (node (lf 48930482233367) (lf 123709890928845) (lf 10201096216) (lf 48930482233367)) (node (lf 58827831894059) (lf 68726792478821) (lf 13893058618) (lf 58827831894059)) (node (lf 16980123805) (lf 8523800631) (lf 125359358771296) (lf 16980123805)) (node (lf 1712335) (lf 3211543) (lf 1712335) (lf 1712335)))) (node (node (node (lf 106663500726406) (lf 14564368581) (lf 3277149) (lf 106663500726406)) (node (lf 35736342749213) (lf 15369789603) (lf 126454307012636) (lf 35736342749213)) (node (lf 35737416572945) (lf 9298226494919463764140) (lf 14228676692) (lf 35737416572945)) (node (lf 105015911309471) (lf 17114833147) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1695889) (lf 53332287332377) (lf 12214919222) (lf 1695889)) (node (lf 11611218083) (lf 8781695141208057757862) (lf 131952670539816) (lf 11611218083)) (node (lf 12550824099) (lf 974899) (lf 14228774996) (lf 12550824099)) (node (lf 1614019) (lf 572024230805094494) (lf 1614019) (lf 1614019))) (node (node (lf 14295474329) (lf 68725987057755) (lf 15436144742) (lf 14295474329)) (node (lf 127005875364007) (lf 860201) (lf 12214460470) (lf 127005875364007)) (node (lf 105565532782744) (lf 1728691) (lf 123159530176596) (lf 105565532782744)) (node (lf 1679555) (lf 139654889996480) (lf 1679555) (lf 1679555))) (node (node (lf 48380659310600) (lf 1826911) (lf 116558433779736) (lf 48380659310600)) (node (lf 1417357) (lf 68727060930605) (lf 131953878499386) (lf 1417357)) (node (lf 138551351410844) (lf 17114783959) (lf 139653010145376) (lf 138551351410844)) (node (lf 7584096337) (lf 3178785) (lf 7584096337) (lf 7584096337)))) (node (node (node (lf 1237127) (lf 9076798002144061571270) (lf 3211631) (lf 1237127)) (node (lf 53330676293661) (lf 59930430971973) (lf 94569274638376) (lf 53330676293661)) (node (lf 106114751783081) (lf 140203907735783) (lf 15033983072) (lf 106114751783081)) (node (lf 9371810785588751483038) (lf 17114816747) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 927837191354318982) (lf 794713) (lf 1597575) (lf 927837191354318982)) (node (lf 11544101026) (lf 1908841) (lf 13087637548) (lf 11544101026)) (node (lf 531458844581576726) (lf 549504032302579762) (lf 15034081376) (lf 531458844581576726)) (node (lf 1613893) (lf 9408965512754617893054) (lf 1613893) (lf 1613893))) (node (node (lf 84023517546408279781031942) (lf 53332555767837) (lf 17046683655) (lf 84023517546408279781031942)) (node (lf 57177826205734) (lf 132506789388457) (lf 123157516910646) (lf 57177826205734)) (node (lf 549471593488007194) (lf 16443547861) (lf 138552693194836) (lf 549471593488007194)) (node (lf 1925327) (lf 3285391) (lf 1925327) (lf 1925327))) (node (node (lf 32437673631771) (lf 140202833862871) (lf 126454038577176) (lf 32437673631771)) (node (lf 4228243495) (lf 132507057873125) (lf 12885549120) (lf 4228243495)) (node (lf 69823350956091) (lf 16577650871) (lf 139653278580836) (lf 69823350956091)) (node (lf 102157552558725185994768402) (lf 3326251) (lf 102157552558725185994768402) (lf 102157552558725185994768402)))) (node (node (node (lf 1677860873) (lf 9076798002144061472918) (lf 3219847) (lf 1677860873)) (node (lf 106113677861009) (lf 9003074085041039229124) (lf 13087604776) (lf 106113677861009)) (node (lf 132503030800529) (lf 62129856913457) (lf 15436636262) (lf 132503030800529)) (node (lf 35738289045536) (lf 16846119099) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 7674638256168252833928) (lf 123709622509781) (lf 14228185172) (lf 7674638256168252833928)) (node (lf 56628540153895) (lf 7584161895) (lf 123156845821996) (lf 56628540153895)) (node (lf 9076653869361651925142) (lf 2023651) (lf 15436734566) (lf 9076653869361651925142)) (node (lf 125908377247941) (lf 17114734817) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 118209782161559) (lf 68725718491165) (lf 94568200896536) (lf 118209782161559)) (node (lf 11342766217) (lf 16846282987) (lf 138550679928886) (lf 11342766217)) (node (lf 16980074669) (lf 974935) (lf 126458199326806) (lf 16980074669)) (node (lf 6241755205) (lf 3244303) (lf 6241755205) (lf 6241755205))) (node (node (lf 1286173) (lf 53332555800609) (lf 92369446043676) (lf 1286173)) (node (lf 1450033) (lf 139104396091621) (lf 123158187999296) (lf 1450033)) (node (lf 69823216705591) (lf 7919698008) (lf 138554572243056) (lf 69823216705591)) (node (lf 14698602707) (lf 3326271) (lf 14698602707) (lf 14698602707))))))
set_option maxRecDepth 524288 in
private def p2403052 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x143a215c443093d10962278484883f109420f441b8896106a209c45908251036214840c881310ac20441dd887607720d8c01b0361070e0f481c2838b07a40e24401887610020eec43703b9003600681dc8017002c0ee400f8a46003a27ac517001d138e293800e88d311a400744cd899a003a25bc4f5001d127e289800e890b147c007441f890a003a20dc51b001d104e295800e881b127c0074409896e003a200c50b001d07660ec800e836306c400741b38366003a0e7c1cf001d06be0d7800e836b06d400743ff88020ffa1fdc40107f50fde20083f687db10041f641cb8826072a013c413004d07de20d81f687e7106c1f943e988360fa21f1c41f0ba107de20681f6839710240e5402787c6009a1efc3df004d0c4e0f2831289070b2c1c04417846a01ba201c35f0b3d0f861ae8592831b04a40c64273824e174a061c1470b59004e00980c28183004c06041f7835607da02bc1e304e500460088056832706440c941f383ce07ca0f8c1e703e1034600c80d0868319142c5427b83d609ea18dc1ed0635070e0d881c2838b06c40e2415d82ba08c4201847e85530f84013415d82c605720c9c37107360eda0aec2a908ca08d41a0843309ea105c241819302ba138c1c5838106fa0adc1ac832d06be0d7427e85030746082c17181b7052e140405a828b053e16840a7833b0b6f018409f4417846a100e12e862683270aa42328235068210cc27c815d09c60e2c321838106fa13fc196835b0a12064c1d1820b0a0a0a5c1668402832719240c943d984ba16da154c64309fe0d041ec863b06b20d6c1af835d0a1213f4281805f048609dc2d28219069e0d1c154814487b30d0420b850504620e041be82cd07b2126a20bc4170c8613fc1a0843309f219240c985090ca708c42f64649805a00ac1df81968c870954324441786820574241825d0ca608143138223045a089427f84fd00be18b428482770436080402944038c86126a189c1cb0626100c20f841680c70ddc031813e8cab08c41ed465386e218b4284465180be0862218c4e70861193e16685de87b30d641ec464d859a0e02325c35d057e0de2324c22d0c4d1076163837e87df02d42b843db85960de210fc21f004d0d0610484c8843f0f6c20e83ee843308641a0821e8833001402943e188320f822ffc35b0bfd191e116823508e5191611682250ab513561af836109a9190e05a850086670ccc1d242098462170a0fac1f50411103e1ad840e830f06240c380368c830d8431c463f859e117231ec2cf085116ae167837e832b046c2d541938326065401b43d9829610cc27a835f06ba13f41ec85028c7708c41be403f804600fa31cc23106fd18de0fa82148c6b0bcc17785728c670b341bd463185160aaa1ecc05f01960f62317c32d041118b61c283a48c570824196837c8c530a2c30f4431886200da313c37d06520e92312c3850765188e113862186be0df230fc36d062e0aaa30ec36d05260d422d9c1470b6507fe10e821f03fe09ea30dc2590749102e20581ca8c3308bc037461782e2051230ac05504de0882309c1c1054d184617583a28c1f0cac14dc211036e0a6a306c2230701182e16283808c1308dc2ec4607809e1562302c0cb0279180e195829a8c0301840a045ff86c21382202c405039517f6049819c8bf706ec10545f984ae08222fbc05f043917d608681a08be7017c09f420d836e0832207c35d0af9101e160837e87af103c0e583d7080d0f661ec81408be3017c0a045ef847a0e022f2c2ef0b21178611b837e8b530b2c1b0837e891b0a6419883a287fb009c0c183e108320ff223fc485084a17842f2848b059e0b2c163847f092212341df84950bda08c411e84870b52116a2f6c35b06f917ae02e80368bd30a941d845e785ee0a3414f45e58bce179424845e7859617822f2c5e1056e0b3c16382c1046e11fc246848f06fa0a2c1ac835b06c2125424085e3862e032c15645e18bc2177424545e186f6177c24a835906be0d84244848104ee0e04111823d08b6017c10d81f90462121a2efc35b06f50cce19982088bbb08dc1c045db870a0e8a2ecc38106fa0b1c1ad85768baf0b3c1c045d58aaa0f142a745d386ce05fc09b45d18806072a2e7c371027d173616285048b9708b41be427184e20eca2e4c191027d0636064818d0275171e05884748b8b120c02784fa8b870d841be45c1814e03922dfc0c5028116f61b0837a8b770a2c14f45b9870a0bcc1d145b787160e92154c2a9076d16d6062812b028116ce06485af8b5e061c2d8c343028516be0c3813a8b5b045c06480e48b57045c01b45a9809602c400745a781ca029c05c45a586de086a2d1c22706f90fae162837a87cf0f9c20f83ea8b4302cc007459b896e10ac2cd450f8a1e003a2cfc22506f9167621f852f006d166e025800e89cb1394218800e823b047407243dd804e072c1ee841f080516660be819a8b2f07e410e43e585160b4c15643d9815604b400743d583f2086a10bc1f9042d0f4e12e83a486d7009c1ec83e4817f0dac05f8134823f047c01180e48407080c1a8400380060f541e9459585120a622c9c2bb06f516461c583a287f3009c08a83db083a0fe22c7c2d5019603920edc1db001d1636113823b08e1162e2a682270a9d162611b82290ab5161e2c38571057e15ca2c3c2c5057615e22c2c10d0335) (q (ReplayFast.packedGroup 6 0x46608c81d683530bb412f83a6823307a40f5836109a20d7c19e40ff81fe134201ac03509f2151c01782cd0bbe0ef42a540358a8e0464268803502e206a42a5835b03af18cc01741a983d607b41c78371076d048628f836f0695046601780ff859a16f2068c401097100d61b2802f81fe07b40f380d10a860c9419381d70b4200bc2d081190c3e128a017c1a9006a00bc0cc81210c620df20ebc0ff08da08f4187854281ff150c19281d701fe0c3e187837c81ff1ac40f681e701a2150c1df854b079613e419380ff045214cc1f086b683af0c940eb858d09a106a60d484f8869714dc0f481eb069516361b0858c8697088c28f822d042e14ba0e6c1eb039a07b42fb41d783ae0d2c1be46af80b205021a5c1e903d607b41ac835d06be14fc29982ab00be0d2a318c35d0d8216b62d6853e8c3f0df41c086c7059214ea2c6c58d06f917ce1bb85f2880302cc200459383ae1682192c2b70a860c94187837a87c307a40f5823f0d650cf61828532864b14dc15b85dc861f0d6c1df854a85fb07a40f68345067a0ad217cc1e903d60dcc120821683af07a40f582230d5d03462a1832501a1075615b837a820f08a41bf40d18b26041c29d80d305c6150c0f481d5006a075c17e82f9061e152c1f0853f0c3e16b414980d10c8a0e8a187c593020e14ec17dc2c90bbd075e29d82c903ae073418783b90bbe152a083c59305c6150c0f481d503da0c0c17d84b90a8e1af427c81070d86152c2cc868b09a214fc1ba86308d8707a4275868b0a7d1ad62c884e68d5f194428f45938a861abc181853b0946164c35a83e10a7d19160ea81d703d607340f6838b070a19140c9854a8d670ddc10b45938a86128c36086af060614ec35984d10196164c29f46b38d8202ec35983cb077e13e42e9854a8d830d741b086c28d5f128c171854303ae073436083ab0a8e0c3c35786c783d20d6c1ae854b09d614fa357c6b3077e1aba362c10b07b91ace2c686b30b861b0e29f80cb09a1174e091817d0ba51b062a186b50a7e1afe1ae86b88bef05c40b985f7076d1af61e086ae8d77088c1be46b985820dea35bc59909a11ad616a85ac8d67163420346b1846214ba1a5c34b04411abe2ed854a8d5b177c2be46ab894a0b242a84271870a09c2354c1c305691a6e19483a28cd708b41bc46298462175a07dc3b301f60eba183c23b0bd904fe0a4813e843f087c04d42f9860e0be433540eb81d60be418a82e08bef0e6c1cb83990c8916b60f481ed055d044e08985ac8b630ddc2fb44cd899a17fa184c3770b610c161bb869a85ff0bfc31442fd85fa0c1217dc2fb061119162738644838b006c0e246a78162104a352c26304ce0032351c0cb06ea19da350c185025204f233bc2d30ced0e1e16983868d3f15ec0b3848e897b157405a84bc836b01140da448182ce120234ec293018e0ab234dc20100c2088215ec04d08950a2615e82888d0f046c34342a7802e00640a04215854e085234cc2e3053d043627d810d09750ae617582b881cf101407383de8d2f04b420641c38036070a300c3850c3516c60968600870f0a2c05881b1056104ee2d8813a8287002c028411b870e0b9c1d14117829a046c08b8187006e01740a1469580be0ddc12085968d2708ec1be468584a61a122f5c3750bd51a460a5805d00e9131e163868f0462131c274468f858e0e0230bc19d00aa185a346c141069e1692314c2d1051613ce1a9829e89db0c5414882ac89d70b4431444c786f60d6c2798361098e0d7c2758381044607e42ee84ed04ee169402f85ef08c51a2e1ae868985860dea174c38705d20e8a117c255045e0cca31bc1c10c6d1a1e1d283a303c2093c202468587120e92341c3850cdd165612a862c85730ae42ca42e585ca1a0a2d6c1050b5a0f74341c38707450a060b8819c83ff04ac1ba80cd0289018e10c821d03fe0d3c045806283df07bc140468183f2084233fc1410cfb04b409581b08c27013c0b542898512184a0fac25703e919ee04b81a08cf302cc0ed467785160ac233ac05504de142a30cc0990c3117ae0a48187027a04fc06785ea8ce704ac09681ae8ce309dc10b43ed82a6055416e807d07da102a337c2ef07450cd612a83a4854f0cd4153466d86ea0a4c06682ac882b11bc17ac2310701072e17a81cb08290f5e2b98567077e15da130c3d704c1173e0c585ce8cd7151c006800b08d10c2e1648380860b0c14185866886130bfc18486698a860034005800e8ccf05dc32446658cc616041e2856e8cc70eec1dc856a8cc308d42eb41e5877214120f1c1e503c60eba32fc1ab035a0cda009c3f30025197604c81a08cb7024c0bb819c8cb30e341384657814e03421b2c111033509c61b2827086230d8c18883b08c93041c0cd4645801a002c27245d386ce04d22e8c567059212a21eac35907aa13522d6c10505ca0f722d0c537047611b228fc51f0a6d163611b85368b17112c115842a8a5711f411d856e8a4f121411d844a8a4716342ad822b08e5147e11385328a3708f42304517847a11f2289c229047a11c2287c237047a11ca285c21904360dcc0e244f586ae0a341a844e3826204bc0ec44cd86b6103c0668412896f048c09b42b3824604d2157c2af067e0aca24fc2370905003e229800e890b111c27a446988aa138a225c42308d110fe21784cc887710cc25b4437887e) (ReplayFast.packedGroup 6 0x792008c36106ba0004140824b06b200442b484d70a9e032c11a815705aa0c5c156828b03d5004611d836106be000400f807d067a155c296850d087a004200fc281077208ec0c1833d003d060e14083b9047600041c082cb0aa900060c1835d00020a040f783c10af107be0c1835d057215a20f3c35d06be157a0c1c001050201940c1836103de135c28781e683df060c00082810476079c1b0838105960f0426e41e784960d640658147061207961c383c100d506461a680cb0cfa0ac20c1c0010502092c032835906be135429180cb0316051c09e833b06920d3c08a83b70c161572000c28104960d641ae8361000213fc28184c90476060c34785008307032c079c2d305160ab418b801f89061412000c01f06c20d7c1ae8001089a15a428e853d0021000600f836106be000426b842d0996133c00840018502000418b824b05aa01941ac80cb055a143c1a6828b01e61a3c2b3400186c2000426b8099893e1372000c0650a1e00041ab806a80030194000850f0132055e241856a81330264035824b019607e41ac811506921342000c01f06c20d7c125806509aa148c29885110ab6032c08d855d0c16000208dc359038619da00fc281003e141c0f2801f06b2092c1ae850306c213241af84fd03f20a04283838f06aa045428084ff0476182a08ac28b004a0d4200fc35d0502007c08a83b90af504561408361022a0ee426f411584960a0416a831700ca0d6406582ad0a1e0d341dc856d01e70264268404385aa0c5c25c84d4803f0d7400f81f9008615a40f7857880870194021856b01d3143c24140858cfa0d42037c26d07cd010e1b0823b0086120c26e4043813208ec021806b870201a616582c70ae5010e12580cb06b20094268403b832204a40a24025819619f433b401f86be0194291855b0ac2092c1af8381058a079c25e4011847202641ad8329065e01bc00f806b0cba06741d183a5032a021407981e1049e0ff41ee804305ba055a000c0990496034c1ad8329065e19740ce83a3074a0654343811b01e60784179824f07d2102c1fb83fb07fe0454012803b030601a40088043000203a2268c3590c2e01aa0f7c099038a08e41ac806b0c2a07ba25cc0cb03860aba140c35b06be159420785ff04960a041ac80650196051c18483870aee0b1c295838085030d6c2b780650a560a04347857685030d6c2078359049617fc06586770a12026433e828505020512142c35b06be15941ac840f0bfe092c0658061070d092e1ad824b050a12cc1e1828504960d6c25983c1095e0a1425482b98476120a142c2b904960f0c142414384ce09ac0a144a3847e06fc340446d8446175a142c35b05090d2e1ad835f0aca103c14585ff06b20d5c0fc834a881b09a41aa81f9047e183a200c26903f208fc1a886730d010f9e005800d09090f862fc849487b7003405b43b786be0f042b041bf837e0774005800d035d0d2e1a8812d05fb04ac209424b85fa092c1928193077e12ba192c23d0bad0c3e09485c885ff070c2af84eb0ac10bf618782fd0a9e198425442fd861e08ec19284fb093601f411d82fd06ba140c11d832d041606dc17f864d0a090c961878325094a0cf6196823b0c320e040e4820a864b08ec2eb430f861e0ae425884a904760c9411d838106ba12b424d835706c2126404c824b00ca053c15b82cb0c7a12bc18b866d06c212641af84a706ba12b41ac819d0d3605c417185bb081a19cc2db430f849601941c782b90a1e0c3c192c68f09550c3e1af84a703f20d8424c835d095a0d541ac828b06a204ac34b42fd8616140217cc12d09090ae6032850f0bad092e032835b049612ca142c0650497145c2eb4233802e006c10e407d8a0e01f427d41ed802e006409d41eb865a153c08c856683d30c5c15641e7813217d20cac3290c3500be017819483af00bc3524117805e045a0a1c02f0285018e0178062839b00bc2f5400b805e002a006c02f0019061e0178186806f00bc01b4119846617ea084c24b06a103ae148839d01d503fe08480da80fb09543174043808601f41f3801081a30ca4308407187d2004201ac129028100be01780ff0a8e00d41ad83610c62152c26882b707760342017c0710a5e00bc1bd82bf058a14fc29d81cd0b3e14ca038c0ff0a8e075c1e48269005e079c0f582cb06f2088c11e8229050a11b429980710231075e01781d7032611b20ebc6bb005e07a40f581d70a66085c17c836f0a7e0bac2a541d7805e14dc11383da83270b2c2f7412182e6066a08cc02f063a07a40f5821903f208fc110836f07a103fe08c81930a9603fc27c803503d607b41ac86c106ba0d8429f84d105fa075a08cc1190326152c07f84f9078604820e6c03503d207b41b9828b05a60aaa08cc3db005d00d601a84a281ff00bc07f84e707160464308853a8233046429f8035094607a40f682d305160aac1b681cc82330ae408c80ff0d69046608c853a85730ae40174119806a128c01782ef02310bae15f85de81ff03fc0e6c54b03270e14017803509460e8c17582ef0a76046605a84b881ff07ac0f6819309a20d840f681eb0326134407f82b30176046207fc02f01fe134208cc02f06f60adc15f85ac81ff07341b6853f057e16f2074c0e902ad00d6017803501fd03462c98380806b00d4017864502320e8c17582ef01a214ea0ebc18b076d))) (q (ReplayFast.packedGroup 6 0xd6402f81050ba214d428a84450ada159c2a786950c0606dc0de81b9074a0e0412681c70d02036c06c804f00960cec08780bb036211fc01d8145014a131c0b88002810b004400f806d00260d8404284d309ae013c23f867b02220ee426e408580260e3c069832b06b2017c08285d10ace153c0fc869506aa086c14d827904da0f9c14880848023007c036835f0aba00441a0830a80230d7c2ad81030ac60654008410380260d7c02784890cf604441dc8560803f18a400f40ff845a175a00fc06d00260d841af8359003e13f426480cf09f5007e00f80ff020a153a07fc06d06c20d6400980cf01af041426b40cf83f20d5c145805f0d2a086c33e8351076a07fc06b401f80260d7c1ae854d05fe01b4088835f0ab60d7c00f406d8002004c232801d00da0efc23c406d8002004c00e83bb08f60b3c13e842108ce11ac010401d80020414239401386be0d6c00083590bfe11f42b2805f03920d6c2ff800108fa11641af856500be00740368013048601f6082856e80db052404e80cf0b5d00761ad800108fa0d7c2b285ff00be0d640368149003a064c259401d88da17fc1ad800108fa01b40a4835f0aca017c22c8075003a12cc0da8023030d00761ad806d00fa00741e58580803b0d6c000847d0bfe05241af856500be040c2ac8075003a066407f84c502ca05742c140ff859a03fa081c35b06be15942ff805f06b21a54025867d099a050203ec35b000211f41af85650bfe017c1ac8149065a15bc031867d028208dc266804b00920f842ac406d86b60d7c2b2800108fa17fc1ac806d096611b4009406d80be06ea009c35b00da15dc28485490a52000423e836106ba0ca4164807d0b06180c24682f105ce0e941c082070ab2012c0278413092a071c052825301b603642028103002501f61ad806d0aee0b2403e835f0aca1034038855880fb0d6c304856e80db0d6c0368581000211f41af85650bfe017c1ac82d103ae12cc082856f059e0bd42ac81f906ae045c10d80cd04ea13b403e411781ae1a52036c06d0446120a036c35b0a12000423e835f0aca17fc02f835900da045c0e4c4b30377052c0c9c0cb06120bf40a0411786b615dc08b82c506be1594068830b0326160a08bc35b000211f41af85650bfe017c1ac856f0376044408b830a80db01b40b8835b000211f41af85650bfe017c1ac81c90966075e0a580cb0cfe19da0e4c35b06ca14220ddc4b30296032c33f806280db0d6c000847d06be15942ff805f036a12cc166860d00d906d60a580cb027501b61ad835f0aca142408882cd00da15dc06885830616045c2b78193881a08c42ac411786b6000423e867b045a181c24a406d859a0d6c28485490a52115c145810500da00842c1406d86b615bc1af856508b217fc1ac806c820b08dc2eb406d80da0bd42ac40f78196045a073c0cb022e039206bc04b0361027604f809d006d01e60bc81050335000e194832f02aa054c03c807b00ee000c073409b84ee071410c4083838a1a52010c11100020ca406d81a10042035c1b283a305ca03dc04182ed05520f741f886850135046e06682b082330ca419a40f389ea06fa04bc0cb038901c60dd860280db0d4c13484010d020e441c981be803f068404b8011809e1222000c00100220f0c008800104960d6c03285170bfe051c1ac840f01960d7c2b28309079616041c3860b0aed0046196801106ba01b42b8801f0232154a00fc0110002103c0f3827706b2007a036c01106ba0d8426d8001081e079c13b824b016210940e28304803f08fc0e2821680230cb4008806d06c2134c00f811909b1007e00883610bfe0004125801f09be1a6c05a84b505de024200fc011003e17fa036c0110bfe0194000824b06b20d8426a8277047e0f5428d806d00e213643058091877e1372038c387001201aa036c36109aa09dc11f83d5018e01ae022843e8023092c196835901960044038811b00d613ec11a811901e61402035c24b019608f40da831703ae01ac11e824b01960cb4194832f06b20b4c14581930aaa1504290862f07a60e0412d825104161a6c0db81c905c6105c036829f0122015419d83870076051402084ef02e20fb20ebc23d090615fa0dac3590496000411e83e507020efc034411b82360d5c03881b5062e07920dac11b0496032c19c835903ae0ab208dc0710496032c000806506b2046c13b823f03f216940da8319062e04f40f2c0690bdd04f60fc823f04ee16940308217022a04f40d841b58002092c0658359036a075e15b85ee836b08fc0fc8233055a19b40da411b86be046c2ae85130386060e305856102af0b540a1c317055d04f61cc807d83ae128a038c0110496032c099835b065a0d6429485490a12160c1af807d0ab208d4199838104b6094415b820b0d3606dc17182970aee0a2c14f80b506760e1c26281c909a20104174806d012201c4202407d86b60d7c2b284590496032c000806506b208fc0fc85170bb20b4c145834b06ae0a1415682df0a1609d40a184a2802300041dd8010803f0eec000401186b60004032851704fa120c332400180020d74008801f0aa615a411a862f04aa095c34f401f80220d841af800104960d6400f855b09ae032c0a38309070e07aa00fc01106c2000411d801f09a618bc12a82570902137a00fc23b00220a0412583590196062c0a3813d025a) (q (ReplayFast.packedGroup 6 0x96e1cf81be83270e340c98272809b09ac108804d035d085e05d821684ab0e1400085db074a1a141d881e105b60d9432481ca84a30a2c168829f000606ba127c347073a0e7c0df82108497012c2344239815e003a119c00103d506ee16585de820304040dd40e786ea039a08ac3570229075e1ba81d68217000408540e7828e039a08ac3750229018e1bb8062843300041be40f786ea03da0c8c3430321085e1b48288841700042e54203800212da0ffc001056507de0008632837b0ddc0de419f84fa067a037c26900dd00ee1b8803a83df0dc4187400386ea000a04ac095034107ae165837a83cf0ddc2f841e582460cda06cc09501b107261218650838f0dd430241bd8402018410d41bb85d21b120dbc1f7066d067e11d864708dd046617983a68223012c353407d80fa03442b7410b82fa17a42e9407d80fa034426b84ff036e067c2de81110ace0aec027848b023205f4222853501a612fc2e9819b033a03c4085808f07be02e41f980a5018106e605a816a822302c408841b781a218ec2a7419f81a212a403e84d7032b0b3c2de41938cea0eca0c1c525070a197a0aec293018f04bc063413d8262080a06cc10b033d026607c813480df0994037407d81b2026403e856f01f6188c2b2407d81b201f4259409981b2156406c8098823701242094119815e044208bc2f9028104460258484821f02c424241038462153a07dc14b06ee017c2da811681b3036408740e981960dd41c340d98d76036407480cb06ea052c02f80fb0612040a087c10f06ee03a2087c0d902961aec0e280fb01d1040e2da81b081ff005c00c8031006607b401a819681f7017c03140e98b1217b206cc0d10952035e167837a81a308dc1be40cf8d1612a2063c39506aa0d4204dc34f0cfa16c204cc5cb0add02460248424810b012424240838c02155a038c5ed0add01b611185ec80d702541b540438b2a124a012c27b0441008607d8313075d007e07680b680270124234401185e61232001c29302350006001835d002215a4207800108ee079c121836109b6017c04d40118006079c1ae836109b6000423b805f081e0d64008818b027e04b409584248023000c1ae80210af20d640f3800108ee0d8426d80110026007c2a9402186ba000c1ac81e7000211dc1b084db0022004c2a982cb00e1004e0a5805f0d2a012c33e85bf084900461ae80030a06004c2a980110af2007e00f81190af5007e00183b9081d004e001835d06c2136c00084770106079a008c00306ba12b40008477022200442a9867b009e123a008c00306ba12b4166807080070d840098011003e0efc26e801f06c2000c26c801300220eec06884de80070d8400f80130002118400184990596004401082f509a5008626a824304ee0d841ea80b100d5007e008801306b2007c065802504ee008402f814b04861a32010c01300220efc00084790002010c23a802101a211ea021c00106b2007c008802500260b2c20a80cb07ca0c641ab813c804b0044009835f077e15841af801f01960d640e186770aba008406885628043004c1dd8010803f0044001801306be000422e84a700be09dc12185a503f20efc25284af0462120a00ec0b1087d00461b0801d003e004426c401f86c2007400f84d680230d8400e801109ae0d64009800108c2000c24c84df0bba0b2c26e80210232134a010c31707ca031c025843e803b0084065801d00260d64021805f02960092021c021019600042398043003e11d2021c00100260d641f2831701d211e2010c01d0022000c25884a90006000422e801306b204642528021003e12aa00ec35f0006129c065801306b216240e1867703061572008c01106c2007426b401f858e177200ec36100260ee404c4011803a004c1ac801f00be00440a580cb004b0c240a0834d0256009402180cf056e07a4034404383621a52008c013003e007400184a9008612ac00884a5058e01c2021c00300260d6401084a5045a0e0416583b9095d007e00e800300260d7c1ac84a70086158400f855d058a021200fc0cb070e01640eb401d8002000c22e80cb00260d64036846f0c8e00741f28483003d01b60008013000611741af8471071e0d640fc8355022a143c00ec68f08e9000e001801307860d8406b801d0006004c1ac818b0122017c09f81ff025a01b416780cf85ea10da048c00300260edc16680858b120e02036c67d0d29008612080ce803f0c5c23c400388da004c1b0835f00da000c00f84fd099209dc02f85a503f218a427d401f800601b40098361003e008404284df09b2034404840858026021413b827d00be16940fc80d880430d84036801f000603fc26f8361099e132c216801304fa0b3c010809081ff0d64009808504fa033c06cc3bf0c520b3c2ab852d0a1a10f40108554810b0d7c2b1835f010a18a42a6408580260d7c1ac80850aba0b2406886030ac20c5c1c081c3038e012c06c842b01760a4c15a408586be1444298844104fa004c1ae82ff059e008200fc0030776004a001c06d0652000c27f801f0a0e0e9412a82590b89007e00f80030a020b2427f836109920d7c27e806d0026004427d8071845a0e02008c38f03f21a541aa804b036219f430e40038006007c06980ff0ba201c42b340038022007c0368361010a000c26984d709be065406dc04f08fd000e06980130652) (ReplayFast.packedGroup 6 0x7161788066836b07a4033415782ae019a0d4c25100cd069634e80668347071c03341978d46019a0aec15d00cd03a6074806681ef03dc033419187ca019a0a8c19100cd053e0da8066828b16ec0334115822a019a001c00300cd039e07380668287075c03341418d52019a075c0eb00cd04e61c38066826f073403341278cda019a066c0cd00cd047618c806681ff0c5403340cb8526019a051c0cb00cd02461b68066811b0dcc033406d85a6019a01dc37500cd00d6156806680670aac03340318542161a014c31700cd006e145806680330a8416c40178542071200ac58f00cd001e1688066800b00142e18014800b001406382230036005c11482c1088600642274005800e0014118843680330dcc2cb4015885e00cc01a815100520dc40188015032e07b422c8007000a0dd403383770bda1a2c048858a802b00ec036842f00520dd40338017003204ec0b8803506e211641c68377088605141888453002a0d641bf4015885e00a41ba80670032005415b82c3023a10a2036c42f0052005c00c803b02760dd4033837706b2005400380050b160dfc15b82c308520694072403b885e00a41ba806706ee0d640038005028e0524214858b011900a6014842f000e00ec051814900da0a42051c01b00da108c34a8443028a0862036c01b000e005c00280650432088c2cb858a807700a4051803a805310bc0038005005217b406a8223000e00141d680ff0036005c2cb81390b1500a62178033006200a400c801700da050400081270b3a0df400d80170446165c1148442824f10bc000823508460df411182250136110a036c007000a104c217801b024e111c09b8437046a108c10c822500da110a09bc127088e001c002841300360ad40908442824f001c0028127041610da093c27d000e001421781270852052c2938218824f034c0a7842f00361a5431184428147059c20c408d85860dfa01dc455011a10cc01d842f0032005c0a1834d026e04ec0b8818b08b20004221801b003200540038017000a049c051807504e2111c12284370c720adc16082b1089d028e0038005014608020a2c015002e088c11380750146111a09bc42f000e00140a4813682870234219842f0032005c0a281a3054d023601d808d024f001c0028136811b000401d8443000e001404685a3090902362178455006a066401d8443006600c401484350872001c00284030b3a023422c80ff02ee052c0278429083e0bec12a408d805200cc018803b088600642178017080616740938429029604ec0b8808c824f000400d801906f61a2c31982b7089e050c2294091829610a201dc03508aa0e2c217801b000e001401d8437046a108c3298413066a111c036c277039100ee217801b000e005c00285970d2a08fc148823b090900d62178033006200a400c8017086200ec22c8091006a001c00280d50036005c0368596806b005c00c803b08b200d4093813982960d6c31e837a824f005c00c803b08b2001c00281a8812310bc00b8019006200a4019843100760ddc0488171030a04e4093420184e212120d4c58b0bd9049e22c8007000a10ec22181270c461212093c007000a049c04681378b160862046c015002e09140468074824f001c00280d58ca610da048c42f006200a4019843106ee110c0488017003200ec22c822b0bd902460f6837500ce0d64211814b0d1210a2033c2330af203442b480670796140a040c2230431019e06a8067012215f402780808123024406883bf0ad102462bc8067018e0b34256858701220352033c199024e05bc247813700ce12b407783ee80cf035403381a8826f049c2bd855304ba0aba093c0d10ad20f142bc83bb04010486114821881df000414240d580020df411e8476817303bc05c409181620242068c00101a10206329855280cf012c0598424807b0d841bd837d02e6049c1b08135026e0e2c1d183a503c204840ce80f10642035401e8067010209fc1fc821f0d0a0402100c2cb0d5906a62b882c9018d044e16a8191038d016e100805b043901160228476812b0b9434281a907ba044c04a41dd83ba003400581af0366084212dc17f0325011e1ce825a808b011422d82ff0bbe18fc15e82c70b8d01162ef8045058e11d2022c2f905160bfc1ab807f06b6108c18085ed0446014402381fd008a144c1b9850b06a209bc1c1824f076605dc231430185fe0934134862d08f50be61ad82f885ff194c23742fd80020be6287837c815b02b417ac49b02d7000406b4153856e031e000837a815b054c05680af00020bd4063804f0d261192063c27d00120004028816f02d601f41be822709fa07e41b780c685eb054c05880af09fe0bd4027816f0a0200041e285cd06f50bd6280800108ca060611e841c82a710ec02582c508c903d60c0815301ea0ec2178c2d503d30db40f442ef80020faa176c2c70bdd080e1b882d50bc5021e043820285cf146c1be42dd833a019c101423b84760862162c23d04310ae611d85c284db06fc13641578196055a15ac23f0ce10ace2e184dc811b02340ce4235846a08620f1c1e3070a151207cc0f907610abe118862a85530b3c2ef429b81ae12c2085c35b02160dea083c2c7020d0a5e11882188523001422542898502194c2a84285858e0dea140c2c70bbd09e609881b084e7057c25d426d86020a7a132c39f06a1)))) (q (q (ReplayFast.packedGroup 6 0x5400b8695056e0d7404f842b0bc20054052c0b10232006204fc21d002901a61ae8106809b16cc0ec403f8296037c01180510275004e0b3801280630afc1b48378805b08a40e082c106ba0852015c01506ba00c431c4025823203f411185cf03e2045c0e88558802b005401180e302a204da00ac015034e068a00ac04d00560d3c096812b002a017c0a7818b0cfa061c012401580760d340518141025a04ac026809f005a03a407b8015017200fc089806f0636077c080404d81ce0adc09b8051025a04ac0a7805f00020de401ec229085500c603482c101d1009e01381210ac1009e06882970aaa0b1423c8117004e137401e857f021e0d540fc868106ee1a5402f867d0436031c03481dd075203ca013c0cb02e6009c23c82dd0431009e0658125009a05cc32484af08a216f414b85550002013c11d8491014a04d40ba819b01b203c401383f5018202c401840cb809a0a5c2aa803d0afe0344277814909221994065817d0bfa19242de8479095e01a4058823a8197034401e857f09de0a5c2aa866509ba04842b080cb039611e2065c35503f20e5434a823b002e032a0a4c03d02c215fa026c00106f601a426182970aaa00f42bf80d102d2057c24884ef0cca196c23c804b0166013201ec0d1007a035e1628478807b000401e80d7095d00f614b855504860d5c08b81490096003c14781c509ba0acc01e8229018e13bc2b082c1049e073c0eb41c58002052c09580c503ce05762b0822906f9052612182970aaa00040ae8149038a19a411f84dd0d72045416f80ea807b1484228803c848701a406341fd83fa035211fc23f03320e840b7c0ed02dd08fe1b0837b098608fc16784ae847f02d4034423b8096003a11cc04b047101c60a380a300e107b603281ec845717fc1bd42278c86160a10fc2ef0aa103a60a1805901d1087611481d083c70d6c31241e184e613a20e5c23d0bd9064601681e281d700ec0c840a983c20b6c0e5408d803603fc2f382f7073a0b840758009015206ba01ec08d007902560468094839702340e54207811a0f8a013c08d004d02de04683de8013002405b4203832e028c18481c28323028c0c842018ca6129432785548213092408441f3846a117a0c9c367032507461b1840681eb0e3407a414d83a209b200ac14d002901961e3806483e309f41e641ef84fa0f3a0f6c27d07a1078e13e81f283bf09f40f840a184fa09ea031c0a100c5077613a8062838b098c03141b9847e018a0dac24300c50656141806282bb099c0314157877e018a0a4c26b00c504661e58062822f0914031410f84d2018a086c3c500c5040e1dd806282030f0c03140fd8792018a032c3b9078a0192046c23301a2018c2a0808d077e1522046c54101a2018c10c823d045208c423585310a5a0f2c00081e309ee07e435f808d02d61284027804b009a05740dc80ef0a7102f60008237080d01f611e840680cf04342aa4065800201f403282f908f9018e03180bc802b019c00a406380c602d40778566817f01640f74085825a1aba032c06505f901c601d86a080d703f432b4063897e01c4042856f00c616e42b34063897e01ac17e808509ae15bc05f806302860aa4254406389ae15bc000807d017e052400b81010102018a080c0010b12101a067c001080d02fe0388059017e16e42b3810f019d02fe02f80590ab600040e181070ace065c25481f70ad6001c0ee408585fa01ac26b84bf0d7e02fc0428059020212a42c485d6820304040748566820301c417982c7091903e60e18156810b1afc03584d706e20bf404280f90296028c2da811681f3174406340858d7e01c403584d705fa050c25481f70ad600a41e083a1000e049c042816e817f017c0778567028602f60b584a880d71afc05f8195095201ac16b85c3017a15bc0148091034a040c242804b0a1d02f605f8195095201ac2e182d700e20e141d182e3017a051405881af0a1e08c4025854e817b0d5c081406b897e02f405f80010ace0df403882f30a6a145422282e9074616e408c8331071215bc14e81df040e0f04205826109fe05ec0bc810100d6068205fc1db0ad502f625f81ff017a1afc00081eb017601c428a856b017e15bc1c2800101f207a205fc071036a07142b3828705e60b1c14c40bd83fe02ec0918071097e000428a84a9017e07dc05e856b03d215bc0da85d106f506d6003801b036907a600083850c4a0ec4174862d0bb6091c0f0831280e315b403881e8822b00ec051811503fa04e20f4c4ff078e15ac1de81bb0add076e16585bc83b3027403a40cb819600ec095835080e315b40ec831d03320004038850f0cc601f2038c1db00e10776001848483b70c74331417582ea023c0ce41d9846615aa033c0670046014202ec05d0275068e0a581a283af07e40468350839f04bc098800e800b001412d4193800a064a0d4c005035103de00280f6813b001404e40e7800a039a017c005005d073600286728393001433c4137800a04da0d9c00509c506be00281ae830f00140ec4113800a076a06ac005036501be00281ce80a300140c34037800a00da026c005009a112c0cc81cf03b2076c1d6835b00fa03541aa8050809b08d421b80650432088c293804d05da106a028c27d048a01bc0ee402586ee16c402f82430049013600281b306ae013402840678226019a0e3c20300cd) (q (ReplayFast.packedGroup 6 0x16601883b90029014602884d300b21542028c051000600f2028c621007a08a4001403d858a11ba00cc0190d56031a00cc551058a11bc028803d057600c400a85bd09a6052c1b8801900050146162846f0aa200c400a805109a6016616385bc80a302440a580a3010a00f6028843680630a240e580170bbe00c401e82cf094a143414a802309a602c421b80590582050a011c38506b605f41d28069070a0d6c0be83b1024607fc01182a503d100f61ad837b00620e141ad82cd057e129407484d302fa166418f83b0806306642ab82a9094a00c4086805b007a005c144805d03b6134a02ec2eb01d100f60438557006204340cc805d007a13a403981a08063155c01e84e902c211fc018867a810f155c01e81e08063155c01e84e9033200c4032805c807b06642ab83ad03da155c086803d01a6080201ec4a5051217540bb803c8107055c00a406b8212083c0de406780d6019c32b40818156007a03ec12904c901ee0bf819280f318a424c402f8c0200ba03bc62d04b2036a017c02f08fd01c603c8095011e05ec0ce401580e200540b584b2802b01dc2bb801502660b1c11540778002044431d8558802b00540b584b309c20004162847d0b46000a03ac15908fd00de0a3803680e7024c0b0847e802b01c4270816b0966048400a4071858a11f2034c5db070a0ec40f182470151019e0c8832680c711ec11a855680c30014257405d81da019a027c0ed07b50026076800880270724009404781da0c32013c0ed02d900160238479000a1afc013850500e2137411e85c2808f009c282805d0afe011c0808237004e141400782b2808f16042f685db018e0adc0278491070a0f4c2aa86bf000a0b8c030801b06ae05140e780470452075c2b040618c6a08e4009405d800a009c0ad8504800b034402d800509ba04042c0835b00b6051c0078479030201f42b9803b006d0016277805d00b604042c08361000a057202ec55500ba018402d806301fa15fa031c4ef009e12441ec855480c308b42e1405d8aaa137402d800f046a11e2027c04f01ad016e0138504809f013c2aa80270a0a003c11882b280ab0904340804b035d014e044808680a302bc009404d83fa04b41a840498082019424f8478808b005c2324041800204340f58478802f17b4020847900ca011400b845d0586177a00bc47b050211d402282ff009211841118513002e0ddc2cb80610162112a024c38502160112021c2370bd901061758044807f0c0c009403d816a1614009400d8166004a005c00d001606c201cc0b5002500de10180a3027100c60af8012805f058c009400583f20012016c165002500160dc800480570d842d5402382f20262009c0230026082425a4023804612ea012c28f025e0d42011c219018e08f422f82cf058e125c260804b0059004e000801306f60df4167823d0045004e0b58219002608f422f4013804a125c0a58013018a00bc01584c4805f125c00980c50b36194c25d402b817e1022009c00103aa00ac260849702960094017801300b200b2009c18d002604ea017c4970296047c11984c2805b02c4204402b8002125c0838002804b125c0008025097607cc0018225083a130401284bb092e07cc00182250426070c0678196804b0b14309845e8047125c007845e8033085c04240038102052c001837700be16d400c85b100b6035200cc0030296006404b81e68033026c0014015802a000c02f814b036a026c0f380c90146006401b808b002e194200cc02300c601d200ac003029617cc00a81b501350056001805f017a053a001c1530d7e00540e180190aba0dc40a580a301f2000c0428561007a182a00cc1c30d7e065a00ac0190aba070c0cb82c10029006616380158bbe1592009c18f006d003e0078073007d003e00a814b00260174007805f06ee079c1848017003204ec2da834f044206d40c581870141003e009814b00ba00bc0728015001e009415b835d0cd50096009814b00ba00bc0728015014a009400c80590856003c1128055002a0d7431b40258446004c0a5805d005e039415b801506ba0de2009c013002a017c062805900aa00b2009c1a70296004c2e780248027052c06e80e1018a003c102834d067604b409481cd00a613940b180130b221a642d34025819202740a580750446003c012814b0be6031400a802b0082122401c8031078e1242020c11b0b2a004a01cc0430929009609f833f029617cc064809d01ba01d411180e1001e0094015c1190055009612b802503e205941d585a7041a13ca012c3c7044e095c31681f50ac5003e0a5800f01860274034804d086e0104096805900ea173c0248487004a1564111843d002a0d740b88051030a00e42748125071a0c442aa815500f601dc08c8659076203d41bc82a3036e02da012c2230296173c00a85f30a9a00942ac80310aaa0f1c04140698296029c2e0802f00bb062402e404d802a0b04026811706ba1782026c04b002a03ec061809d029600643488055005e1704072802d885602ec016401982960132007c0e1001e027c0708015029610dc05580b103ce00642a683c100d1027e00a814b025a016418485cf0a9a01a610e8558801f005400b86950096027c05c822900d2104c1e0864b001d01a600a80170d2a012c05c80b100320f04034857681730054215856501620f0400c409f8096) (ReplayFast.packedGroup 5 0xb142334017802e008c06880588047008c017401780c2005c0e58040802f01840168237002e0134025802b08b9012e31183a9013a006c04081d7064a129a016c23700c20c1c2308045078e16a40024017802e0104086823d00a60e0200bc307002e00b405640238096132c02b80230096132c1b081ad03560e140f240578096132c15c846680970e8400180d1009a008e0008023058a18fc2de4023810607ac00240218002023400ec05306f5000e030801d0006092a00ec061004201d4011804b003a05ac24c402380ae1a0c025802305ea028421d407580ee018601082c50089008601080d1000204640f5857e8043008403081bb09b9018601080530b79015e08b809d001a07f4316824d009606bc1084053859e0b2c0304021804201dc08c4021804200be162847a804300bc03a807b00020b9c18e838500021804316825f04a60ba42f682070042144c20880530426015a03dc3850cde035a03ac5ed044608f4289851b03f201ec03a4025873e0092017c02f0376035a017c119013200bc08c40038112000a009c0130005008e077802280a3014400140318062000a055c115000500960128002815303ac001407380e6000a053c0e9000501b603680028037006c0014007800e000a052c1a90005007600e8002814706fc001400d801a000a050c0b10005027e14f8002807f00fc001409d86ae000a03ec00306ae00fc0e1804b0351019e001835703f601f201bc003007600da01ac0030116006c003803f005201440338034807300e40014099860e11ea03ac07508c5025e252800f09a501361628460800700041428003012e15d40268259046e189a001c09f013a02641628475000608a42f6409f81320aa4255409d89b2026404e81190485027604b857500021464280837b0046166419085da8133027404c82c508ea0484001409989b2026404b8575009a1464224807107ad02760b584aa809b013406d80010c76154204cc0150a01008e01185bc812f034408682330ae50136162847480270a34006804d0025025631484b081130d6c058829a810f022c1a28089010e002c0194093845e119203fc07f02dd02461d681ee802b040400a408f823a0052014c029002902361e080148117024400a408987320052043c397002902161cd801480d704b40354073800e0232034c39f02790046329801080bb004427d405982060052013c07f004d01461ab81d3029900c6003828d01fe00d200cc20b00231afc00c823703320044241805a8023041425282370022006c0188015038e170c2694019833200c400a81570466016a008c0190aa2066410f805b00a21aac02c80110aad))) (q (q (ReplayFast.packedGroup 4 0xfc0938033010e004c01181b08017000c01040098012003400b802701b50026068800d0006002c004801505ea016c012801f09bd009600b81f7093a109c24c807101b5007e00581db0afd0026042808b013a006c0368009011e02840fe8351036604c4051806f008e027a005c0850116006c01480070012007c0054009803600cc04e81a50012070a00ec001003900360008003001a020c00e401f813a07ec0348025030d00360018001003a00e401a400984f2075a001c01b000600ec017800d00820bd400484b10cce13c403380370017027400d800700a200aa004c043003e005c08b80410076027400d80070016070c01983230011007e341805a8017001c00d8051008200ec00b809d0d2a017c0fc821b01360424005801f019a00c2020c0a7002d00de0dd805a801b000c1ad8037003a005c08b803b013a01f402f81f9001a086c0ca8054806f0244017c043005b046402985de8013002405240038006132c1ad81230305005e0178001005a0b1401b801708ba18cc23c80d10105005e23d802d002e02a40558029010a11e42f28462806f0b1401c816b08b900be1628048805b005c01681cb008a00dc22e811903ee11e2011c03b013a006c04f8023038500b600b8237060e011401b85d708b900ae039804e804701ac0514017802e) (ReplayFast.packedGroup 3 0x2c002800f0006004404a85568023002c32180050266000c08280968017004c00580170006017400080830021005e001801300ba018c00c80928027002c00a80010006067c1be400581a20014086801c8023195402d40058022001400180d10106014c004801303ee190426e401384121262004c0090949004600280030022082403c401185521292006c01105e900160008005000618ec02e400581a200540028003052e0172002c00301a2001414b8556800b00e408c86830009002e0018653007900260fb85548007000c003c0650039000e0058003002e01fc06d40038012000c00e808b013a006c014800700a2)) (q (ReplayFast.packedGroup 1 0x1400580a70006000400680830039003600c82f48013001400580a70002000c0064001801600140088001001e000c046800900a619ac00a4011805a) (ReplayFast.packedGroup 0 0x35f80070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2403052 : (runProg 5 (evenMask 217) (s2403052,get4 s2403052 0) p2403052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h26 h28 h36 h58 h60 h64 h74 h82 h94 h100 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u148 := (R Z3509 u208 208)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2403052 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2106 121),Z3613,(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R (R Z2460 u64 64) u176 176),Z3963,(R u7 Z710 7)⟩,⟨Z1184,Z2791,Z4073,Z1184⟩,⟨Z1568,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z4164,Z1568⟩⟩,⟨⟨(R u36 Z160 36),Z2222,Z3895,(R u36 Z160 36)⟩,⟨Z802,Z2594,Z3988,Z802⟩,⟨Z1229,Z2872,Z4095,Z1229⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3158,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z387,Z2253,Z3923,Z387⟩,⟨Z940,(R u60 (R u36 Z2655 36) 60),Z4011,Z940⟩,⟨Z1391,(R u121 Z2937 121),Z4124,Z1391⟩,⟨(R u36 Z1773 36),(R u128 Z3299 128),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨Z535,Z2351,Z3943,Z535⟩,⟨(R u82 Z1000 82),Z2748,Z4049,(R u82 Z1000 82)⟩,⟨(R u94 Z1536 94),(R u60 (R u57 Z3003 57) 60),Z4143,(R u94 Z1536 94)⟩,⟨(R u37 Z1913 37),Z3386,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2140 u10 10) u58 58) u170 170),Z3668,(R u65 Z31 65)⟩,⟨(R u7 Z725 7),(R u57 Z2490 57),Z3972,(R u7 Z725 7)⟩,⟨Z1195,Z2796,Z4078,Z1195⟩,⟨Z1585,(R u57 Z3111 57),Z1585,Z1585⟩⟩,⟨⟨(R u71 Z319 71),(R u60 (R u36 Z2231 36) 60),Z3900,(R u71 Z319 71)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2639,Z3992,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u121 Z1274 121),(R u57 Z2919 57),Z4101,(R u121 Z1274 121)⟩,⟨(R u128 (R u94 Z1647 94) 128),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z1647 94) 128),(R u128 (R u94 Z1647 94) 128)⟩⟩,⟨⟨(R u74 Z467 74),(R u101 Z2313 101),Z3927,(R u74 Z467 74)⟩,⟨Z948,(R u60 Z2662 60),Z4035,Z948⟩,⟨Z1426,(R u121 Z2941 121),Z4130,Z1426⟩,⟨(R u36 Z1834 36),(R u128 Z3306 128),(R u36 Z1834 36),(R u36 Z1834 36)⟩⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z2367,Z3947,(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨(R Z1046 u5 5),Z2762,Z4056,(R Z1046 u5 5)⟩,⟨(R u94 Z1546 94),(R u57 Z3013 57),Z4148,(R u94 Z1546 94)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3425,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2164,Z3752,(R u7 (R u1 Z99 1) 7)⟩,⟨Z764,(R u121 Z2525 121),Z3976,Z764⟩,⟨Z1200,Z2811,Z4087,Z1200⟩,⟨Z1592,(R u121 Z3136 121),Z1592,Z1592⟩⟩,⟨⟨(R u71 Z327 71),(R u60 (R u36 Z2237 36) 60),Z3908,(R u71 Z327 71)⟩,⟨(R u82 Z894 82),Z2644,Z3997,(R u82 Z894 82)⟩,⟨(R u121 Z1280 121),(R u57 Z2923 57),Z4116,(R u121 Z1280 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z3233 u64 64) u191 191),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z2335,Z3931,(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z964,Z2674,Z4040,Z964⟩,⟨Z1447,(R u121 Z2945 121),Z4134,Z1447⟩,⟨(R u101 Z1891 101),(R u128 (R Z3315 u124 124) 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u74 Z573 74),Z2388,Z3952,(R u74 Z573 74)⟩,⟨(R u7 Z1135 7),Z2770,Z4063,(R u7 Z1135 7)⟩,⟨Z1553,(R u121 Z3038 121),Z4153,Z1553⟩,⟨(R Z2058 u100 100),Z3472,(R Z2058 u100 100),(R Z2058 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2218,Z3823,(R u71 (R u65 Z126 65) 71)⟩,⟨Z777,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3982,Z777⟩,⟨Z1221,Z2843,Z4091,Z1221⟩,⟨Z1606,(R u121 Z3143 121),Z1606,Z1606⟩⟩,⟨⟨Z334,(R u36 Z2241 36),Z3919,Z334⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2648,Z4007,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1374,(R u121 Z2932 121),Z4120,Z1374⟩,⟨(R u36 Z1724 36),(R u128 Z3292 128),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨Z522,Z2345,Z3938,Z522⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R (R Z2694 u100 100) u124 124),Z4044,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R u94 Z1529 94),Z2999,Z4139,(R u94 Z1529 94)⟩,⟨(R u101 Z1898 101),Z3328,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z605,Z2420,Z3956,Z605⟩,⟨(R u7 Z1148 7),Z2783,Z4069,(R u7 Z1148 7)⟩,⟨Z1558,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4158,Z1558⟩,⟨(R u121 Z2093 121),Z3545,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2109 121),Z3663,(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z713 7),(R u128 Z2464 128),Z3965,(R u7 Z713 7)⟩,⟨Z1187,Z2792,Z4074,Z1187⟩,⟨Z1579,Z3105,Z4167,Z1579⟩⟩,⟨⟨Z184,Z2223,Z3896,Z184⟩,⟨Z803,Z2595,Z3989,Z803⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u128 Z2887 128),Z4096,(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u94 Z1633 94),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u94 Z1633 94),(R u94 Z1633 94)⟩⟩,⟨⟨(R u1 Z398 1),Z2256,Z3924,(R u1 Z398 1)⟩,⟨Z943,(R u60 Z2656 60),Z4013,Z943⟩,⟨Z1392,(R u121 Z2938 121),Z4125,Z1392⟩,⟨(R Z1813 u100 100),(R u128 Z3300 128),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z538,Z2356,Z3944,Z538⟩,⟨(R u82 Z1012 82),Z2753,Z4050,(R u82 Z1012 82)⟩,⟨(R u94 Z1540 94),(R u57 Z3010 57),Z4145,(R u94 Z1540 94)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3388,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2141 u10 10) u58 58) u170 170),Z3670,(R u65 Z32 65)⟩,⟨(R u71 Z751 71),(R u121 Z2516 121),Z3973,(R u71 Z751 71)⟩,⟨Z1196,Z2799,Z4084,Z1196⟩,⟨Z1586,(R u57 Z3112 57),Z1586,Z1586⟩⟩,⟨⟨(R u71 Z320 71),(R u60 Z2233 60),Z3902,(R u71 Z320 71)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2641,Z3993,(R u82 (R u65 Z845 65) 82)⟩,⟨(R u121 Z1276 121),(R u57 Z2920 57),Z4102,(R u121 Z1276 121)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u128 (R u94 Z3199 94) 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u74 Z470 74),(R u101 Z2316 101),Z3928,(R u74 Z470 74)⟩,⟨Z952,(R u60 (R u36 Z2664 36) 60),Z4036,Z952⟩,⟨Z1428,(R u121 Z2942 121),Z4131,Z1428⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u128 Z3310 128),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z2368,Z3949,(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z1058,Z2764,Z4057,Z1058⟩,⟨(R u94 (R Z1547 u90 90) 94),(R u57 Z3014 57),Z4149,(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3443,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2170,Z3756,(R u7 (R u1 Z100 1) 7)⟩,⟨Z770,(R u121 Z2529 121),Z3978,Z770⟩,⟨Z1202,Z2829,Z4088,Z1202⟩,⟨Z1597,(R u121 Z3137 121),Z1597,Z1597⟩⟩,⟨⟨(R u71 Z328 71),(R u36 Z2238 36),Z3910,(R u71 Z328 71)⟩,⟨(R u82 Z897 82),Z2645,Z3998,(R u82 Z897 82)⟩,⟨Z1341,(R u57 Z2924 57),Z4117,Z1341⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z3234 u64 64) u191 191),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z2339,Z3932,(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z970,Z2677,Z4041,Z970⟩,⟨(R (R Z1469 u30 30) u157 157),(R u121 Z2977 121),Z4135,(R (R Z1469 u30 30) u157 157)⟩,⟨(R u101 Z1892 101),Z3321,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u74 Z574 74),Z2404,Z3953,(R u74 Z574 74)⟩,⟨(R u7 Z1137 7),Z2771,Z4064,(R u7 Z1137 7)⟩,⟨Z1554,(R u121 Z3039 121),Z4154,Z1554⟩,⟨(R Z2059 u100 100),Z3501,(R Z2059 u100 100),(R Z2059 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2219,Z3854,(R u71 (R u65 Z127 65) 71)⟩,⟨Z780,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3984,Z780⟩,⟨Z1225,Z2856,Z4092,Z1225⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3144 121),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z340 7),(R u60 Z2242 60),Z3920,(R u7 Z340 7)⟩,⟨Z917,(R u60 Z2649 60),Z4008,Z917⟩,⟨Z1388,(R u121 Z2934 121),Z4121,Z1388⟩,⟨(R u36 Z1726 36),(R u128 Z3293 128),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z523,Z2346,Z3939,Z523⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u37 Z2703 37),Z4045,(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R u94 Z1530 94),(R u60 (R u57 Z3000 57) 60),Z4140,(R u94 Z1530 94)⟩,⟨(R u101 Z1899 101),Z3382,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨Z609,Z2432,Z3958,Z609⟩,⟨(R u7 Z1149 7),Z2784,Z4070,(R u7 Z1149 7)⟩,⟨Z1559,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4160,Z1559⟩,⟨(R u121 Z2096 121),Z3551,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2117,Z3665,(R u65 Z25 65)⟩,⟨(R u7 Z722 7),Z2483,Z3967,(R u7 Z722 7)⟩,⟨Z1191,Z2794,Z4075,Z1191⟩,⟨Z1580,(R u57 Z3106 57),Z1580,Z1580⟩⟩,⟨⟨(R u7 Z304 7),(R u60 Z2226 60),Z3898,(R u7 Z304 7)⟩,⟨Z811,Z2601,Z3990,Z811⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u128 Z2896 128),Z4099,(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u94 Z1634 94),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u94 Z1634 94),(R u94 Z1634 94)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z2262,Z3925,(R u74 (R u65 Z415 65) 74)⟩,⟨Z945,(R u60 Z2658 60),Z4016,Z945⟩,⟨Z1393,(R u121 Z2939 121),Z4128,Z1393⟩,⟨(R Z1814 u100 100),(R u128 Z3304 128),(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z546,Z2361,Z3945,Z546⟩,⟨Z1021,Z2755,Z4052,Z1021⟩,⟨(R u94 Z1541 94),(R u57 Z3011 57),Z4146,(R u94 Z1541 94)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3390,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z2143 u10 10) u58 58) u170 170),Z3701,(R u65 Z33 65)⟩,⟨Z758,(R u121 Z2519 121),Z3974,Z758⟩,⟨Z1197,Z2803,Z4085,Z1197⟩,⟨Z1590,(R u57 Z3118 57),Z1590,Z1590⟩⟩,⟨⟨(R u71 Z321 71),(R u60 Z2235 60),Z3905,(R u71 Z321 71)⟩,⟨(R u82 (R u65 Z847 65) 82),Z2642,Z3994,(R u82 (R u65 Z847 65) 82)⟩,⟨(R u121 Z1277 121),(R u57 Z2921 57),Z4114,(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3211,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u74 Z473 74),Z2329,Z3929,(R u74 Z473 74)⟩,⟨Z958,(R u60 Z2665 60),Z4037,Z958⟩,⟨Z1437,(R u121 Z2943 121),Z4132,Z1437⟩,⟨(R u101 Z1889 101),(R u128 (R Z3311 u124 124) 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z2372,Z3950,(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z1076,Z2767,Z4058,Z1076⟩,⟨(R u94 (R Z1551 u90 90) 94),(R u121 Z3036 121),Z4151,(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3449,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2194 u171 171),Z3816,(R u71 (R u65 Z115 65) 71)⟩,⟨Z772,Z2541,Z3979,Z772⟩,⟨Z1205,Z2833,Z4089,Z1205⟩,⟨Z1598,(R u121 Z3138 121),Z1598,Z1598⟩⟩,⟨⟨(R u71 Z332 71),(R u60 Z2239 60),Z3913,(R u71 Z332 71)⟩,⟨(R u82 Z903 82),Z2646,Z4000,(R u82 Z903 82)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u57 Z2926 57),Z4118,(R (R Z1363 u28 28) u155 155)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3253,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z493,Z2341,Z3936,Z493⟩,⟨Z977,Z2680,Z4042,Z977⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z2978 121),Z4136,(R (R Z1470 u30 30) u157 157)⟩,⟨(R u101 Z1895 101),Z3322,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z597,Z2409,Z3954,Z597⟩,⟨(R u7 Z1145 7),Z2776,Z4066,(R u7 Z1145 7)⟩,⟨Z1556,(R u121 Z3040 121),Z4156,Z1556⟩,⟨(R u57 Z2067 57),Z3505,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨Z141,Z2220,Z3866,Z141⟩,⟨Z790,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3985,Z790⟩,⟨Z1226,Z2859,Z4093,Z1226⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3149 121),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z342 7),(R u60 (R u36 Z2243 36) 60),Z3921,(R u7 Z342 7)⟩,⟨Z922,(R u36 Z2650 36),Z4009,Z922⟩,⟨Z1389,(R u121 Z2935 121),Z4122,Z1389⟩,⟨(R u36 Z1728 36),(R u128 Z3294 128),(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨Z525,Z2348,Z3940,Z525⟩,⟨(R u82 Z997 82),(R u37 Z2710 37),Z4046,(R u82 Z997 82)⟩,⟨(R u94 Z1534 94),(R u60 (R u57 Z3001 57) 60),Z4141,(R u94 Z1534 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3384,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R Z621 u5 5),Z2435,Z3959,(R Z621 u5 5)⟩,⟨(R u71 Z1161 71),Z2788,Z4071,(R u71 Z1161 71)⟩,⟨Z1560,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z4161,Z1560⟩,⟨(R u121 Z2100 121),Z3610,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2128,Z3666,(R u65 Z26 65)⟩,⟨(R u7 Z723 7),Z2488,Z3971,(R u7 Z723 7)⟩,⟨Z1193,Z2795,Z4077,Z1193⟩,⟨Z1584,(R u57 Z3110 57),Z1584,Z1584⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u60 Z2229 60),Z3899,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z2618 u179 179),Z3991,(R u82 (R u65 Z840 65) 82)⟩,⟨(R u57 Z1248 57),Z2908,Z4100,(R u57 Z1248 57)⟩,⟨(R u128 (R u94 Z1636 94) 128),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u128 (R u94 Z1636 94) 128),(R u128 (R u94 Z1636 94) 128)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u37 Z2278 37),Z3926,(R u74 (R u65 Z421 65) 74)⟩,⟨Z947,(R u60 (R u36 Z2661 36) 60),Z4034,Z947⟩,⟨Z1425,(R u121 Z2940 121),Z4129,Z1425⟩,⟨(R u36 Z1833 36),(R u128 Z3305 128),(R u36 Z1833 36),(R u36 Z1833 36)⟩⟩,⟨⟨Z553,Z2366,Z3946,Z553⟩,⟨Z1038,Z2758,Z4055,Z1038⟩,⟨(R u94 Z1542 94),(R u57 Z3012 57),Z4147,(R u94 Z1542 94)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3424,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u74 Z2158 74),Z3746,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z761,(R u121 Z2523 121),Z3975,Z761⟩,⟨Z1199,Z2804,Z4086,Z1199⟩,⟨Z1591,(R u121 Z3132 121),Z1591,Z1591⟩⟩,⟨⟨(R u71 Z322 71),Z2236,Z3906,(R u71 Z322 71)⟩,⟨(R u82 Z891 82),Z2643,Z3995,(R u82 Z891 82)⟩,⟨(R u121 Z1279 121),(R u57 Z2922 57),Z4115,(R u121 Z1279 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3232 u64 64) u191 191),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u74 Z479 74),Z2332,Z3930,(R u74 Z479 74)⟩,⟨Z961,(R u60 (R u36 Z2667 36) 60),Z4039,Z961⟩,⟨(R (R Z1446 u90 90) u124 124),(R u121 Z2944 121),Z4133,(R (R Z1446 u90 90) u124 124)⟩,⟨(R u101 Z1890 101),(R u128 (R Z3313 u124 124) 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z2382,Z3951,(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2768,Z4061,(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R u121 Z3037 121),Z4152,(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u36 Z2028 36),Z3469,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2217,Z3820,(R u71 (R u65 Z125 65) 71)⟩,⟨Z774,Z2553,Z3980,Z774⟩,⟨Z1213,Z2837,Z4090,Z1213⟩,⟨Z1603,(R u121 Z3142 121),Z1603,Z1603⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u60 (R u36 Z2240 36) 60),Z3914,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2647,Z4004,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4119,(R (R Z1364 u28 28) u155 155)⟩,⟨Z1712,Z3263,Z1712,Z1712⟩⟩,⟨⟨Z519,Z2342,Z3937,Z519⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2686,Z4043,(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1472 u30 30) u157 157),(R u121 Z2980 121),Z4138,(R (R Z1472 u30 30) u157 157)⟩,⟨(R u101 Z1896 101),Z3324,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z602,Z2414,Z3955,Z602⟩,⟨(R u7 Z1146 7),Z2780,Z4068,(R u7 Z1146 7)⟩,⟨Z1557,(R u121 Z3041 121),Z4157,Z1557⟩,⟨Z2086,Z3525,Z2086,Z2086⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z2221,Z3868,(R u36 Z159 36)⟩,⟨Z801,Z2588,Z3986,Z801⟩,⟨Z1227,Z2866,Z4094,Z1227⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3150 121),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z386,Z2250,Z3922,Z386⟩,⟨Z926,(R u60 Z2652 60),Z4010,Z926⟩,⟨Z1390,(R u121 Z2936 121),Z4123,Z1390⟩,⟨Z1755,(R u128 Z3298 128),Z1755,Z1755⟩⟩,⟨⟨Z529,Z2349,Z3941,Z529⟩,⟨(R u82 Z999 82),(R u101 Z2740 101),Z4048,(R u82 Z999 82)⟩,⟨(R u94 Z1535 94),(R u60 (R u57 Z3002 57) 60),Z4142,(R u94 Z1535 94)⟩,⟨(R u37 Z1910 37),Z3385,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z652,Z2448,Z3960,Z652⟩,⟨Z1182,Z2790,Z4072,Z1182⟩,⟨Z1566,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4163,Z1566⟩,⟨(R u121 Z2102 121),Z3612,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2403052 ok2403052)
