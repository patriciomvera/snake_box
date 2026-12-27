import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 138554572243056) (lf 56627600613411) (lf 56627600613411)) (lf 13758931085) (lf 62129722712165)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 9445818464107209818288)) (node (node (lf 7895918115861830975622) (lf 13087637548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550758555) (lf 105181121517887267174711324) (lf 3482023)) (node (node (lf 53328528793625) (lf 123158187999296) (lf 53328528793625) (lf 53328528793625)) (lf 112713432342661) (lf 13134568226422340206628) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (lf 57727112224777) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 53332287332425) (lf 16712016089)) (node (node (lf 10805780631) (lf 13087703092) (lf 10805780631) (lf 10805780631)) (lf 3557138461) (lf 139103053652125) (lf 3227927)) (node (node (lf 106113677893777) (lf 2031811) (lf 106113677893777) (lf 106113677893777)) (lf 98531217821735768159698950) (lf 130857454854342) (lf 3260747))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 7584211051)) (node (node (lf 46730922074117) (lf 10469629980) (lf 46730922074117) (lf 46730922074117)) (lf 3557187621) (lf 136903762026697) (lf 7986864191)) (node (node (lf 86322065875085) (lf 13423263816) (lf 86322065875085) (lf 86322065875085)) (lf 105015911309487) (lf 53332690051105) (lf 3195173)) (node (node (lf 55528088969251) (lf 15302516836) (lf 55528088969251) (lf 55528088969251)) (lf 8560262142083443769540) (lf 13282160193960349040712) (lf 3424599))) (node (node (node (lf 7379454317793297612932) (lf 12483354682) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228259887) (lf 12544200349672429731908) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 13087604776) (lf 117110136283269) (lf 117110136283269)) (lf 12953493673) (lf 14832853147) (lf 141303419248833)) (node (node (lf 2080595991) (lf 13893058618) (lf 2080595991) (lf 2080595991)) (lf 680003) (lf 9445746397716005126304) (lf 3277107)) (node (node (lf 125906229436579) (lf 131955757547606) (lf 125906229436579) (lf 125906229436579)) (lf 1925339) (lf 136905372803273) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 127005338427555) (lf 8707854109071898083468) (lf 62129722662989)) (node (node (lf 3288473609) (lf 2031751) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 999917878962077846) (lf 974931)) (node (node (lf 18143619768341) (lf 116559775957036) (lf 18143619768341) (lf 18143619768341)) (lf 4362559517) (lf 139103053766869) (lf 3547567)) (node (node (lf 53330676293661) (lf 16644571200) (lf 53330676293661) (lf 53330676293661)) (lf 125908377247941) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 62127843385361) (lf 132507057823949)) (node (node (lf 3422740499) (lf 131951596797976) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 123709622509781) (lf 2072763)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 6510338139) (lf 3424537)) (node (node (lf 8265006124671624741008) (lf 117661166649416) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8486466157489704943750) (lf 130857387475110) (lf 3211601))) (node (node (node (lf 1122313) (lf 10200743943) (lf 1122313) (lf 1122313)) (lf 97318390292621) (lf 5839167571) (lf 7584210991)) (node (node (lf 83418980840616371454885892) (lf 123155772080156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148048020) (lf 136904298930329) (lf 210014640652350)) (node (node (lf 121506840682645) (lf 14362787926) (lf 121506840682645) (lf 121506840682645)) (lf 4362592289) (lf 12986944728738600517664) (lf 3326247)) (node (node (lf 29139809902597) (lf 16912449615) (lf 29139809902597) (lf 29139809902597)) (lf 8560262142083443769480) (lf 128108608659625) (lf 3391835))) (node (node (node (lf 95118293049477) (lf 1597575) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 12544200349672429617172) (lf 62129722499121)) (node (node (lf 7822230220957885309060) (lf 116559507521576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711590041) (lf 1810525) (lf 1157561459784024256)) (node (node (lf 10805829787) (lf 125356808634426) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 7181475939) (lf 3473717)) (node (node (lf 99517145063557) (lf 126458870415456) (lf 99517145063557) (lf 99517145063557)) (lf 6241787981) (lf 9150666052578913616040) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 909391) (lf 68726792429645)) (node (node (lf 82209907429036952849055752) (lf 98966247473176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446953) (lf 122060220711062) (lf 679987)) (node (node (lf 48929945329673) (lf 126455380754476) (lf 48929945329673) (lf 48929945329673)) (lf 8389091381) (lf 139103322218709) (lf 3211535)) (node (node (lf 53330676293649) (lf 14228676692) (lf 53330676293649) (lf 53330676293649)) (lf 7822338331541218279556) (lf 129757741613220) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 10994520702001000833058) (lf 123709085556937) (lf 132507057627309)) (node (node (lf 84672462880915) (lf 94568469331996) (lf 84672462880915) (lf 84672462880915)) (lf 7084346957107568115856) (lf 123709622509769) (lf 2072701)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (lf 4228341807) (lf 6376087639) (lf 3195163)) (node (node (lf 6644129827) (lf 131954818023496) (lf 6644129827) (lf 6644129827)) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 11274616839) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577765) (lf 1744981) (lf 7449927727)) (node (node (lf 117108525670547) (lf 16644276252) (lf 117108525670547) (lf 117108525670547)) (lf 12282405033) (lf 9150593986187843141784) (lf 141304224751841)) (node (node (lf 990879889489084564) (lf 16107618416) (lf 990879889489084564) (lf 990879889489084564)) (lf 17248559295) (lf 141302345490653) (lf 3457321)) (node (node (lf 55528894275589) (lf 125358553464916) (lf 55528894275589) (lf 55528894275589)) (lf 876635) (lf 136904835915977) (lf 3318163))) (node (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 11879702695) (lf 120960776315028) (lf 13577312605488242360368)) (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 1116992775226982552) (lf 53332555767885) (lf 3227907)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 46734143692805) (lf 1876069) (lf 3195197)) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 7315628109) (lf 7449960547) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 1958095) (lf 110016824868412175078228012)) (node (node (lf 10805715081) (lf 10201096216) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 48934106603545) (lf 7986798679)) (node (node (lf 10330573011789929414664) (lf 12215287860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8389140533) (lf 139103322218653) (lf 3326223)) (node (node (lf 123705863954589) (lf 15302418532) (lf 123705863954589) (lf 123705863954589)) (lf 1630279) (lf 108203214782563847118798886) (lf 3539273))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 132505178579089) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 136903762043033) (lf 17249050845)) (node (node (lf 1286173) (lf 12483739706) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 123710025162911) (lf 3211553)) (node (node (lf 11476983971) (lf 14228774996) (lf 11476983971) (lf 11476983971)) (lf 114912455614661) (lf 62129454227529) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 12080701492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062944631225090188) (lf 46734814781461) (lf 1080995317913796814)) (node (node (lf 117108525703317) (lf 12215189544) (lf 117108525703317) (lf 117108525703317)) (lf 12953510041) (lf 6241869907) (lf 141304224555201)) (node (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (lf 1153027620231053472) (lf 141302345441441) (lf 3244331)) (node (node (lf 99517145063587) (lf 138552693194836) (lf 99517145063587) (lf 99517145063587)) (lf 1794253) (lf 132506789388457) (lf 3440993))) (node (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 1761367) (lf 141303419314385)) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (lf 11584834533905444192282) (lf 53332555702301) (lf 3293443)) (node (node (lf 14966841503) (lf 12885549120) (lf 14966841503) (lf 14966841503)) (lf 97926090784102505085681668) (lf 59930430971973) (lf 3375425)) (node (node (lf 8412526040113757855906) (lf 131956831289446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15906513101) (lf 1941739) (lf 3211625))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 16913465468) (lf 56628003282983) (lf 56628003282983)) (lf 15906611405) (lf 68727060930667)) (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 103367511432038939215052822) (lf 9445818464106941382832)) (node (node (lf 7896026202252887867526) (lf 109962706092076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104466155389082) (lf 123709890978005) (lf 3490053)) (node (node (lf 53330676293663) (lf 125357211287616) (lf 53330676293663) (lf 53330676293663)) (lf 125908377215173) (lf 13134550210374361710628) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (lf 57727649128457) (lf 53331750395921) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 117657945423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 53332287332377) (lf 140754200363224)) (node (node (lf 10805780629) (lf 109963242962996) (lf 10805780629) (lf 10805780629)) (lf 8389042221) (lf 9298167940976811344076) (lf 3277079)) (node (node (lf 123705863938193) (lf 16912449603) (lf 123705863938193) (lf 123705863938193)) (lf 127008023060679) (lf 130857454854310) (lf 3293515))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 8265082710607389065360) (lf 62129856929839)) (node (node (lf 46732801155093) (lf 13892812828) (lf 46732801155093) (lf 46732801155093)) (lf 3557072917) (lf 119311307448473) (lf 7986733119)) (node (node (lf 121506572230805) (lf 1491023) (lf 121506572230805) (lf 121506572230805)) (lf 105015911309471) (lf 53332689952801) (lf 3211559)) (node (node (lf 55528894275619) (lf 16107823216) (lf 55528894275619) (lf 55528894275619)) (lf 7969930299079227113608) (lf 132506789404901) (lf 3490135))) (node (node (node (lf 1155085) (lf 12885426183) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 12544200349672429731860) (lf 62129856946225)) (node (node (lf 6641530511650192507012) (lf 109962437656616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953493657) (lf 1827035) (lf 1157563659344281824)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 811075) (lf 9445746397715736690848) (lf 3375413)) (node (node (lf 99517413531813) (lf 16644751446) (lf 99517413531813) (lf 99517413531813)) (lf 1053962173398220994) (lf 136905372803241) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 663631) (lf 62129722662957)) (node (node (lf 5435957257) (lf 16912449543) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 122060287959190) (lf 974899)) (node (node (lf 13745439023113) (lf 117659287601196) (lf 13745439023113) (lf 13745439023113)) (lf 8389140539) (lf 121510733455517) (lf 3178761)) (node (node (lf 35736342700049) (lf 138551351017536) (lf 35736342700049) (lf 35736342700049)) (lf 117111747289221) (lf 129757943210180) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 62128917192721) (lf 132507057823917)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 119311441764553) (lf 1925307)) (node (node (lf 10404224882845128286226) (lf 117659824472116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362592315) (lf 6510338135) (lf 3473689)) (node (node (lf 8265006124671490523280) (lf 123158724870216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1646665) (lf 1908841) (lf 3244369))) (node (node (node (lf 22541666164741) (lf 10201653272) (lf 22541666164741) (lf 22541666164741)) (lf 130304007577771) (lf 6107603027) (lf 7449960551)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 12282290327) (lf 136903761928345) (lf 210014640521278)) (node (node (lf 121506840682637) (lf 15033876576) (lf 121506840682637) (lf 121506840682637)) (lf 1441187619047604256) (lf 12986944728738332016672) (lf 3375401)) (node (node (lf 55528894308389) (lf 16913129596) (lf 55528894308389) (lf 55528894308389)) (lf 8560262142083443753096) (lf 136905372803303) (lf 3178845))) (node (node (node (lf 112711552966797) (lf 13422362631) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 121510599237829) (lf 13577312605488510992464)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 16711688361) (lf 53332555817045) (lf 3162371)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (lf 46734412161093) (lf 6778806307) (lf 3506485)) (node (node (lf 125906229469349) (lf 131956428636256) (lf 125906229469349) (lf 125906229469349)) (lf 7315529805) (lf 1925227) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 1712335) (lf 68726792429613)) (node (node (lf 9731940489) (lf 12215058456) (lf 9731940489) (lf 9731940489)) (lf 62125695639569) (lf 1777753) (lf 1666396739890462770)) (node (node (lf 48930482233353) (lf 131952938975276) (lf 48930482233353) (lf 48930482233353)) (lf 8389091373) (lf 123709890928797) (lf 3244303)) (node (node (lf 87045020344130017658339344) (lf 14362001475) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8412634141899923931268) (lf 1062977070777794724) (lf 3424585))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609451) (lf 132505178579145) (lf 139104127590605)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 8855301943827497287824) (lf 136904298930391) (lf 8389501021)) (node (node (lf 102814874558611) (lf 131953475846196) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 6376054815) (lf 3277083)) (node (node (lf 87650737709102135901454371) (lf 16644636744) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 99135754527523827993837576) (lf 62129454243913) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 11275395112) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 51133264076883) (lf 110620845065368920025317422)) (node (node (lf 117110136283283) (lf 138548935098396) (lf 117110136283283) (lf 117110136283283)) (lf 12282405017) (lf 9150593986187708924056) (lf 141304224751809)) (node (node (lf 990879889489084556) (lf 2031798) (lf 990879889489084556) (lf 990879889489084556)) (lf 17248559281) (lf 141302345490593) (lf 3506473)) (node (node (lf 88255274378863047984037892) (lf 126458065109076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12175328519692063703106) (lf 136904835915945) (lf 3342687))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 12819243183) (lf 118761551593620) (lf 13577312604388730732592)) (node (node (lf 10256777031044682629126) (lf 131952670539816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1116998272919339160) (lf 68725987057749) (lf 3252619)) (node (node (lf 12819095707) (lf 12885450816) (lf 12819095707) (lf 12819095707)) (lf 55530236715013) (lf 59930162520133) (lf 3277117)) (node (node (lf 125905692565637) (lf 131956697071716) (lf 125905692565637) (lf 125905692565637)) (lf 7315496973) (lf 7449960491) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 57727112241189) (lf 1712209) (lf 132507057873125)) (node (node (lf 11879456905) (lf 13087473688) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 53332287348809) (lf 141303956185305)) (node (node (lf 10330573015638421454856) (lf 102266661453876) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4362444829) (lf 139103053717709) (lf 3490065)) (node (node (lf 88521223381137) (lf 15436636262) (lf 88521223381137) (lf 88521223381137)) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3162443))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 29139004497941) (lf 10469531676) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 123709622493385) (lf 16980484317)) (node (node (lf 88521223397525) (lf 12886392896) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405471) (lf 1008928926708908190) (lf 3359011)) (node (node (lf 93469629776035) (lf 14362001487) (lf 93469629776035) (lf 93469629776035)) (lf 119310502125765) (lf 62129454227497) (lf 3539285))) (node (node (node (lf 110511187370117) (lf 1490951) (lf 110511187370117) (lf 110511187370117)) (lf 1062946280693858444) (lf 51133264076869) (lf 1080995317913600174)) (node (node (lf 99516339626117) (lf 102265856147496) (lf 99516339626117) (lf 99516339626117)) (lf 16711688375) (lf 12765570287955625000986) (lf 141303956250849)) (node (node (lf 2214846487) (lf 13087752250) (lf 2214846487) (lf 2214846487)) (lf 1597507) (lf 9445746397716005191888) (lf 3457327)) (node (node (lf 125905424130211) (lf 123159664394326) (lf 125905424130211) (lf 125905424130211)) (lf 1925325) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 47834326425623) (lf 9445818464107210014928)) (node (node (lf 118209782145171) (lf 12215222316) (lf 118209782145171) (lf 118209782145171)) (lf 105015911211163) (lf 68725987057693) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 13893107776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 97926681079912863791333380) (lf 59930430971941) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 16644882534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14027432077) (lf 1958123) (lf 3228009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 14832738445) (lf 68726792478821)) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (lf 35737416622121) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 7896026205551422750854) (lf 11543371820) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362559541) (lf 139103322218715) (lf 3514795)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 117111478853765) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920688686960707141640) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 48933972287513) (lf 2072811)) (node (node (lf 10268876937) (lf 12080242740) (lf 10268876937) (lf 10268876937)) (lf 8389042205) (lf 1826911) (lf 3375385)) (node (node (lf 123708011454621) (lf 16913031292) (lf 123708011454621) (lf 123708011454621)) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 8855378520966094717072) (lf 7584211047)) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 136903762026649) (lf 7449862207)) (node (node (lf 121506572230797) (lf 1695926) (lf 121506572230797) (lf 121506572230797)) (lf 1581121) (lf 12986944728738600517712) (lf 3227943)) (node (node (lf 29140078370853) (lf 2031695) (lf 29140078370853) (lf 29140078370853)) (lf 8560226109437932765320) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 95117487743109) (lf 12886007872) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 12544182333624451366932) (lf 62129856913489)) (node (node (lf 7822230220957885309074) (lf 11274936360) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16711688373) (lf 14967070875) (lf 1157563659344150720)) (node (node (lf 6375596055) (lf 117660227125306) (lf 6375596055) (lf 6375596055)) (lf 1614019) (lf 9445746396616225063072) (lf 3391797)) (node (node (lf 95119098552453) (lf 138552827412566) (lf 95119098552453) (lf 95119098552453)) (lf 1679437) (lf 136904835670185) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 647239) (lf 68727060930637)) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 118761685827734) (lf 811091)) (node (node (lf 18143619768329) (lf 123156845821996) (lf 18143619768329) (lf 18143619768329)) (lf 3959857197) (lf 139103053766813) (lf 3326217)) (node (node (lf 53328528744465) (lf 13423370312) (lf 53328528744465) (lf 53328528744465)) (lf 125907840311429) (lf 129757943210148) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331913224) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 136903762043093) (lf 1794235)) (node (node (lf 10404368998033204142098) (lf 123157382692916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592303) (lf 53332690001951) (lf 3490073)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 40136939708425) (lf 62129454243941) (lf 3260753))) (node (node (node (lf 40133852209157) (lf 10469212167) (lf 40133852209157) (lf 40133852209157)) (lf 95119232770189) (lf 5704933395) (lf 61030076833839)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 104465886920854) (lf 8265118743802991411352) (lf 210014103650366)) (node (node (lf 121506572181645) (lf 15302312036) (lf 121506572181645) (lf 121506572181645)) (lf 12953575601) (lf 12986944727638820388896) (lf 3408169)) (node (node (lf 55528088969221) (lf 117661971955796) (lf 55528088969221) (lf 55528088969221)) (lf 630851) (lf 132506789404873) (lf 3195229))) (node (node (node (lf 139271) (lf 13422878792) (lf 139271) (lf 139271)) (lf 91277957943850287122169894) (lf 119311307415701) (lf 13577312605488510992432)) (node (node (lf 17044108140563) (lf 123156577386536) (lf 17044108140563) (lf 17044108140563)) (lf 16711688345) (lf 68725987057755) (lf 3187075)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 55530505183301) (lf 7181492323) (lf 3522869)) (node (node (lf 125905424130181) (lf 16644833376) (lf 125905424130181) (lf 125905424130181)) (lf 6241755205) (lf 7449976939) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 8486322024707362447494) (lf 1695943) (lf 110016382146554406048989228)) (node (node (lf 10805715085) (lf 102264782405656) (lf 10805715085) (lf 10805715085)) (lf 62126769446929) (lf 53332287348821) (lf 974951)) (node (node (lf 10330320810210796666888) (lf 16644407340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362510381) (lf 139103322218701) (lf 3260687)) (node (node (lf 87046201075363972919820304) (lf 14362894422) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8412670170696942895236) (lf 1892455) (lf 3457353))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (lf 96218878664867) (lf 132506252353741) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 12215091228) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 136903762043081) (lf 208915598770268)) (node (node (lf 120409073885339) (lf 16644472884) (lf 120409073885339) (lf 120409073885339)) (lf 11732417495893935505438) (lf 105784551419033653416149022) (lf 3326235)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 11543830572) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907620) (lf 51132995625029) (lf 132507192090855)) (node (node (lf 86321931657349) (lf 94569274638376) (lf 86321931657349) (lf 86321931657349)) (lf 16711606453) (lf 1794139) (lf 141304224686305)) (node (node (lf 990878240020267148) (lf 16912924796) (lf 990878240020267148) (lf 990878240020267148)) (lf 17248559265) (lf 141302345474257) (lf 3522857)) (node (node (lf 88255274414894044026257412) (lf 131955623329876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1695949) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 253959) (lf 14362001415) (lf 253959) (lf 253959)) (lf 16040468655) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 118209782161559) (lf 16644374568) (lf 118209782161559) (lf 118209782161559)) (lf 1116998272785121432) (lf 53332555767837) (lf 3260675)) (node (node (lf 14966579355) (lf 13087801408) (lf 14966579355) (lf 14966579355)) (lf 55531042086981) (lf 59930162520101) (lf 3277119)) (node (node (lf 125906229436549) (lf 16644866148) (lf 125906229436549) (lf 125906229436549)) (lf 14027432133) (lf 13355938164705535475754) (lf 3457383)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 14026940553) (lf 109961363914776) (lf 14026940553) (lf 14026940553)) (lf 132503030849709) (lf 53332287348761) (lf 17249018089)) (node (node (lf 10330573015638421438472) (lf 105565196386356) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 8389140525) (lf 121510330736797) (lf 3227925)) (node (node (lf 106113677893785) (lf 16107724912) (lf 106113677893785) (lf 106113677893785)) (lf 98530627489893313900199942) (lf 108203214782563847118569510) (lf 3195211))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 132505178546321) (lf 1957999)) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (lf 11289668610479358230546) (lf 136904298930389) (lf 140754468831452)) (node (node (lf 88521223397517) (lf 1491011) (lf 88521223397517) (lf 88521223397517)) (lf 106115691372719) (lf 1843297) (lf 3522851)) (node (node (lf 1351717) (lf 15033172047) (lf 1351717) (lf 1351717)) (lf 119311039013063) (lf 57731139051561) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 1491079) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 51133264076821) (lf 1076488969238724782)) (node (node (lf 117108525670533) (lf 105564391079976) (lf 117108525670533) (lf 117108525670533)) (lf 16711606441) (lf 14967087323) (lf 141303956250817)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 565315) (lf 8302034753247350751392) (lf 3309873)) (node (node (lf 99517413499043) (lf 125358687682646) (lf 99517413499043) (lf 99517413499043)) (lf 1794243) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 103367511432038939215151174) (lf 9445818464107210014896)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (lf 12819325099) (lf 68725718556749) (lf 3350935)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 117111747322053) (lf 59930162274341) (lf 3440961)) (node (node (lf 8412526040113757855876) (lf 138553901154406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14832738501) (lf 16040943787) (lf 3359083))))) (node (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 127004935774371) (lf 15906480269) (lf 68727060930661)) (node (node (lf 2214731785) (lf 2031623) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 122060287959238) (lf 974947)) (node (node (lf 1253401) (lf 13892943916) (lf 1253401) (lf 1253401)) (lf 4362559533) (lf 123709890977949) (lf 3522821)) (node (node (lf 53328528777241) (lf 131954281152576) (lf 53328528777241) (lf 53328528777241)) (lf 125907571875973) (lf 13134568226422339960868) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 53332287234073) (lf 2072795)) (node (node (lf 7969714099905612644488) (lf 13893009460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11658900732827557789724) (lf 53332690034775) (lf 3408153)) (node (node (lf 8265006124671624773784) (lf 116561655005256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8486430125394151096454) (lf 127558852591782) (lf 3178833))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 97318390292645) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 46732801122309) (lf 117658213859356) (lf 46732801122309) (lf 46732801122309)) (lf 12148056213) (lf 136904298930377) (lf 210014640652382)) (node (node (lf 88521223348365) (lf 14228570196) (lf 88521223348365) (lf 88521223348365)) (lf 4362592305) (lf 106389051217826615441096736) (lf 3309863)) (node (node (lf 55528357437477) (lf 2031823) (lf 55528357437477) (lf 55528357437477)) (lf 8560262138234951729288) (lf 128108608659657) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 1105987) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 12544200348022960848916) (lf 62129856716849)) (node (node (lf 7822230218758660702340) (lf 13892911144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711590057) (lf 1794203) (lf 1157563658807279808)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 1630403) (lf 6913040483) (lf 3424565)) (node (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 5436448837) (lf 9150666052579047833768) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 778319) (lf 68727060930605)) (node (node (lf 5436219409) (lf 92369177608216) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 999917878962077846) (lf 811059)) (node (node (lf 18143619751945) (lf 125355869110316) (lf 18143619751945) (lf 18143619751945)) (lf 3959857181) (lf 123709890928845) (lf 3162383)) (node (node (lf 53330676293657) (lf 14227767363) (lf 53330676293657) (lf 53330676293657)) (lf 125908377182341) (lf 127558718357668) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 15637749925) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 10403111059) (lf 92369446043676) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 119311441764505) (lf 138554170359994)) (node (node (lf 87421711769747) (lf 125356405981236) (lf 87421711769747) (lf 87421711769747)) (lf 4362592287) (lf 6510338079) (lf 3522841)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 44535120437257) (lf 57731273498697) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 10470088732) (lf 40134925950981) (lf 40134925950981)) (lf 97318390243469) (lf 6107619411) (lf 7449960495)) (node (node (lf 99516339626131) (lf 131951865233436) (lf 99516339626131) (lf 99516339626131)) (lf 12953510069) (lf 9150593986187843240088) (lf 141304224751857)) (node (node (lf 720662262378037388) (lf 15436529766) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953575585) (lf 123710025212113) (lf 3424553)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 876621) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 253969) (lf 1695879) (lf 253969) (lf 253969)) (lf 11879702699) (lf 120960776315076) (lf 13577312605488510795824)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 864791196094234776) (lf 68725718605909) (lf 3195139)) (node (node (lf 14966595743) (lf 16644522042) (lf 14966595743) (lf 14966595743)) (lf 55531042054213) (lf 6913024035) (lf 3359035)) (node (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (lf 7315497029) (lf 7315742763) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 1827023) (lf 110016824881924623630434348)) (node (node (lf 14026940557) (lf 105563317338136) (lf 14026940557) (lf 14026940557)) (lf 91882494649641645491191824) (lf 48934106603593) (lf 974935)) (node (node (lf 10330573015638421454868) (lf 138550008840236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4362510365) (lf 123709890863261) (lf 3293455)) (node (node (lf 106113677910173) (lf 15033983072) (lf 106113677910173) (lf 106113677910173)) (lf 8412670172895966150788) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 123709085556881) (lf 130307497500845)) (node (node (lf 46730922074131) (lf 102265050841116) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 119311441666201) (lf 17249050861)) (node (node (lf 981886983952621714) (lf 138550545711156) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405495) (lf 123710025195735) (lf 3178785)) (node (node (lf 11476967587) (lf 14227767375) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 12080021511) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907596) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 12953510057) (lf 6376104027) (lf 141304224686273)) (node (node (lf 990879889489035404) (lf 105565599039546) (lf 990879889489035404) (lf 990879889489035404)) (lf 141300197630113) (lf 123709622460577) (lf 3195179)) (node (node (lf 95119098552483) (lf 16644735060) (lf 95119098552483) (lf 95119098552483)) (lf 1679555) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 385055) (lf 14362402902) (lf 385055) (lf 385055)) (lf 11745452199) (lf 990910679573102740) (lf 141303419363505)) (node (node (lf 100615985488019) (lf 138549740404776) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 68725987057741) (lf 3285391)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 55531042021381) (lf 55531981545509) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14832771277) (lf 16040960235) (lf 3539303)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 11879587985) (lf 13892780056) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 48934106505241) (lf 17249018073)) (node (node (lf 10268893333) (lf 12080144436) (lf 10268893333) (lf 10268893333)) (lf 8389140509) (lf 139103053717661) (lf 3211543)) (node (node (lf 123705863938201) (lf 2031683) (lf 123705863938201) (lf 123705863938201)) (lf 98531217785703672605851654) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 132506252353681) (lf 62129856929895)) (node (node (lf 29138736029701) (lf 109961632350236) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 123709622493337) (lf 7986864223)) (node (node (lf 121506840682651) (lf 1597622) (lf 121506840682651) (lf 121506840682651)) (lf 106115691372703) (lf 53332690051153) (lf 3178789)) (node (node (lf 29139809902627) (lf 15301640271) (lf 29139809902627) (lf 29139809902627)) (lf 128107668971721) (lf 62129453998121) (lf 3408215))) (node (node (node (lf 6198790635083801870468) (lf 12482723847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 51132995510293) (lf 1974385)) (node (node (lf 117110136348821) (lf 11274838056) (lf 117110136348821) (lf 117110136348821)) (lf 16711606425) (lf 1810651) (lf 141303956119745)) (node (node (lf 6375612447) (lf 12482895930) (lf 6375612447) (lf 6375612447)) (lf 581699) (lf 9445746397716005191840) (lf 3326257)) (node (node (lf 125905692565667) (lf 126458199326806) (lf 125905692565667) (lf 125905692565667)) (lf 1925315) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 103367511432038939215151126) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3449251)) (node (node (lf 35736342749209) (lf 117660629778496) (lf 35736342749209) (lf 35736342749209)) (lf 125907840344261) (lf 13134568226422340206660) (lf 3473729)) (node (node (lf 1368103) (lf 16644964464) (lf 1368103) (lf 1368103)) (lf 15906480325) (lf 1941613) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe961b383a48cbb106432e4213808a084a1d3c367074d040e021810280c301040304abb882e2aea523c043148d2e4632285670b312e3e1d185a0971b1c8c38ac71500f12af60028abd0e3d2e2e364866d050e1b1c336816705262b2e56583348ddf1bbc0024b89824a028a37ec3d30dfa1d223b7c83d0edd05b604f816c970f054c0568156970b1a3c162481f907a207a5c1c2ab053a02025c0c36908c11e761e986530f3a20ac4034b7f8a4a121a5bec403080a095a5bdc3f708061a025bcc1cb13e52dde1b48b758c56164a5b9c5330a6229725b8c6c90d6a18f42ff868096df1164230473780f21c3c41487368e8320ac3a0448f8746123a565cacb00f11c56405871496db1ad40de85ff04b52dae2ff86b494570aa40d08a2a96c7259c2958964945710f45154b5796ae2d8a1cbc365072d2da61d1848696cf0b143a8822688b31a3422c858296cb11242314b638d061a1420185f707c52d8631e86c896bf13742434b5d87fa0fdc1e04b5b8c7a29025acc33f067a02025abc36506ce0f025aac41908261a0a240c44909012d4e2eb858a96a303ac292848a969f112456e4b4d83ae08e41294b4b847206ea5a4c44f0a4e11f25a3c8330d691f06033819b02ad1bae41486eb00091e2641287888f6720c41b487b308c11bfe2a486ff0f812d16259848a96871fbc3a547a58f4a0f4a5a0c1cb0b7608b259fc22503fe0b3259ec42707692cee3ec854c967315b42b78a0e966f13cc2314b358f660ecc418879095eb0dbc57a4b3380ae10941db4a71858a1a44231475194e21d42598c1ff04552cbe2ee858e965b068419d4b2b854e0a6c0404b298fd215fa593c1870a9929e635a87e994f21fa2570c4a716051cbe2538ae08e53209c39447098e121cba388c71100f12c96506879096470e6c590c5670b2d2c7e0ba8136963b17443514b1b80d60962380c7010ea12c6603c87a710521c3a58bc187017a13d42a684630cd21a342c04b1580fa288a589c3f907ee1af23a7c8270e9d2c460f882c8961f10042c84b0d8b861632585c0bd15c12c26529854c943b08b41a58a1d0e9d2c1e212818f076e0d2c582ca1d0f252c0e212854c8f3f1e7c1e94a6b94d62baa580c18f15ff0a4402b822d15fb047457dc75110321caa51aca350f652be62c38af78fca1d3257ac5670afd2bce1b785b90b0d2bc6251818f022d2b3e0578ace95df031427a8aea95db160c346846495d712841b7846895c3061c5704ae986d211a2573c4c715cb176c3514ae3894a2b8602b811c95bf1b4c35e4add8186119256dc37f0b152b66156868495af18cc2c647a18712164237bc3d30dee1e8256ac06b04b52b4e1be84ab08dd2b4613b81b904812b3e0b881368e5b1f7c3964acd943a1ca2549c5bf084a0ed23dec3a30b8e169a0d5c1ab07fa2a4a0fec83d0f7907e60fc800b03f92b2e38a880b0ee92b2604f8080958f0e0c2e3858e83db07b41c7858e958b19542d0479b8a6e121a157c37d08dd0a7e157829f01011bb6376879b07a52b0e07a8a7a9583191429586cc957f159c2c04abd90561bba548c295085619ca0d5c6bd0c3a18b454841a7834e01ec0d540898112021c1a54abb82ea139429d4ab9889211fa55bc68b0d952ad649a81cb13e92ace41987b5904e1ed2558c3830b152abe22584ef08cd2ab6322866a95570e8c2484aa9826602c2553c79d07a52a964f7831d12192a8e49c830d11f52a8635486e2953f147c23846fd8dfa1e9254ec6450ce10cee19c833a953714ac3654a998532020254bc5e10d452a56218856495271a94548c6a707c52a3e18a830511f92a36525882c951713cc2a64a898b462612543ca3308c92a1618c88ac95070c5418c8916950319142cc4a7f83e218d42c64a7d8bfe19fa53dc3a3091929e640c883494ef0e0c2c74a758eda0b12539c01906ca0d9c1e34a19858a28642c1433b86760202139c7e910321eda0b6c27302da0202538c7010ed11f9641887e48dff1bfc3ec4a6f88921192536c3a30b4d1cc6415873094d71534528ca510f650a8653582a1054a261a535c8ff055a244a534ca0d0ef51d5e41587569323264400c47e7904e1f9a4adc95b10c20062533c5dd1365299648e89370da624d2531c5c50d4529863638a5f94961f5252ec07907a61c44415879c94b70b544a04a598a2611c252bc5d50d4529561ff86bc94a71e043eec7df0fb920be4178a5190621f5a527ca21102528fe33686c7146f292c408483b946e20ea3c1c783147e1b2a3f9c8270fe529363f18a4b907a20ea524c7f3104e2102523c171015e03fa522c6450cd9290e2958548948314943634a3f8e12211a51ec8411477209c3e04a39831e0d2a51bc83d0ef11db6384876c8ecb1d9451ac8310e4d28ce382876a903f207c3494a31837a1632385c07900b21c3c414870a945f037c1644a2d8f1e1c6603c86fd0e3113ee27d85489457019c0514a298baa1ee2513c62b03e21632512c2830d091ee6315858c8e0b1c143dc4a2384b6095c0db8240944320c44174a1f8fc61fbe41e87ee943b209c3be46f3800a01e4377882b0e211bc600286f30de1286e2c08a198ed2285e40c87e8942b1c243c14a1390621eca508c0b30591283e00283d30de220943cf47678dfe1d9a506c8310ec9282e17d82569413068c0cc8080940f06941ac43df87be0062502c38308dd) (q (ReplayFast.packedGroup 6 0x1e0e5ef8291154e2fbc16a878297e717142c647838da224b4495832b0d2e14ac3c18bf297df2fbc16a829112621a54322832b0d9220ec5f94bef85221b445f58bf5162e2fbc5fec5d117f52c5e3c087dd0efa1e4c3948b1697f712d45fcc3a317ef169c165848c97eb0cac5f9c6d10696063c5f54bf1896a1ef41658a7a97df0b544914beb85aa24b2553c2910da2252c0c7832b06961de43be878114961ca43c987dd17a62a9c4a7894117d62fb654d894897d7174436783a317d31a945f3c5a10b4e2f9613e865a97c7089c0ff85a697c30e8c3de85a104fa196c10785f7036a16325efc89511262f7c5ec4a3d8d8e28f423e4bdf860a0b6c44b4bdd86de160a5edc4eb09e21e925ecc89305aa2242522c7e5102629125ebc73b0eb619cc33885ff0c7a162c2d08bd586d20e641d84a9b8d2e2a6a5e9c6950c8a1b225e8c7030f1a0e7a5e7c79310292f360ff8228979712d45724bc98c56175433e4bc795261e4c420495b801a256a5e2c5d10b452f0e4e386bd0c3a18b4353893e978318bc35e493f801a24fa4cec9c713392efe2ff86bc977b271c48a899d96aa26725ddc5290a5e29725dcc051031a04725dbc0570b7e08b25dac5ab0b7e16841d189b29767271c1648ad5002e2e724c6c9b916aa26325d8c907122618b457fc00d15fd2ebe00a87cc975b11342314b25858a2c941db4bab924e1af430e862d0d4e2ea600b8015001a1ff25d3c017002a00343ff4ba5874617442d04ba38eaa1e625d0c017002a1ff25cfc6a70d7a18e4312897b16aa005c4114b9d81b6033c4024b9b89661a8a4cbc961132d2e6615f82ee972f17445cac4b50d452c1e02b82910b7e2c1a5c9c73b0e55265e5aa899696af108452e4b558d7a1a94353863900192ce63c987dd154d2c5e0c78aa695ff005400b8776954f128c02b85bf084a2b8c1db845f0a99284602b85bf05222bcc57b822c934b06f450849a194961b2245ec18709ea128c45e8652933b1af435286a70c7224fa4cdc017002a202a4ccc3a30785265e35e86a50d4e18e44adc017002a256a4cac05715251f4600b80150fa1264602b84a71525263635e86a50d4e18e43fdc0170ff525d6172893a927f005c00a880492431b4c368898092030dc423448e1817a1b4c36886cf12ee26044c384f5030e1cbc45ec4250e522cea44dc6730e9e2052442c40d145a0e8243cc87911620c1c45b48818b8a21f62c7858d07fe017a43cc309063623f243bc6cf10e7172c351410582e202bc082486f80ce094a436c60314b921a638c87d290cf1aac00b485589be1474429c6ab0029213e15b82b90de1212e4258b7d04ae100423a484b88060ffc23a434382620d0c181483d85360a9c41448318ad2207a415c8ef0c0e23ca414c33b010204c418147fb802a1fea39fc36508e9074e37586f10e7e1e7c30881d2904f095c129861f0c56005c00681fa904b25ec11d800d12f608e411d8823802a1ffa410c4a715fd00664428018903321e440c4817911a205a405c84b1015201644488049003217440047ff90ca1ffa3fec8590ff91fee43989908feb21dc3fd47df91021fd23e8c84f0fbd1f3643e87d08f93214c3e6477790aa1f2220ac86d0eed0f8e43783e286cf011c1b3435b90ce0d6a1d4c41507510e9620a83a4874f10541d343a1881a0e821cfc40d073d0e76206839c87430d7c1d0439f86be0e7a1cec35f07390f8e43483e2802f005c1f1400d801a0f8a00ac01507c500664ce80189033265c00c4817934a0062405c89b003120164d08018900324fc00c47ff92ea00623fec92100311fee4ca80188feb266c00c47df917a00623e8c99900311f3647080188f93240400c4777931a00621eec3dd00310d9e1b3801886b70d6c00c43d787ae00621b2c36500311bee3bb86fa8ebf1ddc3af47498eee1d2239ac7770e691c363bb870c87a71f441e940798fa201e2002c7d100091bd640586f48f5b202c3d647c7904a1fea3a2c8250e891c8641287208e3b209438e478d904a1e323e1c82b154d1bbe41586ee8f4720ac400479790561f323b8c82b0ee11c1e41487068f0b20a440241b38f0a06ca012c78500491d563c287548f27209c3c9471b90621c6a38bc8310e2d1c4e418871281231f7c04846f98fbe1be23cac7df0f851d863ef879684db2064136475b9032205a39ec8190fe91cee40c87948beb20f42fa44db907a136a387c83d0e1d1a4e41186928e37208434945f58ffa17d238bc7ff0be9136e3e384da8e271f2426d43d38f460f4a15ec761057909b63ad826c83671cf40d9470f8e7606ca048c71b012101e638b80788e0f1c3c03c47038e2601e2012c70700491be63818024800b1be400246f58dea001237dc6fb00092c2e2518b1696032d545ab4aff8b7e2c023cec5bf15fd1c2e208879c8cb30d8c59c465389422c2a0d5c365035514ee01c870a8a6b12d453d4205807a0812217c40b085d0dee1ae837a888b1044329442d881e14d21bcc35d06f1016601c8058874300fc1d0439f807e0e7a1cec03f07390e46205842c81e700ec079405f86ca0e42020c04100bd104e20984448887104c22144478826111a220c413088104060218100820b010c08240ff808603fa10ac045042908460228210841f01141074417882e14ea1c9c36507250e561b283948833106432c465b8832196a1d4c3670751) (ReplayFast.packedGroup 6 0x11941f6837a82bf05740af86ca832b1cdc0ca4c638822103c3634c618a5e312262dc3310c921b2262ccc510b0e0dd43e145358a6a316447a48e791ce316a62cc8d911b6316462fc2d511ad3176304879e98b7003400b80150f91316616d830511b931561958bd28a6b14d44aa89711406315462bc2d5126d315616d830513152ece16d89548a871d1410245358a6a25bc5d985429883191434a86c68a87150c49a899d188d150e49a854313fe1b5c585c3051311150e4eb88ab12a624d418289890db227b415a89c70d4a1a9c35b893f0a862c2c141828d122a3104629c30f11a1310656a806b03e6077c0ab8153015a2012585c9d7115624d462a8c410946030c5858c5298ab06f40e28591122a10041a9825a98a70b145b3876b03fe1cb46294b0b9156275c49a80c3030e234458581bd0b2210041c6815702a62e1e05680e696170b143b48b870e0227ec5db8c431365150e1f284a3126a030c4e28887133e27d455a85bb058a1dac3b4872d0e0a1f7450b8bb915da313c62883690f4a150c1468287161624545dd871911a201ac0c084090836152a2a1c2c50ed61cb45dc87690eb61d8c5258b6703fe150c629c11701d63132628c6010ad21602627c44b09d6118a626c3510599150e0c0871904ce192433885430d99312e32086010cd9312619986ca988f0c3448a4b5386fe2d4a5d9c96f1766254c4ce8915060e311a5d9c9531766311e1678988988b1f743a94c4386fe171c2c54c418b5616fc2c5837f136528fe2da8645147d2ece4a9896f176627fc61b896f0c5e310435289c70d4e24fc035815702a60b1c5ce80cf159e04dc58d817303720b325d9c96f186e25bc5d98c418612234261fc69713c530f611381ff0b452ece32f8345138e1a9435386b7127e01ac0ab8153058e033c09b8bb3187701fc03d82b2987328dc3364c37860e245229ac535128e0b545ef82db12f92f7e4b187fb860a24a23c1c00d0ff514d65ef85350f0530d616d89389867160c3f687eb0eda1c14162869115b930c616d894c90430b6c4a84535904214d2616c2db129d14d629a8c2c985f07fc07582cc985b30ac1868aa305b6255a615c8ff05b623ea614c977184b0b6c4a04ba792f62e9a29ac5350d7a2e7c31286390d4e0b6c60347d1801a1f425e3c4350d092a763b5870515b9208e01d80390231208629a8305132e2a3a29ac6d30d9e14d44b68305130d14d636980c30a6a248449d886312e625e44ab84a3056a208c1438293104216ac5e3898303960b143b1876b0ed2292c3828a1715da0dbc1ba89770ba226142b386450d2a2a725e3c69b1242128c36988650da2176c2e28977130a0e9c02b86450d2a1a9c5fa897f0a560e6c5e386c697eb2fd424648218da6208c14688ff05260a1c15a8921094625e44b98863018620844c181cb0b760b143b1876b0ed207f45258705142e2bb41bb836f184a25fc22486970a562a6c23f881f066603bc2b586f2984b1b4c4bb82b5058a1d8c525897912e6218c23c84b517f226145e98c2506661c0a612c567183f191434a8c2090471a744114a9d8b021b1c3008bba90470ad449084a30da625e44b988630186208c4c181cb0b760b143b1876b0ed2292c39687050e02285c3ad8bb916822bb4024805706d20dd44bb8a9d12fe112434b8a9b103e118c19883330ad213ac52e4a9d896a0f1c1e583a308362a744c24c178732238631e85a090471b4c410830d11fd208631a892109461b4c4bd882111721a9435388e10b16163401b837f03be208a5c3c7690eb61d8c52585b50c8a1a5433885430d8d20864bd86350d4a1a9c2c5858d006e077c3ff801500d62e1a29ac6d101860a44182885f12b2257c4b3818f09462a3c29a8b6312ca1a5c5ff844901de03c44108969183e305a410c697031e0a440e585bb15fa20840258051184a3064381834b0c92309e3bc8a4b0d9930963c6884f0de20b145b38763040207f41cf847c8a6b128c0c7895f12b2217c14880c308f214d42d58c1f12d2072c57e8821009601444ae85d112d6159c3228695184230641a587791847292c5e94c218f1a213c1ce82c50b2e1cf43b44c1f8b56176c2e2895d12d61914532453581862a3c29a8c1d982e25a229ac4790946063c4af895910be0a440618afd0096014429a868b056e0ae442786f50e4630641a587790efa292c39486cb15e2306e29780f298330cb419787028a6b030c148818f09462bf402481cb1042257425a85bb058a1dac3b4872d0e0a285c3ad8af115da03ac1b48535079625ac20d8a9c95fb2bf45a04c1792c218d435286a70b1616344ad81bd06fe20844ae4c0b8ace16c42c04653817a13d46058652982b1f943c84c0b8e4e284c5754c098d7a25d630e862d0d4e301a3c1c783181225d460582db1239302e60482d512eb25d448c4c099802302c6044c138c6618845d44c1186562a6a5d4c9271751303e0e38580981b063c0c288c898170b545aa8ba1860e23e25aac9270d4e1a9435e8b550c722e82604c6bd0d4a1a9c6038639060e23ea603c945002e003400a8800962f0a440c78b1706951e0e3678783180b2544601c2d512651e0e3c18c0192720b5448d4bff8892128c578847f167307f43924a65884a19c440e881510361c2459c47838da61e0c49d82d514c92fd607e8417090d2fbe3ee881a954f128c05e84f508c5))) (q (q (ReplayFast.packedGroup 6 0x24c1d48d2f07321a5c34e86cf12da30d44ab89670d62217c4ac895f08a233dc197832d12720b7416a82df11b6246c44a818f1a621f642a58549062e10ac21087070f9614045a4844f147a1f1431e8755187a34f616a891b05ba236c0e58d3c9a63063c34b87671476120c23e86911abe0144025810b0de606fc1624cf78d2e30d44ab8d3512ce1b2c4238a15069606246a58cf69a5f34d44b3849d1a61024e4cb89651a6a2d8c34f869d0d9e30d44ab86b11a5e024a6b1c8411535024e4b680931ac30a44699409392ce225424e818f12da24e416e82d511b6246c18b88b71ac201246af87d90a96152420d84e9078200ac0208099012614d40ab838301662bf44b44d6192da259c1e4841b0a961f6c3ad86710c7a19142d0896a9abf1d3c394811d058608b26aecbf314d729ac2c54d5b806a0f641c94d598d2e356452e839f0c8228f26acc78f0f1a1c6460c86490d99355e224847c85130cb4144834a98bb180462e4d55991a08c253ac799016629d26a9c52b177622141b683b096af10ac5ab45858d1a16126a8c7ef0b2d265e49c82d5132e246a32ec6850cf609d432e4d4f8bc22e526a6c0bb0e5d352e28f88b69817072c605483b907628e2535c03700bd265e61a8957062e2a3c45b8a6b0c4a265a529ca5306952b061a5883b1581352621285bf0ce135162128d449a8f182c3364cf7831e062444a88b7098a33da69dc4c11639265e4b089970c7234ea6a2c4a10a99350e50984629a83165c3f98d2b908233aa535c9610d7a14342908d2a81d3129c21280bd030e13d453540e581ca00240744d3f895a2a7a69ec969037a07145f9863511f934ee286895a9a6b30d469a89570da2265c69cc8fd1a6f0c546004d359a6a255c4b085150a3214144ad862510f134d63688d349867030c6194d3592c21af435386a50a2a256a699c8db05ba24e2698c8951a5f0b7c49c4d2d8bb6162a695c6a512b534a62538d27831e0a4402b84250b7e047439587290eb61df43ec867106961b142a54d25898e1a8a691c6d1173534860c381168357189c0d5858a9a3f0ff42c94afb845a2bec08d4b07894e2c1a68ec73b0fb5346e1488bb687bf077c0f983de9a330c64185891a9a2f1d6c3bf4d1585aa0c1449b4d1392ae0b5465a4d11895a121a687c433081109ce1b785bd15d609cc2c3401d817e007408e8727141a284c162802315b934160e882c4803b007400f8d049a1b1b6c35185cb0bc20e9a685ccef0a95342647b8d0785ba2552619c1cb18661a3c3468d05950e0b12681c9371a030b544aa4cff873a1e343cf4c9983823262619c1cb186528b62cc8597040628b267ec2c519f71dac5a8c72d0fba045c5a88548945b28b41ce4cf988760f2a67bc0d908e133d62378471006a0e4a679c47307fa11c22fcc5fb0bf21a02379c0f101de1bca678c6c7146e19aa677c7290fb133b6154835899d71a5c29586c6982f1a5c0fe8a4b08fa305c3634ce9894211a4627836b14b9184e3098c0e99cf169c2d0820f84fa083a672ca350231338e36d843b098e1592670c52508f92b9e36f8ae694c329842a24109893213cc35a882d106620dc0fe87b50fba0422665c8cd01b6332a66fc8b501b6200266ec0fb14f529be24c8a6e99b7033c1644ccf894613cc66786b4966b12941af836106ba247c59a8adc99b31cec3db4b6589322d9266bc3a30b42169c5fa827d07c2196a66ac4a30c0e16ec02b836f19a9042627984490d2e14ac59b847f0212152266ac4f3084a1ad41db87931065334e49185d1126133462518b36999f20cc3da8468999b26ac1d189da9997233406787de82cb056c0b2854899930aec2b5871a9967097c6594cc784d2098c1134cc582b60462661c2630e1533062b4857e997f1a342cd4643850e190a65ec79f0ad61bc2426c84d1176297265dc5cd1973082c2d14cb781e6046a65ac30b06222472659c0790ebb1d7414b46158c2a0f4c40142f98c9e1b220d8c81f03620be2658c4fd195f183435a4cad86c20d742304c7398e60dea646c56b191932ae2ff86b315d32ba42c84ca98b8e1632653c82318d62972652c63f0b2d328e0c587029937326c08d4ca18096073411641af845a06bc1154c9f80a23276102822a8c87190c3364c9b985e08aa62ccc5118b218243e14c998c1218042be87a50df6113405b846496332c641c849b99396005c0068015102d266e20d855c8f0726e43c1489f8d4e1a9444f800d1335325e35286a7174d2ebe35286a713832ebc4e04c95974e18b44c34c938c5e18e44e14baf8c4e18cc4e1c9c3002e003400a8018938327cc4e0862d002e00345d74c7f8c5e31fa648c9130c4e243a647c6a50d4e2ea25cfcb9f11fd32360e08580991706f45db4c6f80a2062c08e499b913e1a94353899a98db077456a801698cf319c2318c6f18d932262758548990f00ec01c811a990b10bc2a64c83881610443384c8187d20f9c2344c7f8c6a27ca63ec7ab0b021e241bd4c7b885e1f742a54c79850e099c13582270afa19b263bc2870ce219cc134857d044d31d6205840f0a9531ce0258023045931c621084f10a8931be23183ed08c931b637b87cf09fd31ae1b0835d08c931a62e38be09893057c624811698cf112c26b846289b7112c275852909b53196224844d157b2af40794c4982ca312239bc7070e221e1c377844d08c6) (ReplayFast.packedGroup 6 0x3632648c5cd1ac131fe3138d66978318946494aff98fe32424b0c6d71781241e4838afe92b725844ad493f938e24fa6bac6ab1ae90ea602383a8874f011c1d34ca58896113437d8ca49b8b06e41084ca58f1e1e941ce8ca49b8716d414882269b830e0c2394dbf959a045a6dec9231b6224aa6ddc77d069536e631286bc9ab717d43f14d5381ba201267fc52b0a5233fa5eac5b9084a129c30386b5105e20cc41a88370a5e1e4c3ad87dd0cd615343208649031a354a4c6c3ab095a26345ea846e931b12b46a58bf51ab611ba484c98d121135762d08be707b617dc6ae43a5808e0e926dbc3690bfe333a4b5c96b08c136d629086bc9b67181c4a685ff0c1e2fcc0f388fa9b6316cc3228a3c892303ec2484daf884e06442a64dad884e152a6d5c13302a936a61b68373141d287e50f85969b37232c06d8d9a9b4f1474285800c9b4b11cc23883fd0725368e0f388fe9b430da45098adc82e324c46c8892e815f02bc0b84a4f8c0e13cc3368a4f0d692d6e1d18b8f16b6121a6cfc695065a1944364466987f2111a0c4c18909ea19a26a1c6071a85367624a84f30a5620cc3ec88410d6a15143308cea9b371f3406788ca872f0ffc1cb4d999b321b743698a009b33261c367898a9b2f1b6c36f89869b2b25f436989d89b271ffc36e80189b23181c4b44d8f8a5e1b2a4b4c5670b5a1602334c9690a91199e295866919d6199c331882e8cd320fc4228a210fba1ad433485449b1b260436e89ea9b17159c2d685989b1336246c589cf093a27326c5c4a30932276a6c4c8a1114a12544514d8786c20d742334d85831e35da0b8c1710201013605f804d0239360e0158396999b333445289cf11da279c5c8c4a50b7a2e42004c009002607ea6c0c325062e262a461c5fb0cb51f4646187d09aff1a7c35e4d418b8a1aac5f34a3d87361a5c24d852b1a821a3451e4d7d8952144467a4d7b938e1884319893e959305a45644d79938e18b430e893e9aef015c253811c9aeb1aa435689b8961f101c5874d7383960ae405a82c49ae31194346857e9adf10942a24cbd8ad232f26b6c46f08e20da40598d6b970a160a1bcc6eb0f0e0de26b4c7450e05359e2e1858a9acb072c2c34d638b86289a6acc1a11ab1358632a8b8e92df024c4b742a5854a2b526acc197010132fe65f847c8a77109429d4d4b895a11c26a1c5ad180134f63258a5c9a731d6c3954d378dbe12f43514d358dbe2e6a699c2a90c56162c2c6868503e60fd402f4d31837a163a697c36900920f1a5e4c6dd179134ae332855108e1338e0c78b01894613cc2a44563898e1b6c21d83c1079200ac02080990136338c2b184dd1601349e0c78a9b02363496384884699ef1b2c52f854899b312b4688848d0cca05dc2388c7189ba105a61ec6050382283a61cc6db173530d606f8a58983b30e43644c15816e03043774bcf8ce62f3c1db4c0197a6191461c4093812624e21d8c57f182a0ec2296c6b5149e2ab2293c52d0a4e29725f1c63d19d52f862608a96957f181c0e58abe97230dbc6194b638b76072c1134b4f8c8208c42fa4b37865a0cbc52e4b2386d211d2590c6490c82297251dc44901862cda4cbc60514b925b621285b3155913ee0c384fa92d733641db49699a861f5a4b2c0550852257c5e7867092bf16cc1cd83b4905f1ad4417854492bb16b434a8645164125662d68b9091fb1a5c3228b2290c314f43734093812625c416d87f712ad217e2f08d248fef0b5468c47f384160b323e5c4250a95024e04989388ccb1234243817701ff02ac07f40939a6a30d44ab89970d9e25b4049869f12ce0b7416a82df11b6246c44a84a71a4e02cc06180bb12c62a7c45b444f9abe1f62049cd33012625744cb869d0d9e25b410b85b50b7625ac4b4844f0cca2fc45f046659a6a259c4b28d2b0f6a265c34e8c3512ae34d44b38d3711fa24e431a8a7f05be162c48d889506d20e0c24e8b4f12c5113e4cb86cf12da024c2da896b0b7625a44ae869d186a255c69a896710be25644af863d0c9219942d08399074625945b186971a7218d42c583690706258c24a844908fa1efc0fe8a3b14261f5442084610a9631c4275818303223562049cc01012625744cb869f0d3a24e42278bf912d5113e61a8957132e1b3c4b6895d012634cc1488d3512ce1f2c49c82df112a113c5478841102a0cb4197847910be25644af86450d2a19c421588610e061fdc3b6875517c61fcc113822d0402012c37880b518411fce61a8957151e265c34e86cf12da34d44b381cb1839113e4cb895d012634cc61a89570f9624e43a7844f12d61a54367896d0c8a1fcc3b38d3512ce0b7c44a832f052211e434e885f12be2a3c5f18a2d00a208b45a08c1d858630725f1c9970d3a1a3c2b389690c6a16342c581bd07060b14061896290c31a54322842b084228b42b68bbb0d8d1f2e61a8957132e1b3c4b6895d012634cc1488d3512ce24e416f889514721de43be8a4b0e9e113c5e9896a889f30d44ab89970d9e25b4148869d074634f45f14093932e1b3c4b68c3512ae3584430895d01260ea42ca8399132e259434b8d3516c61b3c4b68c3512ae259c42f895912be34bc2278963089211f43e287bf03fa28ec3aa8a130faa21046b18c71065e0cb449c82dd05aa0b7c69e88db1236225411680c300a2313c6ac444f92ca34d44cb8b6310c2)) (q (ReplayFast.packedGroup 6 0x379e4f985bd136137866f08de5863222426f0cde11bc70c644994de19bc21d3468d8319124537863f28ddd1bbf0c644974ddd8c0e161a57cc987112e25dc4c5898311ba16f43038af9176d08261be851d08dd06e60da81b9041221bc4144b3d870a037423944cb85b6132a4b3c31913dd132e4c082d5125a0c644f783050d52259a25cc4b909960e9202ac0551679376e6d888f29bb3142428d8c069b9b030c2314c09816e2eb2551c293050e2eea330c6610c9215342a2818d177528ae29486c70cc21512505c6ef12eb1d0c102429f86720c0a0a4c149069e0a7c5b5891915460a7c51542fd8622255214fc953029221744a28d59032e0a7c17e82e5123223ec35483138646255217ec237060604d409e8c0904ad052618982fd12ea0c4c154814910ba251419d806702a6282c09a8c098c62187c60342fd85fa33b2515c14912c23732189c14905fa0c4c6048954862728ac1894dd78c5a301a515c8fb0d5228ac4aa4dd389e611a2515c3231b910c4e47d831312711386034825a847b1b2c13586c682970634028811a829337245158bc9047a28ac0a582fd02920aa46768dd310ba251419d8067029e282c2708403180d08f60a582fd047a28aa6eac2ed112537465c8894c9b4f1d54116423d90ba25141888323127223ec1548ced0c3e08ec6d3833a82970bf4515885d128a356409f81a10296374c19d823d0605052e515885d128a35640cb829f034a252c0ce8893027e05f4274814d128e128c4a9814b0bfe372c39387d70a9a106c6e8868304fe09ec1818dd3862224e26e8c0c30bc2178c4a08ae311b1372e51086b48297254c0d2885d128a35640cb829f027e052c0d08dcb1ba21a0433e85e10885374613f827b04ae0c0c5514dcb90ba25146ac8197053e28ac1fb868104f62df45e442fd8dba254a0a4cb6b1232052417e895517930c8c47d4ab9942629c2515c95505fb14342908ab8829b14742858c0682930bf449c81490c5e372c4aa414985fa28ac1548149029a095c12d81b71002033c4a986dd19da09e4175824103f617f45e442fd855205240a68dd104ae254c36e82fd19d93746201861f0d5a301a515c2a90292053442e89450016036c06a80dd0066009c48c8893128e096c129862b0c3e25344a986dd19da09e4175824111b20cec5c88a2b1281373e11b825292eb25d46e6c9551272372e1888dc992322dae172895292eb25d436b86bd1b6a143455cc6a5180d093618e831911f6246406f8a2f03ba07bc40081331b56093418140f9865624e435489550d561ab460380f909d213cc4a3837d1b9611ba07cc32b12721aa44aa8b6b129a03e429586971b92063c35586ad180e15243ea87e10fae0d1c18f831903fa1d545098a21116a246435a895305ce236455c894706fa147406f8474957311245b28ab908c2042c2be857904592dae07c852b1b92063c19589390d52255435586ad180e2d4c4a88dcd0a921f543eb8a4b144231044a78b6b1885373627484f3128e28146e5c4c112a503e619589390d521aac3568c07068a14f44a480f9129a2d4c3738bcb12a503e64a48953065624e435489550d561ab46038dcb1b92063c08384b5068e0c7c18e8319116a23ec48c80f90166036c0678b51100220dc11c81dd0d6a17fc58d40f9865624e435586ad180e01ac25a86a912aa0d1429e8cf3128e0b240f781dd100204cc6d580b101f2053c1fe83f7082e06a404c848707960e8c2d585e1129e25443228a4e9b9713a42798ad3128d372619589390d52255435586ad180e127425384a3129225044a38ad30a3a0c7c45a4dc78e2a1c8c0794da98d5a2fd26d3c06704ad2bde0e481bf0de1272e314861b13711e763ce89f71722315a3cecaf713de280425282d5126e030c4e581bd03e6077c3ce881702fa35d45a5c1330a2e01ac0a949cb911a272c6ba8b0f0a2e18dc58d8ad504de0c04504815295ef28044aa8a0305aa24dc0618d28952f2bdc57945f983ae2d2a2a7c4711b4e36922a3cd030d4617544fb85cb13fa159c2f188f70bc20e9c4da85ab152e03ac0e5895501ea22b45c889d9090e0b6c2fc898b0a8e285c2c1836908de153c26e8bf48a8f106c29287db1b5202cc23884e90a9e27bc253818f0a8d17e64aa82db05be262c35185e311ee17544fb81cb057e172c4fe85e1074e26d42d58a9701d622b41778b9100ae03f44ec84870bf236a418280b312de33cc6ba45f989c6072c2b38701142e08b42c1828306d217e423789b90a1e105a6d4c8430ed21cac2928057022a0b141a48ab6952f2a5c6d4848c88cb1eec3f68465134a160a6d4c873074d3636318861f1371361e09a81549acf2e44633c8ad18cb0b7c4aa496598d6319a460c29312c90d7e1af8c6486c30d844604d61808a011c2d24b8b98c62e2a39bcc6b0e6d33a66c38ce898cf103c6334a658b7e29924b2c5bf12c931de2dd8c7698f316ec63c4cff86ba36a2590c41116412d5e2058b568a4f103c29346f380761bca51fc695147d2dce2078b729777103c5dd4c65881e33fa55fc5b5157d0de61ae8378918300ec632484d91822132561c2170a6912de25b8ac291fb16b447e42a58c620a9251dc4a31475158e2f085629a1b011c6864af58b5e2bd25e4c2a91791217e36d885e9a271fdc6894b538c522d4a68ac30b1a29221601f888497632f045d84c939b2e) (ReplayFast.packedGroup 6 0x25f2425c91d1252248c57987ed0eaa346c33bc2df112112e600985d10b46169c2fb83a30cb609fc3f982df0201068e03080110d5a08e41a781dd0246095c41e81a3097219dc303884b14f224a254bc697125529e6141859503ae07740de86ab1c2e0b7c65c85d119a62a5c705484b847206f470382570506075c35886ab1c2e32e42e882df063225f44bb836f15f119de4998319130d17e62748a788973077411c8011069e095c41e83c3824609d66fa8918834708e4008883d03ae07742e58b830b46169c1a186770d4612e41774123869e08e400886ad0246212c12b8b83068604ee354895482471ab413a8dfd14062ecc09141298b762914605412380161ab413a8dfd04720d3c2fc825303ba280c03080131aea2df4091815718ca039a091c34f00c2004400586ad04ea37f450182390bf2094c0ee8d7516fa048c17f813102520fe43558b4d11ee24dc4c581b5037a381c1cb89f713b217fc009813b184222b45c889b51ace28240d184c7050201041e18de1074610626b3c8f7126e27dc4c589ef0dce359c16689549acf22b45c889b5018603ac0808af1172e1c9c4fe87e51815308650082910b76268c4e481ad00221f040cf808113de0974140863d083219b42ca8811103a204c26d87550fca31644ba82268247002c009815302aa048c07345f980221ab411c834f1c0e09d46fe8a030bfe09442fc88f7054604c4181816d1aea2dfe20181528bf30a0c4fb8a011a0616ec11c81cb0bf21d343f28c0b13fa06ec105895484eb018400886ad04720d3c703801304b2095c0de81b503ba075c141883d0d52276444589c9134627dc5018a01126e23dc4c585bb04ea27f432289550686359c19482cd05be22b408080c3172211e44da84b518421d2c4aec7ef14962574620839916fd308634a8567045a32840288c211831359e00886ad04720d3c12c8d75037a095c1418e0713ee07740eb88f7107a262c4aa86450ace16ec5018c230ef21f8c40885830ce20da420d84090a2e27bc16f8dda84eb0d3c11c82590d52280c12b81b51ace17442d182751c3b1aac32d4d678d520d3c11c825903ae23dc0ee89370d5a381c4fb806113b226d46b38a029c2f09d432d4b2d912e2e444bb4aa191522e444d84999896a2662452c9cf199a22942d38b910ba226aa437c0c31155212e6fe8d8c8bf3089c0ff81ba8a87150c60c406180c21aa45018dfb0286018449a8319165a26220a1c6a900c2280c0308dfb126a004411c80611c2e018435682390606219c43782071bf6212c06c813b02860bd2103c2070bf121be03082390d5a21bc433830300d604c455082a311e9386e41e8a9986322372151c011169a0a8c54c4e1984ae094c2ff81bd0b01050e0308dfb02860bc2550c23910de004435688670d5201846fd893514062a844258e17907a385618c8988954301846fd821704720c0c06c813b1bd60bd40a1c239060604c400886ad10ce01ac0308dfb16560d6412b8253104e2a841ff81b502860b3425480ae9bd7085c1784b7991e62de4499486f869e1aa44378dea9c2727d44ff860714052cb619b895290df00443568239069e381c0308dfb02da21bc12b8253104e17fc0de8b2d0652280c6f889f913fe27ec6fbcbd3180220fc14887e51b22260a030c061098237da708c3191309382647788f31a8623c26f0c3cb078617441d4406180c212f46f04e0783be37a412c4ded9bda235a030c061098a37826ffc9330522235a220c955049b0c6448c40619bf608e400886ad00c2219c181806b026209345c18b4d104d093600886ad00c2219c6fd8dff04720c0c05781311bee384428e86a90882381c12647a183be18dc3d0424d849a2552703c7f31c12384c4da8a011c0e2792709ce011bc60c646de444192fe11043f9893a9c232cac425813b1c1f1a7c1ac4e0d976e109444d4e0b912224cc4918bb711ad01860308011069e05b46f5c2ff1bd5382670189ee9bff12b46fb4ddb9bb60d2a6fcc65f1bce16e44774deb8d5a37ac0a94de98c4637e26edc18f150a2242030c0610d4237da1a7c6ad069d21be356886e80c31ab4030886f969a0d3e035886680c30ca43548dfb0472004400586ad00c20d3c1a1833706820204033886f04ae209c0da86e70d4612b41d285a71bb638141fc80a302fa37a46ff89ef136a2804703cdb113f937a66f489e49c0b1ab44334dff888238046ff8e03863224b2700c319126137fe6f18ac185222b02220c981130e25dc6d88984869f002c0308dfb0472004435682ef069e0cec0338257104e11040514dfd8c72189400b444187f21102413c2570c62209a6fdc1dd145d37e631b80169bb723b447188eb1bb623c26fbc6ad1bc208244334df5863224ea6f9c93317a624c25f6cbed129537c646b8def91ba37b618c88f69bd324ac18c897e93f337a44fc89f10b6a27ca4fcc5b10b7627e26f4c8ef11e616b4478414388de050c2394de18d5a37846f4838910cd37a60ef846f0b22147431180169bc337843568de908de37ae28e88669bd308e4008800b07260ffc1fe840104ae05b417f81529bc308e400886ad10ce0c0c3548cf30a3a01ac09880d901be11bc1b483ff07122c6c12b81bd03ae0a0c5c18b2b15f2378447b88ad136a24dc4fb8a011bce346c3a68a0d0fca35b26f0cde10632235a6f0cde11bcf379c2dd85bf1359)))) (q (q (q (ReplayFast.packedGroup 6 0x246408f819d01ea24ec0ee80d7059202cc1748239069e094c08f8207033a381409281a30c6209d404d81bb03fe0a0c1fc800b0d5a381c03083970bfe03d44a38951112616ec080827f1282048407c894a824b06b408f40d7823e03d40ce82071c0a0d3c11c81250cbe05c40ee825304b209d4201809f02ae035c1794171823e066c49a4125823e066c11c834f1c0a24d40ee82590c6227fa08fc0110d5a08e41a78e071c0a08541a182a305fe27e408f8283024a077412c82d5037617fc0ff89ff0cce05c440887ef13f627d434a8d8a82c7058c08b46678cda05c632289fa824b048c11c821500220d3c702834305fe0f6c20c8125023e1ab470382a302e2004411c800b0d5a0d3c7038123042a0d0c1518e0505fe047c333806107b610640928013037a096413a8403013e055c07382df1569199e70d88d682e30a0c4fc86b11be2199c1418171063212e625c892e8ccf378c0b844b992620f0e3038271948a25a20b8c983130a261c425891c823f004411c834f1c0a08541a182ff04e20ca41ed8419024a048c03086ad1c0e094c5be81b503ba0b341408081023e055c3e08a090472094c0ee81bd04ae17fc0b8897d123a225c57c898082e308e412981dd037a095c2ff8de302e20f0c279831912510f0e11c825303ba380a0b8c6b510660c643f38170823f002c009811f01cd0bfe5c1863104ad09c61a78239042a0d0c1518e0507b6048c00886ad1c0e27e420c812504e20774129825905aa0a0c2ff89ff180227ea138c2ff04e217fc12b82830786260c4c28d43130d0f0e6f186071bbd0bfe0de8b7904a60a0c1e184b9107509c64fc86b11be209c417f8de2824b0cdc0924271930a37dc4c342159c0a0f6c09180110d5a08e41a78e07042a20f412b82530c6206f420c812506522544334894c824b08e41a78011107a094c0ee81b51c0a095c1fc8b7d00c2002c0098281105235640518157024a039a10ace05024600443568239069e381c13888670cce05b410a81d7054609640988b7e8ccf08e45a6825711ba18c4333486784e208e41a7830302620a8c46c43c385062e0c7044271842e085611c834f0786077412981bb04e20852425c607025120ee0de8253107a260c0e5891c8cd3253c6c88c230fc5199e1a286b10cce07746f84667865208e412982831c1112e625b83191a8624ba25bc9f1039624c217fc3451bee3802128c5bb039a0ddc6ee4101835a066c0ce8207069e08e4128810104eb094c0dd82710565094600586ad04720d3c7038061072e048c0d6819b01ea0674103886708060fe4128825302030774080893484a3181c14885bb04a2027c04d81bb02ae07fc05989471232035c44982f304ea250413fc057094a0dbc115874d14261f946b84275933204845f6883b129506b607a86ad04720d3c703894c8337048c18c819a83470d3c11c8259036a068a0cdc19d01ea24ea090c4c70ba20f2a080c1b5033a09d207ac10104721ab41a78e07033a048c33381230472082c0dd80f504a2068c080819d1c29040611c8343002203d45c186ad069e381c10581bb03ba0674103892f1266235c13a893481eb08e410581bb03ba0674103812300c21ab41a78e07104e04040cd83a5024217a465c8e1d04fe1fcc07a82f48337040411c834f0d5a082c0dd81dd040e209c0308e07033a048c2d385e9024319a416f8121063225f2090c2070472082c0dd81bd03ba095c3348a990cce212c55041018d5a08e410581bb03ba081c1a7882704ae0d0c0ce84b9020212dc17a4101835a229411c820b037607741a18061069e0044005801302020d0417f808102aa066c073410180261fcc0908100914b08e435688a4835b08e435681ad114b2df443346698472095c10581bb03ba06f4103892f1266212c46b46678632260a0d6c00b0472082c0dd81dd069e0184009815302ae039c17f811f0fe50676030834f0472004400586ad002620f412981dd033a06b416c886701ce2df40ab41ad92a608e41a780110016018441e825303ba06b40ce80130dbe281c17680e705fe053a19ccb91128106b60ce801100c2002c0098239069e20f412981dd0d5a048c35881ad02ae039c103882704ae38141fc833914f21b8a19cc35917120cea0dcc83f0d9106b65be8522833b004400586ad047220f4103834f04a607744138e0700c2095c1cb85ff0372048c17b81ad02fa06940ce8d59034219a4020825d06720a0443383030c7a0f9457988a5015e0b3433348a588f226dc4f3892d11da22944f649b784a606f412b85ff136e23a446b8af9111d26de12981bd04ae17fc12189b71092229c45088990b7613cc52786b5105a20cc52587e718a2386455186870d8d26de4db892f125233544918999126926de57c89d115f226dc438898f0b7630842768b2d017e02d437d86f10f4a1d6462885690462356a596cb2d084a35dc69c866a984326dc438898f0b2a2f54596c9d71332269a57cc0c309e6128c35a883910661db43da8a7095e727cc4ea893311e627ac4548109172227844d8899913fd199e6c4894b15e6199c4e888a702122772579c8e9111e0424475466795e622a445188a10b7613cc3338a4e95e7251c084894894f3002c009815705da039a13ac34f00c2048c0de81dd03ae1ab411c81a304a2209c13a884b8bfe08e41a182db0972212c16f8319165a) (ReplayFast.packedGroup 6 0xf241c083fd152a0264020487b8e42029407940038632000a414c5d5187117be25985ee8997132c4a547518b962e6a280c3a30ac5000e00186970d2a1a1c34585010546280c4f789e513fa1afc2a38a01052221ec41482c50ea21da44da8701142e0e8c182896f10fe17444fb85bb168234bc2c1487f87463502414c0b3018620a243dca03037a072c0e289f7122e2fcc311863713721ab443547cf8166030c3e747518d160b143a88d1a90d70c144b7480994aa35f23dec3a306fa1e6c3a2c6a5127d1b0e2e6843b0781140600186970a021afc36189ed0a3221aa361c49309d2000c34b86950d121a2c36189e913b612b425a89cf1356030c6e68b910f760c544f3876d10122432361c4b30a320c5c46346bf940627bc25989e48a0313a434b86950d7e1d1450189e513fa25542a38a0105220c5c469851313b214044fb8a630aa2123c4da80570d8603ac5a2448f8f7a0b2c247450181861a2c0e585bb17222d9c4da81ff0a01151e36d85468e8b145428285190e8921ae18b88d0907b2e444ea47458d4a0c5c3e846bf8006085c34b8695020e27a44f689ef12961afc18b88c90a3e1d12404c5c5058a18d4518474593b62fd466686b914c51b0e34480c3094a33946e646bf8a1a066e18b88c880071a5c34a853d0006124c25384a307d2066c4e989cd128e269c2f7c5d117f1066e18c80030946129c249853d0d2e1a540cd83170bde0f8428488668bdf1d9c35f851f13ca27f42f789b48d7f1d9c46688c7117e17be1d18bf48337000c24984a70632066c15189b4833711bc1be819a87d327ec4f1895313660e8c243826d89c62fd2110cd4b01a2037440083671b51000e001831907d1000e2f78221000607140e581bd031e1a544fd89d713ea09b456389b3042a16fc21286c30d7e068a1f4c69507d20a8c4fe43e984421d1400181cb0d2e1a541f482a313ed0fa60e281cb037a17145f9858f07fe201c1f486350c421a9c48343e990520fa40598d28900f2bfc48b862b140109b64fd891513fe09b44fa45ef800606f40e581c5052217ba3e7c9df1a96274a2f7c695060a25bc18c86a913fa245c50089f704db18ac5864221800607140e581bd031e1a54344830501860c644b782210522087c08e872714262b741b4883c8443063c182896f0632030c00181bf039207140e581bd0d2a1a243b284f109d61f3c3bd877d0efe1e0450987290eb61f746358add190e361408b811d177231d41b4837b044208643c387890dda1bac60c80ed0e6e193c13685ef0c8620f23e7c18f060a25bc18c80c3000606fc0e481c5039606f434a868906960cb419787cf0fc21f5c3ed870914261d6c6438d85023a2ee456e82210e6e0da4641880913891f3e0c7834b0d860cbc19686c1060a25bc18c80c3000606fc0e481c5039606f434b869518ea152c40387bb0e121f3a403c0c30d2e1a543448add06d2201c41ec80913f627fc4fa8c7f1405202635489fd122e28044fb85cb16e9201e532842b0e6e221c43f885b10ea21ac5f8887a8f9f361435483e914051d960c786891b9a1eec3da8a150fb21d923a2c003031e1a2427483170f9e030c6e687bb0f6a285438487d9023a152410f87448f9f0c6418287cf12dd000e34b80030166030c05d830512de0c6441e87cf8d5622923d6c4ad10ed1d9e4aa89470a3e22d23b2c5490e8b1b0c1a545018ba229b21e8c9fb13c626cc3de89f48007063c1e88003068a085c34b8695020e0afc3458305058a0c644b7876b0ed21d9c39687dd0e021df46438d85022e2ee463a834b065a0cbc3618c190e0e05842a587210e8a1e9c21780f3000208145b182f50d520fa64f289fd12aa26d45f889f687a31a2c02580bf023a06b63b282c48007000c1f281ac8367275c468851f140505862a483e90a95000e1478291050a0a2c0c786970d2a1a243458319062e0c141a3896f02c20b143b1876b0ed2292c39687050fba285c6438d85022e0474075822300060f440d98add0a0214943548a0313ca27f44da8785896a123a280c6870a961b3421785ed18f906ce0d9852f02ca152c280842f0f5a1f3a0d9cc750e2a1c1c3e787a70a023212001cc75036614bc5dd87030006087639080f28367152c366842f088a1e143d3416192de1a5c34a86870d1602cc06180b5107a13a445285eb124e25142a487d50fc2292c38486cd190e0584222821d1012201c378875703652516294852f17762134445851f10e1058634a8689190e046c5dd85490faa1f5c52586cd19861114389880702c21cc40954927933e264c45d898f1a7e268a452c6a910cf2764469851d0a1626e2425c51f0a12146c3e8483d90761aa4414483b8d52280a414c9e51a9627620d9c23303651f0656e82c506d234c2334c3190ccf0c1413a8a028a5b0dbc56e41a383460d2a270c6fb0f1d113e05a80bf0df50fe621285b309e614b21eac39b08f9040608089c6872f35a4102434f8dce0a8e18282758d5225ba10ac18f052216fc02b844f0f95081e57b879e833b11242958188820325140ce810083cb0dbc303846115661ad20ebc67317de1f2a0cec945033a0b6c4bd41ad8632066a0d1cd170ce1067618c83d503370c146ba896e82e307942704125805a096a080c2d5124d03d616e82eb1275035e0ed81d70c75026e26384b30749018608f820701ea236408f819b01ea)) (q (ReplayFast.packedGroup 6 0xcc0de8805058a03443b588d10e5a1cba158c14312de01fc04c830d0d4a245431a86a70b160e2449f414380fe026435486ab0d5a280c49f81430a3a05e619288d082870e2423a832511a2037406888050f420c8c48a407f8132000c34b86950286261449d897f0b8a12b45fb83a30286000c04c869712fe12b41ef8695130a24ec2e28bf71a1a298c32f8d9910ee085c3e0848b1576138c1928417117201fc03d817902de0b343f9859f0d5e0f6c30d844317e6162c33f80370562093c3ff80d1029d1abe25686af174e147411047c1895a298c32f8d990b8a03ec16585a30cea2fcc2c580370ffe077c281c32311fd0f7e0a180030d2a261404c869712fe12b453185c512760f7c368898b0f822d1416585a30bf622942878503174d2296256846f07122e9c3568d128f8312b453186d1131614dc2a8846f07122e9c355831112ad10ee0ff87690e0208a21efc1010006050c4c3897700ae026434a898512761a5c4bf85c5095a2fdc1cc8a6313021b9c21284a7132a1e643c987090fb20f7c24585250f9615140c384e91172352c23780d101ba0e243ff86a50d4e005a1efc0eb023202cc35c847082870b6c08086950d2e026421d885d129e25242e284ad1a6e298c1a98351064a0c4419188b512de23ec0a18221029a215411d862307be095221dc2db129e25244aa85c5095a1b4c35140998d2a02644938c2d124e026421d85f785b6251a21dc927114a197c04c86890d16030c21d85c512f6128c3e0899317ce16842fb8bf30b1606f41b48a9d0589264e34b83a306ad1f0621d80990b8a25ec25187c1114a249c32f8d5d0732265461247c181861a2434587c092f7026421d85c5124e229432f897b1aba0e9469a8099124e0b6c4a5497b95ce132a21dc0c3124e229404c869712f6264c21d8999135a27744a685ef13cd26b6343868b039616ec3038a1b058926664f789e50bde25524c9c9270132264c5c88c249327249c618809892f7030c49380990d1625ec16281cb186125ee45284a30a7a030c493865f01321a5c344876b0ed21c1450b8cd11b9a13a44c98de712f61b4c4cc8b911861266634389ad03962efc2c0497b92f627da4c9c43b1765249e452809900061a5c34a8985127625fc4be892713062e445fe8976924f25f4061886312f2197c2e2892713022e6c2f7892112ee35744c58057094a16fc1cc832513261dac3b4872d0ec21c04571811907660ed40ad8369085206542c782871915264e080868b058a344c19181bd11fe2fcc44086230c6e1ab400649278b8a25f4061865f0d121a2c2518bf112ee357402b839915261f063cc87910eda284c3e048a58202026400186970d2a22944c2897f12fa261c2e58927096612d44c089771722260c4c98d990356262a4c9c0c30d121a2c4c949278186261c344868b10ee262c493898314c6324c4c9ccd10f760c8c3b688ff058a18ac0de8bf2924f030c10b81070d121a2c0e58b91058a25dc3b585010e0a33444c048a581321a5461686950d2e026445282db124d25ee0e586890d16030c5c882c5136a26ac3b5870519a1251651982c4924f25544a489510dba2e5c4a385cb0dba25045c8894d1a662f22452cc2d02021b4c21d82db12a225044a385cb0356374241ec9f3107a26c221dc6d3172e0d5e16d89488133000c34b86950d121a2c4c489fb13c6275c061843b140602644f684a306ae24540e282c50ed61da43828701142e373456e84e906d222944fa88c913fe243636b8bc291931a1c46448a58d4a31fc4ff828d176e26cc1d185c717cd0d5e1ab89d70876280c34a89fb057e22940de8ab50c6a1644654825b00622c3c02f48a5800626244eb843b140602644f684a30186041c344868b058a1dac3828dcd09d22674354835515850f462dd8580813310ec501800313121b6404c87451229026621d8a030006262436c80c312a61a5c4f1869513f61a2434581c5058a1dac3b4890d0e0a285c146809913fe27d41e88c7f094a0da456e435793ae10ec50180c300062624345828306ae27b44528915038a0b14486c1c50876280c00189890db2254c34b89e30d2a27ec344876b0ed21c143808a17013227d41e884a5176e2b744ff836918fd0f464fa89e313f626cc1e883a30962171c105879b19ba20146bd83870b15026610b81070d0e2e444d9809913fe232630585bb181d229636c8745933a1b0e28a85050e890d5e4eb843b1406030c34a89fb0006262410b8107057e1a2434584a30d8625bc1868915055227fc1ab8dcd0f761db416281bd156a18d42c8858d19520da42d589b300ae10944b54357940613a429a835713391b0e4eb883b0877030c4a9869713c61a544fd800313120afc344868b06220c94191896f11a2245419b86ad0d5624fc361843b05060aa470b89ff119227b466888a50f761ed402b876d106626cc16286b5156a17fc62148c9820201ac03081a50a2e055c0a980ad026220140038b2a914b030c34484a319a21eec3848755023203ac1668bb5166110ee36186ab0d5a24fc03580c30d121a2c21d89ed19a21eec3da876d10662db4162443b82021aac356893f00d601840d2851702ae054c0568805006610ea361c1010d561ab449f806b00c213a427989ed034a055c0a980ad026220140038033165610ee180825281330e8c25885cd192210ec3cd86c3127e) (ReplayFast.packedGroup 6 0xc46c8695129e1a244a5809912aa050e2798cd10f6a0c641928833127622d435a81491b66254204cc01d00ff000c46c82eb054624ea00ec0030d2a050c00e80030db9007634b800300fe00742f7817905ba0b6c47488dd06ae026428c834e86af000c16e81ac8133238c25286890d0e1b4453188ef1bf214b41b787b7142e2efc2bf401d800605e416e88e511d223b404c84e9003a0a2616d88dc803b128c3448dcd0f6a1f643dd8709142a030c001868b031e0a245788765003a04742a68165052a14ea04cc00305ba23b40bc88e90946197c3448687096e16ac04c85c50d5e14b41b787b7142e15fc2ff8356896f000c16e865f096e1a8a0bcc0030d2a05e43af894f11b2254443b82eb0ecf37d44aa475f80061a540a1800302f21b7616e88f310ee06b616d8dee82f3000c0d6817911b20bac49d86dd0a260c5c45a46dd82f2000c46c8695129e174c175893b0d4606b432f84510dce1ac418b876682f31a540018143035a000c16e817905b6144c46e834f862e22ba0bcc2dd0d2a000c34b807f02f206b432f834f09d2000c34a88e511be21444768bd511ee142428d86a511cd0d3e35786a305b61ae437341ad8d2a000c0d6894f11b2174c35182eb12760d3c3688613863225521a7c00311b20bac49d865f069d06b634a80030286184c16d81070d2a000c34b807f1a9606b41d5875f0ae21ef436e85d31bdd1ef623786d110111d7e30982db00061abc36ec6a305ba1b446f746138d2a000c0a186950d2e000c03f8d4b08de00d408381ad0756197c36e857107260f645fa839907fe16e41b486870c26174c47684a7084a0ec41abc82b11ee2b7c1ab472f860a236a36ec0030c261abe2e985c511dd184e00186a305ba12de16d86e706af237414bc3050d52236a0d6c179129e25041d1866482f3050c04c82dd17f2238a0a1c2dd11e102662e985d111c501fe47582dd1291000e34b80990286278c03f84a9095627b400189b280ff0a5c0d68143096e27fc34b809913c61a544fd83571366000c4f6851302f1000e14b81ad096e01fc0a189f5057e2ad40018887138a02642538613017617e618888d112de142c28e83e98d5624fa1abcc910b9a0e8c2438b5d09ba24fa14bc07f028627d404c80030d2a27ec34b89e3096e27fc1ab89b30b7a015c0d682bf156a221c4e2868707d2124c25489ed0c2602cc23a83690b061fb43f585f90eaa1d842138323045a08a41d9825f07420a5c3af878e8c2716f402b86870d160b143b587690e5a1c0450b8bb90232047411682290c26056c6594357895632441d1848708de0df4271893e835b050c25b89ff00fe0afc55a86970132114400189890d2a1a2c5018357121a06cc28880bb035a27b225bc10100fe050c4fa82bf156a026434385bb096e26b430380b301761604188832311a21f9c4b789150d5a20cc03086b50d5613a449f806b1b5620141c58474896f0afc03f8143156a1a5c4f1809908a21a543458357096e12a44f686af036602ec0d6c1ad0e5d1abe34a86970132050c1ab89e3096e12a44f684250926085c03f865f075617a402b8a0313ea16ec15f8ab513f61a1c34585f90b060da423a80b30d4a0b145f3876b07321d844ca45f98d161fb43f5876d0ec20b141db80b3164512de34a86970132050c1ab8a0300fe27d42dd82bf156a11444f1868b07d213a40d98511017627b416284a7030e33ea1f4c6870d1611bc2fc847086af280c4f189fb136612ac1f485110f7a11ba0a1c07f0132000c34a8143096e1abc616869706ae12b416d89510dba21ca357c6970d2a261449d897f1306261c25681cb0b962fe44bb85bd0d5e344c19287ad9172142c28e87a18d562e9a357c4ad0d0e1a2c6a5846f0bf302cc1b48a18896f050c03f82170d2e1a5415f86870cbe1abc25b89f113f226b430387cf0bf21602357c7ad0d2e000c04c807f02861e8410b81070d0e1f041d58df9114a25340e586ae914b026403f81430d2e000c16d87a08f831f0436f82db1a7625023e0c2db12820e8c66c47ad8d2e000c04c807f02860d5c3d0c68712fe260c0e585bb0d5f26b430380b30b0217e46a541438132000c34b86950c36050c35787a10b962082357c97f13161eb44c341438d2a1a5c00180990c3601fc32f814307561abc45287c105b62554288894a8f831a5c34a861b0cbe050c1d588a50f82352c256846f006a0e4c1ff82db15be2552452c97f1316260425686d10a22202423746af820e1a5c00180990d2a186c32f814300ae01fc228853d094e109435788a50f82249c66c8767073202ec3978b931329249e16d86ae914b085c1d58df90d161f042568d4b08de02cc01a836907260edc1ff87990eda0b140e58adf13ed1f0634b83568f430d5c256859f0d451abe34b82170006026434a861b0cbe050c21284a70a7a0eac03f8df90d1624ec4bf8983131612b40e586af09d2147c45c80bb030e33f2357c68b131a29d46a541439852050c69d853d0da2266230dc94f05b626120a1cc290ba234ec0a1859f8da62eca0a1c93b12fe25dc2568cd680ff050c4b7831100fd0ac62558a0480ff050c4b7807f0132114450182b1061e06ca158c07f0d2e278c04c82b113da12a4237838907bf1a94353893e8563050c4b7869500fe27ec04c82b10b8e26cc623868b0c6a1a94353893f07121e8423a85910166))) (q (q (ReplayFast.packedGroup 6 0x2b7400f86ef0dd61c7c3c3837b075e0eb42a58bd11835371625180c3031e060c2a48ba10a561c846e287bb181229c4079876b0e5a02626e2c76d0e1235cc0798098987314a461c86ca9b7b176c2c64d358d5a1aac69a478b89021e2c1cf4cb39966231a0b7c16f082d36ce4a78da392a225246d889409b3f01843ff4a87906616163f387b50b0a11820c8c0c706ee2a1c6cf41838a5e060a047c1910696023c2a64d9f818e341265fc411081e1b3214cc2991b9d1fa630385bb0d6a1fa46b2449b908a210c3ca873d093616dc1cd8cbe9adf14ac24d8d6e981f0ffc31d480f91661aa4607470b96ae1114385880f08461c626c8c5c5041e2fbe5f3862117e52eb659086c8817302e45d64b03852212846a48bef1605362632282910696068c3bc842b0842292c38d4c2785221914613834a9afb1b3c52b4d718ae2201c2c6858b03e6077c1b24cfb92662eae3678cfb17552f5e49889230b8a16fc5eb4d69926221dc4994d67874a22026aec6a919f906ae36781aa9ab708dc0404d5986160c744b78915059201840f788049a37073468d4d5781161532616c3a30b8e31a41078c2c94a70a4452987ca835717540d54d538ada166269fc2e91231110e2c583f5088534e60f788009a6f1a943538d35932611d2699c031072534c635984609103171444040cb81aa032a270c4e1073d34be6588b2099f71484647420f8b4e16840da820e976b2ed467d82e912762a5654a89189103339c2d3800b036a2202691c63d03fe169268dc3770b0533f6195893899f72ed44a941f583ea07844024ce585162c4448a4cd79b4a00dc2394cd58f220eca668ca4b1881322e6458930999b003402f4cc396861672659c8cd119e36c445f4ca98e0a2112428c50910a132561698b8912dd32262948c88992718bc12d4c8b9b7a24ca642c309060a22ca63ecdb1003131b652586ca8e371b246cf864b177506e62b6864b0e3606e2635c62b0c26096a623c2771b8930e61a48548890700ec01f8482985b189c2eb858c984318d42c84c0f861222dc48d4bfd93ca1fd418e81ef121505862a4816109d61f0a5e8c52b1aad10362068bd097431c0c60c828506952dbe5418937063a23e2547ca8f1742246a575c36f0fca284c5b78aea8307060c2a44bf79a3225c449b472f8e5e235a5eecc7f0c4e017c01b8b0c976b0b4c16f8bb4979308f438586c6977f17146ae4bb5926a26244358989063220ea5c9c133029d2e261828934970708341a082cc96ff1a945024abb81f602c455d84908a5b03ec29680b096f3142c28e8ba896771ed420d8b3a878b00a401b83c496db037c54f4a65831e000c46b89331bfe2c5c3608a6496cf1a5c4e64b638d2e26a254bc003152d2d6628d8ab3801a005c5594b4d8c66005a1cbc03d072d2c2e188896e946707cc2c8400380062c2c4558a33168b0b644a94b2d8d2e2782585ca3300062c2a595c69513f92c3e34b89e496170bb457fc2db11252bce48a86310c3e24fa573ca0511a12b2631b8623127d2b1e1bf858e9567005440549dd8d1220d43db89dd0d691bf637e8204953b082c2d349dd88c217fc4ee4a3394662a744a94aa18d120dbc2508460953b2a5449d4a998d2a253a54ac31912aa2a161828a798d52024a536c697129129563438a54946728cc4c48a6d14eb0c645014a6d94660a8c4c44a558b7a2f72065c0cb0ffd2916542889693bf1a5434b89de9467000c16f88970632225618288ad0d522252518c0d11aa5281e312893e92e30afc4b88cb50632255a4b8c971131522de5038317060a22da4b8c30512e1286e4be831913b128664be830512c528262868521180d281e4ab830f117128162868521127d27ce310859093e31144425886693d318cc4e349e782a205540b5809503510826255820893bb0da42c549c7801a005400b87f4937318dc62149b7837a08a24d7c01703ed26b600681f6933310bc2a24993871e0e241f1c3e3131b005400b836492f72d4c49f4927870a0d921a7c51d069d24363a3820491df1c24075811a91cb037423a48df930e187464a40438086011c24648db874e121a452c9b510e727dc5c889d890ab079c2c748538fae1f2a428c51b174d16be42888e30b5e23c2428c5bd0b6226ba307c5ff0c1e368c5f941018a260ac2030c10100c1047e080811e85ff040417f454f8202153a415c1011bf9209e0808de89013040441347cf8202381a091c10102451f060808ac88f7b04046ac41ab820206aa3cec10118d90036080800c802b040400a4765820221523afc10110a51b760808b2a802f040400b468b82022d620b6c10102d9184e0808b828677040419d4081820202022f7c101141114ee70889fc8a5b2aec245450380d6094c5be803302ad12de541850313150e2e31b829686af0c6447b89d90f3a26d21a7c0dd071611da14bc1f3071a164a144cd8111a60c6445c41ad861e25ba04cc0c315e1007601384768007007404c8a0312a6000c47a82d71c29026600e8953000623d404c827482f311bc0a1c03508e1026616b8b0a80ff142428d893e803b026400e807f12a9007604c801d0d2e25242568947018612cc4a5800311b21a544a78689028501fe03f809985ba026400181ac81330b74001828900060a5a00ec0030d2e1a5400e894f129223642e9809905d624ec6918612813305e400e89470186) (ReplayFast.packedGroup 6 0x170402b8224804b012c01243338c1a2c8203bc0010d62229403b8bb5000226043b386a912760ccc16e88dc866722dc0e58983037a071447f863517e626142da865f112e25f425180c311be13a43d589f306d2163423485db0f6e25dc39d8b32866318e45d34077800201dc358870d131101de00089890e3e00044be898112ce13ac2788077176a225c25180c312f21f044c185bb186611543548957056a0cc419982c50ec61dac40f872d0e0a15a45dc8ca68f8300044be8bb51302259c27a88b909d613c427480770d62225c25180c310c625cc4bc82bf0d52255c56182b5061a0cc4199817d058a23fc3b1876b0c6a292c39687c11772045c0f981df16421c0c3ff8ceb10f5259e0008077176a262438f897d112e030c4c084a3075a1c9c5dc899512ce260a4d0c6a9116d265606184a3075a1c9c5dc883f10261f5c3a6886312e625e42dd8b91186625dc1bb837518f226543dd87b70eda285c1628c510d1e213c1e88a2b0f3d26564c484a30186218c4b98979189e29c45b2876b0ed225fc50b84b518b22d440c0871092cf25f444b898901860eb441f872710c625e43548957056a0c3462d8333058a23fc381876b0c6a1c84382846918122d941b480f30232015c696897680ef1ac40008077114b1d9c386cd990e6d016625184690a9a04740458c81075e10bc02c870d0f5d01de3b380011302197c5da807712fa229427484f51172237c38f47c190ca1a9c3528ba700d62c6c56a826f0482004c00580e702ae1f040aa48df837a1ac410b81cb038a260c47f86350d4a1a9c3548ba715862c6c56a826f013e0aca452cbb5112e260438f81bd0946030c0e581c5130623fc31a8bf3130a1e1c57447c7916e1eae290850d174d1e1e61187b08ecf00044c447378d521a9c35288b711be36d45d340778002262403b871f8cd22372119c4a3189e218c4b989790d961b2429786490c8208cc5ab89770a9a0634674470f91ba1a464c4866985ba24ea03bc001176a225c4c0897d13121ac40618077130e36640d58983172225dc2f08b9512fe026416287630be7292c54d4099856a17ca03bc00112fa01dc04c464f861a17ce354895687771b2438f86ca84672d944bf86cb17a612d42928b691309026610b8bb5173101de5da88971302262425180c310c625cc3548957056a0b143b1876b14961cb43b0870518c2316c5e98a9b0d922ee46278b21110a26144bf84f1132a11a44bb837517e2260a000c2a30002286a00fc0ab01cd000615189670cd20a8c1dd8a4506320afc18a8289096e007c1a389551b120c645008a3506320c140498a010946030c0008bb900a21c9c3958d75141a284c1d687010c6201ac16284e9045a1a442d58add06d2162c68788a480030c644aa832d065e0ca40c789c91116268c25180c318321c843e38077058a29a400040779402222c4d180c30d221e1c42789f7100e012c2ea811d0e4e36842c540018e32063c18284a301860b143b1876b0ed207f439687050fba1c0404c8d85023a03ac02582cd03fe089c00085b11b8a10345ed8bd10ad22684079400181d60b340ff8a4b0e221d5c39b85c1000215bc079870f0a5608cc2f986c6803f0a8c33483bb148a12dc15f8bb5003e01dc6f6437b85ba1d9a03bc3191a0d007e18a83191402272444589a3031e128c06182bf003e01dc1428ddb0ef21dec3be8a4b14261ca404c8d85023a26d402585e106f606f40df81cb06c227dc5bb8adc86f7284c6278a0d075a0b14278884f0d92193c3cf401f857e030c251837b0632280400f852f146a0c6444589a301861eac2b88acd031e128c0618ab719ee211c41f884509e21c2450987950fba306a3d5c3191116268c0c780c313ee21cc3d58acd858a31b43b147ab89461e1c55b8cf70f5621142788c7a803f0c64500801f146b06f40e589f7100e17542c6401f857e030c251837b003d0fd6025811c86f70a3c5dc8acd1bb5007e18c89c91116268c0c784a301861c0c1bd87790ef61df43c081fd141a284c1d687290fba0b142788099023a1e1c00f437b8632222c4e487190e06268c0c784a301860afc6ed828307ea27dc3c382c50ec61dac525872d0fba02646e28bdb06f615a44d0c44d103d0fd618280930632280406185d50c56162c6ba8b5307ea26d433f8d850c7a2684392478781861a44427804b06ee047451a8adc87770a8c4b882a312ce1e1c151866906520cbc1968a450632255432f86e7051212dc1a382dd063227244d1818f0946030c32f82bf1bda0d5c1dd81bf039607244fb8bcb13ca14ac5ff86f30856342c5dc43bb8632272444589a3031e128c06183bb13ee16ec57e804b00a21c44381884f058a1dac3b48705142e313c62c43bb8cbe2f2c2ed8ae513ca14ac5ff80eb059a07fc66889fd1a820eec6e7c58b0c6e35d2668cdc319a21d2a522cbb514891e1e15189670cd20a8c3b382bf176a197c3738a450f0e362616e8dec8f0f0c644e4888b1346063c25180c3057e0a4458b8ddb136a1de43bd877d14962834509872915e204745dc804b0f0e06fc0e589f71796279436486490de5309e61385b51b1137361958a7898372bc400f811c971b0b744a84ab986ea11a2559c4f1084215323c3cc4f058a29c455b84f10d921c7e2978b208dd714842868ab2875b283455c437b95361b2407982631719007e34882b70572)) (q (ReplayFast.packedGroup 6 0x292c38480a0838716f4575407d80b2221c03e87790efa292c394874f038626cc13384f104ee27d4199828f00a208b411285ab0b6207fc4fd8b610b450cce4d982f982c21b2a13cc30712dd058629589e3133e1b2438d863d02c227ea13bc6a50d4e25ea133c059033a01f43bc8a4b0efa1ca40e1899f031e128c6448c75110e197c5da81830a921534292852b04ce0a2c147809504c209ac4fa426780b201f43be84a3031e152429589e30a4a15340c1877914961ca43a781c31366267c6448c75110e197c13389f504d60984028814b045a03ac2d88aab13f509ae1f383eb0b09099e02c807d0efa128c0c785490a5614940ce877914961ca40e18bb5012a0996183827484c310bc3d487a70f860be438341c3831e02862518bb50756015c269811b01d61b2c292852b0916278a03ec059031e128c63a8887027206743588001176a0d2c141828b050a0a3c13084e909e2028403e852f0e2a1dcc19382f7133e24545dd862f0bd61a9c3ce893f173a01ac0aa8a2304ae2b3c179827704f20b320b0c5cd171d025635286a7012a175c5a98a27120d025626989031352358c46d407d98ea197c358854b085e1ea43d387710e0e0c9c0ac82f7158606a403e8095133e24540b0862f0bd6288a050c059033a098427884e9031e0d2c14782850946221c05081c30d9614bc295853f0d92267c4fa8bbb0e3616f41b785ed0be222141d841c389e2063c2518c8918ea211c41f87090fca361406080b708be267c4fa8cbd0b7a160a050cbb50756015c0c7834b0d62189c13286bd0d521b2c0e18ac30cf202842214261831e0d2c14782850946322463a88870cbe060c2a4854d0e061c1c388852b08361e343d38267085e0e741e683cf07ce0fac130826b0e161b24420858513e909ae25189f50b62159c2c387e30fd61fbc382859b08d2080460a42618506189c4d985d70cfe18f4364883f142609842344267831e221c1a5828f050a1c0c390841b0a56128c02b841d0386099c4238709023a046c05b80f284cf267c364863d083a015c443828f050a106c295828b0506128c38d8885122a18bc33f85ab13ea0dbc5758cd48387063c1a5828f0506189c0e18265831e128c4238709023a09860598ce48387221c364863d0cfe170c4cf871b13f50676000819d11ae08cc0e1425591ae08ce16e8918833b070c02c8001125a08cc45984f5033a373400081d11259067605e84a30d9e06ac497819d0ca624ac6a789228467070c02c8001125a2eac6e68933042e08466ff818f0946247c42b8a39162e1de449181fd184e24c46698be907320e8c5e8892a83a724cc6ff89231c1631146a241d19266085c6ff818f0946247c42b8a390ef21e0452587dd19121534210842b0775070e000893482d3015c49140778d722b0a017c02f078a05540ab843d02d206a202cc001004a2ed45ec404b85aa224a012cbb5115500065da8001112e25e44b98863130225f4061807713160a2425b8971064600940de82c10096074c4c389891452260c0e581c303a2237415082a500b217fc12a86ad104901662798ccf0d6a372c2bb8375105a20cc39387d7103e1ed402c848f089611340c686ef0df61c443d2826b04ca17d20e9c001176a225c4c0897d00ee0094025898b037a12dc061865f0dce26240e988dd0422260c3038109199e25fc1b789770bca2e52108c97d1302225c2ee82110bfe1632108c5dd199e0da442a41d3837a13cc061886312e625e40e5898303a617fc301860d17e6261432282070f621edc3da8a4b0eb63674620897f15462f2c6a48976840f128c061820683a713cc251886312e6042466786b51b9625fc41987270fae204c5e587b51772123c4bb8c4f084a16fc1b58b210cd5012e4c582c1037a0a244b884b700c20c8c061886312e625e402589871312084446e82a1054a08cc4c181c303a209842ff860504aa096c412806909aa1ffc05281d284c313cc431897312f2042466786b51b9625fc2bb837506de20b441987270fae20fc4bb881f0f6a016436486cb096a112c226818d0302149424386fb0dde0e8c3d287110c9a2612119c5e30f7108460de84b7039628a44c1404b837a13cc25180c31312012c2ff86030c1a084430388dd130617743078593130a0da45e98ca908d108464c481bd0946030c431897312f2072c4c18bf3130a1e1c103cc4f1812081a025c4f30d6a372c41987d7107e1ed41194025804a23741bd8988804b2ed444b80c31302128c4c584f3075a20fc3eb874d0e4e2be42ff8989051225c425b80610622218c4b9897917720094199848f0422260c5c886050c220fcc1308267047a08941138529009615e43cf8469109e25121f9c71917761ebc4cc4211912e030c25183ad107e1d3410883f2891f14bc0ae8b0084230ca410b825d04c2099c135823d12760894675852500ae25fc4bb8bcb096a123c10882cd01f636f40f98d9287e7225c06184a3075a1c9c5dc886312f22b2a199c98b1302218c4b98bb5112e197c301860d0c0e1b9c33089830d8e33ac551897f176e2f2c4bb40258186128c27983ad0e4e2ee441f898915f20c8c431897312f21b243658a9b0c7a17b4294852f12fe0ccc0128b910c2225dc5dd8651174a2612012c5ed01860eb43a6861507de0fcc23487bb0eda0b1415b82b9004a213c37787030ff2098c663865104d2) (ReplayFast.packedGroup 6 0x24c48c832d065e197c49b84f30a9a106c492891f10ae21645b7831f07e622cc25a86a1124636bc193892f0c561a142c68613048e0d0a222c27b12322ed444886e705ba235c32f832b01262464196832f065224dc27984a30d3e11143ea87e10fae07f438487551426288460486b516de0c7c1a385ff08ae24ac247c52b08922d9423f810b01d62cfa22bc0931166018448c818f0946249448f885708f208940a58457076224ba112c0eb01e60b3439181ff0e2a01441124457831e128c578811b0166015c29689230ffa07cc6de444592320cb41978937031e128c67185250a5624ac1f9c4430cbe249448f885710b224dc5b7831f1166018407e87fd0c2601a41f9892f064e020c04086ad046e20221f9c1f318d509ee5da83f3046609ea1f5cbcb125d09ee5fb88d705de09ec448893709e6074432f830b0946063c67b852f063e249448f88570faa1f843eb8a4b142a28843648ddb0d6a18f41318283051e17fc1d8867d0baa24ba13dc891126e13cc0e884a3031e33dc295892b063a23e418f88b300c214bc29288590a9a106c1f587790ef609ec5258a210c261b2435a80fd0c7a17fc350867a87d72244251818f126e13cc2a6841b0cbe0c7447c8925123e215c6ed808f07d60a0c14287fd064e110c49786a10c561a121f9cbb50dce08cc5fb88d707e624620b4c16902350fce32f89371122128c279818f19ee14ac495831d11f20c7c4598061061614bc2928925123e215c42c869f0d3a03f430984430ffa01a41f987e10fae28545108ddb0d6a0a3c14285ff0762096c0f9892e87e724dc44884a309e6063c67b852f0a9a0fac20d83f2888703ec24543f38ef21dec5258a210d921ad431e8a7c81fb03f424543eb912224dc18e88f9031e13cc18f88b300d2197c2518925123e215c6ed808f05060a14193892f0c5607cc12d43cf80c22e720c1c001126a02540c1408b894613cc045427b8ef21dec5258a2116e1087667b8529091e181c1dd8a8d0d69060e5da800100a624d40c188ab052a09ec47a408b9912153419386110c0a022c3cf821d023509ee13d8887140624544a9832b12de23440308b9d162227d4444899f138a063c196832f06520d1c15d83b1010635640998aa9060603dc6ad43b189e6128c3888731064e1f543eb8a131442302435a812b0c22181426d8a5c864f1c643d784f3191215341358a5d085e18141b78a870d6909ae308826b168d0aee27986070b761ad452788370d8a1f746714183976a000402986e51156060c14ac31d1405060e47a818304f70c7c501418384f6063c44384a303061de43bd877d0f02292c5098a210e9e1f7465f8c89133e280c4ff84f30d921ad4604854d0c7a17b42ff841b07d61a0433d83d30f4a185414185ab101a32846638227088a080437d418391a209ec1398183126909ce5018223861625ba0c1ca39050a0a3c0c788870946088c41f884514421f7463a8c89133e2454501806109e62e7435a81830a9a33941f5899713e9088e17b8a39050a0a3c4438cbf0d9614bc38a8773064e267c0c7888714720a141478cbf0d9614bc38a87230e221b2454d8915044601845ce8ce513ea0a5427986cb0a5e14a465f84a3199e372c13983750fae09842a6422389e614bc142828f031e128c05980b7182a03cc67289f504460a562f686111775088e35a883910661c243f3811b0446323213dc8f5031e221c2518291133e280c51c84f30ef21dec67b848f149628842948cb1077506765be840516f6022613d8a2280a7014c0ce8117011106c62408b39023104b66df834a822f0b544a5408980a627b203ec8690859014e03e80530d520c1c049407392a21a9c3528dd707e501be16a88d880b31e043ee818f09460f141d8405380fa373403e8059033a022427a83cf14f2014c221406d831e2ee414787291b75014e037807300da063c251829506961de43be8a4b0e522a6c3648c550d961904292812d023a045c5dc805301d60b9c47188f10f0a23aa096c76f09d613c427a80c1016e115c16a893d17b61e7c3788735057604b40d843cf80b2067403e808909ea13c42758a79079e110a2bbc2d508b30b9c46c40db9176033c06d835a879f063c25182d505ce11643bc877d14961ca46308c87127a2eb21e6c8af11aa018406780db0f9102260c784a3079e15dc2bc8089079a023a2bcc77d0f021ca43ee8d57023915de251818f091e02f4221448f852a10ac584834a879f0b9c0c786a901260f3c16a8459061210f222cc18f06960a4446c43cf894633dc29787790ef61df43c08a4b14261ca43ee8c87076202f41e7844385aa10f635386a517620fce45a895114121b3c35e43cf99ee14a45598cad07750f36677811c878b14bc67b43b18946153464487790ef61df45258a130e520dae2518c87197e04742348c8106ba0daa1d7cbbb14ba152422587130fad01f603e837b865609d21b5c3af0776098203ec07d05f32344133c30904e9058604a88f480fb01f437480a104ca2452050cb7f133901f603e819d012b0b444a9407d91ea01640c7888700fa1f543f087d71496285450987e506960a2c142828f014226cc04a84f105f102564d98cbf00b2063c443865f094606745da8161079e1b2c292852f0a5601e404a880d13ea0dd423484610d9211642d8844482c3058467b40a180b2063c03e87e10faa))))) (q (q (q (ReplayFast.packedGroup 6 0x14410c8d53166d07a6197832d0c8a16d41488dc3045a08040288b370e2215b438b87570461078e2da892f0972181c2b3866d1022207440987ef0e121f945108d8b023b15fc35a821908b6117c08e41dd98c628dc64141d9807e00e401e8cc30455060e16a8183129d074e08f8ccb059207bc3ef81d1834e36ac03581c38d5a1d7a0d3c5070a2e1d7a0c1c2910b6a0c7418f88fb116a0c2c049811f025e06f40f883c3129904be45a8cdb19be0b22079c5b501e503de07b812f016105863618bc2828f107c5b9412d83de0774402412b8892125c1ea41099a622bd2079c1c70c1609c2076c0ed03c607640f4877681db23540f781dd0f9101b60f0858c80a704cc4f380b0804b0d142288001000a24b44a582d513d900161a284510002009449a834508a200040128255004a0d142288001000a24dc5da889100a601b4459821717560844499408b816e03b4096406d868a04e4407405985ba235a029c32b0d52246a012c0f302c20d142288053000a022c0798025176a280c0c78887094606f416480b300da016427484eb09e2042456181a7028e04ac3bc877d14961ca46bb899f06660eec4ff412b837a28e414182450522245464989fe821303cc002883a80b3128c036818f110e04ac1e28059023a28e439287270e5209141488a4b14261f6465f8c3908d215342a4835d1902098448a89ff0e360dbc4fd8d6313e9009601280f38aee014c0de82c903060424049830901e60b5404580b3094601b442d893d00e60a4451c877900b2292c27584f10775042635480f385aa00144aa40a994be1f2a045c32b12de0014045883a811f1f7463a408b8656024c16a813a800b0d142288001038624d40e1834508a2000412a81c30d620d145da8451000222440028b6f124a247c42b84f300a606f40e8865f011628a4497408b89e6063c2518cf70a5e14ac0e681c101161bec37a86f10f5e1c8c079808f00a2015c5d0877b0f0228843ee86b50a9a18442174005868a114400081c3126a070c1a28451000224645da88910d62014c0de82dd11ae2dbc1a38005125e128c0c784f30d620d1451489330dce02a45e585db125604242248d9d0bfe1ed45c085928153248c6a2842516061f6c3228bd6800b0cac251818f124a247c42b84f3039a070404586f5057a001408484490a5615d42a487dd0d2500160e081cd01161bc460c86f50e460cbc25180050fc203cc384814a8117128c27980b7089a302404587b10f6a02a4419881f0aea1ad2002cce30d8a13cc251818f0a9a32240e081cd065a0cbc1a386fb0dea0014378878f0e461d1c60c80f3029636bc21181d30e4a0e7465e820504363542018c03100bd023e0e081cd0946063c279811b01161ca405b877d0fb21bc40478ba083a7128c27981c101163054388814b00a21c9c3958a210e021ad42bd822a8117128c279808a8387014c0de81c303a60c7c18e830b12de05a4164421d85a223d20e9c4a3031e13cc0de82e705aa074c18f831d19ee0c2c207852901260b2405983cd025601b408e80590e4a1c9c3948a391496284c6e587d905221b2465684690a9a17b42be83e70c29074e0de8cfd063a0c7c16488fb116a033c0308cde83870d145da88ab03070d145da804a82d324541e788d08257128c036821f00b228e2045caf10e4e284c6e5857d08d100961a2802480a70d14228805306d501c601d8dc680a70d1422881d3068a11440c180710002014c0b484a3065625bc27982e705aa236404587d50fc21f5c3848a131442302418e831f11f622d4030812b02962ee407580b305922aa469c412b89e60c7447d831f0d6a250c49e885b065e0cb419587110e6204ac26d81c3196221b20e1c943127a216c0c7832b065e0cb44a883b10385022e16a82e711b2128c0c784f319c615342958949043a08940458daf01f22502045c31d011623ea112c3450cbe109415d86e70449022e4a1893d10b6128c0c7832f065a022a10ec4a3031e0b544a1893d10b60b9c46c832f065a0a3c145829111f6022e19381c312a101c61a2845103a60d14228800100a6060c0b482e70946063c2798cf70a5e103c185831f05aa236442d893d011601c43ea87e10fae292c50a8a210d9228e435a863d05060a3c14882850bfe25441d8867d0baa2532038c4a3031e13cc67b852b129224f442d807112a22c5c559821d044b25045e5894c80e30c7447d893d10b6197c03881c3929a1754513408b85aa063c279831f063a23ec49e885b0616128c67b852f081e1b9c34e865f144e253403887e1142a28e4147808a80e3128c0c784f319ee14bc207830b063e01c451c808f01170a141d84071894613cc0c7854d04d633dc295852f0a52103c3bc877b0efa08945258a2103861ca405b86b504c201c4045436b830600040298d0102d109ee06083f4844b1df4394877b14261de4525818f094601b41b541d3976a014c0008183009605a65da827b1232111416e889111ae074c1958919065a0cbc194893709e6063c2518925123e215c3ea87e10fae07f438487551426288460486b516de0c7c1a385ff07d624ac1128169029632c43018715075e1ccc09543eb8946123a0b4c919031e128c492885708f2115c11284b502d1074e46b893709e622440c78ce30a5624ac1f989331bfe074c15d83ea87e724dc671852b12561494251818f0656) (q (ReplayFast.packedGroup 6 0x11c03e86b509d2157429286cb107e284c53781c080fb20b44198a4b0f6a1b243658aaf14de192443a807c839b171422887790ef6292c50986c90c7a358447d81f116222fcc2c780b30c6e188c1b4803514de017c63481c1918e271c0308cdb07b9036e14880db123e215c49786070b760704087cc1d069619240bf818b021e34bc27786b481b70c7c01281cd0c0e036a0e6c8cb121e01846cd82c903de07443e640db863e0a442dd8c1d0c82192447d810f19621ad427484ef03820d2c0be817f0316213406d885b1a5d036e03080db059205440f7813306b507062dd877b0fca070442d808b852216ec3bf875b0ce61dec3f28c8d04a21df43a78c1d0c92043c35a84ef19621904012853d01161e943e187490f52327c1c8410f8b760a44012853d107220cc41a8a150eaa1ed43f3875b06963234339817f0316043c1cb822a83830d741b1857e8227008c0c181150616024c18f8291020e009408985c505aa2dbc4598061037e169c2d18399013618f43648847108a28543aa8795069605f40e685ff0b162fcc0de81f31c161ff443f83b9034e07020e6c6c910861d6c4228795107e288416a8c1d0b7e248c35a866f10fe13a420d81c192561574224849919c106fe0308859041a17bc35686ab1752145c0358637052e06fc0a980ad0ff9044e0e08607022507061488595004a14f416a891f10ae24bc2dd8c1d0c7a190432481c119621ad427781d91422073404541d9923e1bb43d388570522248c0ec8a5d072205fc3398d17069507660c5805106961df45e2874f166107062dd8291107220cc50a87e7069632340bf818b00f224340ec408b852216ec60e86490c82129402b836f14222f3c0e0841f0852084435a84ef0f3e2974378817f0115084641688391066292c50a87930d960d2c1d98b7302fe2212102c92f05aa253208ac183063e008c012832b01260c7408a891903d322d447d86ad03ab018409781ef1002033c0d3875f00d636aa08ac32b01260ca418f8025022a17fc30381130b8a2fcc2c582d5006e21645b788b31a82018435586ad06ce2ea40d3813300d6075418141158656024c1a4832f065a0c7c14881150226171416a8b6f1166350403086ab0d5a2ea431b8bf30b16310c14b81bd06d2248c1d287fd094a11e405285bf00ae2f3c214807115f50456195809306920c74197832d06520c7c1488595004a14f42dd82d5123e216442b8b6f1166078c65886b509d213bc07e8051022a02cc05b80c108be11740df8cbd0bde15fc5c188ef0fd90456028891f0b760a442ca81e903fe0b3407581150e4e1cac3f2875b191a312c37e41e980a21654012822b04fe1d2c3a98cd31246292c39684c716b631bc24c892a83c716ec41c883303b21c243f381ff191a0b3410280eb0e861d1c60a807900a204520ecc5bb107220cc41a87550f6a1f9c3ad8ca104563234339805104361c4427e8375182a1bbc226846683ab08dc0e4c5ef02a5044e16a892e821f00e4089810f1902086a0dfc06102ae054403481330ff906e609981a702a1060e18c8083810634fc44940fd865a0cbc388875706560a4459b8b21189615a440888130bea1f946aa408385aa19da011c02311ee222c4d189c9140227f44aa82d505be345449b88ad012603f404183e51ae9020e18a86450b6a0a44012853d17a630044238843142a1d543ad834b0ce205fc0c58083039607240df82c103061ea438883910406015c11541838f461bbc30c844d037103f60118a0111ee27f44aa82d5126e0d1416f88ad1a2a024c1448b6f08a20d5c6ba83e50756222c4e48955052234540498349065e0cb41948317018619142da80250a7a03f40288d75030608441168a0d0e961d4c16287ef0e5a1a3c2cc8c2f0229060e0de81cb13ee176c56340fd865e0cb432285b50522009429e8c190e221c643c487970fa61ebc1c886711022207440987ef14961d545098c4101fa135c225853108ce28b42b38c7281fb13fc5b2842c8047008c048c06f1bd9008e01180639bc60b544a84023868a060c011853b1261008e0c1844105be0a44012853d0b6a191468a831d03b207745b783191122247c0318bd31a863004423883f1086180c30686b3142a1d54509873d0eb60d2c338817f0316020c04881af0456080c3888a5d0e82305422581d50046119a048c113021e0864231868d0b31020e2da82911b8608b4101821a80c7024c18c831f1166047c48f8891052216d40ee864503b200941a283490d56078c0f485ff0c0618343598225037a08c433888111036292c62080fd01060144048806304b6096411b82b281fb1494355832d10b2247c59b821f16e613544958ba9096603f458d84371ab508c611884291b7a248a118c41b065e0cb448f853d166e1c6410f84d508961ebc6208ba9072220fc28b806b081212943d94225923e224432285b5052208943388811103a292c3aa8c411c1608b40288b37043e13542188ba8844b0cbc19685b5052214f420d821b045a1d2c5258c41043e10a449186ad0bb6162c1bf8ba8843f1494196891f166e2dcc26a892b175212cc221851700d610241c687fc8437014402b8b1884231d344098bb7045a19c40288b1883d30ca414885b503ba19140ec831d0cda204440e88130fde1c243aa8a2119621ad427781e9042208ac0ff82cd01d6046c22e81148423) (ReplayFast.packedGroup 6 0x5fc6698bfb124505fe2dd810f05221a5c34a8687094a015c0bf40fd8cbe022c00181d11232043c49b831f1166085c54b8695126224d419480fd125e171443f892314ca24b418e88f900c21aac0df86ad059a2ea407d838b0ff903f6196832f0cbe022c3608329021e0a4400181d110ae249448f8919126e1a543438607057616ec18e866d0692207440981e30e121f9465886b50afe13bc22f845b18de03f20bfc36f0afe2f3c3f687eb0fce10a450a8761102a0d2c1d9866d02fe192444241d183a2254c22c81d112aa088c087865f011607444aa831f12a60d145368a9904c20c740f486e712962e5c58b894084c3085c4a98a6d1532197c22886ad04c225342e28c69063a23ec0f8812084c3043c18f829105760c740f4894a83a30b54501822305aa197c0458a03063e234461f831d122a05a40c58199825a0b220c5c0fb1551043e0c5810f000607440c5810f0006066416f891883330ba40c5c10f1126000c44882d51155043e0cc818b021e008c64a418b8cbe062a12ac30912dd0936224824c81e70a340794215894e085210dc495043509460ef8c20849b1a246524221895a0882122c49d1a4d08c62558bf8844b1a6424d421f86c632f20b0c6d502c1086e34b8bd082571a640954219807e1032108c4b30a8d07761a28bf683b318bc6c641d58c4e272a0e6c4011a65062e354808a823b171c1d2410f804622aa045c02314060c640458023012a24d2045c02314060c640118a03004627fc01188f5031604740e682910046009429e899f110e271449a89f51c2616ec0ea808b021d075618f88d1138a221c4cf829106520cac196832f12de254c18e834902d21ab448a81e30d561ad449f84e900d636ac6ac41c1863e07020e8c1d11269074e45581d185a6254a08ec023023a280c0e6c023063e0c7418581c1926a24544b78169162104760c5811d0046280a08ec02313fe16544fc802313ea008c47a86070ace19141488d430cda09c41a48811103a204c3f787090fca288408e89588317062c0ccc02312a5062e01188ab05a624d2090c58d10fa18dc311800c80470484542802282470b9c11940238246008c0c1c2e71231048e16e8022824304840118d0700460b74126412185ce008a08fcbd3149223f208acc8f0c722a3a025c2e90095008e0118a850229020e36880830d52024c43c83070a321a9435e86a70c66241a041c63503e2020c2c886a50d4e3332039c2d500e50456011802b0049044e43c808301371a9435387d08107145431c86bc80571b4401582d50d52024c1848307116a23ec28c8db90d7a1a9c023c639180d00ae36886a901262a3c642851916a9008e01280230106018c08980230056020c45688f708a226d443985d5004a026c23c83a5111a197c02385a10cae0c5c46983050bde024c18a8a831aea2d2c6b8404788a221cc2ea8b91057e009436d865f068a0c54541828917ee201c514811f03e6011c40b41138056340a04dc53d0d7e151c4f2408398ca00ae18c802b00de235a015c0250046217c01180830056044c2e58107004a1b6c228892300ae0c7c68c8b6f1166045404d86a2822b0d1417789230b961b6c090892f022a16f42d085a70c7a19540ff86c90d5a211c5d487550c6210d4512822a824306fc2d3411590b21b6c19580930d561ab45d48631086a145c03586850812184c1ca8131033200d40a84113804a042616a831d06160c7c0f480928057020c0838025004600ac031c4c71a1a158a015c0230056018c48c85d501b70c74036407d944e242a036ca2711f5018e2ea80250db60b5418f8d1916de22cc51480610c5607cc3fe80478d561ab432e84350ebd00ae0418107068a00ac1778047004a12cc1d3879b063e0c741858093116a075447d4047929a0c7c01285af063a0c2c04980631282129402b80471291018e46681d3122100ae1d38083004a008c36d831f05aa24c44978923116616c418e84a500ae23e468c8047125612cc015404786de11241cd83b30f22284c3f2810880571e6c42c86ab175210d428b806b0ab6159429c85ef046e0bfa011c451068a008c02388f71402018c03682bf00560c5448b807d0b8a2fdc06d8dcf06fe35d206dc345057e2fdc144810706ae0bba03ec2911392268c445802508a227dc43985bb136a0c1404981131682012406d807c8227072c2dd80c305221d2c3a6874f149628343f28d73058a1a3c15b86c91a361bc43248dbb02fe328a06dc4311ae900ae0368063008e280447b802308a20d14195809312aa00ac541828906ae26e46ba4091835e3272015c32b012625540618291111a0094228834513ee21cc2dd89b50ba2131c54182890692048c6ba843100fa012457e849913ca33741d183d700560f0203ec4c70ba20f2409083a306d2279424c8c3280db011c681406398ce011e03180470121017e1e682c8808f0a44023840b0822318c0ee88430b5616ec3ad89bf063a19bc48285ff0b1a07c418c8924808f0c640c1831f0522041c0118595068a045418e830b0126044c06d85c505de011c2ff858b17e601b40f88037058e1ddc45886ad0266017c1a5817d029e054420286ab120d017e083834505de0c7c0e64047820e0d14228802505de171418f82910a7a07341a5817d02fe062c47d81f116222fcc2c780b30c6e188c1b4803500be2f9c2638c690772))) (q (q (ReplayFast.packedGroup 6 0x162c0f983690ffa11840c587bb01661c24571407d80fa24aa02fc0370632017c0ee8829050b29b410ac023128d07764a3814d8116254205bc08b1805017e02f811d1806022c16a892880bf12cc16a805992522a5c0114037829a342402c814d136a012c05b81dd060a0c5c4b7803700bd076615d847080bf0d14469888d08a212dc355806110ce017a01bc9ef095a279429582151402015c4fb81cb062e234c0c785bd042e0afc2288285062a245c3558867143a0a0c03080370d5a35d40ec8ad4849714ac253839b147a0bfc31e841b04950a1625689e50a560854500805713ee129c0c785bd068a12dc1a38d5f0d5a1a7c35087d9108207642a5841b17c619ea0eec4bd062e234c541827b057e077213dc88d0581081619582c112dd07463188684811f318c4de8845031e023a0a6c31900b103b66438b39090500de0fd803711c90066238817901a2006202cc05912aa315c02cc205016e012c185896f029a016202fc2bb0a9d0166083805f1232041c02c805f863e0c741a282e7115e0f3402f80ed0266335c05884bd0eca279a0a6c30b12de0c7c05b804b020e0d1410b81d1029a0bbc25688b501be0aca0ebc29113222c1451c414d92320e9418f831d020e0a1414788b5057a2504295818f145e037c0838345093e09ec0eb88fb129e254403081ef0b962b14400814d00a50af651780df068a2a9403081ef021e206213dc93d0b7a09ec42d832712950a3e1a2890b118e018451780df021e2ff2142c31f063a07a20e8c30b12de0c7c05b81d105aa08865b788b3095a018402182bd04421aac5bc41d1861625bc02580b7074a08cc34b82e917d6063c295849d05aa215c48f89251246015c19389310b7a075c499833303a22a6c67b8245108e20fc27b86b309da03c450a87e5191a0d2c142828f0de629741b98cc083a3015c0c78329068e326c0d7822b0e5207443ec8dac8667172c3a58a4b11c233aa0ebc5bd0c0e0a4421281d6864f015c24e852b031e1a5c2d8839b147a192c32882ff083a109c1838b3714ba03c41224307969213b437f424b8d3e1a8433d86830c26092c1a142ff8a9634741da42e9863e12f416a82d390b22dbc45982c180c20af62898a59057711bc0bc80d106c90ace66b8a2e84ff12b46888bf507b2137467a427b882226ec51e89bc84e3129c24f89da84670b54495412f8452080437940b7868a02dc0018023143502de05b823305ce02de13f804b04e21a1c344812f1252215c48f8925125e24dc49188d7125a015c252836f0b7a13cc0c78aa112d61eec3db87b5083a1c2450b87d91b0a09ec52a857f191202dc61e412f84c23404344804b05aa253446c8941129612941b784f3063a194c230830b11f622d43db896f142e018452a81bd025d09fe13f86db04e21a5414b8a970ea224c214bc6db05aa2a643a88a6c84ff09ac0458c0484e3008c135c92904c30b544a3425596ce022c596423582c227fa10eca751269086632285b30b2d078e2e18b0d0b162a740e9c03706c907461968542837f0c6449a41bb8d561ab40bfc99308dd012e02583451769045635481150d79012e02588911bca225208ec6db14ad012e02581d2821f1d9402940fd9b62228a045c08b01fa21aa045c10b126a246416e810b126a008c48c869512622a5c3438857124a247c0bf810f0cbe37fc46b808b125a063c2518a651472334c491877b0efa1dfc3c084b517e20e8c50987e50e521d3c3ad87dd037e24ba045c10b126a00ac045410b823a254c0858458823b042c16a821c8217042c0878291042e022c08e80250d0e1a5454c8a6d127a216c4a189531296063c25181bb162e28e44a0877b0efa1dfc3c085d1185a12d41d18a130fca1ca43a7875b0fba25340dfc27b156632242dd8c4b0f861d0c0df857f1932160a0dfc5bb06d20f1c1e08049083631dc04841bb8116042c6ae411d82160afc045802b12a5042e148808b021e197c1a282d502161a2434a8c3f13f605fc08e89ed0dd22c5c51c89b30ef60e8c50987e5154e23440508915119227d42e38be8823b0b54085869513f630fc087808b0d62041c22886a912de047428c8ac3186e22242f7820d0e8a15642a98443025a0b245ce82350375047604582d505f1042e0bf802505aa043c148808b0d62041c2288889037e03f4085811d11a21464561817d0bde0d2c10687790efa292c394874f0d9218f40e889b315c626945db41d1874616a208ec0fd04a9042e4b785951112009429e810f0522022c358810708a2278c24c84490612234428c8ac302fa17bc1a5825d041a1de43bd877d03fa292c394874f0d961b24299863d0c82074408585a9023a168a085ca13133e221c4fa89650b7633240858c150e8602420e8c4990902046c02b8051043106fe0bf802505aa043c148808b0d62041c22889fb01fa25bc62a884706122854468834b0a3205f4561417f865625bc07ec6a90117197c045800303a224d448c805903a207740e8865f0116000c0878937063e22cc1488217152e1a544988919126a041c22880fd063a23e40bf85c510fe2efc4918399094a29942df8057125a12cc0df85a30c7a078c33685ff17e6162c0de83691c162e8c1d941e39022207440a875b149628543c989dd0d9a0d2c1da84e90a4a05f44cd417f83a2197c0458003126e03f454b86951262246449a892f0c0e) (ReplayFast.packedGroup 6 0x75c112411380aa00ac0108073095a012c0838b6d00fa1aa416a8cd9074e171453f887880fb12b4122407380560154010804b00e606ac03e86a9068a044c0c1808b004629944f54113868a12cc08a80a98116044c0114073805600840d5807281072a6410a4073809600840158083008a02a40a689d5139e0a442df842503ae063c0d183990c8a2efc4e9402b804200ac039818b8546235a039c06f005701cc015865f00421aa40c5896e830724a4001821c80e700ac01086a900e625ba089c0030d2a35a203ec923134e000c011402b80960154022802100561aa44b781830422044c11984ad00fa2a7c0598d290449060e0e08a5b095a2db40ea8107022e075c16a839919b101f6606829106961e043ee8183094e075c3e5839900f9060e0cd892c8227379c0548183022507066f380a9030627540a6c2d50299060e02b808b05222744438898f139e28e40c784a7084a2c1c3bf8a1d14a6068c1b6857d0eb614bc2948a91164100ae0108a850055044e41e89328153269c04589b080ab0114010804b01521aa44b780550d5201bc3974055822607040d580550422060c11941c182261aa40e084bd048b14440bfc6a50d4e05fa0e0ca9700462f7a08aca191251044e0d5811501060b540e08112822b0e9416a8d911b66252a054c0450042012c354896f01520454119c3051245045608a80a90cbe062a112c3051259062e1828309031508760008928831733ec459411581521aa408a805504221cbc0c1c305031504560548115030508461828932822b144436883050229078e182892a83072a5c01187fa8153296c05480738306197c09c807283070b54089c309116902a60898055030623ac47988ed0a5630440c780a88307044c0c180571bce078c09c82d5145e06f41088a1d031e252a108c28b052210f20f1cc0d03c60d2c3bc8a4b05aa2fb20f1c29103ab0c2446741138306070435486d10612044a0e0c4bd1869060e083821103aa0154266818310ee277c0e0418384aa078c01188e9139a060c4e7421196c6008c4d341e384aa008c4ea41d583aa0a5c0e041d584aa07060118260831724ac49681838a56063c529412f85aa0a12022c37b00430084501804506160c6418e81c0808b00844a980211406088c0108a03063a011418f88d1063224d40b4808f83163562022c0210096280c022831d122a041c61f84d1063e009446889d701b6018428e806b069e023a022c021008a09ca076c17d030a234428980df009a055a022c02112a6011401082d10439036e35580a78d5a24fa047c80501a236aa022c02111ea008450181bf004226cc50189f5063a01144eb831f11a205a42898d591b5601360e68474808b280c0258b91126a0c7c18e803791a205a448a86ab0d5a24fc164851700d636ac09640218042341c0108045006e23dc02680db12aa0d1404785c501da276425686a3014e1b9a076c0230006315a047cb2b00462764256808e809b012c0108045006e013406dc96f1a2a2552026cb0f004627644f783a5009a27f42e28d41014f029c2c586ad03a9029e1c48d74809b27942958b0f136a015c253818f1116268c4e4839b0b6e36c417f8a3d1402255420d841d084e18f432586510baa0b5449b80a718da1c943a58d8502360134161812e814f063c1948b3709aa2d240ea87c50cfe1c243aa8283193501160108955004234544b7804513b212f416a8937068a0c5448b805f84f60a22022c08b004628041088b0e8043008416e83190305008606d805f006e012c0228021044501b61368d108043041c1a2802100da33641d385c505de1aac356899308e60b1c2c7406d80420d141d2806d0b8a298c2d0820f0dce19d45f9406d8632252c18e89191b6617540364021868a008404785c505aa298c37386ab0d5a264c2c584730b1e18a43158033135d023e1d38da880430d141d2808f0042078a047c5c514c6168437386750caa03242c540218632008202ac27101da26aa010c9df17d6063c076808f014e08cc16a852b1536247c4918931108e211402b839b0b6e08943848761048a0ecc02a8203040235dc01086f281db09c424e89a8814f0cb41978beb031e277c04782330a5603b416a891f124624c402b80a6808b036c02f80370096011411141e38632317a022c319008a0c7418f88b5123223ec06f8b1081931ab44c940a78a560e6c2db830705fe28f420e84271a79011618c804480a715b42cb4045895a0e942498107068a092c2e28a9d0b42169c31e8045014e0c7c5f5818f04d60b544918a9711ae24ac364852b108e33dc529870916de13a44998d850c5602cc02981e2814f12b42498451051e2fac0c7826b05aa215c492892311ae24ac02b852b19d6211c42287090fba361408d854b0166029c075842718321c74064801b15521ff2147cbeb046614ac6758a5f09f5092e256828f05aa2fac42c89231916235c4958931031e015c2db824b16dd0a3e18f826b85aa22ca06dc31901b5048e25e8d111a562e6a06dc1230446012c083834501b60c7418f81e905dd036e02f84bd006e0b5435586ad0376143c5d4407d8a4a344202fc34500be01f405bc003000101f6091805f006e012c111826b00461a5403e8919129e05342e280da80fb008c34b8689016e0c7c2ea8beb09e6128c0c7831d05aa01f44918ded16de22cc31580611452)) (q (ReplayFast.packedGroup 6 0x23ea002c01d004211443588019000a0d1401288d10366008c022891501421ba435b83df06fa01ac687404584ca007201bc51b07bd00be24e8a42804b099c00e40238032001400e80210976144415783de8043001400c89d7011627fc01082770039008600c89530032007401082a31269008601b801913ae022c4ff801d000a012c0838345004223440b080250d2a30fc4fd85cd19ba0e8c6488a9d140a2e740174021806e00644eb808b13fe00140258185017a00844f68025094613d434480231676118a010c01913ae008400e40238d2a30fc01189fa806f124c00c89d7011627fc00e80050096041c1a28059126a01140b08025099e1a2434a89fb0b9a0e8c6488a9d006e0154468403782c227b40c7831b154e00dc48a87bb0a4a18bc50a8491069620140cc812d0506049202cc2a3003901565028b9d157600be164802f100901161bd801c806f02f40c4401d8032280c0df803700320074501831f11a2037c0258107068a011448a8a2f025a0c2c087896e808b006414a40378032275c501801d004a088c00c8c3f12a60c6449a831d063e05a404788d0803b0064501801d037d008e1d18cdd0b9a2a741e083c9100a0e046c1401d8032280c00c831f063a00dc1114019803a2a541738018803b0b7400cc05511b2012c0838055068a0bbc0258023003a0114002801900b201540838cd90746252c0318951052228e43bc8c23129d01560228019000a007402a807305aa062a039c04b0046001400e801900b20dec16a807d0d5225bc108829114721de452583051be501be35286a70d722b4c00b401980e6006439786a900390066002801d008a01bc03984c10032020c04a804b052228e43bc8a4b1536007403981e304e90256011801d00e601f2041c37b003900664998211062a25bc4898317119e147c030801880fb0a8c4964073800a0114260801d05aa2364039887700c601f4025894912a20a4451c85f30ef101f616a8023129501ce022801d000a01bc0028045098200745b6804b05aa008c606894b00e625244a88ac1129d01ce00280f90095017e26085db00bd018e0118005009603e408b4045804600740028345008a12d403182d50152060a031c005003a01140ee80598d9e353a022c023025e0162011c01d000a012c08380630086008c0ee4043898e144435286a7005705e4237837d07c5008e16a8a85005500760028345008a12d400e888d008624dc001802313b225c418b84b7012a0a22021cd01003b011400e804300e60c6468c831f044101ce00284b5068a060c04580231bc6000c34a85e112622fe448c4043808a0b54021830b063a0c7c4b78005096a22d406f8209167a352c28588fb00c21d7c4004043868a001402284b5003a0b540258107063e010c45a83a314f6121c3328a4702ee31c44f3404385aa020a00ec005008a12d40258107068a04240398063008601f400e8319063e2dbc4998dff126224bc45982051a85007625a80430ba234ec1d18a7b003a048c54e80fb124d01f625a85db17960e0c158810105de11cc2a8855508860f2c01380e280e7042418c802a808b0d14039807d126e12dc022800500b20c144b78289062e2234260809580c21aac4f881d880fb0014039804500b2130418c8d19063e2dbc459806110b21aac5bc81d880bf0e0c1e383c1013a01040148a76808b012c0398107068a0bbc0228005098e01cc1a2807d126e25c402f84b680fb011400284c700e60c643fb831f05a500761e383c1013a01042aa801c808b01cc0158319008901ce097807305aa2554025830b063a0c7c4b78107068a23ec45a80df145e37ec0f7810f100101ce16a895506160c7418f81e912dd01be3678be080b30d1454b800100b101562e88230808b2764587802280570014025810712522464045802312661a5454b893105ba1402002c02b000a01ca010c08b04690016037802b0042001402286a912de0c2422886b1012901160028451005626cc02588f500ae01144f6818f00421ac4083834513ea16f413289150d5225bc195805511a206cc06f80a108ea0b2435286b7039a06f409682f302ae287407b81a905062c5202ac267004100160158045004200144d986b10096041c4eb84d3011600944ff86870d121a544fd895300aa27d43138c7f17ba2c341ec83fd03ea110c354816f0a69015647a805713da129c0c785bd06de1194384875515c602cc164852d037a04b4116828b122901160158005004205844ff808b13ae12a461a82f8800b00ac02a896f171201544b78045005630fc01086b100fa27b4002830913ae025646881b301be34da03ec021008a00ac0b089ff0216275c288807d122a18d40f882c90b2211b40bf407d80aa09e2022c02b008a01ce49a805510d50116022806f80560252022c02b00421ac4022866712690116025802b00de041c2688021187e011422886b100aa25bc18488d10366037c238406f804200ac0b0805512de0cac0158c3f008a27d44d988f50b7a012c02b83a513c627fc2f48291023e0c144fd893500de03b41a5406f8ef21df4525874f0d92348c11540558d520082022c02b0042275c0458235004900ae022802b00421aa44b782dd060a2462022c2e700570084015818b00de00ae0158055008a00840258107068a01cc256811300fa0bbc354806d12de0e641198d7d0422) (ReplayFast.packedGroup 6 0x5e20eec20d02f10766105817883af0e8c0bc41d58b8a05e20e8c5cf02f107262e481788383174c0bc41bf8ba205e20dcc5cd02f106d62d281788367168c0bc41a98b4e05e20d3c5a102f1068e2ca8418833716541d441998b2a084a0c7c595074d06362e18178831716542f34189894213cc0f2405989de0162008c3fb0825003e05f8d04800f0044003800f0312217416d8888831300143ff40ad815a047a043c0870769061641b86b4824b1ef40928237027a095a0c1c51f0c4e1b5c35e417993f6001430d40a389da1ad2014c029014505c627a8b2680ef1ac403b416f848e09bc11f41158f6a04520b3c6d317690596413859082c7090c32784b682c311fc23e80ef09c103e603080f902c1032e4b884b700c2032c0b0c06102ae054403481330ffd05360118988824703bc3c5411f89ca2c7a087c003056a207a01bc0371785040e055810281ef0e141be898c80ab015447f40a18c8e080c2ce4071848a02842e285dd0bb601c407b40a18046197c087866911ba047c07b8071006202841d281bd17dd047e36886a2821f0e0c5588a770c42010c428847681ef03dc011865f11ba364401883a481ef25dc5da8981004626141d38db1029902864bb8bb5112e015c4c080230b7e01c4018897f074a00042d38755179901c64c08977004626141d38db100da25fa018c4ad00e200c44c1407192762ed444b897700ae260425384ad0b2a008c23c857104fe0e6454987990f221e4c3b687090eaa1f943ec8161112e015c2df84a710c625e44b981cb1ae602846b68287052613a40388bd50232042c4c540e18c6e188c5d3409d838a089a018c9810046197c5da803114c62b944c283a712ee36c44bf806d19b100c637386b902fd008e07b8022805b36c44bb402381c219a446e8737005a0a2449d80230d4200c2011c2df112e008c4c381710baa17844c18977172225f42a783db07c21e8202ac625066100c601880e0806b03044804031823e05c4018897f096612b405b403181ee1cdc4b88035051201844bb81710046261c4328055099212f444b897d1722260c3158a2903e61ffc0dc8133034e155c018868480ab03dc39b8971006a0a240b88023130e2ed423c8061099a043c3ff8069013a1e8428e805502ae055409881a8823f05c426084c7016d047600185670b62287c60540238046038208ac7d9005d008e07b8987004625dc08a8be1016d0456011897710be261a016c0f70e6e25c2011c02d12760b540b2811f02ba00b44be88970046260c48e8b910e3d00b649d82d5123a00b407b873712e20a2401a80d11b3d00d607b8737096d008e4c3802312fa12f408e402382ba24ec48e8451005a0b7c07380e5015a261c07b84510baa0eac4328737096e25c431581a7145200c4011402d930e00cc01a8167005a260c0b1893b05aa12dc48e402d805a03860ae891c805b261c013803501c226040b7897702ce00b40198865096e25c414480d501ba225c4be8b9111ba048c15282990c3e003409a811482e303dc351416f898e05ba0b3c15d02cd05be2f08cf881c30574070898b02cf247407b873681c31ac40b3897d01c20374144891c82cf0574228853d02cb02dc48e41638baa2dd207bc93b02c6365c4c380f71b31048e12182a102e103de5da86cf1a260b5448e80b70512048c03080f70ffe01a404e87a10d3e0d3a0b1c93b05aa261c48e86cf096d058616a891c81931aac064415d85aa24ea0a6ccd912fd04de59486b4825f0a4c1438a5c825b14245ac40538c7e014a092c7bd046e0a7a091c06101ee03743ff41158a0e0722089c6d1016d042e06180bb12fa147c45c41018d92059c363406f89822b92021c2c7123a01bc02180330d2207e40fd80090202048c030897082031ac45da80e302020492021c04300df044c08a40438d220b1c01981f903f600240da82c7123a042c4bb8033016606f409180d900c20bd44ab897100860ad4092898100de0b1434e897f0ec614ac5258ceb188218f4544412382462622085c98902160454089810b858e00cc0de89830cd207e40fd800902161a74091891d00c225c4092c51f0d7a1a9c415410b91ba16e448e83ab000602cc431897302460364030889705de255c15a82c50ec61da45258701142e2edc62889710a3e042c2ff86090cc61af43638aa31241042e6058587130a0da40858a9c8247038c08fc2df1275045e6d8897e822b0b1c48e8033051212dc06881df0ffd044e35286a713262e9c28d863302fe162c35e869b1311043634783d082170e94084c4ad08dd04066cc898880031274295869708f21f843e28977074a35bc2128db10f9626140c0818d0202000423f4101908e1fb43cc886312e61a3426c86c70c7a2c841f683f102020edc2bf80570d5e1682080c5ab0b41000629587e1093a25dc3e58187117236c44c28d6f09d2109429e8697108e1e64075810d1276000419486ca80030b7416a87f311ba24742df8001076e0da423a80f981ba03443ff40f781a2043a076c005122a1b4c47f40a98d521a9c09b40a1839608b204ec50b1b0d0256311858c811f18e4503407182ca01c2041cbc117621874489407d883619aa039c1af0456080c379406389e22ae202cc44b08c5015621c82ab03a1012e0ae8162808b2b2448a4031849e0a740e44025880200c2011cbc7004329ac2c6401d80c2)))) (q (q (q (ReplayFast.packedGroup 6 0x16442c686bd0bb60ff466640ed8da6044a071c2df01af0bb449d40cd92a61a9c6bd8591019a01fc1ef83fd000a262435e88f500ef1aa416c8076819b033417580d385ae254a066c0050d4e1a94069409b800a1a9c352809b019a0b84069c989174e177456b40cd923a0bac49a409b8136246403f86a70d52033417282e31af60f7c47a859107fa1af403bc35500ed0336002893a8137001404d809f859e0b5204dc005123a0b6c49a40138d4e1a943548015002e00344ad8273061a164431a890680031a9435488b70d7a096c12c8001187609bc1208013013d01fe35386a5132601fc2c88633000a2e9c0768c1305ca35ea03fc6a50d4e264c066807f0a3611d404d80d703c2034c13540d7926a00140768988813701fc28d817f0136162434d86bc80ff1a943538993019a026c2c48015002e00143ff80ed1752035c35e82e500fd035e36983de8137026c35286a71326162c2c782ff0d760b1c23a40cd8d4e1a94019800d0a3611d204dc09b019a177c53340cd81361a9435389930b16163c0f686330c4e1aec06b801502fe1054260830481371a94353899301c6162c2c781ed0c66189c35d80d703d6005423a8367182600141108043019a026a071c6a50d4e264c0e485d9045e164431986bb002a005c0068475019a00143ff82e11826026e07181390135033635286a7132605fc23a8297095e033463e87f481db0c1c04dc6a50d4e264c15f80fd05fe093c0c6809b0d4a1a9c4c9884b08ea0afc07e82ff049e1aa42c486bd12de28c412880ec81371a943538993013503f635286a7132603f404dc09b0c66162c12788d081fb1a94353899301fa197c42584750306162c2c7863301ae0bac51841838d4a1a9c4c9884b08ea093c0c1818d9af616420c1c1db146103f635286a71326212c23a8571138216442c5803301fa17640ed88cf1386034413540fd8d4a1a9c2b889c11326162c12780fd020e27fc0c1827a81fb1a9435389930ae227042c5884b08ea114415f80fd031a22a406c88ce84f71a94353899308a20afc313859105f211d44b08033052207da127c27b0756175412781d484f709ec183c6a9035909ee353827b1af609ec4d986a50d4e264c425817f0d520efc1ef840912de23446da806b01db0c3407643058d4e35ea13dc6a50d4e264c42584750da6176c45f80dd01a210545a686bc849f09ec36986a901261a9435389930ae20c3c4258109047e093c6d889e90d7909ee14a816302fd04b635386a50d521e0c4b1863313ae1b4c6da830f118903f635386a513260bfc13d85d50bb60bb4454812d113a05fc08480fd02c509ee35286a7132609ec17fc6a70d4a162c2c786330c6a005c4d6427b8d4a01fc35386a505fe18cc3138783113e05fc176827a85ff1af436986d70316275c0bf84c311550be61ef851b13ad0b5616a898885eb001447f418983ae0622179c2a30d7906163038184814316d405042198d2a0862000c6d700010ba629e86e285cf14f426942dd8a7a148a169c53d088d0b4629e8416850b158414242c98abe0a12161c55b05090b062b28284857b14dc14242bb8a0e0a12159c50505090ac62588284855f10fc14242ab8aa60a12152c51705090a8e28a8284854310c4142429f8a260a120cfc19f05090a7628c828485331b841424297897e0a1214ac511050908462648284834b1b7c142417389660a120b1c4bd050904be0d2828481f31b4414240f18db20a1205bc4bb050902a62018d1e80031b54000406f898e0a12036c9c5000a25e416d8942800300140004031902a19aa000c9890e3e02a44c480230002260c32f86e7016e2ed415f821700de0bbc03681d500620e940d385fb042101b64bb8023050a063c6d8897f095a01b2000c0a913162624011865f0dce000c5da8863016e225c303870f02c6072c2dd88ff06220a244b88001157e19143f187e7149620545c54001804616ec303828512e6218c4bc820b12ee00c42538bd5084a015c4bf84e909da13dc295800101f233c4384875502fa19045db811b01e204ba0b6c11712ed02a6054816b861a09d2054c9a10d4e02dc4c488ff0d52147c02a86bd0d4a325c34f806b08e2010c0688ad5163609bc568809f02d6054c5678173015105ae0b6816b01530b3449d409f8152020404f81528097012c6c742918026002c071428f893e257a145c3fd07ee0f2a142c4cb13d90276146809c84ff0dfc696427b8986062a092c98712a20b6c4ff4007800e049207bc00701ed074e00381d284f3001c39f4277800e1b72139c00706c909c600383dc84db001c539426b800e0f5a133c0070d1505b6003816c84cb001c3094261800e0cea040c007010109560ea858e849f147c5d786bc827f001c098813f0dba0c04281401d9272007445a403b80762af2125c93b029322d40a4895082bf14bc0af8548831312ac24341798176348209bc4f30b720dbc30381890d1a04da018c03102f1091658e8178847f1654659420f841e05e211acd6702f108ce5df8178846322040bc422b970605e2113ca9d02f108965d2817884471654623422197d205e210ec59513f10856555817884272d6c0bc421197ce05e2106c7f302f1082e69d81788413305c0bc420599ce05e2101ccdd02f107ee621817883f32fcc0bc41f1997605e20f7ccb902f107a65cb817883cb29ec0bc41e394c6) (ReplayFast.packedGroup 6 0x128c0bc43cf86560f361918a02857b001415e43bb800a262404d83ba8793001404d8988878b0cac1e1c6ad161503ee4c385bf12ed02c607d84e709c602c4236844287770c8c19543b986220caa1d9cde7027e26cc2de89f4876314341c843af8a160e420d9c1dd03650c761c3831c819b1a9c06643ab86420caa1d4c21705fd033609f827b0d4a0332187c30f0655033609f8d79019a24fa06fc0df07210e9e1308302874712ac6e0424581f2091216fc00501ae0af65a2898885472e7c1518c96833f067c1c840d785be001406b40d981b20e42159c2b305790a7e14f8390873b02b4142412f825e0e420b2c6a902c90e461c888d0846703242c841eb8c2e07ac40140fd827e01bc0b180fd04650e460028391117109060e5824082cb0014352813f131206741ef4037827e00da0a4c1df02c904fe32f8149027d0e5e3528dd887230b6c45a414985b6197c0a482e505aa0b6c1c88395864a25521c8c6a905ca06b416a42c785d60b1a1c5c32305a90e160028aff00450e06188837b82ba0b5208ac11516c903061bb80c115d9086e10d897e86e72b846778d7682bb0014172815c86cb0d942c642e187fe100c237419d833a0b8217ccced05c1018603082e080130024170424384860be2023c04705c106ae0d582e081130224170400180020b82003c00705c1038607082e0811f023c1704095812a0b82090c12105c10db612184b686d70e2c1704365904e0b821b1c7cf05c109de13b82e086c32584170435f96fa0b82033c06705c1019603282e0848f091c170424984920b8214dc29b05c108ee11d82e086b7188c1704357848618ea034c06905c108e611c82e086ab288c170425984b20b8212bc25705c101ae03582e0869f18dc170434b8c720b8212dc25b05c10d2630f82e083e707cc17042a7854e0b82154cb8d13fd08de11b82e084a7094c170416582ca0b8203cc0790eb9067631c86d7055206744b04347851a351a15ec2bd05910d0e002889715fe22aa19dc62b05c1098e33982630cd508862da8645084a10ac210852b0a5e08842b68bbb06be028211fc1d308e9078e11f81e2866700144c14061833e25c4065806105760a943af87fe827f001401140cf820e0bc2004c2a900d62b5409f8009019e2e4a09fc2a915aa01ac030880503a600cc687813f029d0cc615982a3127d077e0ef82e0865f005c006801506cd06c624c81b0865b255400282db13150c160e385bd051a109418241e783ce0b82046c26b04e20b72043c08d010d0cae16a8934864f13dc65742018ade080218fcb7505c10c7651982e0863713cc35a431985520b82132c833102a210435a866b0d8e13a413243178a521b1a18ac6a50d4e03dc23a430b85b60b9448c430985b6275a182c60b11362eda17fc2d712a50be635e86a5181e11ba17ac1bd19550bce25582f2838b17a40e242418c0e0902179c1d703ca05dc24342e185c223ea0bbc17705a109066b985bb0fca028c1e88587191a0de4347800e8403080454040a38c0e16fc50687e5144235cc6468d6518a2028c12042ed83aa162a170c91505b60bd2104c449092a14ac104424580de091216bc8f5000a0b5c4c442c3853227fa148c525059109fe0e5860715f10996292841b058508fe07e806f046107161d281a68113022412b417f800a05fc4be41ab84ca1a020bfc2e513ad056e002897c825b05cc35140fd80de05cc1d240f5838a0a34072cbb717462642023c625008d022e0378ae480ff058c07c86a280ef1bc40bf40198892125c231401380ee006407a80770032004c0ae801305ca01da009c077003201fc0098929025a25f2009c0770032004c48e807700fe03b404586bd0d4a006435487c68027004c14881df01fa1aa403b809301161a9c35286d305c203944738db5061e22ba07ec0770116004c35386a50bb609fc2c5801503a50396045807715be01fc072858b07fa0082072c2e10d5201dc04982910356022c56f801303e6077c0de807f0d4e1a942d581d5031e056c17980fd047e0bb440586eb01ca05d444940fd854603f211fc30f047e14844e18db1138d0bce176889c82b71aa404982b509d2030c162876b0ed21cb4382870102b630920bac0fb092202c40ba82d082b7015c2528ae3023208a4231803502b608041b042e180ee06ac0458adf0da6323c46b893304fe36d4151892311660bb445e8890852301dc14882d58032247416d8918858f0b6c46c429180ee0a4400c8c2a852301dc354830d0125038e071889684ff01dc045827e80ef01dc13dc005131101b6036839684df01b462e407380da01ca128c06d141d081e0368206843f01b410f424f80da2b2a126c06d049909060368cfe845f01b45ea422180da28b20cac06d032907de0368a5c83eb01b462c41ed80da329a0f5c06d07a5078603686f683b701b43e141c980da1e920c6c06d0e2101e60368078830701b43cf417f80da1c0a09cc06d0cb1044e43789d681a7026c49a4077813624d404583df12a6034c03f86a912de314c03b8db481a7034c47a40cd81e20bca04dc2cf12a5022e35286a70ae227040098633002a003400b807f0f06022c3ff809b18260b940fa409b80261a9c3528633002a003400b8571138201fc3c1808b0ffe18d415f81f705d635ea009c09b019a18cc00940fd85da227a066c07f0136033407686a70d4a)) (q (ReplayFast.packedGroup 6 0xc16287630ed61da4525872d0ec21c040258c5b02322ee44c8822908f601b42b5810e80b312b46a5846f01660da4592405389d20fb4085818706e5012638f8307004616b40008c0b0fce20543f18a4b0fde002c0ad83ed000625cc4318049173e03e43228aad04421b1a024c0f300450006005815b07da085c01185ff0c161af464b869f08e201ac02180008077002c0ad84c108de0df464b402182ee123200cc0c31426081c1d6400b8092260c009893b004225dc02489830076035c44b84a50cd2237402b815d123a030c00c898b0046002c2da800312e6218c0298a13064a0c4402c80350d6613a427e808712fe0e6c537864503620dc4460806101de04e402d8219168601ca043c4a500ae030c2da800302e61914030826500b6357c51f817d0521014e01d80d7112e19a446e802112ee015c252815d123a030c393811901d62b8c41f87910f7e1fc4005818f004616d4001897310c602644bf839b051e04ac02980a1010e051a04cc17309121914520403b9316002c010818f12ee008c33488dd0b6a01244c1815d123a13cc25084250646045c06b88970186015c18889570d5a038401a87270f221f5c08c83b70a8a03ac1b485250b161a8424440359426372c17a83ac803304fc430898b004225dc011866911ba002c2da80491306057448e800312e6218c06b88970c8a030c02b836d094a0c944b88cb500c2016c04c811901d603041948bd31802211c41f86b30eaa284c00c8035181206bc01d40c18042002c02489830cd2114435582cd0d5a088c34e836502422e9c18181f3026609aa04cc4a50e4a1c9c3958a4b14261c043ad8bb705ea2e2a030c0610e4a292c0804061894a015c6628ae280b70a1c149824f032a2f4c6928ae28043057448e802106da01240098982804301244c18013004205744b8891c804301244c185db0d561ab40708adb174d002e0058049130607540ae891d002636044b8836d13161144011805b12ee128421286ad01c20d9409082ed00420da401281d307fa04cc0a9815502fa02cc5458a511ba5016e35680e10d560f5a005c049130607540ae891d002636044b8836d0cd2114402d80fd0132002c35680e106ca0bb403081f90406074a030c365024200840e9802507fa04cc22182ab02a5002e024898308a219a40ea815d123a004c6c0836d05de002c030819f03e6032c15d8120813301244c184510cd2057448e80131b020264177800b04690266024898303aa057448e801312e20db409f86ab0d5a03845d382ed06fe0e940d381a903ba196a02dc1d5027e022c09681e3074a069c0d481dd1c39002e0df819f042219a40ae891d06da0184005805b01aa01a41028127029e075c082404981c619a446e815d123a072c01185bb12e6218c0618b9112ee0124303860913161aa404c8957056a0b143b180c1048a159c68d87ef021e080412640c18cd223740ae891d0396030c02480230c0e262c22880ed0d52255c15a82c50ed61c143b181fd0132182c5c885bb12e6218c2518c4f1866030413785730f1a048c60f80c307de2d92091c45102ba2474076897703d20e7c10d404982ba247433488dd172225dc06181cb004616ec001845112e6218c024898b01da026460583d10b0e3144646824503d21a3c346837706ea128c4bf82c50ec61dac3b481fd0e5a1c143ad816117722d94293853f04c5026606187ed0eda026416240498cd22374011815d123a1ac406181cb0b7625cc43182cb06ee0dd4024897f0932048c6b982c506221a3c15b884f06da0f443ac87e30fd61f9c382881500b209443218b4e824712645c880c3039616ec00187630ed61da40fe8705142e016460583d103ea048c10f404985960da40ae8669123a23745c88977004609fc03780c3039616ec0f28c0b07a206fc0eb868f078e06a4162804908750796083815d0cd20bbc46e8023123a09fc5c889770006218c3f187e703c90b2e083815d0cd20bbc46e80230b76247413f8b9112ee000c4318c331aca12643f187e712fe079640a8311149601bc2dd83f10d3a25745c581d703ca18f416581b487e301bc4ae81e887df13a45cf406186da01821c8c15d123a0e440768b9f07a6325a1c8c3ed173e1a7c23883ed173e010c35b825a829f053c1c8415382a60e420aac15507210a7614e8390854b0a941c842bb85760e420cbc1970721019e033839080d301a41c840d581aa0e4206ec0dd072106860d0839087db147c1c840d181a20e42035c06b07210f6e28e839087a714841c84135826a0e420a0c141072105160a28390826304c41c8413d827a0e42099c133072105862418160849b1a34126424184fe0902110c69504410a2627b83d280c3018414442438026090a065c0cb051108ce0ef8232868f16ec1a342018d2a08021b2c1df06c905c62518170833b0f6c0ce4035894a00d2085c005021505a60ae816887d704fc57941b7800a365204bc5f702b5004604b801082df06dc0b743e783ce2cba1f2c9b3027e26c21c2c887027e220a01ec385115500e601c803d0451055e0ab839087c70af4455400985320cdc19182f8800f0c4400386ab12dd001e4fa81cb042e0c44191832515f225bc18c83910bfe001c00480a687c3229c2dd88a887bb0b3c195415182a20e421eccb0b06550f5e0fd8ba687ab04fc41043d387de0f9c41741799156) (ReplayFast.packedGroup 6 0x95a096c12100de0c4409582bf042e010c09680dd01a20074400412d853e11c40b182f082570c94090c04302420b6c0934121940603c4090412792aa0a544a9895502472b7c023c6a7008d0126097804880571ab40154121852a2ef2082c0d1020902be11b822b068202bc181410f81a2037440040fb846e0a02065cb5f00430084243406f800a01cc091800500e60bac17f405987a603ea025c081046e0c0a021c04300b20014065807280870164002807306160014039805905b6255402183210095010e02c800500e60b94087806f00b2019419580d7008605ac18288ac8087016402180051851045e00282db00e503e617588d880df049c02c404b80b2001403981a5021e197c09780530d521a94025835680b3001403980d306460014039809b000a01cc5018059075601ba02cc00500e6045c19580650086043c32f805905fe071c305828d05c603e2037c0f1025e014c35483df00972c4c025404380de0014039830b0642010a037c00500e6026c03740f385b20d0a037c3ab0087010c002807300de032e191830a80df0eec021c00500e6010c065832d00de0694097810f0cbe0a7402982c105421a941ab40cb800a01cc021812f140603c402986a907be0a84025c4070195010e0028073013a012c087800500e60194021812b01e6167c105411782d6280a025c00500e6012c04ec2cf16d5012e0028073008617dc090810f022e019419581cf0006182c25180c3025603cc619835d06ea0274162868f07a21f8c3f687eb0fce292c3848705102a012c5dc8823189e2c841a3412b8086049e00281268087010c501409d839e182c3b587690e0a1c0450b875b189e0274646834703ea09a44ba4121800a019408781210b76049e1638072824703f446c412180ca043c2dd82fe822f0b7c1a1410f800a053408782cf01bd043e1958323021d00de4ff803713ad043e07780438d52010a04bc09713ad042e09e8302820b037440241018c0e2074409876d1b96216c27b824081fb0b6c16b40fb87621e0a07cc8ab1c1a26ca077ca03027e280202dc19700b503b6591858281c7278c09f89e081c304d449f40df92a6035609f895081970a740ab839d02a503160118b8702ad02b60338023015a055a060c12f06b102ee5d98a028143028416d88f5172226ca050c33911b102660358152811b32340b04087800a01ca03fc065043a0ecc2dd8a01048a27fa039c001131100a60338157029e04d409982dd06be00a411c808c801704c4005406580ca0cca038c6a705e501b63ad896c80cb30c44fa4053853a1af2024c0df00a60a7c23a80b70091018613b808103420d6202ec3db00d6055a02dc1a1010101664ff89f50b7226ca014c06508060fdc014825a80ab1a941aa405381be0a7c2384049839a055a021c96f061a0caa00ac6a70029005e187896e802b005c024804303721b5c3528015086618b4016868500a60c6200bc6d70d521a9400b862d005a0674029c13f00a5012602186d7037204fc02486a5001a10cc316802d0d0a0c64029c953059e0eaa024c13f1009010e02180378dae00da021c6a70d4a04fc021893f0dae05fc09f8013019a197c3168b13005a01244fa805311ea0b8c329803c80a7074456c40498cbe0f92021c65f07ca0cac09f89d7027e004c4fa813f127e0dbc06686d70c5a00b457780c50f761edc3b68a1700860d8418c8b13080a1a1412d85ab037a35aa021c6d70c5a0c84016c3d30d79008e03381528017054c1248302800300040ae891d12e2360401680230016056c3d6846e805b057448e80010016056c029802d01ee1ab44b8402d80a6057448e80010016056c01683fd00aa2e9a016c0230016056c0a18049039a0e4c1ff815d123a008c000800b02b636044b8836d005a08e412c804319e501566c083ae80a700040ae891d0d5625c2024c15d123a0004005815b019225c201dc3c707820174169402d8046002c0ad87ff01a23692011c71f06f6002c0ad84c5112e13044bb8057004600044c580491306181c01d802d02c6109425683a510c6072c051874d102608a433581ff0c7a1a840da4049805a0754005815b095a13041d281a7035209f409f88c28077002c0ad84c1027e03ec38f402d8016056c0b184ad12fe008c260802c8003002c0ad80230002012401d84c1095a05b201dc00102ba2474005803b02b50126005815b02ba24740008163007701c402489828003002c0ad805300fe000438f402f85c233d2000c6a902ba2474000805500a6225c005815b12ee130400180590ec61dac52587dd007613a41f68187005e084c4bf405982ba24744ab82b50016056c0098983039606b416283ed01660c5202ac00b02b625dc0b3820a8003014c005815b0002225c26281670d450006011842502ba24740098983039616ec005815b12e6218c02c805500b60e441418bb70e9e2054000867280b701ac64b4055894e015c0e585bb0176061c6a68afd06e61c9c39484f90fca1f646288aa30f95014e009898302ba2474005815b004607040df88dd12ee035c44b805900a601541a5850919ea1a7c5cf4059827e0c8418283ed02c603e4121405380a603e41514053837e25dc0e088dd0016056c06b889700ae057448e80131306072c2d58023084a129c02986a912ae0ad402c897f00b602cc6bf847080b70ad425380570396))) (q (q (ReplayFast.packedGroup 6 0xcdc02182cf0656000c0048107068a0b6c1e282e905e6278c057852b153608f419a815900c10176032805900860074167832b039600b4037800909ee13b41a283850d660c444b7833700e615a42c087e30fda292c384875500ba0f9402b822d0452097c0ff82cd01d6052c08d818100f10176167832b0006018c363863d05b6010c35582cf13fe0f140f883eb127e0414017805c80e70e1403281cb000607840e481830e461e340398bc9108e20fc3b687e5191a16042278b8480e70024032852b0a5e14fc2a0806307420f9402b83b50f321db43848d73196d01be274801d00b20b3c19582db00de1aac585406f800e01942dd80970766010c4ff83c507d624fc07b806b1a1d018e003809700121494295818901c5016607e801d803a0b1c4a9404d8632014c02383490476095c0338145074d011e029805d075e24fa00ec955003a372403285b10d2a159c004802d068a072c125885b0c0e0404188864507a229345c5401d9b92011c1a28059003a092a017c197034209dc1308081046e042c12b401d805a00240218065062225bc42d801d021e00bc4a4849d0a56018c274804d032e068413b808104c208dc181813d026608fc129406380ca16ec30381cb0012001c00d87e90d6a08bc05a80bf051220cc1bc87e71919013623881570982013202cc02d057e085c0674047800e251a016c0f3005900f635880070086275c0db89090d4a0162017c4ad1a9611cc27483690fd100b64a980d7112500563a1818d00a20a4c0484007800a01cc00a813f000e2082015c6a50d4e020c01689c2800f0014039801505b6002403780650b7600540ae82d50396000c01584a3018630cc1ae8375000e09d415a82c50ec61dac3b48a4b0e5a1c1450b885b18b631845dc8c4f18a207da003c00712a900ae00280731baa00560038a03008600540b289fe802b254c002807307ba002403283e3002a03a44d9806f030e02f427a811513c6128c0838887133e072c1d687f10e4e1f5c0bc81710a9203ac29282210429005600483e30946041c0218451000a01cc0038a03133e01bc0328953059e0cac55a81130d5225bc15a82c50ed61da43828a170056018c62789ff06c200545738c0b0bd607aa015c3e300121144003806f000a01cc5018953059e128c083832b0226019455a86a912de0ad4162876b0e5a2ee400187631496312438285bb186600ac1ba845509d213ac56181970342020412e883103d900ae0048451000e01bc03285bb07c6128c0838a030006072c0898c33075a0dd4393883f17721aa44b782b51892316c162876b0ed21c1450b8c4f18a207b2003c0050012019403780070002057416a802b04fe0f52015c06500de001c0ae82d5027e0024279802b007a0f8409b86070fd2227418d8dcb06d220b441988130fce2afc0df8209114612d411281d70c7a01f41e0402b81ae001e04382bd115601bc004806512a60b3c195827f13fe002415e88ab00de01945c88007136500260158097005e035c004402f857a002200bc5e9038a0e94017400980ca00ac00280730086005c023800902ba069416a82db05d6023401184e911b2072c12588930186006a011c12f011e0d341308067004603140ab82fb0066094a047c12f00160302046c009008e01fe1c0896e8013011c0028073002e04bc02188ab05fe254c03f833700120b3c1958ab50186006c07082f913fd006e03286070d6a20e4419876d0fce0434162400980560014039895300fe0cdc17b82ff110e267c45580470d62005c097804300ca13a427784fd00a602cc0b4832b156a000c5c889b300160d64004829901c2124c24c845b08a6384c2dd89e31aca1f8c3f687e714961db440a82c517161a3c322808f0406006c073400985fe010c03f8017000a01cc09784e900a605a455a832b008e13f427782f712a6221c4cf88ab0d62019400489ff1c2616ec619837708aa0234047c0650b7616043f388150fc6000c525881f056e0ae4128864117150236032804300fe005c015800500e604bc274805302d20cac45582ff008e254c00489ff0b7630cc1bb8337001613f42778887043e029407380690066054c18082528017002c13b407f92de254c023809f0771014e0ab815100d604d41f44047808600140398017068601fc0d282db0176011c029407f8086001403980d90186000c0978065133e0bfc501883b042e072c5c880cd01e2014c4b780a100fe17fc04782b502420b144f187630ed61da4224849903fa1c1450b819110622594605808c82430ac41594017802e04840ae832505a9048600b8953013e0476192832a813f001404f4017800a01cc00b883b05b604ea00bc01702ba0f2206cc32b02ba280c07886a506622ef2024c13102a500ae0158086805f2f940d4402b80560a5c08e829f01b211c2015c11d00920cac14f802f016e0484188896f0d5600aa08ec11d059e04ac195411d82560cac06fc15d12a500be017809d065500be021812b053e04bc01780df01c20b6c4ff831906b20cdc056c267055e02b414240e1834a0b0a06fc0df005f04ac001806f076604841a280650cbe181c188896f025a00bc55f803f8c8a1f8c3f3811d1496205401f8b8a805f010c355812f053e01bc10b82db0bd200bc02e80e102a100be02183370d56041411c820d03de089c181865b074a12140a0802f0536) (ReplayFast.packedGroup 6 0x1232021ca47026204d4168848a80771aac271832f05a201ac0244035801e001c00484b51c1e00cc1888092806709dc0478131002e0c0c081824702f6137402e4027801e0b6c07c800e803f02ac07f80e700f60144013806505a60f2a00bc14f0d5a01ac16e401582a60544034801e800f002409f80150982005c02f80070075005e00080150012066c08480a9075e0374068809f06cd003e5a2809d001e280c19583230656005c17f8deb00632c2c005c3370015005e00a80b7053e11ba007c95305b2027400783d91405003e1e7800f066e1ab43558045127e00bc00b8063016a020c01882e9100a0d6409980b0801f0bc400780a3000e01cc053402d8342065c02d826104ee03ea003c0a3001e010c01640018026001c000800705ca001c16d800705aa0e540198117000d00ce019808705ca001a019c007006a00040238033034a0bac048404781ae001a019c035000e0b540258033008e03bc45689b500aa023447b839901e9011e1c580068067012c019889312aa001c00082d501860c444b78047014a01f46db8088808f001c040804700de010c035826b012a00bc09983fd02a5012e00382d50626012a02ac075000d012e00382d50102012c02a804705fa024a023c1c3000e020435586ad013e0cbc13980b3040900ce01a8946800f09ec04d80130656280c191827b168a254c1958a03000e0cdc58540078656280c1928a03006a0cac0038b0b001704bc35686ab008a24fc152806b02a6002c0198052800f09ec5a2832b04f6254c501831112de0cdc35582d700f226cc4558057006a044c4eb84a109e60c943568045127e00bc03580070e4e1d3408c80eb041a0b340ff80bf008e0ff405e8272817f00e401885ab136d01e6501832b064601e41ec405580a2029402a40798d5a1aac0228079127d0036032800c8067096c019813301cd02f60998152816305bc181402580560092037c03500dd023e1538261001501be04b806e80bb023c16e404b808601e2016c017005900fe0d0819704c2012a012c05d004a096a01ac013006a000416d803502ba0b5401f8323065901d61758000807f00d40408001007e010c02c82eb016201d4356807d065e083a058c15d12aa2c2c16a403f82ba0b5404a807505fa25ba01ac013006a280c1918a03006a00fc03bc3c3008900fe01f8097064a04142fc8077161500fe5858031007e036a00dc01b1615007600e8174807b00f406e8474803b09c41d780d1016211d2002c01d055100060028000806b0dec0698086800f00d400340b5863a001a059c3e7000d022e0458006815f08cc00340a98746001a052c1f3000d028e0f38006808b011400340a186c6001a04fc365000d025e0ef8006812b0bb4003409183c6001a009c013000d023e0548006811b08c4003408983f2001a041c149000d02060ea800680fb0954003407983f6001a03bcd35000d01d6064800680e70254003405f80be001a038c1bb000d01be43e800680cb0dac003406396a6001a030cbcb000d017618f800680b30d6c00340558b1e001a028c387000d011e1c6800680870d3c003403f8712001a01ec38f000d00e62c58006806f163400340318b22001a016c593000d00ae19d8006803b1764003401786fe001a00ac383000d003e2ef80068013176c003c087000e0b6c0038087059e0cac004832514061aa40038087059e0cac0d68008800f001c04b800901be0cac1ca808700860e5c0154009810e00244cf82db127900260048065005a0054018803d003a0fb4167827506560ad400182db110e0b5c2dd8ab5002e00dc4b481290fc61fb414382930fde292c3b6820118c2003c6b98076806f01942b385bb00060ad4004803918c200da01cc847107e1db43f28039058900de03286010c1219142dd800918b6310418b8aa317762d5c33880511b4e207200bc043002a00c416d803d07da2ef435b80310086005416d82d7042e007432f803d07da1a9435383df00d600dc00b831501ee0414237840903b20efc1de81a8806f010c00a803105b600f41f683df00d60b5c10b8bbd04ea0bdc00e865f001201c401b4039816603b201bc5e906a61a9404481b300a900c600a8043007a0fb4015c12312a50076021803d07da0d8400380370da600aa00ac01d002a0b6c5014015802a001c04b401580ca016400a85b10d2a00741a282cf065600c43038abf062200fa018c01d059e0cac188806080370cdc3558046802b007402e803100b20024032801d005a0d14167832b0006072c18880610c0e16ec0c2801b0d6a372c3ee80b5017e20cc3a68813107e1f9c01c8b8b191a19243778a0b002a08a4088815e80c325bc02182cf068a018409283c507d5018602183370d560b6c023c02f13fe011c18c810504720c0c0a0825680630074004802d00ba0b3c01884a7093a0b6c00489b3078a0bcc4f1405d800e0c22018c06f001213dc02c801d005a0194167832b039601740188847107e1db43aa8039048100c6032805d0c0e016400e82cf0656072c001806f001201843208c510d8e1f9c29f803080c30074167832b00b200b4004805d0622197c00184f709da0d140f0877500c2018c365823d066a01d40c0807305b626ca039c06503960024051885280c7002427b84ed03061e3400e806500b200b40e5852b07420b6c004888713662a8c072406192de)) (q (ReplayFast.packedGroup 5 0x35c00240018002004c5d98004800300041c58004800300140098bb3000a0b54192801301760014000800300fe00140d282db00460a9415d86ab180d000e002813f000206940b1800305b60b5419281268007001c097829f05920b04008815702a60344038811e8003000400780150b6610943228009000a0b5400183450026005c44c8849115a228400684a109e60fe41758a610c06223c29785291546076c0c18d490e722044409881b14261f7405c83251516002c57b8193009e0dc406380850df1005e002800f002a002416d80170026255200bc001094e001416a85b3084a1914001800d05d6236402b8947166a13cc1fc8a610c06216c00084a70c8a2a8c00c88131a91005600282db000e2502007c00505b603540024009800a0b6c0008005027e001c0c780091b45003600083270c1a01b441a400b800219143f78a4b04020c5c1284009895a032c3328470800b2d140028013140500161958953000a0024191800b064a00c2005c325000204bc00382d7042e197c0c5800b020a0f0c04f400b853e014c585400992a60cac192832b000a002419189ff000a03840158319001a002c19e833f04ce0abc03381ab04ae17f41aa400986460a7c09789ff01c2003400480ac801b0c64060400580262d140008a03000e26cc0068005065636c44f18451031e0b9c188896f0d5a0082002ca0306560c8c5a2800113fe0c64015800d14060cac2288325062225bc002802f05e20cdc35686ab05f224fc035825b04ae0c0405280970446053c40280ab1899001600382a9055a0012006c01313ae000400383a9002a197c0c589530656280c1928001000e26cc1918db113c601dc000818f001e003400b80ca802b0cac1e68014801b04140064015802a27fa00bc46b007100564a9832b14060c94501802b0035003e04b8036801b00040c7803d003a09e2004c02b005e02bc082804c800b028c15480050049001e009800717660022003c00906160c9400340099406026c08e8007801e035c0078007034a022a003c00f05ca003c5d980070716003a003c00f05b6255400782d5000e0b6c000800f00b604fc175831112de00bc01f823700b204d409e80a1034606640164007801e0b6c007800705aa0024194800d06a20182006c00101aa2f4c4498947129220fc5098a3a8013003c16a8027062225bc10b80350002003c0038009002a066c019800d16ba137c16e400d801e001c00480170d561ab400680e70ebe04cc04c4017805205440ab8133026a01a404f804104d9005600780070012010c00a8017003e122c26e82dd05a20a2c032807b0081007e004813f003d005600a848b0076) (ReplayFast.packedGroup 0 0x43809d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h27 h30 h58 h60 h63 h64 h92 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z4163,Z921,Z921⟩,(R u101 Z1938 101),Z2754⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3930,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1177,Z2194,Z2909⟩,⟨⟨Z541,Z4004,Z541,Z541⟩,(R u125 Z1493 125),Z2354,Z3335⟩,⟨⟨Z765,Z4072,Z765,Z765⟩,Z1751,(R Z2563 u58 58),Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,Z986,Z2025,Z2784⟩,⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,Z2234,(R u92 Z3098 92)⟩,⟨⟨(R u92 Z578 92),Z4021,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u30 Z1517 30),Z2375,Z3425⟩,⟨⟨Z798,(R Z4098 u60 60),Z798,Z798⟩,Z1791,(R (R Z2641 u113 113) u123 123),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),Z2058,(R u63 Z2808 63)⟩,⟨⟨Z455,Z3969,Z455,Z455⟩,(R u30 Z1293 30),Z2263,(R u63 Z3229 63)⟩,⟨⟨Z683,(R Z4038 u27 27),Z683,Z683⟩,Z1590,Z2439,Z3489⟩,⟨⟨Z868,Z4121,Z868,Z868⟩,Z1865,(R Z2668 u60 60),Z3719⟩⟩,⟨⟨⟨Z191,Z3908,Z191,Z191⟩,(R u7 Z1137 7),(R Z2138 u58 58),Z2862⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,(R u92 Z1431 92),(R u101 Z2311 101),Z3310⟩,⟨⟨(R u7 Z716 7),Z4055,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2485,Z3559⟩,⟨⟨Z899,Z4143,Z899,Z899⟩,(R u101 Z1901 101),Z2690,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,Z1957,Z2765⟩,⟨⟨(R u7 Z340 7),(R Z3934 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,(R Z2218 u105 105),(R u57 Z2921 57)⟩,⟨⟨Z547,Z4008,Z547,Z547⟩,(R u30 Z1503 30),Z2361,Z3339⟩,⟨⟨Z774,(R Z4076 u60 60),Z774,Z774⟩,Z1755,Z2580,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z994 u28 28),Z2030,Z2791⟩,⟨⟨(R u1 Z401 1),Z3956,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1223,Z2250,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1553,(R u63 Z2385 63),Z3434⟩,⟨⟨Z809,Z4106,Z809,Z809⟩,Z1817,(R (R Z2646 u113 113) u123 123),Z3690⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z1105,(R u57 Z2067 57),(R u63 Z2815 63)⟩,⟨⟨Z465,Z3973,Z465,Z465⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2268,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z691,(R Z4042 u27 27),Z691,Z691⟩,(R u30 Z1609 30),(R Z2458 u64 64),Z3506⟩,⟨⟨Z878,Z4128,Z878,Z878⟩,Z1869,Z2677,Z3735⟩⟩,⟨⟨⟨Z290,Z3914,Z290,Z290⟩,(R u7 Z1148 7),(R Z2143 u58 58),Z2875⟩,⟨⟨Z492,Z3990,Z492,Z492⟩,(R u92 Z1436 92),Z2329,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z733 71),Z4059,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1712,(R u57 Z2493 57),Z3568⟩,⟨⟨Z904,Z4148,Z904,Z904⟩,(R u37 Z1907 37),Z2699,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u37 (R u7 Z1974 7) 37),Z2770⟩,⟨⟨Z360,Z3942,Z360,Z360⟩,Z1200,(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z561,Z4012,Z561,Z561⟩,(R u30 Z1507 30),Z2367,Z3384⟩,⟨⟨Z778,Z4086,Z778,Z778⟩,Z1760,(R (R Z2592 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1044 u5 5),Z2048,Z2795⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3961,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1229,Z2254,Z3158⟩,⟨⟨Z628,Z4029,Z628,Z628⟩,(R u63 Z1568 63),(R u63 Z2394 63),Z3443⟩,⟨⟨(R u1 Z830 1),Z4110,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1839,Z2651,Z3707⟩⟩,⟨⟨⟨Z158,Z3899,Z158,Z158⟩,Z1115,Z2117,(R u63 Z2824 63)⟩,⟨⟨Z473,(R Z3977 u60 60),Z473,Z473⟩,(R u92 Z1422 92),Z2274,Z3302⟩,⟨⟨(R Z701 u94 94),(R Z4046 u27 27),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u92 Z1639 92),Z2464,Z3512⟩,⟨⟨Z884,Z4134,Z884,Z884⟩,(R u37 Z1885 37),Z2681,Z3756⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3921,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1161 71),(R (R Z2166 u105 105) u122 122),(R Z2884 u64 64)⟩,⟨⟨Z500,Z3994,Z500,Z500⟩,(R u92 Z1444 92),Z2340,Z3321⟩,⟨⟨(R u71 Z742 71),Z4063,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1727,Z2541,Z3599⟩,⟨⟨Z908,Z4153,Z908,Z908⟩,(R u37 Z1913 37),(R u37 Z2712 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2778⟩,⟨⟨(R u71 Z365 71),Z3946,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,Z2227,(R u57 Z3013 57)⟩,⟨⟨(R Z570 u28 28),(R Z4017 u27 27),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u30 Z1513 30),Z2371,Z3390⟩,⟨⟨Z788,Z4092,Z788,Z788⟩,Z1765,Z2616,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,Z2053,Z2799⟩,⟨⟨Z450,Z3965,Z450,Z450⟩,(R u57 Z1245 57),Z2259,(R u125 Z3187 125)⟩,⟨⟨Z652,(R Z4034 u27 27),Z652,Z652⟩,Z1581,Z2415,Z3470⟩,⟨⟨(R u65 Z849 65),Z4115,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1845,Z2659,Z3713⟩⟩,⟨⟨⟨Z164,Z3904,Z164,Z164⟩,(R Z1127 u94 94),Z2126,(R Z2853 u127 127)⟩,⟨⟨Z479,(R Z3982 u27 27),Z479,Z479⟩,(R u92 Z1426 92),(R u37 Z2281 37),Z3306⟩,⟨⟨Z705,Z4051,Z705,Z705⟩,(R Z1656 u94 94),Z2480,Z3521⟩,⟨⟨Z892,Z4138,Z892,Z892⟩,(R u101 Z1891 101),Z2686,Z3760⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2170,Z2902⟩,⟨⟨Z532,Z3999,Z532,Z532⟩,(R Z1473 u61 61),Z2344,Z3325⟩,⟨⟨(R u71 Z751 71),Z4068,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1734,Z2553,Z3614⟩,⟨⟨Z912,Z4158,Z912,Z912⟩,(R u101 Z1934 101),(R u125 (R u101 Z2734 101) 125),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R Z4165 u60 60),Z924,Z924⟩,(R u101 Z1939 101),Z2755⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,Z1182,Z2195,Z2910⟩,⟨⟨Z543,Z4005,Z543,Z543⟩,(R (R Z1494 u89 89) u94 94),Z2356,Z3336⟩,⟨⟨Z768,Z4073,Z768,Z768⟩,Z1752,(R Z2565 u58 58),Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,Z2026,Z2786⟩,⟨⟨Z386,Z3952,Z386,Z386⟩,Z1220,Z2236,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u92 Z584 92),Z4022,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u30 Z1518 30),Z2376,Z3427⟩,⟨⟨Z799,Z4099,Z799,Z799⟩,Z1799,(R (R Z2642 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,Z2059,Z2810⟩,⟨⟨Z456,Z3970,Z456,Z456⟩,(R u30 Z1305 30),Z2264,(R u63 Z3230 63)⟩,⟨⟨Z685,(R Z4039 u27 27),Z685,Z685⟩,Z1591,Z2444,Z3500⟩,⟨⟨Z873,Z4125,Z873,Z873⟩,Z1866,Z2674,Z3722⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,(R u7 Z1139 7),(R Z2140 u58 58),Z2863⟩,⟨⟨Z487,Z3987,Z487,Z487⟩,(R u92 Z1432 92),(R u125 (R u101 Z2316 101) 125),(R Z3311 u127 127)⟩,⟨⟨(R u7 Z722 7),Z4056,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2486,Z3563⟩,⟨⟨Z901,(R Z4144 u60 60),Z901,Z901⟩,(R u101 (R Z1904 u69 69) 101),Z2691,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u37 (R u7 Z1962 7) 37),Z2766⟩,⟨⟨(R u7 Z341 7),Z3935,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,(R (R Z2219 u105 105) u123 123),(R u57 Z2922 57)⟩,⟨⟨Z548,Z4009,Z548,Z548⟩,(R u30 Z1504 30),Z2362,Z3351⟩,⟨⟨Z775,Z4077,Z775,Z775⟩,Z1756,(R (R Z2588 u113 113) u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z995 u28 28),Z2031,Z2792⟩,⟨⟨(R u65 Z415 65),(R Z3957 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,Z2251,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z620 u5 5),Z4026,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u63 Z1557 63),(R u63 Z2388 63),Z3436⟩,⟨⟨Z810,Z4107,Z810,Z810⟩,Z1818,Z2647,Z3691⟩⟩,⟨⟨⟨Z155,Z3896,Z155,Z155⟩,Z1106,(R u57 Z2070 57),(R u63 Z2817 63)⟩,⟨⟨Z467,Z3974,Z467,Z467⟩,(R u92 Z1375 92),Z2269,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z693,(R Z4043 u27 27),Z693,Z693⟩,(R (R Z1631 u28 28) u64 64),(R Z2460 u64 64),Z3508⟩,⟨⟨Z879,Z4129,Z879,Z879⟩,Z1870,Z2678,Z3742⟩⟩,⟨⟨⟨Z293,Z3915,Z293,Z293⟩,(R u7 Z1149 7),Z2154,(R Z2880 u64 64)⟩,⟨⟨Z493,Z3991,Z493,Z493⟩,(R u92 Z1438 92),Z2330,Z3317⟩,⟨⟨(R u71 Z736 71),Z4060,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1723,(R u57 Z2497 57),Z3569⟩,⟨⟨Z905,Z4149,Z905,Z905⟩,(R u37 Z1908 37),Z2700,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u101 (R u71 Z1988 71) 101),Z2771⟩,⟨⟨(R u71 Z361 71),(R Z3943 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1201,Z2223,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z564,Z4013,Z564,Z564⟩,(R u30 Z1509 30),Z2368,Z3385⟩,⟨⟨Z779,Z4087,Z779,Z779⟩,Z1761,(R Z2593 u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1047 u5 5),Z2049,Z2796⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,Z1233,Z2255,(R u30 Z3178 30)⟩,⟨⟨Z631,Z4030,Z631,Z631⟩,(R u63 Z1569 63),(R u63 Z2401 63),Z3446⟩,⟨⟨Z833,(R Z4111 u60 60),Z833,Z833⟩,Z1842,Z2653,Z3708⟩⟩,⟨⟨⟨Z159,Z3900,Z159,Z159⟩,(R Z1123 u94 94),Z2118,Z2829⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,(R u92 Z1423 92),Z2275,Z3303⟩,⟨⟨(R Z702 u94 94),(R (R Z4047 u27 27) u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u92 Z1650 92),Z2471,Z3514⟩,⟨⟨Z887,Z4135,Z887,Z887⟩,(R u37 (R Z1888 u5 5) 37),Z2682,Z3757⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3922,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),(R (R Z2167 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨(R Z519 u27 27),Z3995,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 Z1445 92),Z2341,Z3322⟩,⟨⟨(R u71 Z745 71),Z4065,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1728,Z2547,Z3602⟩,⟨⟨Z909,Z4154,Z909,Z909⟩,(R u37 Z1915 37),(R u37 Z2716 37),Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,Z974,Z2011,Z2780⟩,⟨⟨(R u71 Z366 71),Z3947,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,Z2228,Z3095⟩,⟨⟨(R Z571 u28 28),Z4018,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u30 Z1514 30),Z2372,Z3397⟩,⟨⟨Z795,Z4094,Z795,Z795⟩,Z1773,Z2618,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,Z2054,Z2802⟩,⟨⟨Z452,Z3966,Z452,Z452⟩,(R u57 Z1253 57),Z2260,(R u125 Z3192 125)⟩,⟨⟨Z679,(R Z4035 u27 27),Z679,Z679⟩,Z1582,(R Z2432 u127 127),Z3477⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4116,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1846,Z2660,Z3715⟩⟩,⟨⟨⟨Z182,(R Z3905 u27 27),Z182,Z182⟩,(R Z1128 u94 94),Z2128,(R Z2856 u127 127)⟩,⟨⟨Z483,Z3983,Z483,Z483⟩,(R u92 Z1427 92),(R Z2299 u61 61),Z3307⟩,⟨⟨(R u7 Z710 7),Z4052,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1659,Z2482,Z3540⟩,⟨⟨Z894,Z4140,Z894,Z894⟩,(R u101 Z1892 101),Z2687,Z3761⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3927,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2185,Z2906⟩,⟨⟨Z535,(R Z4000 u27 27),Z535,Z535⟩,Z1487,Z2345,Z3327⟩,⟨⟨Z754,Z4069,Z754,Z754⟩,Z1735,Z2554,Z3615⟩,⟨⟨Z914,(R Z4159 u60 60),Z914,Z914⟩,(R u101 Z1935 101),(R u125 (R u101 Z2740 101) 125),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3818,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z943 u27 27),(R u101 Z1940 101),Z2758⟩,⟨⟨(R u7 Z336 7),Z3932,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1187,Z2205,Z2911⟩,⟨⟨Z545,Z4006,Z545,Z545⟩,(R u30 Z1501 30),Z2358,Z3337⟩,⟨⟨Z770,Z4074,Z770,Z770⟩,Z1753,(R Z2566 u58 58),Z3620⟩⟩,⟨⟨⟨Z61,Z3854,Z61,Z61⟩,(R Z991 u28 28),Z2028,Z2788⟩,⟨⟨Z387,Z3953,Z387,Z387⟩,Z1221,Z2238,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u92 Z586 92),Z4023,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u30 Z1519 30),Z2382,Z3432⟩,⟨⟨Z800,Z4100,Z800,Z800⟩,Z1813,(R Z2643 u113 113),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1087 30),Z2060,(R u63 Z2811 63)⟩,⟨⟨Z459,Z3971,Z459,Z459⟩,(R (R Z1312 u28 28) u58 58),Z2265,(R u63 Z3231 63)⟩,⟨⟨Z687,(R Z4040 u27 27),Z687,Z687⟩,Z1606,(R Z2456 u64 64),Z3501⟩,⟨⟨Z875,(R Z4126 u60 60),Z875,Z875⟩,Z1867,Z2675,Z3724⟩⟩,⟨⟨⟨Z285,Z3910,Z285,Z285⟩,(R u7 Z1143 7),(R Z2141 u58 58),Z2865⟩,⟨⟨Z489,Z3988,Z489,Z489⟩,(R u92 Z1433 92),(R u101 Z2317 101),(R Z3313 u127 127)⟩,⟨⟨(R u7 Z723 7),Z4057,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2487,Z3564⟩,⟨⟨Z902,Z4145,Z902,Z902⟩,Z1905,Z2693,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u37 (R u7 Z1971 7) 37),Z2767⟩,⟨⟨(R u7 Z343 7),Z3936,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,(R (R Z2220 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z551,Z4010,Z551,Z551⟩,(R u30 Z1505 30),Z2365,Z3359⟩,⟨⟨Z776,Z4080,Z776,Z776⟩,Z1757,(R (R Z2589 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z996 u28 28),Z2033,Z2793⟩,⟨⟨(R u65 Z418 65),Z3958,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1226,Z2252,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z621 u5 5),Z4027,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u63 Z1562 63),Z2389,Z3437⟩,⟨⟨Z811,Z4108,Z811,Z811⟩,Z1822,Z2648,Z3692⟩⟩,⟨⟨⟨Z156,Z3897,Z156,Z156⟩,Z1108,(R u57 Z2074 57),Z2819⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,(R (R Z1393 u89 89) u123 123),Z2271,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z696,(R Z4044 u27 27),Z696,Z696⟩,(R u92 Z1637 92),(R Z2461 u64 64),Z3509⟩,⟨⟨Z880,Z4132,Z880,Z880⟩,(R u37 Z1874 37),Z2679,Z3743⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3916,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1151,Z2158,(R Z2881 u64 64)⟩,⟨⟨Z494,Z3992,Z494,Z494⟩,(R u92 Z1439 92),Z2332,Z3318⟩,⟨⟨(R u71 Z739 71),Z4061,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1724,(R u57 Z2499 57),Z3570⟩,⟨⟨Z906,(R Z4150 u60 60),Z906,Z906⟩,(R u37 Z1910 37),(R u37 Z2703 37),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u101 (R u71 Z1997 71) 101),Z2776⟩,⟨⟨(R u71 Z362 71),Z3944,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1202,Z2224,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z567 u28 28),(R Z4014 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1511 30),Z2369,Z3386⟩,⟨⟨Z782,Z4088,Z782,Z782⟩,Z1762,Z2594,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1050,Z2051,Z2797⟩,⟨⟨Z443,(R Z3963 u27 27),Z443,Z443⟩,(R u57 Z1242 57),Z2257,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z635,(R Z4031 u60 60),Z635,Z635⟩,(R Z1574 u27 27),Z2404,Z3449⟩,⟨⟨(R u65 Z840 65),Z4112,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1843,Z2654,Z3710⟩⟩,⟨⟨⟨Z160,Z3902,Z160,Z160⟩,(R Z1124 u94 94),Z2122,Z2833⟩,⟨⟨Z477,Z3980,Z477,Z477⟩,(R u92 Z1424 92),Z2276,Z3304⟩,⟨⟨(R Z703 u94 94),(R Z4048 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u92 Z1651 92),Z2475,Z3515⟩,⟨⟨Z889,Z4136,Z889,Z889⟩,(R u101 Z1889 101),Z2684,Z3758⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3923,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1165 71),(R (R Z2168 u105 105) u122 122),Z2887⟩,⟨⟨Z529,(R Z3996 u60 60),Z529,Z529⟩,(R u92 Z1446 92),Z2342,Z3323⟩,⟨⟨(R u71 Z746 71),Z4066,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1729,Z2548,Z3610⟩,⟨⟨Z910,(R Z4155 u60 60),Z910,Z910⟩,(R u101 Z1932 101),(R Z2722 u61 61),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z976,Z2022,Z2781⟩,⟨⟨(R u71 Z367 71),Z3948,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1212,Z2230,(R u92 Z3096 92)⟩,⟨⟨(R Z572 u28 28),Z4019,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u30 Z1515 30),Z2373,Z3415⟩,⟨⟨Z796,Z4096,Z796,Z796⟩,Z1787,Z2619,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1064,Z2056,Z2806⟩,⟨⟨Z453,Z3967,Z453,Z453⟩,(R Z1256 u27 27),Z2261,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z680,(R Z4036 u27 27),Z680,Z680⟩,Z1584,Z2435,Z3486⟩,⟨⟨Z864,Z4118,Z864,Z864⟩,Z1849,Z2663,Z3716⟩⟩,⟨⟨⟨Z186,(R Z3906 u27 27),Z186,Z186⟩,Z1129,Z2130,(R Z2858 u127 127)⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,(R u92 Z1429 92),(R u101 Z2304 101),Z3308⟩,⟨⟨(R u7 Z713 7),Z4053,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2483,Z3550⟩,⟨⟨Z895,Z4141,Z895,Z895⟩,(R u101 Z1898 101),Z2688,Z3762⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3928,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2191,Z2907⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,(R u125 Z1488 125),Z2346,Z3328⟩,⟨⟨Z758,Z4070,Z758,Z758⟩,Z1749,Z2560,Z3616⟩,⟨⟨Z916,Z4160,Z916,Z916⟩,(R u101 Z1936 101),(R u101 Z2742 101),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,Z947,(R u101 Z1941 101),Z2764⟩,⟨⟨(R u7 Z339 7),(R Z3933 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,(R (R Z2217 u105 105) u123 123),(R u57 Z2920 57)⟩,⟨⟨Z546,Z4007,Z546,Z546⟩,(R u30 Z1502 30),Z2359,Z3338⟩,⟨⟨Z771,Z4075,Z771,Z771⟩,Z1754,(R Z2567 u58 58),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z992 u28 28),Z2029,Z2790⟩,⟨⟨(R u1 Z389 1),Z3954,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2241,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z594,Z4024,Z594,Z594⟩,(R u30 Z1525 30),Z2383,Z3433⟩,⟨⟨Z807,Z4105,Z807,Z807⟩,Z1814,(R (R Z2644 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1103,Z2061,Z2813⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,(R u92 Z1328 92),Z2266,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z689,(R Z4041 u27 27),Z689,Z689⟩,(R u30 Z1608 30),Z2457,Z3505⟩,⟨⟨Z877,(R Z4127 u60 60),Z877,Z877⟩,Z1868,Z2676,Z3733⟩⟩,⟨⟨⟨Z287,Z3913,Z287,Z287⟩,(R u7 Z1146 7),(R Z2142 u58 58),Z2869⟩,⟨⟨Z490,Z3989,Z490,Z490⟩,(R u92 Z1435 92),(R u125 (R u101 Z2322 101) 125),(R Z3314 u127 127)⟩,⟨⟨(R u7 Z725 7),Z4058,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3566⟩,⟨⟨Z903,Z4147,Z903,Z903⟩,(R u37 Z1906 37),Z2698,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u37 (R u7 Z1973 7) 37),Z2768⟩,⟨⟨(R u7 Z344 7),Z3940,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨⟨Z557,Z4011,Z557,Z557⟩,(R u30 Z1506 30),Z2366,Z3382⟩,⟨⟨Z777,Z4085,Z777,Z777⟩,Z1758,(R (R Z2591 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1011 92),Z2034,Z2794⟩,⟨⟨(R u65 Z424 65),Z3960,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1228,Z2253,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z626,Z4028,Z626,Z626⟩,(R u63 Z1563 63),(R u63 Z2392 63),Z3439⟩,⟨⟨(R u1 Z814 1),Z4109,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1831,Z2650,Z3696⟩⟩,⟨⟨⟨Z157,Z3898,Z157,Z157⟩,Z1114,(R u57 Z2076 57),(R u63 Z2821 63)⟩,⟨⟨Z472,Z3976,Z472,Z472⟩,(R u92 Z1421 92),Z2272,Z3301⟩,⟨⟨(R Z699 u94 94),(R Z4045 u27 27),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u92 Z1638 92),Z2463,Z3510⟩,⟨⟨Z882,Z4133,Z882,Z882⟩,(R u37 Z1876 37),Z2680,Z3746⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3920,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1158 71),(R (R Z2164 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z497,Z3993,Z497,Z497⟩,(R u92 Z1441 92),Z2335,Z3319⟩,⟨⟨(R u71 Z740 71),(R Z4062 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1726,(R u57 Z2503 57),Z3589⟩,⟨⟨Z907,Z4151,Z907,Z907⟩,(R u37 Z1911 37),(R u37 Z2710 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u101 (R u71 Z1999 71) 101),Z2777⟩,⟨⟨(R u71 Z364 71),Z3945,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1206,Z2225,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z569 u28 28),Z4015,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u30 Z1512 30),Z2370,Z3388⟩,⟨⟨Z787,Z4090,Z787,Z787⟩,Z1763,Z2615,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,Z2052,Z2798⟩,⟨⟨Z444,Z3964,Z444,Z444⟩,(R u57 Z1244 57),Z2258,(R u125 Z3186 125)⟩,⟨⟨(R Z651 u69 69),Z4032,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1580,Z2409,Z3469⟩,⟨⟨(R u65 Z843 65),Z4114,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1844,Z2657,Z3712⟩⟩,⟨⟨⟨Z161,Z3903,Z161,Z161⟩,(R Z1126 u94 94),Z2124,Z2839⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,(R u92 Z1425 92),(R u37 Z2278 37),Z3305⟩,⟨⟨(R Z704 u94 94),Z4050,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1652,Z2479,Z3519⟩,⟨⟨Z891,(R Z4137 u60 60),Z891,Z891⟩,(R u101 Z1890 101),Z2685,Z3759⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3924,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R Z2169 u122 122),Z2894⟩,⟨⟨Z531,Z3997,Z531,Z531⟩,Z1447,Z2343,Z3324⟩,⟨⟨(R u71 Z749 71),Z4067,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1732,Z2551,Z3613⟩,⟨⟨Z911,Z4156,Z911,Z911⟩,(R u101 Z1933 101),(R u101 Z2729 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,Z2023,Z2783⟩,⟨⟨(R u71 Z368 71),Z3950,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2232,(R u92 Z3097 92)⟩,⟨⟨(R u92 Z575 92),Z4020,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u30 Z1516 30),Z2374,Z3424⟩,⟨⟨Z797,(R Z4097 u60 60),Z797,Z797⟩,Z1788,Z2639,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2057,Z2807⟩,⟨⟨Z454,Z3968,Z454,Z454⟩,Z1288,Z2262,(R u63 Z3228 63)⟩,⟨⟨Z682,(R Z4037 u27 27),Z682,Z682⟩,Z1585,Z2437,Z3488⟩,⟨⟨Z866,Z4120,Z866,Z866⟩,Z1861,Z2666,Z3718⟩⟩,⟨⟨⟨Z188,Z3907,Z188,Z188⟩,(R u7 Z1135 7),Z2135,Z2859⟩,⟨⟨Z485,Z3985,Z485,Z485⟩,(R u92 Z1430 92),(R u125 (R u101 Z2310 101) 125),Z3309⟩,⟨⟨(R u7 Z714 7),Z4054,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2484,Z3551⟩,⟨⟨Z897,Z4142,Z897,Z897⟩,(R u101 Z1899 101),Z2689,Z3763⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3929,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2193,Z2908⟩,⟨⟨Z540,Z4002,Z540,Z540⟩,(R u125 Z1489 125),Z2353,Z3333⟩,⟨⟨Z764,Z4071,Z764,Z764⟩,Z1750,(R Z2562 u58 58),Z3617⟩,⟨⟨Z917,(R Z4162 u60 60),Z917,Z917⟩,(R u101 Z1937 101),Z2753,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
